use super::*;
use sha2::{Digest, Sha256};

#[derive(artifact::Relocate, serde::Serialize, serde::Deserialize, Clone, Copy)]
pub(super) struct Site {
    anchor: [u8; 32],
    occurrence: u64,
}

impl Site {
    pub(super) fn digest(self) -> [u8; 32] {
        let mut hash = Sha256::new();
        hash.update(self.anchor);
        hash.update(self.occurrence.to_le_bytes());
        hash.finalize().into()
    }
}

type Entries = [Vec<(usize, u64)>; 5];

#[derive(Default)]
pub(super) struct Sites {
    entries: Entries,
    anchors: indexmap::IndexMap<[u8; 32], u64, rustc_hash::FxBuildHasher>,
}

impl artifact::Relocate for Sites {
    fn relocate(&mut self, _: &mut artifact::Relocation) -> artifact::Result<()> {
        Ok(())
    }
}

impl serde::Serialize for Sites {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serde::Serialize::serialize(
            &(self.anchors.keys().collect::<Vec<_>>(), &self.entries),
            serializer,
        )
    }
}

impl<'de> serde::Deserialize<'de> for Sites {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (keys, entries): (Vec<[u8; 32]>, Entries) =
            serde::Deserialize::deserialize(deserializer)?;
        Self::from_parts(keys, entries).map_err(serde::de::Error::custom)
    }
}

impl Sites {
    fn from_parts(keys: Vec<[u8; 32]>, entries: Entries) -> Result<Self, &'static str> {
        let mut sites = Self {
            entries,
            ..Self::default()
        };
        sites.anchors.reserve(keys.len());
        for key in keys {
            if sites.anchors.insert(key, 0).is_some() {
                return Err("duplicate resolver anchor");
            }
        }
        for &(index, occurrence) in sites.entries.iter().flatten() {
            let (_, count) = sites
                .anchors
                .get_index_mut(index)
                .ok_or("unknown resolver anchor")?;
            *count = (*count).max(
                occurrence
                    .checked_add(1)
                    .ok_or("invalid resolver occurrence")?,
            );
        }
        Ok(sites)
    }

    fn record(&mut self, space: usize, anchor: [u8; 32], occurrence: Option<u64>) {
        let entry = self.anchors.entry(anchor);
        let index = entry.index();
        let next = entry.or_default();
        let occurrence = occurrence.unwrap_or(*next);
        *next = (*next).max(occurrence + 1);
        self.entries[space].push((index, occurrence));
    }

    pub(super) fn iter(&self, space: usize) -> impl ExactSizeIterator<Item = Site> + '_ {
        self.entries[space].iter().map(|&(index, occurrence)| Site {
            anchor: *self.anchors.get_index(index).unwrap().0,
            occurrence,
        })
    }

    pub(super) fn extend(&mut self, space: usize, sites: impl Iterator<Item = Site>) {
        self.entries[space].reserve(sites.size_hint().0);
        for site in sites {
            self.record(space, site.anchor, Some(site.occurrence));
        }
    }
}

impl Resolver {
    fn site(&self, space: usize, path: &[String], qualifier: &str, item: Option<&ModuleItem>) {
        let mut hash = Sha256::new();
        let mut field = |text: &str| {
            let text = if text.contains('<') {
                "<generated>"
            } else {
                text
            };
            hash.update((text.len() as u64).to_le_bytes());
            hash.update(text.as_bytes());
        };
        for component in path {
            field(component);
        }
        field("");
        match item {
            Some(ModuleItem::Definition { owner, name, .. }) => {
                field("definition");
                if let Some(owner) = owner {
                    field(owner.type_name.as_str());
                }
                field(name.as_str());
            }
            Some(ModuleItem::ChildModule { module }) => {
                field("child");
                field(module.name.as_str());
            }
            Some(ModuleItem::Import { import_name, .. }) => {
                field("import");
                field(import_name.as_str());
            }
            Some(
                ModuleItem::MathMacro { name, .. }
                | ModuleItem::UserMacro { name, .. }
                | ModuleItem::UseMacro { name, .. },
            ) => {
                field("macro");
                field(name.as_str());
            }
            Some(ModuleItem::Structure { name, .. } | ModuleItem::SetStructure { name, .. }) => {
                field("structure");
                field(name.as_str());
            }
            Some(
                ModuleItem::Record { type_name, .. } | ModuleItem::Inductive { type_name, .. },
            ) => {
                field("type");
                field(type_name.as_str());
            }
            Some(_) => field("query"),
            None => field("header"),
        }
        field(qualifier);
        hash.update([space as u8]);
        let anchor = hash.finalize().into();
        self.sites.borrow_mut().record(space, anchor, None);
    }

    pub(super) fn current_site(&self, space: usize, qualifier: &str) {
        let path = self.path(self.current);
        let item = self
            .dependency_stack
            .iter()
            .rev()
            .find(|(id, _)| *id == self.current)
            .and_then(|(id, i)| self.work.get(id)?.items.get(*i));
        self.site(space, &path, qualifier, item);
    }

    pub(super) fn source_module_site(&self, path: &[String]) {
        self.site(0, path, "module", None);
        self.site(1, path, "module binding", None);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sparse_sites_keep_occurrences_after_restore_and_append() {
        let mut entries = Entries::default();
        entries[3] = vec![(1, 17), (0, 0), (1, 2)];
        let restored = Sites::from_parts(vec![[1; 32], [2; 32]], entries).unwrap();
        let mut live = Sites::default();
        live.record(3, [3; 32], None);
        live.extend(3, restored.iter(3));
        live.record(3, [2; 32], None);
        assert_eq!(live.anchors.len(), 3);
        let actual: Vec<_> = live.iter(3).map(Site::digest).collect();
        let expected = [(3, 0), (2, 17), (1, 0), (2, 2), (2, 18)].map(|(byte, occurrence)| {
            Site {
                anchor: [byte; 32],
                occurrence,
            }
            .digest()
        });
        assert_eq!(actual, expected);
    }

    #[test]
    fn reject_malformed_site_tables() {
        let mut entries = Entries::default();
        entries[1].push((1, 0));
        assert!(Sites::from_parts(vec![[1; 32]], entries.clone()).is_err());
        assert!(Sites::from_parts(vec![[1; 32]; 2], entries.clone()).is_err());
        entries[1][0] = (0, u64::MAX);
        assert!(Sites::from_parts(vec![[1; 32]], entries).is_err());
    }
}
