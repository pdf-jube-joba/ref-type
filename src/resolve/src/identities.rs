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

#[derive(artifact::Relocate, serde::Serialize, serde::Deserialize, Default)]
pub(super) struct Sites {
    pub(super) entries: [Vec<Site>; 5],
    counts: FxHashMap<[u8; 32], u64>,
}

impl Sites {
    pub(super) fn append(&mut self, space: usize, site: Site) {
        let count = self.counts.entry(site.anchor).or_default();
        *count = (*count).max(site.occurrence + 1);
        self.entries[space].push(site);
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
        let mut sites = self.sites.borrow_mut();
        let occurrence = sites.counts.get(&anchor).copied().unwrap_or(0);
        sites.append(space, Site { anchor, occurrence });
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
