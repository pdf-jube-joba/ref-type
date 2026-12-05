use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Purpose {
    Build,
    Standalone,
    Dependency,
}

struct Baseline {
    checker: Vec<u8>,
    catalog: ArtifactCatalog,
    verified: Paths,
}

struct Branch {
    cone: Paths,
    manifest: StoreManifest,
    artifact: Option<Arc<PackageArtifact>>,
}

impl Branch {
    fn unit(&self, run: &Run<'_, '_>) -> Result<MemoryUnit, String> {
        let artifact = self
            .artifact
            .clone()
            .or_else(|| Run::load_artifact(run.db.disk.as_ref()?.store(), &self.manifest))
            .ok_or("checked scope objects are unavailable")?;
        Ok(MemoryUnit {
            manifest: self.manifest.clone(),
            artifact,
        })
    }
}

#[derive(Default)]
struct Branches {
    entries: Vec<Branch>,
    resident_bytes: usize,
    first_resident: usize,
}

impl Branches {
    fn add(&mut self, cone: Paths, unit: MemoryUnit, persisted: bool) {
        let size = |a: &PackageArtifact| a.environment.len() + a.resolver.len();
        self.resident_bytes += size(&unit.artifact);
        self.entries.push(Branch {
            cone,
            manifest: unit.manifest,
            artifact: Some(unit.artifact),
        });
        if persisted {
            while self.resident_bytes > 16 * 1024 * 1024
                && self.first_resident + 1 < self.entries.len()
            {
                let entry = &mut self.entries[self.first_resident];
                if entry.manifest.environment.is_some()
                    && let Some(artifact) = entry.artifact.take()
                {
                    self.resident_bytes -= size(&artifact);
                }
                self.first_resident += 1;
            }
        }
    }
}

impl Run<'_, '_> {
    fn reset(&mut self, base: &Baseline, standalone: bool) -> Result<ArtifactBoundary, String> {
        self.checker =
            PackageChecker::restore(&base.checker, |id| self.snapshot.source(&id.0).cloned())
                .ok_or("cannot restore checking baseline")?;
        self.catalog = base.catalog.clone();
        self.verified = base.verified.clone();
        let boundary = self.checker.artifact_boundary();
        if standalone {
            for root in &self.inputs.graph.scopes {
                self.checker.reserve_scoped_root(root);
            }
        }
        Ok(boundary)
    }

    fn join(&mut self, root: &syntax::Module, unit: &MemoryUnit) -> Result<(), String> {
        self.reserve(root);
        let paths = unit.manifest.coverage.iter().cloned().collect();
        self.checker
            .resolve_selection(root, &paths)
            .map_err(|e| format!("{e:?}"))?;
        let (checker, catalog) = std::mem::take(&mut self.checker)
            .join_verified_unit(&unit.artifact, std::mem::take(&mut self.catalog), |id| {
                self.snapshot.source(&id.0).cloned()
            })
            .map_err(|e| e.to_string())?;
        self.checker = checker;
        self.catalog = catalog;
        self.verified.extend(paths);
        Ok(())
    }

    pub(super) fn check_branches(
        &mut self,
        root: &syntax::Module,
        paths: &Paths,
        purpose: Purpose,
        boundary: &mut ArtifactBoundary,
    ) -> Result<(), elaboration::Diagnostic> {
        let baseline = self.checker.checkpoint();
        if purpose == Purpose::Standalone {
            for root in &self.inputs.graph.scopes {
                self.checker.reserve_scoped_root(root);
            }
        }
        let Ok(bytes) = baseline else {
            self.db.stats.scope_fallbacks += usize::from(purpose == Purpose::Dependency);
            return self.check(root, paths);
        };
        let base = Baseline {
            checker: bytes,
            catalog: self.catalog.clone(),
            verified: self.verified.clone(),
        };
        let result = self.branch_plan(root, paths, purpose, &base, boundary);
        match result {
            Ok(result) => result,
            Err(error) => {
                self.db.stats.scope_fallbacks += usize::from(purpose == Purpose::Dependency);
                if std::env::var_os("REF_TYPE_PROFILE_ENVIRONMENTS").is_some() {
                    eprintln!("branch assembly: {error}");
                }
                *boundary = self
                    .reset(&base, purpose == Purpose::Standalone)
                    .expect("valid checking baseline");
                self.check(root, paths)
            }
        }
    }

    fn branch_plan(
        &mut self,
        root: &syntax::Module,
        paths: &Paths,
        purpose: Purpose,
        base: &Baseline,
        boundary: &mut ArtifactBoundary,
    ) -> Result<Result<(), elaboration::Diagnostic>, String> {
        self.reserve(root);
        if let Err(e) = self.checker.resolve_selection(root, paths) {
            return Ok(Err(e));
        }
        let all: Paths = self
            .inputs
            .graph
            .indices
            .keys()
            .filter(|p| !base.verified.contains(*p))
            .cloned()
            .collect();
        let mut edges: BTreeMap<_, Paths> = all.iter().map(|p| (p.clone(), Paths::new())).collect();
        let resolved = self.edges(&all);
        for (from, to) in &resolved {
            if all.contains(to) {
                edges.get_mut(from).unwrap().insert(to.clone());
            }
        }
        for (p, deps) in &mut edges {
            if p.len() > 1 && all.contains(&p[..p.len() - 1]) {
                deps.insert(p[..p.len() - 1].to_vec());
            }
        }
        let closure = |p: &Vec<String>| {
            let mut members = Paths::new();
            let mut stack = vec![p];
            while let Some(p) = stack.pop() {
                if members.insert(p.clone()) {
                    stack.extend(edges.get(p).into_iter().flatten());
                }
            }
            members
        };
        let selected = if purpose == Purpose::Dependency {
            paths
                .iter()
                .flat_map(&closure)
                .filter(|p| p[0] == root.name.0)
                .collect()
        } else {
            paths.clone()
        };
        let mut groups: BTreeMap<Paths, Paths> = BTreeMap::new();
        for path in selected {
            groups.entry(closure(&path)).or_default().insert(path);
        }
        let family = if purpose == Purpose::Dependency {
            hash(&(b"generic-dependency-scope-v1", self.inputs.namespace))
        } else {
            hash(&(b"verified-source-cones", self.inputs.namespace))
        };
        let mut cones: Vec<_> = groups
            .into_iter()
            .map(|(cone, members)| {
                let identity = if purpose == Purpose::Dependency {
                    &members
                } else {
                    &cone
                };
                let owner = hash(&(family, identity));
                (cone, owner)
            })
            .collect();
        cones.sort_by_key(|(cone, _)| cone.len());
        let lookup = |run: &Self, owner, cone: &Paths| {
            let unit = run.read_unit(owner, cone, family, false)?;
            (unit
                .artifact
                .dependencies()
                .ok()?
                .iter()
                .all(|owner| base.catalog.contains(owner))
                && resolved
                    .iter()
                    .filter(|(from, _)| unit.manifest.coverage.binary_search(from).is_ok())
                    .eq(&unit.manifest.edges)
                && unit
                    .artifact
                    .matches_unit(run.inputs.namespace, unit.manifest.validity))
            .then_some(unit)
        };
        if purpose == Purpose::Dependency {
            let mut covered = Paths::new();
            let mut hits = 0;
            for (cone, owner) in cones.iter().rev() {
                if cone.is_subset(&covered) {
                    continue;
                }
                let Some(unit) = lookup(self, *owner, cone) else {
                    break;
                };
                if self.join(root, &unit).is_err() {
                    break;
                }
                covered.extend(unit.manifest.coverage);
                hits += 1;
            }
            if paths.is_subset(&covered) {
                self.db.stats.environment_hits += hits;
                self.db.stats.scope_hits += hits;
                self.report_cone_hits(&covered, &Paths::new());
                return Ok(self.check(root, paths));
            }
            *boundary = self.reset(base, false)?;
        }
        let mut units = Branches::default();
        let mut checked = Paths::new();
        let mut disk_hits = BTreeSet::new();
        let mut joined = BTreeSet::new();
        let mut reused = Paths::new();
        for (cone, owner) in &cones {
            let owner = *owner;
            if let Some(unit) = lookup(self, owner, cone) {
                disk_hits.insert(owner);
                units.add(cone.clone(), unit, self.db.disk.is_some());
                continue;
            }
            let mut origin = self.reset(base, purpose == Purpose::Standalone)?;
            let projection = hash(&(self.family(), cone));
            if purpose != Purpose::Build
                || !self.restore(projection, cone, false, Some(&mut origin))
            {
                for index in maximal(&units.entries, cone) {
                    let unit = units.entries[index].unit(self)?;
                    self.join(root, &unit)?;
                    if disk_hits.contains(&unit.manifest.key) && joined.insert(unit.manifest.key) {
                        self.db.stats.environment_hits += 1;
                        self.db.stats.scope_hits += usize::from(purpose == Purpose::Dependency);
                        reused.extend(unit.manifest.coverage.iter().cloned());
                    }
                }
            }
            let prior = self.verified.clone();
            if let Err(e) = self.check(root, cone) {
                self.report_cone_hits(&reused, &checked);
                return Ok(Err(e));
            }
            checked.extend(self.verified.difference(&prior).cloned());
            let coverage = self.verified.difference(&base.verified).cloned().collect();
            let edges = self.edges(&coverage);
            let coverage: Vec<_> = coverage.into_iter().collect();
            let validity = self
                .inputs
                .receipt(owner, &coverage, &edges)
                .ok_or("unknown checked source path")?;
            let dictionary = units
                .entries
                .iter()
                .rev()
                .find(|unit| {
                    purpose == Purpose::Dependency
                        && unit.cone.is_subset(cone)
                        && unit.artifact.is_some()
                })
                .and_then(|u| u.artifact.as_ref().map(|a| (&u.manifest, a.as_ref())));
            let mut catalog = base.catalog.clone();
            let artifact = if purpose == Purpose::Dependency {
                self.checker.export_verified_scope(
                    self.inputs.namespace,
                    validity,
                    &origin,
                    &mut catalog,
                    dictionary.map(|(_, a)| a),
                )
            } else {
                self.checker.export_verified_unit(
                    self.inputs.namespace,
                    validity,
                    true,
                    &origin,
                    &mut catalog,
                )
            }
            .map_err(|e| e.to_string())?;
            let manifest = StoreManifest {
                key: owner,
                input: family,
                validity,
                coverage,
                edges,
                ..Default::default()
            };
            let mut unit = MemoryUnit {
                manifest,
                artifact: Arc::new(artifact),
            };
            if let Some(disk) = &self.db.disk {
                if let Err(e) = unit.publish(disk.store(), dictionary) {
                    self.db.stats.cache_write_failures += 1;
                    self.progress.storage_failed(e.to_string());
                } else {
                    self.db.stats.environment_writes += 1;
                    self.db.stats.scope_writes += usize::from(purpose == Purpose::Dependency);
                }
            } else {
                self.db.units.insert(owner, unit.clone());
                self.db.stats.environment_writes += 1;
                self.db.stats.scope_writes += usize::from(purpose == Purpose::Dependency);
            }
            units.add(cone.clone(), unit, self.db.disk.is_some());
        }
        *boundary = self.reset(base, purpose == Purpose::Standalone)?;
        for index in maximal(&units.entries, &all) {
            let unit = units.entries[index].unit(self)?;
            self.join(root, &unit)?;
            if disk_hits.contains(&unit.manifest.key) && joined.insert(unit.manifest.key) {
                self.db.stats.environment_hits += 1;
                self.db.stats.scope_hits += usize::from(purpose == Purpose::Dependency);
                reused.extend(unit.manifest.coverage.iter().cloned());
            }
        }
        if purpose != Purpose::Dependency {
            self.catalog = base.catalog.clone();
        }
        self.report_cone_hits(&reused, &checked);
        Ok(self.check(root, paths))
    }

    fn report_cone_hits(&mut self, reused: &Paths, checked: &Paths) {
        for p in reused.difference(checked) {
            self.progress
                .reused(self.inputs.graph.indices[p], std::time::Duration::ZERO);
            self.db.stats.restored_modules += 1;
            self.db.stats.reused_modules += 1;
        }
    }
}

fn maximal(units: &[Branch], within: &Paths) -> Vec<usize> {
    let mut chosen = Vec::new();
    let mut covered = Paths::new();
    for (i, unit) in units.iter().enumerate().rev() {
        let cone = &unit.cone;
        if cone.is_subset(within) && !cone.is_subset(&covered) {
            chosen.push(i);
            covered.extend(cone.iter().cloned());
        }
    }
    chosen
}
