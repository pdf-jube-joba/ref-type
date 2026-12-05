use super::*;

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
    pending_hits: BTreeSet<Fingerprint>,
    reused: Paths,
}

impl Branches {
    fn join(
        &mut self,
        run: &mut Run<'_, '_>,
        root: &syntax::Module,
        within: &Paths,
    ) -> Result<(), String> {
        for index in maximal(&self.entries, within) {
            let unit = self.entries[index].unit(run)?;
            run.join(root, &unit)?;
            if self.pending_hits.remove(&unit.manifest.key) {
                run.db.stats.environment_hits += 1;
                run.db.stats.scope_hits += 1;
                self.reused.extend(unit.manifest.coverage);
            }
        }
        Ok(())
    }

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
        standalone: bool,
        boundary: &mut ArtifactBoundary,
        checkpoint: Option<&mut Checkpoint>,
    ) -> Result<(), elaboration::Diagnostic> {
        let baseline = self.checker.checkpoint();
        if standalone {
            for root in &self.inputs.graph.scopes {
                self.checker.reserve_scoped_root(root);
            }
        }
        let Ok(bytes) = baseline else {
            self.db.stats.scope_fallbacks += 1;
            return self.check(root, paths);
        };
        let base = Baseline {
            checker: bytes,
            catalog: self.catalog.clone(),
            verified: self.verified.clone(),
        };
        let result = self.branch_plan(root, paths, standalone, &base, boundary, checkpoint);
        match result {
            Ok(result) => result,
            Err(error) => {
                self.db.stats.scope_fallbacks += 1;
                if std::env::var_os("REF_TYPE_PROFILE_ENVIRONMENTS").is_some() {
                    eprintln!("branch assembly: {error}");
                }
                *boundary = self
                    .reset(&base, standalone)
                    .expect("valid checking baseline");
                self.check(root, paths)
            }
        }
    }

    fn branch_plan(
        &mut self,
        root: &syntax::Module,
        paths: &Paths,
        standalone: bool,
        base: &Baseline,
        boundary: &mut ArtifactBoundary,
        mut checkpoint: Option<&mut Checkpoint>,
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
            .filter(|p| (standalone || p[0] == root.name.0) && !base.verified.contains(*p))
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
        let family = hash(&(b"checked-package-scopes", self.inputs.namespace));
        let mut seen = BTreeSet::new();
        let cones: Vec<_> = self
            .inputs
            .graph
            .units
            .iter()
            .filter(|unit| paths.contains(&unit.path))
            .map(|unit| closure(&unit.path))
            .filter(|cone| seen.insert(cone.clone()))
            .map(|cone| {
                let owner = hash(&(family, &cone));
                (cone, owner)
            })
            .collect();
        let lookup = |run: &Self, owner, cone: &Paths| {
            let unit = run.read_unit(owner, cone, family, UnitRole::CheckedScope)?;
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
        let mut units = Branches::default();
        let mut checked = Paths::new();
        for (position, (cone, owner)) in cones.iter().enumerate() {
            let owner = *owner;
            if let Some(unit) = lookup(self, owner, cone) {
                units.pending_hits.insert(owner);
                units.add(cone.clone(), unit, self.db.disk.is_some());
            } else {
                let origin = self.reset(base, standalone)?;
                units.join(self, root, cone)?;
                let prior = self.verified.clone();
                if let Err(e) = self.check(root, cone) {
                    let result = if units.entries.is_empty() {
                        Err(e)
                    } else {
                        *boundary = self.reset(base, standalone)?;
                        units.join(self, root, &all)?;
                        self.check(root, paths)
                    };
                    self.report_cone_hits(&units.reused, &checked);
                    return Ok(result);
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
                    .find(|unit| unit.cone.is_subset(cone) && unit.artifact.is_some())
                    .and_then(|u| u.artifact.as_ref().map(|a| (&u.manifest, a.as_ref())));
                let mut catalog = base.catalog.clone();
                let artifact = self
                    .checker
                    .export_verified_scope(
                        self.inputs.namespace,
                        validity,
                        &origin,
                        &mut catalog,
                        dictionary.map(|(_, artifact)| artifact),
                    )
                    .map_err(|e| e.to_string())?;
                let manifest = StoreManifest {
                    role: UnitRole::CheckedScope,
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
                        self.storage_failure(e.to_string());
                        return Err(e.to_string());
                    } else {
                        self.db.stats.environment_writes += 1;
                        self.db.stats.scope_writes += 1;
                    }
                } else {
                    self.db.units.insert(owner, unit.clone());
                    self.db.stats.environment_writes += 1;
                    self.db.stats.scope_writes += 1;
                }
                units.add(cone.clone(), unit, self.db.disk.is_some());
            }
            let due = checkpoint.as_deref_mut().filter(|c| c.due());
            if position + 1 == cones.len() || due.is_some() {
                *boundary = self.reset(base, standalone)?;
                units.join(self, root, &all)?;
                self.catalog = base.catalog.clone();
                if let Some(checkpoint) = due {
                    let coverage: Paths =
                        self.verified.difference(&base.verified).cloned().collect();
                    if let Err(e) = self.check(root, &coverage) {
                        return Ok(Err(e));
                    }
                    checkpoint.save(self, boundary, coverage);
                }
            }
        }
        self.report_cone_hits(&units.reused, &checked);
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
