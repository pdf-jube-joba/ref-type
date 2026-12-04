use super::*;

struct Baseline {
    checker: Vec<u8>,
    catalog: ArtifactCatalog,
    verified: Paths,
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
            self.checker.reserve_roots(self.inputs.graph.roots);
        }
        Ok(boundary)
    }

    fn join(&mut self, root: &syntax::Module, unit: &MemoryUnit) -> Result<(), String> {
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
    ) -> Result<(), elaboration::Diagnostic> {
        let baseline = self.checker.checkpoint();
        if standalone {
            self.checker.reserve_roots(self.inputs.graph.roots);
        }
        let Ok(bytes) = baseline else {
            return self.check(root, paths);
        };
        let base = Baseline {
            checker: bytes,
            catalog: self.catalog.clone(),
            verified: self.verified.clone(),
        };
        let result = self.branch_plan(root, paths, standalone, &base, boundary);
        match result {
            Ok(result) => result,
            Err(error) => {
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
    ) -> Result<Result<(), elaboration::Diagnostic>, String> {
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
        let cones: BTreeSet<_> = paths.iter().map(closure).collect();
        let mut cones: Vec<_> = cones.into_iter().collect();
        cones.sort_by_key(Paths::len);
        let family = hash(&(b"verified-source-cones", self.inputs.namespace));
        let mut units: Vec<(Paths, MemoryUnit)> = Vec::new();
        let mut checked = Paths::new();
        let mut disk_hits = BTreeSet::new();
        let mut joined = BTreeSet::new();
        let mut reused = Paths::new();
        for cone in &cones {
            let owner = hash(&(family, cone));
            if let Some(unit) = self.read_unit(owner, cone, family, false)
                && resolved
                    .iter()
                    .filter(|(from, _)| unit.manifest.coverage.binary_search(from).is_ok())
                    .eq(&unit.manifest.edges)
                && unit
                    .artifact
                    .matches_unit(self.inputs.namespace, unit.manifest.validity)
            {
                disk_hits.insert(owner);
                units.push((cone.clone(), unit));
                continue;
            }
            let mut origin = self.reset(base, standalone)?;
            let projection = hash(&(self.family(), cone));
            if standalone || !self.restore(projection, cone, false, Some(&mut origin)) {
                for index in maximal(&units, cone) {
                    let unit = &units[index].1;
                    self.join(root, unit)?;
                    if disk_hits.contains(&unit.manifest.key) && joined.insert(unit.manifest.key) {
                        self.db.stats.environment_hits += 1;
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
            let artifact = self
                .checker
                .export_verified_unit(
                    self.inputs.namespace,
                    validity,
                    true,
                    &origin,
                    &mut base.catalog.clone(),
                )
                .map_err(|e| e.to_string())?;
            let manifest = StoreManifest {
                key: owner,
                input: family,
                validity,
                coverage,
                edges,
                ..Default::default()
            };
            let unit = MemoryUnit {
                manifest,
                artifact: Arc::new(artifact),
            };
            if let Some(disk) = &self.db.disk {
                if let Err(e) = write(
                    disk.store(),
                    owner,
                    family,
                    validity,
                    unit.manifest.coverage.clone(),
                    unit.manifest.edges.clone(),
                    &unit.artifact,
                ) {
                    self.db.stats.cache_write_failures += 1;
                    self.progress.storage_failed(e.to_string());
                } else {
                    self.db.stats.environment_writes += 1;
                }
            } else {
                self.db.units.insert(owner, unit.clone());
                self.db.stats.environment_writes += 1;
            }
            units.push((cone.clone(), unit));
        }
        *boundary = self.reset(base, standalone)?;
        for index in maximal(&units, &all) {
            let unit = &units[index].1;
            self.join(root, unit)?;
            if disk_hits.contains(&unit.manifest.key) && joined.insert(unit.manifest.key) {
                self.db.stats.environment_hits += 1;
                reused.extend(unit.manifest.coverage.iter().cloned());
            }
        }
        self.catalog = base.catalog.clone();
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

fn maximal(units: &[(Paths, MemoryUnit)], within: &Paths) -> Vec<usize> {
    let mut chosen = Vec::new();
    let mut covered = Paths::new();
    for (i, (cone, _)) in units.iter().enumerate().rev() {
        if cone.is_subset(within) && !cone.is_subset(&covered) {
            chosen.push(i);
            covered.extend(cone.iter().cloned());
        }
    }
    chosen
}
