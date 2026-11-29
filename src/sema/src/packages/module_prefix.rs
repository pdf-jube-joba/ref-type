use super::*;

impl PackageRun<'_, '_> {
    pub(super) fn observed_dependencies(
        &self,
        state: &PackageState<'_>,
        checker: &PackageChecker,
    ) -> BTreeMap<usize, BTreeSet<usize>> {
        let owner = |path: &[String]| {
            (1..=path.len())
                .rev()
                .find_map(|len| self.graph.indices.get(&path[..len]).copied())
        };
        let mut edges = BTreeMap::<usize, BTreeSet<usize>>::new();
        let mut observe = |from: &[String], to: &[String]| {
            if from.first() == Some(&state.module.name.0)
                && to.first() == from.first()
                && let (Some(from), Some(to)) = (owner(from), owner(to))
            {
                edges.entry(from).or_default().insert(to);
            }
        };
        checker.visit_source_dependencies(&mut observe);
        for result in state.independent.values() {
            for reference in result.references.iter() {
                observe(&result.path, &reference.target.module);
            }
        }
        edges
    }

    pub(super) fn unproven_results(
        &self,
        state: &PackageState<'_>,
        edges: &BTreeMap<usize, BTreeSet<usize>>,
    ) -> BTreeSet<usize> {
        let outside: BTreeSet<_> = edges
            .iter()
            .filter_map(|(&from, targets)| {
                (!targets.is_subset(&self.graph.closure([from]))).then_some(from)
            })
            .collect();
        if outside.is_empty() {
            return outside;
        }
        state
            .indices
            .iter()
            .copied()
            .filter(|&i| !self.graph.closure([i]).is_disjoint(&outside))
            .collect()
    }

    pub(super) fn validate_independent(
        &self,
        state: &mut PackageState<'_>,
        checker: &PackageChecker,
        selected: &mut BTreeSet<usize>,
    ) {
        let edges = self.observed_dependencies(state, checker);
        let mut needed: Vec<_> = self
            .unproven_results(state, &edges)
            .into_iter()
            .chain(selected.iter().copied())
            .collect();
        let mut checked = BTreeSet::new();
        while let Some(unit) = needed.pop() {
            if state.indices.contains(&unit) && checked.insert(unit) {
                needed.extend(&self.graph.units[unit].dependencies);
                needed.extend(edges.get(&unit).into_iter().flatten());
            }
        }
        selected.extend(&checked);
        state.independent.retain(|unit, _| !checked.contains(unit));
    }

    pub(super) fn common_prefix(&self, indices: &BTreeSet<usize>) -> Option<BTreeSet<usize>> {
        let dependencies: BTreeSet<_> = indices
            .iter()
            .flat_map(|&i| self.graph.units[i].dependencies.iter().copied())
            .collect();
        let mut leaves = indices.difference(&dependencies).copied();
        let mut common = self.graph.closure([leaves.next()?]);
        let second = leaves.next()?;
        for leaf in std::iter::once(second).chain(leaves) {
            let closure = self.graph.closure([leaf]);
            common.retain(|i| closure.contains(i));
        }
        let prefix: BTreeSet<_> = indices
            .iter()
            .copied()
            .take_while(|i| common.contains(i))
            .collect();
        (!prefix.is_empty()
            && self
                .graph
                .closure(prefix.iter().copied())
                .intersection(indices)
                .all(|i| prefix.contains(i)))
        .then_some(prefix)
    }

    pub(super) fn module_environment_key(
        &self,
        project: &resolve::Project,
        metadata: &Metadata,
        selected: &BTreeSet<usize>,
        start: usize,
    ) -> Option<Fingerprint> {
        let keys: Vec<_> = selected.iter().map(|&i| self.keys[i]).collect();
        let context = crate::cache::fingerprint(
            &artifact_store::serialize(&(
                b"resolved-module-prefix",
                &metadata.inputs,
                &metadata.history,
                &metadata.coverage,
                &metadata.syntax,
                keys,
            ))
            .ok()?,
        );
        let plan = crate::environment::EnvironmentPlan::new(project, self.graph, Some(&context));
        if !plan
            .steps
            .get(start..)?
            .iter()
            .all(|i| selected.contains(i))
        {
            return None;
        }
        let (end, key) = plan.checkpoints.last()?;
        (*end == project.order.len() && *end > start).then_some(*key)
    }

    pub(super) fn restore_module_environment(
        &mut self,
        checker: &mut PackageChecker,
        key: Fingerprint,
        start: usize,
        end: usize,
    ) -> bool {
        let Some(disk) = &self.database.disk else {
            return false;
        };
        let mut restore = || {
            let manifest = disk.store().read_manifest(&key).ok()?;
            if manifest.input != key {
                return None;
            }
            let object = manifest.environment.as_ref()?;
            if object.kind != ObjectKind::Environment {
                return None;
            }
            let bytes = disk.store().read_object(object).ok()?;
            let (saved_key, steps, graph, payload): (
                Fingerprint,
                usize,
                Vec<artifact_store::ObjectRef>,
                Vec<u8>,
            ) = artifact_store::deserialize(&bytes).ok()?;
            if saved_key != key || steps != end || graph != manifest.graph {
                return None;
            }
            let pages = GraphPages::new(disk.shared_store());
            pages.validate(&manifest.graph)?;
            elaboration::with_graph_store(pages, || {
                checker.restore_checked_environment(start, &payload)
            })
            .then_some(())
        };
        let started = Instant::now();
        if restore().is_some() {
            disk.store().record_relocation(started.elapsed());
            self.database.stats.environment_hits += 1;
            return true;
        }
        false
    }

    pub(super) fn save_module_environment(
        &mut self,
        checker: &PackageChecker,
        key: Fingerprint,
        end: usize,
    ) {
        let Some(disk) = &self.database.disk else {
            return;
        };
        let pages = GraphPages::new(disk.shared_store());
        let Some(bytes) =
            elaboration::with_graph_store(pages.clone(), || checker.checked_environment())
        else {
            return;
        };
        let Ok(bytes) = bytes else {
            self.database.stats.environment_skips += 1;
            return;
        };
        let graph = pages.references();
        let saved = artifact_store::serialize(&(key, end, &graph, &bytes))
            .and_then(|bytes| disk.write_environment(&key, &bytes, graph));
        match saved {
            Ok(()) => self.database.stats.environment_writes += 1,
            Err(error) => {
                self.database.stats.cache_write_failures += 1;
                self.progress.storage_failed(error.to_string());
            }
        }
    }
}
