use super::*;
use crate::artifact_store::{ArtifactStore, ObjectKind, StoreManifest, UnitRole};
use elaboration::{
    ArtifactBoundary, ArtifactCatalog, PackageArtifact, PackageChecker, PackageProgress,
};
use serde::Serialize;

#[derive(Clone)]
pub(super) struct MemoryUnit {
    manifest: StoreManifest,
    artifact: Arc<PackageArtifact>,
}

type Paths = BTreeSet<Vec<String>>;

fn hash(value: &impl Serialize) -> Fingerprint {
    fingerprint(&postcard::to_allocvec(value).expect("unit input serialization"))
}

struct PackageJob {
    index: usize,
    build: bool,
    release_after: bool,
}

pub(super) struct Plan {
    jobs: Vec<PackageJob>,
    output_scope: BTreeSet<usize>,
}

impl Plan {
    pub(super) fn new(
        packages: &[project::package_loader::PackageInfo],
        graph: &ModuleGraph<'_>,
        targets: &BTreeSet<usize>,
        complete: bool,
    ) -> Self {
        let output_scope = graph.closure(targets.iter().copied());
        let names: BTreeSet<_> = targets.iter().map(|&i| &graph.units[i].path[0]).collect();
        let targets: BTreeSet<_> = packages
            .iter()
            .filter(|p| names.contains(&p.name))
            .map(|p| p.id.0)
            .collect();
        let mut providers = BTreeSet::new();
        for package in packages.iter().rev() {
            if targets.contains(&package.id.0) || providers.contains(&package.id.0) {
                providers.extend(package.dependencies.iter().map(|id| id.0));
            }
        }
        let mut last_user = BTreeMap::new();
        for &index in targets.union(&providers) {
            for dependency in &packages[index].dependencies {
                last_user.insert(dependency.0, index);
            }
        }
        let mut live_until = 0;
        let jobs = targets
            .union(&providers)
            .map(|&index| {
                live_until = live_until.max(*last_user.get(&index).unwrap_or(&index));
                PackageJob {
                    index,
                    build: complete || providers.contains(&index),
                    release_after: index == live_until,
                }
            })
            .collect();
        Self { jobs, output_scope }
    }

    pub(super) fn coverage(
        &self,
        packages: &[project::package_loader::PackageInfo],
        graph: &ModuleGraph<'_>,
    ) -> BTreeSet<usize> {
        let mut selected = self.output_scope.clone();
        let full: BTreeSet<_> = self
            .jobs
            .iter()
            .filter(|job| job.build)
            .map(|job| &packages[job.index].name)
            .collect();
        selected.extend(
            graph
                .units
                .iter()
                .enumerate()
                .filter_map(|(i, u)| full.contains(&u.path[0]).then_some(i)),
        );
        selected
    }
}

fn build_error(package: &str, detail: impl std::fmt::Display) -> Diagnostic {
    Diagnostic {
        cause: diagnostics::DiagnosticData::new("package.certification").with("package", package),
        message: format!("Cannot certify package {package}: {detail}"),
        location: None,
        goals: Vec::new(),
    }
}

enum JobError {
    Source(Box<Diagnostic>),
    Import(String),
}

impl From<elaboration::Diagnostic> for JobError {
    fn from(error: elaboration::Diagnostic) -> Self {
        Self::Source(Box::new(diagnostic(&error)))
    }
}

struct Inputs<'a> {
    graph: &'a ModuleGraph<'a>,
    context: Fingerprint,
    namespace: Fingerprint,
}

impl Inputs<'_> {
    fn receipt(
        &self,
        key: Fingerprint,
        coverage: &[Vec<String>],
        edges: &[(Vec<String>, Vec<String>)],
    ) -> Option<Fingerprint> {
        let bodies = self.validity(key, coverage)?;
        let mut inputs = Vec::with_capacity(edges.len());
        for (source, target) in edges {
            if coverage.binary_search(source).is_err() {
                return None;
            }
            let index = *self.graph.indices.get(target)?;
            inputs.push((source, target, self.graph.units[index].local_key));
        }
        Some(hash(&(bodies, inputs)))
    }

    fn validity(&self, owner: Fingerprint, coverage: &[Vec<String>]) -> Option<Fingerprint> {
        let mut bodies = Vec::new();
        for path in coverage {
            let unit = &self.graph.units[*self.graph.indices.get(path)?];
            bodies.push((
                path,
                unit.local_key,
                unit.module.span,
                &unit.module.header_source,
            ));
        }
        Some(hash(&(self.context, owner, bodies)))
    }
}

struct Checkpoint {
    key: Fingerprint,
    interval: std::time::Duration,
    last: Option<std::time::Instant>,
}

impl Checkpoint {
    fn due(&self) -> bool {
        self.last
            .is_some_and(|last| last.elapsed() >= self.interval)
    }

    fn save(&mut self, run: &mut Run<'_, '_>, boundary: &ArtifactBoundary, coverage: Paths) {
        match run
            .encode(self.key, boundary, coverage, UnitRole::BuildProgress)
            .and_then(|mut unit| run.publish(&mut unit))
        {
            Ok(()) => {
                self.last = Some(std::time::Instant::now());
                run.db.stats.checkpoint_writes += 1;
                run.progress
                    .checkpoint_saved(run.checker.complete_prefix().expect("verified boundary"));
            }
            Err(error) => {
                self.last = None;
                run.db.stats.checkpoint_skips += 1;
                run.storage_failure(error);
            }
        }
    }
}

struct Run<'a, 'g> {
    db: &'a mut Database,
    inputs: Inputs<'g>,
    snapshot: &'a SourceSnapshot,
    progress: &'a mut crate::progress::Reporter,
    store_units: bool,
    checkpoint_interval: Option<std::time::Duration>,
    checker: PackageChecker,
    catalog: ArtifactCatalog,
    verified: Paths,
}

impl Run<'_, '_> {
    fn reserve(&mut self, root: &syntax::Module) {
        if !self.checker.has_resolution(root.name.as_str()) {
            let scope = self
                .inputs
                .graph
                .scopes
                .iter()
                .find(|scope| std::ptr::eq(scope.source, root))
                .expect("package root");
            self.checker.reserve_scoped_root(scope);
        }
    }

    fn family(&self) -> Fingerprint {
        hash(&(
            b"checked-dependencies",
            self.inputs.namespace,
            self.inputs.context,
        ))
    }

    fn check(
        &mut self,
        root: &syntax::Module,
        paths: &Paths,
    ) -> Result<(), elaboration::Diagnostic> {
        self.reserve(root);
        self.progress.phase(ProgressPhase::Checking);
        let graph = self.inputs.graph;
        let mut steps = Vec::new();
        let mut checked = BTreeSet::new();
        let mut remaining = BTreeMap::<usize, usize>::new();
        let result = self
            .checker
            .check_reachable(root, paths, |event| match event {
                PackageProgress::Prepared {
                    paths,
                    start,
                    selected,
                } => {
                    steps = paths
                        .iter()
                        .map(|p| {
                            (1..=p.len())
                                .rev()
                                .find_map(|n| graph.indices.get(&p[..n]).copied())
                                .expect("source module")
                        })
                        .collect();
                    for &position in &selected {
                        *remaining.entry(steps[position]).or_default() += 1;
                    }
                    self.progress
                        .include_sources(graph, selected.iter().map(|&i| steps[i]));
                    self.progress
                        .begin_batch(&steps, start, steps.len(), &selected);
                }
                PackageProgress::Step(elaboration::CheckStepProgress::Started(i)) => {
                    self.progress.start_step(i)
                }
                PackageProgress::Step(elaboration::CheckStepProgress::Finished {
                    position,
                    elapsed,
                    success,
                }) => {
                    let index = steps[position];
                    checked.insert(index);
                    if success {
                        *remaining.get_mut(&index).expect("selected step") -= 1;
                    }
                    self.db.stats.checked_steps += 1;
                    self.progress.step(position, elapsed, success);
                }
                _ => {}
            });
        self.progress.finish_batch();
        self.db.stats.checked_modules += checked.len();
        checked.retain(|index| remaining[index] == 0);
        self.progress.verified(&checked);
        self.verified
            .extend(checked.iter().map(|&i| graph.units[i].path.clone()));
        result
    }

    fn read_unit(
        &self,
        owner: Fingerprint,
        required: &Paths,
        family: Fingerprint,
        role: UnitRole,
    ) -> Option<MemoryUnit> {
        let matches = |manifest: &StoreManifest| {
            manifest.role == role
                && manifest.input == family
                && manifest.results.is_empty()
                && manifest.graph.is_empty()
                && manifest.checkpoint.is_none()
                && required
                    .iter()
                    .all(|p| manifest.coverage.binary_search(p).is_ok())
                && (role != UnitRole::Package || manifest.coverage.len() == required.len())
                && self
                    .inputs
                    .receipt(owner, &manifest.coverage, &manifest.edges)
                    == Some(manifest.validity)
        };
        self.db
            .units
            .get(&owner)
            .filter(|u| matches(&u.manifest))
            .cloned()
            .or_else(|| {
                let store = self.db.disk.as_ref()?.store();
                let manifest = store.read_manifest(&owner).ok()?;
                if !matches(&manifest) {
                    return None;
                }
                let artifact = Self::load_artifact(store, &manifest)?;
                Some(MemoryUnit { manifest, artifact })
            })
    }

    fn load_artifact(
        store: &ArtifactStore,
        manifest: &StoreManifest,
    ) -> Option<Arc<PackageArtifact>> {
        Some(Arc::new(PackageArtifact {
            resolver: store
                .read_scope_object(manifest, ObjectKind::Resolver)
                .ok()?,
            environment: store
                .read_scope_object(manifest, ObjectKind::Environment)
                .ok()?,
        }))
    }

    fn restore(
        &mut self,
        owner: Fingerprint,
        required: &Paths,
        complete: bool,
    ) -> Result<bool, JobError> {
        let (family, role) = if complete {
            (owner, UnitRole::Package)
        } else {
            (self.family(), UnitRole::BuildProgress)
        };
        let Some(unit) = self.read_unit(owner, required, family, role) else {
            return Ok(false);
        };
        if !unit
            .artifact
            .matches_unit(self.inputs.namespace, unit.manifest.validity)
        {
            return Ok(false);
        }
        self.progress.phase(ProgressPhase::Restoring);
        let (checker, catalog) = std::mem::take(&mut self.checker)
            .import_verified_unit(
                &unit.artifact,
                std::mem::take(&mut self.catalog),
                complete,
                |id| self.snapshot.source(&id.0).cloned(),
                |p| {
                    let unit = &self.inputs.graph.units[*self.inputs.graph.indices.get(p)?];
                    Some((unit.module.clone(), unit.opening.clone()))
                },
            )
            .map_err(|e| JobError::Import(e.to_string()))?;
        if complete && checker.complete_prefix().is_none() {
            return Err(JobError::Import("incomplete package certificate".into()));
        }
        self.checker = checker;
        self.catalog = catalog;
        self.report_import(&unit.manifest);
        Ok(true)
    }

    fn report_import(&mut self, manifest: &StoreManifest) {
        for path in &manifest.coverage {
            self.progress
                .reused(self.inputs.graph.indices[path], std::time::Duration::ZERO);
        }
        self.db.stats.restored_modules += manifest.coverage.len();
        self.db.stats.reused_modules += manifest.coverage.len();
        self.db.stats.environment_hits += 1;
        if manifest.role == UnitRole::Package {
            self.db.stats.package_hits += 1;
        }
        self.verified.extend(manifest.coverage.iter().cloned());
    }

    fn edges(&self, coverage: &Paths) -> Vec<(Vec<String>, Vec<String>)> {
        let mut edges = BTreeSet::new();
        let graph = self.inputs.graph;
        let source_path = |path: &[String]| {
            (1..=path.len()).rev().find_map(|length| {
                graph
                    .indices
                    .get(&path[..length])
                    .map(|&i| &graph.units[i].path)
            })
        };
        self.checker.visit_source_dependencies(|from, to| {
            if let (Some(from), Some(to)) = (source_path(from), source_path(to))
                && coverage.contains(from)
                && from != to
            {
                edges.insert((from.clone(), to.clone()));
            }
        });
        edges.into_iter().collect()
    }

    fn encode(
        &mut self,
        owner: Fingerprint,
        boundary: &ArtifactBoundary,
        coverage: Paths,
        role: UnitRole,
    ) -> Result<MemoryUnit, String> {
        let complete = role == UnitRole::Package;
        if !coverage.is_subset(&self.verified) {
            return Err("unverified modules in artifact coverage".into());
        }
        let edges = self.edges(&coverage);
        let coverage: Vec<_> = coverage.into_iter().collect();
        let validity = self
            .inputs
            .receipt(owner, &coverage, &edges)
            .ok_or("unknown checked source path")?;
        let object_limit = elaboration::MAX_PACKAGE_BYTES;
        #[cfg(test)]
        let object_limit = tests::CERTIFICATE_LIMIT.get().min(object_limit);
        let artifact = self
            .checker
            .export_verified_unit(
                self.inputs.namespace,
                validity,
                complete,
                boundary,
                &mut self.catalog,
                object_limit,
            )
            .map_err(|e| e.to_string())?;
        Ok(MemoryUnit {
            manifest: StoreManifest {
                role,
                key: owner,
                input: if complete { owner } else { self.family() },
                validity,
                coverage,
                edges,
                ..Default::default()
            },
            artifact: Arc::new(artifact),
        })
    }

    fn storage_failure(&mut self, message: String) {
        self.db.stats.cache_write_failures += 1;
        self.progress.storage_failed(message);
    }

    fn publish(&mut self, unit: &mut MemoryUnit) -> Result<(), String> {
        if let Some(disk) = &self.db.disk {
            unit.publish(disk.store(), None)
                .map_err(|e| e.to_string())?;
        } else {
            self.db.units.insert(unit.manifest.key, unit.clone());
        }
        self.db.stats.environment_writes += 1;
        self.db.stats.package_writes += usize::from(unit.manifest.role == UnitRole::Package);
        Ok(())
    }

    fn build(
        &mut self,
        root: &syntax::Module,
        package: &project::package_loader::PackageInfo,
        force: bool,
        input: Fingerprint,
    ) -> Result<(), JobError> {
        let graph = self.inputs.graph;
        let paths: Paths = graph
            .units
            .iter()
            .filter(|u| u.path[0] == root.name.0)
            .map(|u| u.path.clone())
            .collect();
        let owner = hash(&(b"package", &package.instance));
        self.inputs.namespace = owner;
        if !self.store_units {
            self.check(root, &paths)?;
            return self.require_complete(package, &paths);
        }
        if !force && self.restore(owner, &paths, true)? {
            return Ok(());
        }
        let mut boundary = self.checker.artifact_boundary();
        let key = hash(&(b"build-progress", owner, input));
        let prior = self.verified.clone();
        let resumed =
            !force && self.db.disk.is_some() && self.restore(key, &Paths::new(), false)?;
        if resumed {
            self.db.stats.checkpoint_hits += 1;
        }
        let mut checkpoint = self
            .checkpoint_interval
            .filter(|_| self.db.disk.is_some())
            .map(|interval| Checkpoint {
                key,
                interval,
                last: Some(std::time::Instant::now()),
            });
        if !resumed && !force {
            self.check_branches(root, &paths, false, &mut boundary, checkpoint.as_mut())?;
        } else {
            if let Some(checkpoint) = &mut checkpoint {
                for path in graph
                    .units
                    .iter()
                    .map(|u| &u.path)
                    .filter(|p| paths.contains(*p))
                {
                    if self.verified.contains(path) {
                        continue;
                    }
                    self.check(root, &Paths::from([path.clone()]))?;
                    if checkpoint.due() {
                        let coverage = self.verified.difference(&prior).cloned().collect();
                        checkpoint.save(self, &boundary, coverage);
                    }
                }
            }
            self.check(root, &paths)?;
        }
        self.require_complete(package, &paths)?;
        if let Err(error) = self
            .encode(owner, &boundary, paths, UnitRole::Package)
            .and_then(|mut unit| self.publish(&mut unit))
        {
            self.db.stats.package_skips += 1;
            self.storage_failure(error);
            self.store_units = false;
        }
        Ok(())
    }

    fn require_complete(
        &self,
        package: &project::package_loader::PackageInfo,
        paths: &Paths,
    ) -> Result<(), JobError> {
        if paths.is_subset(&self.verified) && self.checker.complete_prefix().is_some() {
            Ok(())
        } else {
            Err(JobError::Source(Box::new(build_error(
                &package.name,
                "verification did not cover every declaration",
            ))))
        }
    }

    fn scoped_results(
        &self,
        paths: impl Iterator<Item = usize>,
        output_scope: &BTreeSet<usize>,
    ) -> BTreeMap<usize, ModuleResult> {
        let graph = self.inputs.graph;
        let mut modules = self.results(paths);
        if modules
            .iter()
            .any(|(index, module)| !output_scope.contains(index) && !module.outputs.is_empty())
        {
            let mut visible = output_scope.clone();
            let mut edges = BTreeMap::<_, Vec<_>>::new();
            for (from, to) in self.edges(&self.verified) {
                edges
                    .entry(graph.indices[&from])
                    .or_default()
                    .push(graph.indices[&to]);
            }
            let mut pending: Vec<_> = visible.iter().copied().collect();
            while let Some(index) = pending.pop() {
                for next in edges.remove(&index).into_iter().flatten() {
                    if visible.insert(next) {
                        pending.push(next);
                    }
                }
            }
            for (index, module) in &mut modules {
                if !visible.contains(index) {
                    module.outputs = Arc::default();
                }
            }
        }
        modules
    }

    fn results(&self, paths: impl Iterator<Item = usize>) -> BTreeMap<usize, ModuleResult> {
        let graph = self.inputs.graph;
        let mut results: BTreeMap<_, _> = paths
            .map(|i| {
                let unit = &graph.units[i];
                (
                    i,
                    ModuleResult {
                        path: unit.path.clone(),
                        status: if self.verified.contains(&unit.path) {
                            ModuleStatus::Verified
                        } else {
                            ModuleStatus::Incomplete
                        },
                        dependencies: unit
                            .dependencies
                            .iter()
                            .map(|&d| graph.units[d].path.clone())
                            .collect(),
                        ..Default::default()
                    },
                )
            })
            .collect();
        collect_analysis(self.checker.analysis(), graph, &mut results);
        results
    }
}

impl MemoryUnit {
    fn publish(
        &mut self,
        store: &ArtifactStore,
        base: Option<(&StoreManifest, &PackageArtifact)>,
    ) -> Result<(), crate::error::CacheError> {
        let mut manifest = self.manifest.clone();
        let mut bases = Vec::new();
        manifest.resolver = Some(store.write_scope_object(
            ObjectKind::Resolver,
            &self.artifact.resolver,
            base.map(|(m, a)| (m, a.resolver.as_slice())),
            &mut bases,
        )?);
        manifest.environment = Some(store.write_scope_object(
            ObjectKind::Environment,
            &self.artifact.environment,
            base.map(|(m, a)| (m, a.environment.as_slice())),
            &mut bases,
        )?);
        manifest.scope_bases = bases;
        store.publish(&manifest)?;
        self.manifest = manifest;
        Ok(())
    }
}

#[path = "packages/branches.rs"]
mod branches;

impl Database {
    pub(super) fn standalone_units(
        &mut self,
        snapshot: &SourceSnapshot,
        options: &CheckOptions,
        graph: &ModuleGraph<'_>,
        requested: &BTreeSet<usize>,
        progress: &mut crate::progress::Reporter,
    ) -> Option<Arc<SemanticResult>> {
        let headers: Vec<_> = graph
            .units
            .iter()
            .map(|u| {
                (
                    &u.path,
                    &u.module.parameters,
                    u.module.span,
                    &u.module.source,
                    &u.module.header_source,
                )
            })
            .collect();
        let namespace = hash(&(b"standalone", snapshot.entry()));
        let mut run = Run {
            db: self,
            checker: Default::default(),
            catalog: Default::default(),
            verified: Default::default(),
            snapshot,
            progress,
            inputs: Inputs {
                graph,
                namespace,
                context: hash(&(
                    env!("REF_SEMA_REVISION"),
                    &options.configuration,
                    namespace,
                    headers,
                )),
            },
            store_units: true,
            checkpoint_interval: None,
        };
        let paths: Paths = requested
            .iter()
            .map(|&i| graph.units[i].path.clone())
            .collect();
        let root = graph.roots.first()?;
        let mut boundary = run.checker.artifact_boundary();
        run.check_branches(root, &paths, true, &mut boundary, None)
            .ok()?;
        let modules = run.results(requested.iter().copied());
        run.db.stats.session = run.checker.session_statistics();
        Some(Arc::new(SemanticResult {
            modules: modules.into_values().collect(),
            diagnostics: Vec::new(),
        }))
    }

    pub(super) fn check_units(
        &mut self,
        snapshot: &SourceSnapshot,
        options: &CheckOptions,
        graph: &ModuleGraph<'_>,
        requested: &BTreeSet<usize>,
        packages: &[project::package_loader::PackageInfo],
        plan: &Plan,
        local: &BTreeSet<String>,
        progress: &mut crate::progress::Reporter,
    ) -> Arc<SemanticResult> {
        let schema = hash(&(
            b"certified-package-inputs-v5",
            env!("REF_SEMA_REVISION"),
            &options.configuration,
        ));
        let cache_enabled = !options.skip_environment_cache
            && (self.disk.is_some() || !(options.force || options.collect_statistics));
        let inputs = Inputs {
            graph,
            context: schema,
            namespace: schema,
        };
        let mut run = Run {
            inputs,
            snapshot,
            progress,
            checkpoint_interval: options.checkpoint_interval,
            store_units: cache_enabled,
            checker: Default::default(),
            catalog: Default::default(),
            verified: Default::default(),
            db: self,
        };
        let mut keys = vec![(schema, schema); packages.len()];
        if cache_enabled {
            for package in packages {
                let dependencies: BTreeMap<_, _> = package
                    .named_dependencies
                    .iter()
                    .map(|(name, id)| (name, keys[id.0].1))
                    .collect();
                let headers: Vec<_> = graph
                    .units
                    .iter()
                    .filter(|u| u.path[0] == package.name)
                    .map(|u| {
                        (
                            &u.path,
                            &u.module.parameters,
                            u.module.span,
                            &u.module.source,
                            &u.module.header_source,
                        )
                    })
                    .collect();
                let header = hash(&(&package.instance, &package.manifest.text, headers));
                run.inputs.context = hash(&(schema, header, dependencies));
                let paths: Vec<_> = graph
                    .indices
                    .keys()
                    .filter(|p| p[0] == package.name)
                    .cloned()
                    .collect();
                let build = run
                    .inputs
                    .validity(hash(&(b"package", &package.instance)), &paths)
                    .unwrap();
                keys[package.id.0] = (run.inputs.context, build);
            }
        }
        let mut earlier = BTreeMap::new();
        let mut diagnostics = Vec::new();
        'groups: for group in plan.jobs.split_inclusive(|job| job.release_after) {
            earlier.extend(run.scoped_results(
                run.verified.iter().map(|path| graph.indices[path]),
                &plan.output_scope,
            ));
            run.store_units = cache_enabled;
            let mut retry = None;
            let mut rejected = BTreeSet::new();
            let mut force_group = false;
            'verify: loop {
                run.checker = PackageChecker::default();
                run.catalog = ArtifactCatalog::default();
                run.verified.clear();
                for job in group {
                    let index = job.index;
                    run.inputs.context = keys[index].0;
                    let package = &packages[index];
                    let root = &graph.roots[index];
                    let force = force_group
                        || retry == Some(index)
                        || options.force
                        || options.collect_statistics
                        || (options.force_local && local.contains(&package.name));
                    let result = if job.build {
                        run.build(root, package, force, keys[index].1)
                    } else {
                        run.inputs.namespace = hash(&(b"package", &package.instance));
                        let paths = requested
                            .iter()
                            .map(|&i| &graph.units[i].path)
                            .filter(|p| p[0] == package.name)
                            .cloned()
                            .collect();
                        if force || !run.store_units {
                            run.check(root, &paths)
                        } else {
                            let mut boundary = run.checker.artifact_boundary();
                            run.check_branches(root, &paths, false, &mut boundary, None)
                        }
                        .map_err(JobError::from)
                    };
                    match result {
                        Ok(()) => {}
                        Err(JobError::Source(error)) => {
                            diagnostics.push(*error);
                            break 'groups;
                        }
                        Err(JobError::Import(message)) => {
                            if std::env::var_os("REF_TYPE_PROFILE_ENVIRONMENTS").is_some() {
                                eprintln!("unusable cached package state: {message}");
                            }
                            force_group = !rejected.insert(index);
                            retry = Some(index);
                            continue 'verify;
                        }
                    }
                }
                break;
            }
        }
        earlier.extend(
            run.scoped_results(
                requested
                    .iter()
                    .copied()
                    .filter(|i| !earlier.contains_key(i))
                    .chain(run.verified.iter().map(|p| graph.indices[p])),
                &plan.output_scope,
            ),
        );
        run.db.stats.session = run.checker.session_statistics();
        run.progress
            .session_statistics(run.db.stats.session.clone());
        if let Some(disk) = &run.db.disk {
            run.progress.storage_stats(disk.store().stats());
        }
        if options.collect_statistics {
            run.db.verification_statistics = run.checker.statistics().lines();
        }
        Arc::new(SemanticResult {
            modules: earlier.into_values().collect(),
            diagnostics,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    thread_local! {
        pub(super) static CERTIFICATE_LIMIT: std::cell::Cell<usize> = const { std::cell::Cell::new(usize::MAX) };
    }

    #[test]
    fn oversized_certificates_leave_current_verification_usable() {
        let mut source = SourceSnapshot::new("/virtual/B");
        for (path, body) in [
            ("/virtual/A/ref.toml", "[package]\nname='A'"),
            (
                "/virtual/B/ref.toml",
                "[package]\nname='B'\n[dependencies]\nA={path='../A'}",
            ),
            (
                "/virtual/A/src/root.ref",
                r"\module Data { \inductive Unit: \Set := | unit: Unit; }",
            ),
            (
                "/virtual/B/src/root.ref",
                r"\module Use { \import { A.Data[] \as T }; \definition value: @T.Unit := @T.Unit::unit; \infer value; }",
            ),
        ] {
            source.insert(path, body);
        }
        let path = ["B".into(), "Use".into()];
        let mut db = Database::new();
        let expected = db.module(&source, &path);
        assert!(expected.is_success());
        let new_source = source.with_file(
            "/virtual/A/src/root.ref",
            r"\module Data { \inductive Unit: \Set := | unit: Unit | second: Unit; }",
        );
        CERTIFICATE_LIMIT.set(1);
        let mut uncached = Database::new();
        let no_cache = CheckOptions {
            skip_environment_cache: true,
            ..Default::default()
        };
        let reference = uncached.module_with_options(&new_source, &path, &no_cache);
        assert!(reference.is_success());
        assert_eq!(uncached.stats().cache_write_failures, 0);
        assert!(
            uncached
                .check_with_options(&new_source, &no_cache)
                .is_success()
        );
        assert_eq!(uncached.stats().cache_write_failures, 0);
        assert_eq!(uncached.stats().environment_writes, 0);
        for _ in 0..2 {
            let checked = db.module(&new_source, &path);
            assert_eq!(checked, reference);
            assert_eq!(db.stats().package_skips, 1);
            assert_eq!(db.stats().package_hits, 0);
            assert_eq!(db.stats().package_writes, 0);
        }
        CERTIFICATE_LIMIT.set(usize::MAX);
        assert_eq!(db.module(&new_source, &path), reference);
        assert_eq!(db.stats().package_writes, 1);
        assert_eq!(db.module(&new_source, &path), reference);
        assert_eq!(db.stats().package_hits, 1);
    }
}
