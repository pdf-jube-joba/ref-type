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
    reset: bool,
    imports: Vec<usize>,
    provider: bool,
    build: bool,
}

pub(super) struct Plan {
    jobs: Vec<PackageJob>,
}

impl Plan {
    pub(super) fn new(
        packages: &[project::package_loader::PackageInfo],
        graph: &ModuleGraph<'_>,
        targets: &BTreeSet<usize>,
        complete: bool,
    ) -> Self {
        let names: BTreeSet<_> = targets.iter().map(|&i| &graph.units[i].path[0]).collect();
        let targets: BTreeSet<_> = packages
            .iter()
            .filter(|p| names.contains(&p.name))
            .map(|p| p.id.0)
            .collect();
        let mut dependencies: Vec<BTreeSet<usize>> = Vec::new();
        for package in packages {
            let mut closure = BTreeSet::new();
            for id in &package.dependencies {
                closure.insert(id.0);
                closure.extend(&dependencies[id.0]);
            }
            dependencies.push(closure);
        }
        let providers: BTreeSet<_> = targets
            .iter()
            .flat_map(|&i| dependencies[i].iter().copied())
            .collect();
        let mut active = BTreeSet::new();
        let mut jobs = Vec::new();
        for &index in targets.union(&providers) {
            let required = &dependencies[index];
            let reset = !active.is_subset(required);
            if reset {
                active.clear();
            }
            let imports = required.difference(&active).copied().collect();
            active.clone_from(required);
            active.insert(index);
            let provider = providers.contains(&index);
            jobs.push(PackageJob {
                index,
                reset,
                imports,
                provider,
                build: complete || provider,
            });
        }
        Self { jobs }
    }

    pub(super) fn coverage(
        &self,
        packages: &[project::package_loader::PackageInfo],
        graph: &ModuleGraph<'_>,
        targets: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        let mut selected = graph.closure(targets.iter().copied());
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

impl From<elaboration::Diagnostic> for Diagnostic {
    fn from(error: elaboration::Diagnostic) -> Self {
        diagnostic(&error)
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
    last: std::time::Instant,
}

impl Checkpoint {
    fn due(&self) -> bool {
        self.last.elapsed() >= self.interval
    }

    fn save(
        &mut self,
        run: &mut Run<'_, '_>,
        boundary: &ArtifactBoundary,
        coverage: Paths,
    ) -> Result<(), String> {
        let mut unit = run.encode(self.key, boundary, coverage, UnitRole::BuildProgress)?;
        run.publish(&mut unit)?;
        run.db.stats.checkpoint_writes += 1;
        run.progress
            .checkpoint_saved(run.checker.complete_prefix().expect("verified boundary"));
        self.last = std::time::Instant::now();
        Ok(())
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
                    checked.insert(steps[position]);
                    self.db.stats.checked_steps += 1;
                    self.progress.step(position, elapsed, success);
                }
                _ => {}
            });
        self.progress.finish_batch();
        self.db.stats.checked_modules += checked.len();
        if result.is_ok() {
            self.progress.verified(&checked);
            self.verified
                .extend(checked.iter().map(|&i| graph.units[i].path.clone()));
        }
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
        boundary: Option<&mut ArtifactBoundary>,
    ) -> Option<MemoryUnit> {
        let family = if complete { owner } else { self.family() };
        let role = if complete {
            UnitRole::Package
        } else {
            UnitRole::BuildProgress
        };
        let unit = self.read_unit(owner, required, family, role)?;
        let MemoryUnit { manifest, artifact } = &unit;
        if !artifact.matches_unit(self.inputs.namespace, manifest.validity) {
            return None;
        }
        self.progress.phase(ProgressPhase::Restoring);
        if let Err(error) = self.import(artifact, complete, boundary) {
            if std::env::var_os("REF_TYPE_PROFILE_ENVIRONMENTS").is_some() {
                eprintln!("unit import {:?}: {error}", manifest.coverage);
            }
            return None;
        }
        self.report_import(manifest);
        Some(unit)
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

    fn import(
        &mut self,
        artifact: &PackageArtifact,
        complete: bool,
        boundary: Option<&mut ArtifactBoundary>,
    ) -> Result<(), String> {
        self.checker
            .import_verified_unit(
                artifact,
                &mut self.catalog,
                complete,
                boundary,
                |id| self.snapshot.source(&id.0).cloned(),
                |p| {
                    let unit = &self.inputs.graph.units[*self.inputs.graph.indices.get(p)?];
                    Some((unit.module.clone(), unit.opening.clone()))
                },
            )
            .map_err(|error| error.to_string())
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
        let artifact = self
            .checker
            .export_verified_unit(
                self.inputs.namespace,
                validity,
                complete,
                boundary,
                &mut self.catalog,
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

    fn publish(&mut self, unit: &mut MemoryUnit) -> Result<(), String> {
        if self.store_units {
            if let Some(disk) = &self.db.disk {
                if let Err(e) = unit.publish(disk.store(), None) {
                    self.db.stats.cache_write_failures += 1;
                    self.progress.storage_failed(e.to_string());
                    return Err(e.to_string());
                }
            } else {
                self.db.units.insert(unit.manifest.key, unit.clone());
            }
            self.db.stats.environment_writes += 1;
            self.db.stats.package_writes += usize::from(unit.manifest.role == UnitRole::Package);
        }
        Ok(())
    }

    fn build(
        &mut self,
        root: &syntax::Module,
        package: &project::package_loader::PackageInfo,
        force: bool,
        provider: bool,
        input: Fingerprint,
    ) -> Result<MemoryUnit, Diagnostic> {
        let graph = self.inputs.graph;
        let paths: Paths = graph
            .units
            .iter()
            .filter(|u| u.path[0] == root.name.0)
            .map(|u| u.path.clone())
            .collect();
        let owner = hash(&(b"package", &package.instance));
        self.inputs.namespace = owner;
        if !force
            && self.store_units
            && let Some(unit) = self.restore(owner, &paths, true, None)
        {
            return Ok(unit);
        }
        let upstream = if provider {
            Some((
                self.checker
                    .checkpoint()
                    .map_err(|e| build_error(&package.name, e))?,
                self.catalog.clone(),
            ))
        } else {
            None
        };
        let mut boundary = self.checker.artifact_boundary();
        let key = hash(&(b"build-progress", owner, input));
        let prior = self.verified.clone();
        let resumed = !force
            && self.db.disk.is_some()
            && self
                .restore(key, &Paths::new(), false, Some(&mut boundary))
                .is_some();
        if resumed {
            self.db.stats.checkpoint_hits += 1;
        }
        let mut checkpoint = self
            .checkpoint_interval
            .filter(|_| self.db.disk.is_some())
            .map(|interval| Checkpoint {
                key,
                interval,
                last: std::time::Instant::now(),
            });
        if !resumed && !force && self.store_units {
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
                        checkpoint
                            .save(self, &boundary, coverage)
                            .map_err(|e| build_error(&package.name, e))?;
                    }
                }
            } else if !resumed {
                let shared: Paths = graph
                    .units
                    .iter()
                    .filter(|unit| unit.path[0] == package.name)
                    .flat_map(|unit| &unit.dependencies)
                    .map(|&index| &graph.units[index].path)
                    .filter(|path| path[0] == package.name)
                    .cloned()
                    .collect();
                if !shared.is_empty() && shared != paths {
                    self.check(root, &shared)?;
                }
            }
            self.check(root, &paths)?;
        }
        let mut certificate = self
            .encode(owner, &boundary, paths, UnitRole::Package)
            .map_err(|e| build_error(&package.name, e))?;
        if let Some((baseline, catalog)) = upstream {
            self.checker =
                PackageChecker::restore(&baseline, |id| self.snapshot.source(&id.0).cloned())
                    .ok_or_else(|| {
                        build_error(&package.name, "cannot reconstruct prerequisite environment")
                    })?;
            self.catalog = catalog;
            self.import(&certificate.artifact, true, None)
                .map_err(|e| build_error(&package.name, e))?;
        }
        self.publish(&mut certificate)
            .map_err(|e| build_error(&package.name, e))?;
        Ok(certificate)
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
        let package_headers: BTreeMap<_, _> = packages
            .iter()
            .map(|package| {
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
                (
                    package.name.as_str(),
                    hash(&(&package.instance, &package.manifest.text, headers)),
                )
            })
            .collect();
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
            store_units: self.disk.is_some()
                || !(options.force || options.skip_environment_cache || options.collect_statistics),
            checker: Default::default(),
            catalog: Default::default(),
            verified: Default::default(),
            db: self,
        };
        let mut contexts = Vec::new();
        let mut build_keys = Vec::new();
        for package in packages {
            let dependencies: BTreeMap<_, _> = package
                .named_dependencies
                .iter()
                .map(|(name, id)| (name, build_keys[id.0]))
                .collect();
            run.inputs.context =
                hash(&(schema, package_headers[package.name.as_str()], dependencies));
            contexts.push(run.inputs.context);
            let paths: Vec<_> = graph
                .indices
                .keys()
                .filter(|p| p[0] == package.name)
                .cloned()
                .collect();
            build_keys.push(
                run.inputs
                    .validity(hash(&(b"package", &package.instance)), &paths)
                    .unwrap(),
            );
        }
        let mut earlier = BTreeMap::new();
        let result = (|| {
            let last_import: BTreeMap<_, _> = plan
                .jobs
                .iter()
                .flat_map(|job| job.imports.iter().map(move |&i| (i, job.index)))
                .collect();
            let mut certificates: BTreeMap<usize, MemoryUnit> = BTreeMap::new();
            for job in &plan.jobs {
                if job.reset {
                    earlier.extend(run.results(run.verified.iter().map(|p| graph.indices[p])));
                    run.checker = PackageChecker::default();
                    run.catalog = ArtifactCatalog::default();
                    run.verified.clear();
                }
                for &i in &job.imports {
                    let unit = &certificates[&i];
                    run.import(&unit.artifact, true, None)
                        .map_err(|e| build_error(&packages[i].name, e))?;
                    run.report_import(&unit.manifest);
                    if last_import[&i] == job.index {
                        certificates.remove(&i);
                    }
                }
                let index = job.index;
                run.inputs.context = contexts[index];
                let package = &packages[index];
                let root = &graph.roots[index];
                let force = options.force
                    || options.collect_statistics
                    || (options.force_local && local.contains(&package.name));
                if job.build {
                    let unit = run.build(root, package, force, job.provider, build_keys[index])?;
                    if last_import.contains_key(&index) {
                        certificates.insert(index, unit);
                    }
                } else {
                    run.inputs.namespace = hash(&(b"package", &package.instance));
                    let paths = requested
                        .iter()
                        .map(|&i| &graph.units[i].path)
                        .filter(|p| p[0] == package.name)
                        .cloned()
                        .collect();
                    if force || !run.store_units {
                        run.check(root, &paths)?;
                    } else {
                        let mut boundary = run.checker.artifact_boundary();
                        run.check_branches(root, &paths, false, &mut boundary, None)?;
                    }
                }
            }
            Ok::<_, Diagnostic>(())
        })();
        let diagnostics = result.err().into_iter().collect();
        earlier.extend(
            run.results(
                requested
                    .iter()
                    .copied()
                    .filter(|i| !earlier.contains_key(i))
                    .chain(run.verified.iter().map(|p| graph.indices[p])),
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
