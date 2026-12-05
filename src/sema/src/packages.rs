use super::*;
use crate::artifact_store::{ArtifactStore, ObjectKind, StoreManifest};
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

fn resolved_demand(
    graph: &ModuleGraph<'_>,
    domain: &BTreeSet<usize>,
    targets: &BTreeSet<usize>,
) -> Paths {
    let mut resolver = resolve::Session::default();
    for &index in domain {
        resolver.reserve_root(&graph.roots[index]);
    }
    for &index in domain {
        let root = &graph.roots[index];
        let selected: Paths = targets
            .iter()
            .map(|&i| &graph.units[i].path)
            .filter(|path| path[0] == root.name.0)
            .cloned()
            .collect();
        if !selected.is_empty() && resolver.append_selected(root, Some(&selected)).is_err() {
            return Paths::new();
        }
    }
    resolver
        .resolved_source_paths()
        .filter_map(|path| {
            (1..=path.len()).rev().find_map(|n| {
                graph
                    .indices
                    .get(&path[..n])
                    .map(|&i| graph.units[i].path.clone())
            })
        })
        .collect()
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
        complete: bool,
    ) -> Option<MemoryUnit> {
        let matches = |manifest: &StoreManifest| {
            manifest.input == family
                && manifest.results.is_empty()
                && manifest.graph.is_empty()
                && manifest.checkpoint.is_none()
                && required
                    .iter()
                    .all(|p| manifest.coverage.binary_search(p).is_ok())
                && (!complete || manifest.coverage.len() == required.len())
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
    ) -> bool {
        let family = if complete { owner } else { self.family() };
        let saved = self.read_unit(owner, required, family, complete);
        let Some(MemoryUnit { manifest, artifact }) = saved else {
            return false;
        };
        if !artifact.matches_unit(self.inputs.namespace, manifest.validity) {
            return false;
        }
        self.progress.phase(ProgressPhase::Restoring);
        if let Err(error) = self.checker.import_verified_unit(
            &artifact,
            &mut self.catalog,
            complete,
            boundary,
            |id| self.snapshot.source(&id.0).cloned(),
            |p| {
                Some(
                    self.inputs.graph.units[*self.inputs.graph.indices.get(p)?]
                        .module
                        .clone(),
                )
            },
        ) {
            if std::env::var_os("REF_TYPE_PROFILE_ENVIRONMENTS").is_some() {
                eprintln!("unit import {:?}: {error}", manifest.coverage);
            }
            return false;
        }
        for path in &manifest.coverage {
            self.progress
                .reused(self.inputs.graph.indices[path], std::time::Duration::ZERO);
        }
        self.db.stats.restored_modules += manifest.coverage.len();
        self.db.stats.reused_modules += manifest.coverage.len();
        self.db.stats.environment_hits += 1;
        if complete {
            self.db.stats.package_hits += 1;
        }
        self.verified.extend(manifest.coverage);
        true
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

    fn save(
        &mut self,
        owner: Fingerprint,
        boundary: &ArtifactBoundary,
        coverage: Paths,
        complete: bool,
    ) {
        if !self.store_units {
            return;
        }
        let edges = self.edges(&coverage);
        let coverage: Vec<_> = coverage.into_iter().collect();
        let Some(validity) = self.inputs.receipt(owner, &coverage, &edges) else {
            return;
        };
        let family = if complete { owner } else { self.family() };
        let result = self
            .checker
            .export_verified_unit(
                self.inputs.namespace,
                validity,
                complete,
                boundary,
                &mut self.catalog,
            )
            .map_err(|e| e.to_string())
            .and_then(|artifact| {
                let mut unit = MemoryUnit {
                    manifest: StoreManifest {
                        key: owner,
                        input: family,
                        validity,
                        coverage,
                        edges,
                        ..Default::default()
                    },
                    artifact: Arc::new(artifact),
                };
                if let Some(disk) = &self.db.disk {
                    unit.publish(disk.store(), None)
                        .map_err(|e| e.to_string())?;
                } else {
                    self.db.units.insert(owner, unit);
                }
                Ok(())
            });
        match result {
            Ok(()) => {
                self.db.stats.environment_writes += 1;
                if complete {
                    self.db.stats.package_writes += 1;
                }
            }
            Err(error) => {
                self.db.stats.cache_write_failures += 1;
                self.progress.storage_failed(error.clone());
                if std::env::var_os("REF_TYPE_PROFILE_ENVIRONMENTS").is_some() {
                    eprintln!("unit export: {error}");
                }
            }
        }
    }

    fn build(
        &mut self,
        root: &syntax::Module,
        package: &project::package_loader::PackageInfo,
        force: bool,
    ) -> Result<(), elaboration::Diagnostic> {
        let graph = self.inputs.graph;
        let paths: Paths = graph
            .units
            .iter()
            .filter(|u| u.path[0] == root.name.0)
            .map(|u| u.path.clone())
            .collect();
        let owner = hash(&(b"package", &package.instance));
        self.inputs.namespace = owner;
        if force || !self.restore(owner, &paths, true, None) {
            let mut boundary = self.checker.artifact_boundary();
            let key = hash(&(b"build-progress", owner));
            let prior = self.verified.clone();
            let resumed = !force
                && self.db.disk.is_some()
                && self.restore(key, &Paths::new(), false, Some(&mut boundary));
            if resumed {
                self.db.stats.checkpoint_hits += 1;
            }
            if let Some(interval) = self.checkpoint_interval.filter(|_| self.db.disk.is_some()) {
                let mut last = std::time::Instant::now();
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
                    if last.elapsed() >= interval {
                        let coverage = self.verified.difference(&prior).cloned().collect();
                        let writes = self.db.stats.environment_writes;
                        self.save(key, &boundary, coverage, false);
                        if self.db.stats.environment_writes > writes {
                            self.db.stats.checkpoint_writes += 1;
                            self.progress.checkpoint_saved(
                                self.checker.complete_prefix().expect("verified boundary"),
                            );
                        }
                        last = std::time::Instant::now();
                    }
                }
            } else if !resumed {
                if !force && self.store_units {
                    self.check_branches(root, &paths, branches::Purpose::Build, &mut boundary)?;
                } else {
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
            }
            self.check(root, &paths)?;
            self.save(owner, &boundary, paths.clone(), true);
        }
        Ok(())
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
    fn dependencies(
        &mut self,
        roots: &[&syntax::Module],
        selected: Paths,
        base: &mut ArtifactBoundary,
        owner: Fingerprint,
        force: bool,
    ) -> Result<(), elaboration::Diagnostic> {
        if !force && self.restore(owner, &selected, false, Some(base)) {
            return Ok(());
        }
        let prior = self.verified.clone();
        if !force && !selected.is_empty() {
            let family = self.family();
            let mut candidates = match &self.db.disk {
                Some(disk) => disk.store().list_matching(&family).unwrap_or_default(),
                None => self
                    .db
                    .units
                    .values()
                    .filter(|u| u.manifest.input == family)
                    .map(|u| u.manifest.clone())
                    .collect(),
            };
            candidates.retain(|m| {
                m.key != owner
                    && !m.coverage.is_empty()
                    && m.coverage.iter().all(|path| selected.contains(path))
            });
            candidates.sort_by_key(|m| std::cmp::Reverse(m.coverage.len()));
            for candidate in candidates {
                if self.restore(
                    candidate.key,
                    &candidate.coverage.into_iter().collect(),
                    false,
                    Some(base),
                ) {
                    break;
                }
            }
        }
        for root in roots {
            let paths = selected
                .iter()
                .filter(|p| p[0] == root.name.0)
                .cloned()
                .collect();
            self.check(root, &paths)?;
        }
        self.save(
            owner,
            base,
            self.verified.difference(&prior).cloned().collect(),
            false,
        );
        Ok(())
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
        run.check_branches(root, &paths, branches::Purpose::Standalone, &mut boundary)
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
        targets: &BTreeSet<usize>,
        requested: &BTreeSet<usize>,
        packages: &[project::package_loader::PackageInfo],
        local: &BTreeSet<String>,
        complete: bool,
        progress: &mut crate::progress::Reporter,
    ) -> Arc<SemanticResult> {
        let schema = hash(&(
            b"ordered-checked-closure-v3",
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
        let mut source_contexts = Vec::new();
        let mut build_keys = Vec::new();
        let mut closures: Vec<BTreeSet<usize>> = Vec::new();
        for package in packages {
            let dependencies: BTreeMap<_, _> = package
                .named_dependencies
                .iter()
                .map(|(name, id)| (name, build_keys[id.0]))
                .collect();
            let headers = graph
                .units
                .iter()
                .filter(|u| u.path[0] == package.name)
                .map(|u| {
                    (
                        &u.path,
                        &u.module.parameters,
                        &u.module.source,
                        &u.module.header_source,
                    )
                })
                .collect::<Vec<_>>();
            source_contexts.push(hash(&(
                schema,
                &package.instance,
                &package.manifest.text,
                headers,
                &dependencies,
            )));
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
            let mut closure = BTreeSet::from([package.id.0]);
            for id in &package.dependencies {
                closure.extend(&closures[id.0]);
            }
            closures.push(closure);
        }
        let mut earlier = BTreeMap::new();
        let result = (|| {
            if complete {
                let mut active = BTreeSet::new();
                for (index, closure) in closures.iter().enumerate() {
                    if !requested.contains(&graph.indices[&vec![packages[index].name.clone()]]) {
                        continue;
                    }
                    if !active.is_subset(closure) {
                        earlier.extend(run.results(run.verified.iter().map(|p| graph.indices[p])));
                        run.checker = PackageChecker::default();
                        run.catalog = ArtifactCatalog::default();
                        run.verified.clear();
                        active.clear();
                    }
                    let missing: Vec<_> = closure.difference(&active).copied().collect();
                    for i in missing {
                        run.inputs.context = contexts[i];
                        let package = &packages[i];
                        let force = i == index
                            && (options.force
                                || options.collect_statistics
                                || (options.force_local && local.contains(&package.name)));
                        run.build(&graph.roots[i], package, force)?;
                        active.insert(i);
                    }
                }
            } else if !targets.is_empty() {
                let selected_packages: BTreeSet<_> = targets
                    .iter()
                    .map(|&i| graph.units[i].path[0].as_str())
                    .collect();
                let domain: BTreeSet<usize> = packages
                    .iter()
                    .filter(|p| selected_packages.contains(p.name.as_str()))
                    .flat_map(|p| closures[p.id.0].iter().copied())
                    .collect();
                let mut roots = Vec::new();
                let mut imported = BTreeMap::new();
                let demand = std::cell::OnceCell::new();
                let force = options.force || options.collect_statistics || options.force_local;
                for &i in &domain {
                    let package = &packages[i];
                    let root = &graph.roots[i];
                    if selected_packages.contains(package.name.as_str())
                        || options.force
                        || options.collect_statistics
                        || !run.store_units
                    {
                        roots.push(root);
                        continue;
                    }
                    let all: Paths = graph
                        .indices
                        .keys()
                        .filter(|p| p[0] == package.name)
                        .cloned()
                        .collect();
                    let mut needed: Paths = all
                        .iter()
                        .filter(|p| requested.contains(&graph.indices[*p]))
                        .cloned()
                        .collect();
                    run.inputs.context = contexts[i];
                    run.inputs.namespace = hash(&(b"package", &package.instance));
                    if !needed.is_empty() && run.restore(run.inputs.namespace, &all, true, None) {
                        run.verified
                            .retain(|p| p[0] != package.name || needed.contains(p));
                        imported.insert(&package.name, (build_keys[i], None));
                    } else {
                        needed.extend(
                            demand
                                .get_or_init(|| resolved_demand(graph, &domain, targets))
                                .iter()
                                .filter(|path| path[0] == package.name)
                                .cloned(),
                        );
                        run.inputs.context = source_contexts[i];
                        let mut boundary = run.checker.artifact_boundary();
                        if needed.is_empty() {
                            run.check(root, &needed)?;
                        } else {
                            run.check_branches(
                                root,
                                &needed,
                                branches::Purpose::Dependency,
                                &mut boundary,
                            )?;
                        }
                        imported.insert(&package.name, (build_keys[i], Some(needed)));
                    }
                }
                run.inputs.context = hash(&(
                    schema,
                    domain
                        .iter()
                        .map(|&i| package_headers[packages[i].name.as_str()])
                        .collect::<Vec<_>>(),
                    &imported,
                ));
                let shared: Paths = requested
                    .difference(targets)
                    .filter(|&&i| !run.verified.contains(&graph.units[i].path))
                    .map(|&i| graph.units[i].path.clone())
                    .collect();
                let instances: Vec<_> = domain
                    .iter()
                    .filter(|&&i| !imported.contains_key(&packages[i].name))
                    .map(|&i| &packages[i].instance)
                    .collect();
                run.inputs.namespace = match instances.as_slice() {
                    [single] => hash(&(b"package", single)),
                    _ => hash(&(b"projection", instances)),
                };
                let mut base = run.checker.artifact_boundary();
                if roots.len() == 1 && imported.values().all(|(_, partial)| partial.is_none()) {
                    let i = packages
                        .iter()
                        .position(|p| p.name == roots[0].name.0)
                        .expect("root package");
                    run.inputs.context = contexts[i];
                }
                let owner = hash(&(run.family(), &shared));
                run.dependencies(&roots, shared, &mut base, owner, force)?;
                for root in roots {
                    let paths: Paths = targets
                        .iter()
                        .filter(|&&i| graph.units[i].path[0] == root.name.0)
                        .map(|&i| graph.units[i].path.clone())
                        .collect();
                    if !paths.is_empty() {
                        run.check(root, &paths)?;
                    }
                }
            }
            Ok::<_, elaboration::Diagnostic>(())
        })();
        let diagnostics = result.err().map(|e| diagnostic(&e)).into_iter().collect();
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
