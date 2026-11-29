//! Resumable, dependency-ordered package checking, including frontend state.
use crate::{Checker, api::CheckStepProgress, elaborator::GlobalEnvironment};
use std::{
    collections::{BTreeSet, HashMap},
    sync::Arc,
    time::{Duration, Instant},
};
use syntax::syntax::{Module, SourceFile, SourceId};

pub enum PackageProgress {
    Prepared {
        paths: Vec<Vec<String>>,
        start: usize,
        selected: BTreeSet<usize>,
    },
    Step(CheckStepProgress),
    Saving(Box<SessionStatistics>),
    Checkpoint {
        steps: usize,
        bytes: postcard::Result<Vec<u8>>,
    },
    ArtifactCheckpoint {
        steps: usize,
        artifact: artifact::Result<PackageArtifact>,
    },
}

#[derive(Debug, Default, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SessionStatistics {
    pub completed_steps: usize,
    pub namespace_entries: usize,
    pub materialized_definitions: usize,
    pub materialized_inductives: usize,
    pub materialized_datatypes: usize,
    pub retained_tables: std::collections::BTreeMap<String, usize>,
    pub graph: kernel::StoreStats,
}

pub const MAX_PACKAGE_BYTES: usize = 512 * 1024 * 1024;

#[derive(artifact::Relocate, Default, serde::Serialize, serde::Deserialize)]
pub struct PackageChecker {
    #[serde(serialize_with = "serialize_resolution")]
    resolution: resolve::Session,
    #[serde(serialize_with = "serialize_workspace")]
    workspace: GlobalEnvironment,
    steps: usize,
    pending: bool,
    completed: BTreeSet<usize>,
}

// The field order is the same as PackageChecker; borrow the live workspace
// rather than cloning it while writing a checkpoint between checking steps.
#[derive(serde::Serialize)]
struct Checkpoint<'a> {
    resolution: &'a resolve::Session,
    workspace: &'a GlobalEnvironment,
    steps: usize,
    pending: bool,
    completed: &'a BTreeSet<usize>,
}

struct ArtifactCheckpoint<'a> {
    owner: ArtifactOwner,
    input: ArtifactOwner,
    boundary: &'a ArtifactBoundary,
    catalog: &'a mut ArtifactCatalog,
}

fn serialize_resolution<S: serde::Serializer>(
    value: &resolve::Session,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let _phase = crate::profiling::Phase::start("package.serialize-resolver");
    serde::Serialize::serialize(value, serializer)
}

fn serialize_workspace<S: serde::Serializer>(
    value: &GlobalEnvironment,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let _phase = crate::profiling::Phase::start("package.serialize-checker");
    serde::Serialize::serialize(value, serializer)
}

impl PackageChecker {
    /// Position immediately after the last completed step in this snapshot.
    pub fn checkpoint_position(&self) -> usize {
        self.completed.last().map_or(0, |position| position + 1)
    }

    pub fn statistics(&self) -> crate::Statistics {
        crate::Statistics::from_workspace(&self.workspace)
    }

    pub fn session_statistics(&self) -> SessionStatistics {
        Self::statistics_for(&self.resolution, &self.workspace, self.completed.len())
    }

    fn statistics_for(
        resolution: &resolve::Session,
        workspace: &GlobalEnvironment,
        completed_steps: usize,
    ) -> SessionStatistics {
        let env = &workspace.crate_env;
        let materialized = env.materialization_stats();
        SessionStatistics {
            completed_steps,
            namespace_entries: env.namespace_entry_count(),
            materialized_definitions: materialized.definitions,
            materialized_inductives: materialized.inductives,
            materialized_datatypes: materialized.datatypes,
            retained_tables: env
                .storage_counts()
                .into_iter()
                .chain(resolution.storage_counts())
                .map(|(name, count)| (name.to_owned(), count))
                .collect(),
            graph: env.arena().core.store_stats(),
        }
    }
    pub fn has_resolution(&self, name: &str) -> bool {
        self.resolution.contains_package(name)
    }

    pub fn append_resolution_selected(
        &mut self,
        module: &Module,
        selected: &BTreeSet<Vec<String>>,
    ) -> Result<(), crate::Diagnostic> {
        self.resolve_selection(module, selected).map(drop)
    }

    pub fn resolve_selection(
        &mut self,
        module: &Module,
        selected: &BTreeSet<Vec<String>>,
    ) -> Result<resolve::Project, crate::Diagnostic> {
        self.workspace.release_resolution_tables();
        let project = self
            .resolution
            .append_selected(module, Some(selected))
            .map_err(crate::Diagnostic::resolution)?;
        self.steps = project.order.len();
        Ok(project)
    }

    pub fn visit_source_dependencies(&self, mut visit: impl FnMut(&[String], &[String])) {
        self.resolution.visit_source_dependencies(&mut visit);
        for reference in &self.workspace.analysis().references {
            visit(&reference.module, &reference.target_module);
        }
    }

    pub fn complete_prefix(&self) -> Option<usize> {
        (!self.pending
            && self.completed.len() == self.resolution.order().len()
            && self.checkpoint_position() == self.completed.len())
        .then_some(self.completed.len())
    }

    pub fn checked_environment(&self) -> Option<postcard::Result<Vec<u8>>> {
        self.complete_prefix()?;
        Some(crate::checkpoint::serialize(&self.workspace))
    }

    pub fn restore_checked_environment(&mut self, start: usize, bytes: &[u8]) -> bool {
        let end = self.resolution.order().len();
        if self.pending
            || self.completed.len() != start
            || self.checkpoint_position() != start
            || end <= start
        {
            return false;
        }
        let Some(restored) = Checker::restore_environment(bytes) else {
            return false;
        };
        self.workspace = restored.workspace;
        self.workspace
            .restore_artifact_analysis(&self.resolution.references());
        let checked = (start..end).collect();
        self.resolution.retire_checked_bodies(&checked);
        self.completed.extend(checked);
        self.steps = end;
        true
    }

    /// Live shared syntax retained by this checker, excluding source snapshots.
    pub fn expression_count(&self) -> usize {
        self.workspace.crate_env.arena().core.len()
    }

    /// Live syntax and namespace entries, before portable export scratch tables.
    pub fn artifact_entry_count(&self) -> usize {
        self.expression_count() + self.workspace.crate_env.namespace_entry_count()
    }

    pub fn prepare_export(&mut self) {
        if self.artifact_entry_count() > 500_000 {
            self.workspace.crate_env.clear_judgements();
        }
    }

    pub fn append(
        &mut self,
        module: &Module,
        progress: impl FnMut(PackageProgress),
    ) -> Result<(), crate::Diagnostic> {
        self.append_with_checkpoints(module, None, progress)
    }

    pub fn is_pending(&self) -> bool {
        self.pending
    }

    /// Checkpoint only at source-module completion boundaries. The callback
    /// receives a resumable prefix, not a fully verified package result.
    pub fn append_with_checkpoints(
        &mut self,
        module: &Module,
        interval: Option<Duration>,
        mut progress: impl FnMut(PackageProgress),
    ) -> Result<(), crate::Diagnostic> {
        self.append_selection(module, None, None, interval, None, |_, event| {
            progress(event)
        })
    }

    pub fn append_selected_with_checkpoints(
        &mut self,
        module: &Module,
        selected_paths: &BTreeSet<Vec<String>>,
        interval: Option<Duration>,
        mut progress: impl FnMut(PackageProgress),
    ) -> Result<(), crate::Diagnostic> {
        self.append_selection(
            module,
            None,
            Some(selected_paths),
            interval,
            None,
            |_, event| progress(event),
        )
    }

    /// Emit owned package checkpoints directly from the live checking boundary.
    pub fn append_selected_with_artifact_checkpoints(
        &mut self,
        module: &Module,
        selected_paths: &BTreeSet<Vec<String>>,
        interval: Option<Duration>,
        owner: ArtifactOwner,
        input: ArtifactOwner,
        boundary: &ArtifactBoundary,
        catalog: &mut ArtifactCatalog,
        mut progress: impl FnMut(PackageProgress),
    ) -> Result<(), crate::Diagnostic> {
        self.append_selection(
            module,
            None,
            Some(selected_paths),
            interval,
            Some(ArtifactCheckpoint {
                owner,
                input,
                boundary,
                catalog,
            }),
            |_, event| progress(event),
        )
    }

    pub fn append_session_selected(
        &mut self,
        module: &Module,
        selected_paths: &BTreeSet<Vec<String>>,
        interval: Option<Duration>,
        mut progress: impl FnMut(PackageProgress),
    ) -> Result<(), crate::Diagnostic> {
        self.append_session_selected_after(module, selected_paths, interval, 0, |_, event| {
            progress(event)
        })
    }

    pub fn append_session_selected_after(
        &mut self,
        module: &Module,
        selected_paths: &BTreeSet<Vec<String>>,
        interval: Option<Duration>,
        prepared_through: usize,
        progress: impl FnMut(usize, PackageProgress),
    ) -> Result<(), crate::Diagnostic> {
        self.append_selection(
            module,
            Some(prepared_through),
            Some(selected_paths),
            interval,
            None,
            progress,
        )
    }

    fn append_selection(
        &mut self,
        module: &Module,
        prepared_through: Option<usize>,
        selected_paths: Option<&BTreeSet<Vec<String>>>,
        mut interval: Option<Duration>,
        mut artifact_checkpoint: Option<ArtifactCheckpoint<'_>>,
        mut progress: impl FnMut(usize, PackageProgress),
    ) -> Result<(), crate::Diagnostic> {
        self.workspace.release_resolution_tables();
        let offset = prepared_through
            .filter(|&length| {
                length != 0
                    && !self.pending
                    && self.resolution.order().len() == length
                    && self.completed.len() == length
                    && self.completed.last() == Some(&(length - 1))
                    && !self.has_resolution(module.name.as_str())
            })
            .unwrap_or(0);
        let project = self
            .resolution
            .append_selected(
                module,
                if prepared_through.is_some() {
                    selected_paths
                } else {
                    None
                },
            )
            .map_err(crate::Diagnostic::resolution)?;
        self.pending = true;
        let end = project.order.len();
        fn collect(
            module: &resolve::hir::Module,
            prefix: &mut Vec<String>,
            paths: &mut std::collections::HashMap<resolve::hir::ModuleId, Vec<String>>,
            seen: &mut std::collections::HashSet<Vec<String>>,
        ) {
            prefix.push(module.name.0.clone());
            let mut occurrence = 1;
            while !seen.insert(prefix.clone()) {
                occurrence += 1;
                *prefix.last_mut().unwrap() = format!("{}#{occurrence}", module.name.0);
            }
            paths.insert(module.id, prefix.clone());
            if let resolve::hir::ModuleBody::Inline(items) = &module.body {
                for item in items.iter() {
                    if let resolve::hir::ModuleItem::ChildModule { module } = item {
                        collect(module, prefix, paths, seen);
                    }
                }
            }
            prefix.pop();
        }
        let module_paths = |roots: &[resolve::hir::Module]| {
            let mut paths = HashMap::new();
            let mut seen = std::collections::HashSet::new();
            for root in roots {
                collect(root, &mut Vec::new(), &mut paths, &mut seen);
            }
            paths
        };
        let step_module = |step: &resolve::CheckStep| match *step {
            resolve::CheckStep::Parameters(id)
            | resolve::CheckStep::Declaration { module: id, .. } => id,
        };
        let suffix = project
            .modules
            .last()
            .filter(|_| offset != 0)
            .and_then(|root| {
                let paths = module_paths(std::slice::from_ref(root));
                project.order[offset..]
                    .iter()
                    .all(|step| paths.contains_key(&step_module(step)))
                    .then_some((offset, paths))
            });
        let (offset, paths) = suffix.unwrap_or_else(|| (0, module_paths(&project.modules)));
        let paths: Vec<_> = project.order[offset..]
            .iter()
            .map(|step| paths[&step_module(step)].clone())
            .collect();
        let mut last = HashMap::new();
        for (position, path) in paths.iter().enumerate() {
            let end = path
                .iter()
                .position(|part| part.starts_with('<'))
                .unwrap_or(path.len());
            last.insert(&path[..end], offset + position + 1);
        }
        let boundaries: BTreeSet<_> = last.into_values().collect();
        let selected: BTreeSet<_> = paths
            .iter()
            .enumerate()
            .filter_map(|(position, path)| {
                let position = offset + position;
                let source_end = path
                    .iter()
                    .position(|part| part.starts_with('<'))
                    .unwrap_or(path.len());
                let source_path = &path[..source_end];
                let requested = selected_paths.map_or(
                    path.first()
                        .is_some_and(|name| name == module.name.as_str()),
                    |selected| {
                        selected.iter().any(|request| {
                            request == source_path || request.starts_with(source_path)
                        })
                    },
                );
                (requested && !self.completed.contains(&position)).then_some(position)
            })
            .collect();
        let start = selected.first().copied().unwrap_or(end);
        let mut progress = |event| progress(offset, event);
        progress(PackageProgress::Prepared {
            paths,
            start,
            selected: selected.clone(),
        });
        let mut completed = self.completed.clone();
        let mut checker = Checker {
            workspace: std::mem::take(&mut self.workspace),
        };
        let progress = std::cell::RefCell::new(&mut progress);
        let mut saved_at = Instant::now();
        let mut observed_at = Instant::now();
        let result = checker
            .workspace
            .add_project_range(
                &project,
                start,
                end,
                &selected,
                &mut |steps, workspace| {
                    completed.insert(steps - 1);
                    let caches: usize = workspace
                        .crate_env
                        .cache_counts()
                        .iter()
                        .map(|(_, count)| count)
                        .sum::<usize>()
                        + workspace
                            .crate_env
                            .kernel
                            .borrow()
                            .cache_counts()
                            .iter()
                            .map(|(_, count)| count)
                            .sum::<usize>();
                    if caches > 262_144 {
                        workspace.crate_env.clear_judgements();
                        let _ = workspace.crate_env.arena().core.trim();
                        timing::costs::count("session.collections", || 1);
                    }
                    if observed_at.elapsed() >= Duration::from_secs(10)
                        && std::env::var_os("REF_TYPE_PROFILE_STORAGE").is_some()
                    {
                        eprintln!(
                            "session steps={} namespaces={} expressions={} caches={} pages={:?}",
                            completed.len(),
                            workspace.crate_env.namespace_entry_count(),
                            workspace.crate_env.arena().core.len(),
                            caches,
                            workspace.crate_env.arena().core.store_stats()
                        );
                        eprintln!("storage {:?}", workspace.crate_env.storage_counts());
                        observed_at = Instant::now();
                    }
                    if steps == end
                        || !boundaries.contains(&steps)
                        || interval.is_none()
                        || interval.is_none_or(|period| saved_at.elapsed() < period)
                    {
                        return;
                    }
                    let _time = timing::Scope::shared();
                    progress.borrow_mut()(PackageProgress::Saving(Box::new(Self::statistics_for(
                        &self.resolution,
                        workspace,
                        completed.len(),
                    ))));
                    if workspace.crate_env.arena().core.len()
                        + workspace.crate_env.namespace_entry_count()
                        > 500_000
                    {
                        workspace.crate_env.clear_judgements();
                    }
                    let failed = if let Some(checkpoint) = artifact_checkpoint.as_mut() {
                        let artifact = artifacts::State {
                            resolution: &self.resolution,
                            workspace,
                            steps,
                            pending: true,
                            completed: &completed,
                        }
                        .export_package_state(
                            checkpoint.owner,
                            checkpoint.input,
                            checkpoint.boundary,
                            checkpoint.catalog,
                        );
                        let failed = artifact.is_err();
                        progress.borrow_mut()(PackageProgress::ArtifactCheckpoint {
                            steps,
                            artifact,
                        });
                        failed
                    } else {
                        let bytes = crate::checkpoint::serialize_bounded::<MAX_PACKAGE_BYTES>(
                            &Checkpoint {
                                resolution: &self.resolution,
                                workspace,
                                steps,
                                pending: true,
                                completed: &completed,
                            },
                        );
                        let failed = bytes.is_err();
                        progress.borrow_mut()(PackageProgress::Checkpoint { steps, bytes });
                        failed
                    };
                    // A growing environment will not fit again after hitting the budget.
                    if failed {
                        interval = None;
                    }
                    saved_at = Instant::now();
                },
                &mut |event| progress.borrow_mut()(PackageProgress::Step(event)),
            )
            .map_err(|error| checker.diagnostic(&error));
        self.workspace = checker.workspace;
        self.completed = completed;
        if result.is_ok() {
            self.steps = end;
            self.pending = false;
            self.resolution.retire_checked_bodies(&selected);
        }
        result
    }

    pub fn analysis(&self) -> &crate::analysis::Analysis {
        self.workspace.analysis()
    }

    /// Call after a successful append. In-flight prefixes are emitted as
    /// PackageProgress::Checkpoint; source text is supplied by the loader on restore.
    pub fn checkpoint(&self) -> postcard::Result<Vec<u8>> {
        crate::checkpoint::serialize_bounded::<MAX_PACKAGE_BYTES>(self)
    }

    pub fn restore(
        bytes: &[u8],
        sources: impl Fn(&SourceId) -> Option<Arc<SourceFile>>,
    ) -> Option<Self> {
        if bytes.len() > MAX_PACKAGE_BYTES {
            return None;
        }
        let deserialize = crate::profiling::Phase::start("package.deserialize");
        let mut saved: Self =
            crate::checkpoint::deserialize_bounded::<Self, MAX_PACKAGE_BYTES>(bytes)?;
        drop(deserialize);
        let _reconnect = crate::profiling::Phase::start("package.reconnect");
        saved.resolution.restore_sources(sources)?;
        saved.workspace.crate_env.restore_shared_arena();
        saved
            .workspace
            .restore_artifact_analysis(&saved.resolution.references());
        Some(saved)
    }
}

#[path = "package_artifacts.rs"]
mod artifacts;
pub use artifacts::{ArtifactBoundary, ArtifactCatalog, ArtifactOwner, PackageArtifact};
