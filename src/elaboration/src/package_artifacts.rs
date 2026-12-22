//! Portable package identities shared by the resolver and checking workspace.
use super::*;
use artifact::{Error, Identity, Relocate, Relocation};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

pub type ArtifactOwner = [u8; 32];

const ARTIFACT_VERSION: u32 = 10;

/// Source allocation ordinals have exact compact identities; structural values
/// retain full SHA-256 labels. The variant separates the two identity domains.
#[derive(
    Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize,
)]
enum Label {
    Digest([u8; 32]),
}

#[derive(
    Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize,
)]
struct Reference {
    owner: ArtifactOwner,
    local: Label,
}

/// The active dependency closure's correspondence between portable and live IDs.
/// Saving it with a checkpoint preserves the same ownership boundary on resume.
#[derive(Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct ArtifactCatalog {
    runtime: rustc_hash::FxHashMap<CatalogIdentity, u32>,
    portable: rustc_hash::FxHashMap<CatalogReference, u32>,
    entries: Vec<CatalogEntry>,
    spaces: Vec<String>,
    space_ids: rustc_hash::FxHashMap<String, u16>,
    owners: Vec<ArtifactOwner>,
    owner_ids: rustc_hash::FxHashMap<ArtifactOwner, u32>,
    packages: BTreeSet<ArtifactOwner>,
    dependencies: BTreeMap<ArtifactOwner, BTreeSet<ArtifactOwner>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
struct CatalogIdentity {
    first: u64,
    second: u64,
    space: u16,
    pair: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
struct CatalogReference {
    owner: u32,
    local: Label,
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
struct CatalogEntry {
    reference: CatalogReference,
    identity: CatalogIdentity,
    source: u32,
    next: u32,
}

const NO_ENTRY: u32 = u32::MAX;

impl ArtifactCatalog {
    pub fn contains(&self, owner: &ArtifactOwner) -> bool {
        self.packages.contains(owner)
    }
    fn identity_key(&self, identity: &Identity) -> Option<CatalogIdentity> {
        let space = *self.space_ids.get(identity.space())?;
        Some(match identity {
            Identity::Scalar { value, .. } => CatalogIdentity {
                first: *value,
                second: 0,
                space,
                pair: false,
            },
            Identity::Pair { arena, index, .. } => CatalogIdentity {
                first: *arena,
                second: u64::from(*index),
                space,
                pair: true,
            },
        })
    }

    fn wire_reference(&self, reference: CatalogReference) -> Reference {
        Reference {
            owner: self.owners[reference.owner as usize],
            local: reference.local,
        }
    }

    fn reference_key(&self, reference: &Reference) -> Option<CatalogReference> {
        Some(CatalogReference {
            owner: *self.owner_ids.get(&reference.owner)?,
            local: reference.local,
        })
    }

    fn entry(&self, reference: &Reference) -> Option<&CatalogEntry> {
        self.entries
            .get(*self.portable.get(&self.reference_key(reference)?)? as usize)
    }

    fn lookup(&self, reference: &Reference) -> Option<Identity> {
        let identity = self.entry(reference)?.identity;
        let space = self.spaces[identity.space as usize].clone();
        Some(if identity.pair {
            Identity::Pair {
                space,
                arena: identity.first,
                index: identity.second as u32,
            }
        } else {
            Identity::Scalar {
                space,
                value: identity.first,
            }
        })
    }

    fn agrees(&self, reference: &Reference, identity: &Identity) -> Option<bool> {
        Some(Some(self.entry(reference)?.identity) == self.identity_key(identity))
    }

    fn source(&self, reference: &Reference) -> Option<ArtifactOwner> {
        let source = self.entry(reference)?.source;
        (source != NO_ENTRY).then(|| self.owners[source as usize])
    }

    fn references<'a>(&'a self, identity: &Identity) -> impl Iterator<Item = Reference> + use<'a> {
        let head = self
            .identity_key(identity)
            .and_then(|key| self.runtime.get(&key).copied())
            .unwrap_or(NO_ENTRY);
        std::iter::successors((head != NO_ENTRY).then_some(head), |&index| {
            let next = self.entries[index as usize].next;
            (next != NO_ENTRY).then_some(next)
        })
        .map(|index| self.wire_reference(self.entries[index as usize].reference))
    }

    fn reference(
        &self,
        identity: &Identity,
        owners: &BTreeSet<ArtifactOwner>,
    ) -> Option<Reference> {
        self.references(identity)
            .filter(|reference| owners.contains(&reference.owner))
            .min()
    }

    fn owner_id(&mut self, owner: ArtifactOwner) -> artifact::Result<u32> {
        if let Some(&id) = self.owner_ids.get(&owner) {
            return Ok(id);
        }
        let id = u32::try_from(self.owners.len())
            .map_err(|_| Error("too many artifact owners".into()))?;
        self.owners.push(owner);
        self.owner_ids.insert(owner, id);
        Ok(id)
    }

    fn register(
        &mut self,
        reference: Reference,
        runtime: Identity,
        source: Option<ArtifactOwner>,
    ) -> artifact::Result<()> {
        if self.agrees(&reference, &runtime) == Some(false) {
            return Err(Error(
                "package identity registered with conflicting runtime ID".into(),
            ));
        }
        let source = source.map(|owner| self.owner_id(owner)).transpose()?;
        let reference = CatalogReference {
            owner: self.owner_id(reference.owner)?,
            local: reference.local,
        };
        if let Some(&index) = self.portable.get(&reference) {
            if let Some(source) = source {
                self.entries[index as usize].source = source;
            }
            return Ok(());
        }
        if !self.space_ids.contains_key(runtime.space()) {
            let id = u16::try_from(self.spaces.len())
                .map_err(|_| Error("too many artifact identity spaces".into()))?;
            self.spaces.push(runtime.space().to_owned());
            self.space_ids.insert(runtime.space().to_owned(), id);
        }
        let identity = self
            .identity_key(&runtime)
            .expect("registered identity space");
        let index = u32::try_from(self.entries.len())
            .map_err(|_| Error("too many artifact references".into()))?;
        let next = self.runtime.insert(identity, index).unwrap_or(NO_ENTRY);
        self.entries.push(CatalogEntry {
            reference,
            identity,
            source: source.unwrap_or(NO_ENTRY),
            next,
        });
        self.portable.insert(reference, index);
        Ok(())
    }
}

pub struct ArtifactBoundary {
    resolution: resolve::PackageBoundary,
    workspace: crate::elaborator::exports::Boundary,
    steps: usize,
}

/// Independent store objects. Environment bytes include the one shared raw and
/// kernel expression graph; result-only clients need neither object.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct PackageArtifact {
    pub resolver: Vec<u8>,
    pub environment: Vec<u8>,
}

impl PackageArtifact {
    fn header(&self) -> artifact::Result<ArtifactHeader> {
        if self.resolver.len() > MAX_PACKAGE_BYTES {
            return Err(Error("package object size limit exceeded".into()));
        }
        let (header, _): (ArtifactHeader, _) =
            postcard::take_from_bytes(&self.resolver).map_err(error)?;
        if header.version != ARTIFACT_VERSION {
            return Err(Error("unsupported resolver artifact version".into()));
        }
        Ok(header)
    }

    pub fn owner(&self) -> artifact::Result<ArtifactOwner> {
        Ok(self.header()?.owner)
    }
    pub fn matches_unit(&self, identity: ArtifactOwner, validity: ArtifactOwner) -> bool {
        self.header()
            .is_ok_and(|header| header.owner == validity && header.input == identity)
    }

    fn wire_layout(&self) -> artifact::Result<BTreeMap<(String, Reference), Identity>> {
        let mut resolver: ResolverObject = postcard::from_bytes(&self.resolver).map_err(error)?;
        let workspace: crate::elaborator::exports::Export =
            postcard::from_bytes(&self.environment).map_err(error)?;
        identity::restore_expression_references(
            &workspace.graph,
            resolver.input,
            &mut resolver.references,
        )?;
        resolver.resolver.validate_sites()?;
        Ok(resolver
            .references
            .iter()
            .cloned()
            .chain(resolver.site_references())
            .map(|(id, reference)| ((id.space().to_owned(), reference), id))
            .collect())
    }

    pub fn dependencies(&self) -> artifact::Result<Vec<ArtifactOwner>> {
        Ok(self.header()?.dependencies)
    }
}

/// Prefix decoding reads dependency metadata without allocating resolver tables.
/// Field order matches the beginning of ResolverObject's postcard representation.
#[derive(serde::Deserialize)]
struct ArtifactHeader {
    version: u32,
    owner: ArtifactOwner,
    input: ArtifactOwner,
    dependencies: Vec<ArtifactOwner>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct ResolverObject {
    version: u32,
    owner: ArtifactOwner,
    input: ArtifactOwner,
    dependencies: Vec<ArtifactOwner>,
    join_only: bool,
    environment_digest: [u8; 32],
    pending: bool,
    supplies_catalog: bool,
    completed_steps: usize,
    checked_steps: Vec<usize>,
    references: Vec<(Identity, Reference)>,
    resolver: resolve::PackageExport,
}

impl ResolverObject {
    fn site_references(&self) -> impl Iterator<Item = (Identity, Reference)> + '_ {
        self.resolver
            .semantic_ids()
            .take(if self.supplies_catalog { usize::MAX } else { 0 })
            .map(|(id, digest)| {
                (
                    id,
                    Reference {
                        owner: self.input,
                        local: Label::Digest(digest),
                    },
                )
            })
    }
}

fn builtin(identity: &Identity) -> bool {
    matches!(identity, Identity::Scalar { space, value }
        if ((space == "resolve.module" || space == "raw.module" || space == "raw.remapping" || space == "raw.remapping.snapshot") && *value == 0)
            || (space == "symbol" && *value < 2))
}
fn identity_of_expression(expression: kernel::syntax::Expression) -> Identity {
    Identity::scalar("expression", expression.index() as u64)
}
fn error(error: impl std::fmt::Display) -> Error {
    Error(error.to_string())
}

impl PackageChecker {
    pub fn artifact_boundary(&self) -> ArtifactBoundary {
        ArtifactBoundary {
            resolution: self.resolution.boundary(),
            workspace: self.workspace.artifact_boundary(),
            steps: self.steps,
        }
    }

    pub fn export_verified_unit(
        &self,
        owner: ArtifactOwner,
        validity: ArtifactOwner,
        retain_catalog: bool,
        boundary: &ArtifactBoundary,
        catalog: &mut ArtifactCatalog,
        object_limit: usize,
    ) -> artifact::Result<PackageArtifact> {
        self.complete_prefix()
            .ok_or_else(|| Error("unit contains unchecked declarations".into()))?;
        self.export_package_state(
            validity,
            owner,
            retain_catalog,
            boundary,
            catalog,
            object_limit,
        )
    }

    pub fn export_verified_scope(
        &self,
        owner: ArtifactOwner,
        validity: ArtifactOwner,
        boundary: &ArtifactBoundary,
        catalog: &mut ArtifactCatalog,
        base: Option<&PackageArtifact>,
    ) -> artifact::Result<PackageArtifact> {
        self.complete_prefix()
            .ok_or_else(|| Error("scope contains unchecked declarations".into()))?;
        State {
            resolution: &self.resolution,
            workspace: &self.workspace,
            steps: self.steps,
            pending: self.pending,
            completed: &self.completed,
        }
        .encode(
            validity,
            owner,
            true,
            boundary,
            catalog,
            ArtifactForm::SourceScope(base),
        )
    }

    #[cfg(test)]
    fn export_artifact(
        &self,
        owner: ArtifactOwner,
        boundary: &ArtifactBoundary,
        catalog: &mut ArtifactCatalog,
    ) -> artifact::Result<PackageArtifact> {
        self.export_verified_unit(owner, owner, true, boundary, catalog, MAX_PACKAGE_BYTES)
    }

    #[cfg(test)]
    fn export_resume(
        &self,
        owner: ArtifactOwner,
        boundary: &ArtifactBoundary,
        catalog: &mut ArtifactCatalog,
    ) -> artifact::Result<PackageArtifact> {
        if !self.pending {
            return Err(Error("resume export requires a pending package".into()));
        }
        self.export_package_state(owner, owner, true, boundary, catalog, MAX_PACKAGE_BYTES)
    }

    fn export_package_state(
        &self,
        owner: ArtifactOwner,
        input: ArtifactOwner,
        retain_catalog: bool,
        boundary: &ArtifactBoundary,
        catalog: &mut ArtifactCatalog,
        object_limit: usize,
    ) -> artifact::Result<PackageArtifact> {
        State {
            resolution: &self.resolution,
            workspace: &self.workspace,
            steps: self.steps,
            pending: self.pending,
            completed: &self.completed,
        }
        .encode(
            owner,
            input,
            retain_catalog,
            boundary,
            catalog,
            ArtifactForm::Package(object_limit),
        )
    }

    pub fn import_verified_unit(
        self,
        package: &PackageArtifact,
        catalog: ArtifactCatalog,
        retain_catalog: bool,
        sources: impl Fn(&SourceId) -> Option<Arc<SourceFile>>,
        modules: impl Fn(&[String]) -> Option<(Module, Arc<syntax::opening::Opening>)>,
    ) -> artifact::Result<(Self, ArtifactCatalog)> {
        let (mut checker, catalog) =
            self.import_package_state_owned(package, catalog, sources, false, retain_catalog)?;
        checker
            .resolution
            .attach_deferred(modules)
            .ok_or_else(|| Error("missing deferred source".into()))?;
        Ok((checker, catalog))
    }

    pub fn join_verified_unit(
        self,
        package: &PackageArtifact,
        catalog: ArtifactCatalog,
        sources: impl Fn(&SourceId) -> Option<Arc<SourceFile>>,
    ) -> artifact::Result<(Self, ArtifactCatalog)> {
        self.import_state(package, catalog, sources, false, true, true)
    }

    #[cfg(test)]
    fn import_artifact(
        &mut self,
        package: &PackageArtifact,
        catalog: &mut ArtifactCatalog,
        sources: impl Fn(&SourceId) -> Option<Arc<SourceFile>>,
    ) -> artifact::Result<()> {
        self.import_package_state(package, catalog, sources, false)
    }

    #[cfg(test)]
    fn import_resume(
        &mut self,
        package: &PackageArtifact,
        catalog: &mut ArtifactCatalog,
        sources: impl Fn(&SourceId) -> Option<Arc<SourceFile>>,
    ) -> artifact::Result<()> {
        self.import_package_state(package, catalog, sources, true)
    }

    /// Import into a disposable checker without copying its dependency closure.
    /// Failure consumes both values; success returns their updated state.
    #[cfg(test)]
    fn import_artifact_owned(
        self,
        package: &PackageArtifact,
        catalog: ArtifactCatalog,
        sources: impl Fn(&SourceId) -> Option<Arc<SourceFile>>,
    ) -> artifact::Result<(Self, ArtifactCatalog)> {
        self.import_package_state_owned(package, catalog, sources, false, true)
    }

    /// Resume in a disposable checker, preserving the dependency-only catalog.
    #[cfg(test)]
    fn import_resume_owned(
        self,
        package: &PackageArtifact,
        catalog: ArtifactCatalog,
        sources: impl Fn(&SourceId) -> Option<Arc<SourceFile>>,
    ) -> artifact::Result<(Self, ArtifactCatalog)> {
        self.import_package_state_owned(package, catalog, sources, true, true)
    }

    #[cfg(test)]
    fn import_package_state(
        &mut self,
        package: &PackageArtifact,
        catalog: &mut ArtifactCatalog,
        sources: impl Fn(&SourceId) -> Option<Arc<SourceFile>>,
        resume: bool,
    ) -> artifact::Result<()> {
        // Keep the borrowed API transactional for callers retaining this checker.
        // Dependency loading uses the consuming API and avoids this copy.
        let bytes = self.checkpoint().map_err(error)?;
        let staged = Self::restore(&bytes, &sources)
            .ok_or_else(|| Error("cannot stage package import".into()))?;
        drop(bytes);
        let (staged, updated) =
            staged.import_package_state_owned(package, catalog.clone(), sources, resume, true)?;
        *self = staged;
        *catalog = updated;
        Ok(())
    }

    fn import_package_state_owned(
        self,
        package: &PackageArtifact,
        catalog: ArtifactCatalog,
        sources: impl Fn(&SourceId) -> Option<Arc<SourceFile>>,
        resume: bool,
        retain_catalog: bool,
    ) -> artifact::Result<(Self, ArtifactCatalog)> {
        self.import_state(package, catalog, sources, resume, retain_catalog, false)
    }

    fn import_state(
        mut self,
        package: &PackageArtifact,
        mut catalog: ArtifactCatalog,
        sources: impl Fn(&SourceId) -> Option<Arc<SourceFile>>,
        resume: bool,
        retain_catalog: bool,
        resolved: bool,
    ) -> artifact::Result<(Self, ArtifactCatalog)> {
        let _phase = crate::profiling::Phase::start("artifact.import");
        if self.pending {
            return Err(Error("cannot import into an unfinished package".into()));
        }
        if package.resolver.len() > MAX_PACKAGE_BYTES
            || package.environment.len() > MAX_PACKAGE_BYTES
        {
            return Err(Error("package object size limit exceeded".into()));
        }
        let decoding = crate::profiling::Phase::start("artifact.decode");
        let mut resolver: ResolverObject =
            postcard::from_bytes(&package.resolver).map_err(error)?;
        if resolver.version != ARTIFACT_VERSION {
            return Err(Error("unsupported resolver artifact version".into()));
        }
        if Sha256::digest(&package.environment)[..] != resolver.environment_digest {
            return Err(Error("typed environment digest mismatch".into()));
        }
        if resolver.join_only && !resolved {
            return Err(Error("source scope requires fresh resolution".into()));
        }
        if retain_catalog && !resolver.supplies_catalog {
            return Err(Error(
                "editing projection cannot supply a package catalog".into(),
            ));
        }
        if resolver.pending != resume {
            return Err(Error("package artifact/checkpoint kind mismatch".into()));
        }
        if !resolver
            .dependencies
            .iter()
            .all(|dependency| catalog.contains(dependency))
        {
            return Err(Error("verified dependency version missing".into()));
        }
        if catalog.contains(&resolver.owner) {
            return Ok((self, catalog));
        }
        let mut workspace: crate::elaborator::exports::Export =
            postcard::from_bytes(&package.environment).map_err(error)?;
        drop(decoding);
        // Owned expression labels are a pure function of the topological graph
        // and its external references. Reconstruct them instead of persisting a
        // random 32-byte digest alongside every already stored expression node.
        if retain_catalog {
            identity::restore_expression_references(
                &workspace.graph,
                resolver.input,
                &mut resolver.references,
            )?;
        }
        let mut relocation = Relocation::default();
        for (space, value) in [
            ("resolve.module", 0),
            ("raw.module", 0),
            ("raw.remapping", 0),
            ("raw.remapping.snapshot", 0),
            ("symbol", 0),
            ("symbol", 1),
        ] {
            relocation.insert(space, value, value)?;
        }
        resolver.resolver.validate_sites()?;
        let mut seen = BTreeSet::new();
        for (identity, reference) in &resolver.references {
            if !seen.insert(identity) {
                return Err(Error("duplicate portable identity".into()));
            }
            if let Some(runtime) = catalog.lookup(reference) {
                relocation.insert_identity(identity.clone(), runtime)?;
            } else if reference.owner != resolver.input {
                return Err(Error(format!(
                    "missing dependency artifact identity: {identity:?}, {reference:?}"
                )));
            }
        }
        for (identity, reference) in resolver.site_references() {
            if seen.contains(&identity) {
                return Err(Error("duplicate portable identity".into()));
            }
            if let Some(runtime) = catalog.lookup(&reference) {
                relocation.insert_identity(identity, runtime)?;
            }
        }
        drop(seen);
        let mut own_order = resolver.resolver.order().to_vec();
        if resolved {
            self.resolution
                .match_resolved(&resolver.resolver, &mut relocation)?;
        } else {
            self.resolution
                .reserve_import(&resolver.resolver, &mut relocation)?;
        }
        own_order.relocate(&mut relocation)?;
        self.workspace
            .reserve_artifact(&mut workspace, &mut relocation)
            .map_err(|e| Error(format!("reserve environment: {e}")))?;
        self.workspace
            .import_artifact(workspace, &mut relocation)
            .map_err(|e| Error(format!("import environment: {e}")))?;
        if retain_catalog {
            for (identity, reference) in resolver.site_references() {
                let runtime = relocation
                    .lookup(&identity)
                    .ok_or_else(|| Error(format!("unreserved exported identity {identity:?}")))?;
                if !resume {
                    catalog.register(reference, runtime, Some(resolver.owner))?;
                }
            }
        }
        if !resolved {
            self.resolution
                .import_package(resolver.resolver, &mut relocation)?;
        }
        self.resolution
            .restore_sources(&sources)
            .ok_or_else(|| Error("artifact source missing from snapshot".into()))?;
        self.workspace
            .restore_artifact_analysis(&self.resolution.references());
        let order = self.resolution.order();
        let end = order.len();
        let start = own_order
            .first()
            .and_then(|first| order.iter().position(|step| step == first))
            .unwrap_or(end);
        if !resolved && order.get(start..start + own_order.len()) != Some(own_order.as_slice()) {
            return Err(Error(
                "package checking order does not match imported resolver".into(),
            ));
        }
        if !resume
            && resolver
                .checked_steps
                .iter()
                .copied()
                .ne(0..own_order.len())
        {
            return Err(Error("unit contains unchecked steps".into()));
        }
        let positions: std::collections::HashMap<_, _> = if resolved {
            order
                .iter()
                .copied()
                .enumerate()
                .map(|(i, step)| (step, i))
                .collect()
        } else {
            Default::default()
        };
        for position in resolver.checked_steps {
            if position >= own_order.len() {
                return Err(Error("checked step outside package coverage".into()));
            }
            let target = if resolved {
                *positions.get(&own_order[position]).ok_or_else(|| {
                    Error("verified source step absent from resolved program".into())
                })?
            } else {
                start + position
            };
            self.completed.insert(target);
        }
        if resolver.completed_steps > own_order.len()
            || (!resume && resolver.completed_steps != own_order.len())
        {
            return Err(Error("invalid completed checkpoint step count".into()));
        }
        self.steps = if resume {
            start + resolver.completed_steps
        } else {
            end
        };
        self.pending = resume;
        // Overlapping partial artifacts share one resolver. Its retained bodies
        // must follow the union of verified coverage, regardless of import order.
        self.resolution.retire_checked_bodies(&self.completed);
        if !retain_catalog {
            return Ok((self, catalog));
        }
        let dependencies = resolver
            .references
            .iter()
            .map(|(_, reference)| reference.owner)
            .filter(|owner| *owner != resolver.input)
            .collect();
        for (identity, reference) in resolver.references {
            let runtime = relocation
                .lookup(&identity)
                .ok_or_else(|| Error(format!("unreserved exported identity {identity:?}")))?;
            if !resume {
                let source = (reference.owner == resolver.input).then_some(resolver.owner);
                catalog.register(reference, runtime, source)?;
            }
        }
        if !resume {
            catalog.packages.insert(resolver.owner);
            catalog.dependencies.insert(resolver.input, dependencies);
        }
        Ok((self, catalog))
    }
}

/// Borrow the live checkpoint boundary without serializing its dependencies.
pub(super) struct State<'a> {
    pub(super) resolution: &'a resolve::Session,
    pub(super) workspace: &'a GlobalEnvironment,
    pub(super) steps: usize,
    pub(super) pending: bool,
    pub(super) completed: &'a BTreeSet<usize>,
}

enum ArtifactForm<'a> {
    Package(usize),
    SourceScope(Option<&'a PackageArtifact>),
}

impl State<'_> {
    pub(super) fn export_package_state(
        &self,
        owner: ArtifactOwner,
        input: ArtifactOwner,
        boundary: &ArtifactBoundary,
        catalog: &mut ArtifactCatalog,
    ) -> artifact::Result<PackageArtifact> {
        self.encode(
            owner,
            input,
            true,
            boundary,
            catalog,
            ArtifactForm::Package(MAX_PACKAGE_BYTES),
        )
    }

    fn encode(
        &self,
        owner: ArtifactOwner,
        input: ArtifactOwner,
        retain_catalog: bool,
        boundary: &ArtifactBoundary,
        catalog: &mut ArtifactCatalog,
        form: ArtifactForm<'_>,
    ) -> artifact::Result<PackageArtifact> {
        let join_only = matches!(form, ArtifactForm::SourceScope(_));
        if catalog.contains(&owner) {
            return Err(Error("package already exported".into()));
        }
        let _export_phase = crate::profiling::Phase::start("artifact.export");
        let snapshots = self.workspace.crate_env.snapshot_transaction();
        let mut resolver = self.resolution.export_package(&boundary.resolution)?;
        if !self.pending && self.completed.len() == self.resolution.order().len() {
            resolver.omit_deferred_bodies();
        }
        let mut resolver_inventory = Relocation::collecting();
        resolver.relocate(&mut resolver_inventory)?;
        let mut dependencies: BTreeSet<_> = resolver_inventory
            .into_identities()
            .into_iter()
            .flat_map(|identity| {
                catalog
                    .references(&identity)
                    .map(|reference| reference.owner)
            })
            .collect();
        dependencies.remove(&input);
        let mut pending: Vec<_> = dependencies.iter().copied().collect();
        while let Some(owner) = pending.pop() {
            for dependency in catalog.dependencies.get(&owner).into_iter().flatten() {
                if dependencies.insert(*dependency) {
                    pending.push(*dependency);
                }
            }
        }
        let workspace_phase = crate::profiling::Phase::start("artifact.export-workspace");
        let source_modules = resolver.owned_modules().collect();
        let mut workspace = self.workspace.export_artifact(
            &boundary.workspace,
            &source_modules,
            |binding| resolver.owns_binding(binding),
            |expression| {
                catalog
                    .reference(&identity_of_expression(expression), &dependencies)
                    .is_some()
            },
            self.pending,
            |snapshot| {
                catalog
                    .reference(&identity::identity(&snapshot), &dependencies)
                    .is_some()
            },
        )?;
        drop(workspace_phase);
        if join_only {
            resolver.retain_join_sites();
        }
        let mut inventory = Relocation::collecting();
        resolver.relocate(&mut inventory)?;
        workspace.relocate(&mut inventory)?;
        let mut identities = inventory.into_identities();
        // Kernel nominal numbers encode the owning raw module and declaration
        // index. Include the module reference even when only a type is reachable.
        let nominal_modules: Vec<_> = identities
            .iter()
            .filter_map(|identity| match identity {
                Identity::Scalar { space, value }
                    if matches!(space.as_str(), "inductive" | "datatype" | "parameter") =>
                {
                    Some(Identity::scalar("raw.module", value >> 32))
                }
                _ => None,
            })
            .collect();
        identities.extend(nominal_modules);
        let labels_phase = crate::profiling::Phase::start("artifact.identity-labels");
        let semantic = identity::labels(
            &mut workspace,
            self.workspace,
            &resolver,
            &identities,
            catalog,
            &dependencies,
            input,
        )?;
        drop(labels_phase);
        let mut depths = rustc_hash::FxHashMap::default();
        for (expression, node) in &workspace.graph.nodes {
            let mut depth = 0usize;
            node.try_for_each_child::<Error>(|child, _| {
                depth = depth.max(depths.get(&child).copied().unwrap_or(0));
                Ok(())
            })?;
            depths.insert(*expression, depth + 1);
        }
        workspace.graph.nodes.sort_by_cached_key(|(expression, _)| {
            (
                depths[expression],
                semantic[&identity_of_expression(*expression)],
            )
        });
        workspace.raw.symbols.sort_by_cached_key(|(symbol, _, _)| {
            semantic
                .get(&Identity::scalar("symbol", symbol.0 as u64))
                .copied()
        });
        drop(depths);
        let mut references: Vec<_> = semantic.into_iter().collect();
        let exact_dependencies: Vec<_> = references
            .iter()
            .filter(|(_, reference)| reference.owner != input)
            .filter_map(|(_, reference)| catalog.source(reference))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        // Canonical IDs depend only on portable references, never previous
        // runtime allocations or a consuming package's location.
        references.sort_by(|(a, ar), (b, br)| a.space().cmp(b.space()).then_with(|| ar.cmp(br)));
        let mut relocation = Relocation::default();
        for identity in identities.iter().filter(|identity| builtin(identity)) {
            relocation.insert_identity(identity.clone(), identity.clone())?;
        }
        drop(identities);
        let mut next: BTreeMap<String, u64> = BTreeMap::new();
        let (base, object_limit) = match form {
            ArtifactForm::Package(limit) => (None, limit.min(MAX_PACKAGE_BYTES)),
            ArtifactForm::SourceScope(base) => (base, MAX_PACKAGE_BYTES),
        };
        let layout = base
            .filter(|a| a.resolver.len() + a.environment.len() >= 16 * 1024)
            .map(PackageArtifact::wire_layout)
            .transpose()?
            .unwrap_or_default();
        for id in layout.values() {
            let ordinal = match id {
                Identity::Scalar { value, .. } => *value,
                Identity::Pair { index, .. } => u64::from(*index),
            };
            let entry = next.entry(id.space().into()).or_insert(2);
            *entry = (*entry).max(ordinal.saturating_add(1));
        }
        for (identity, reference) in &references {
            if matches!(identity, Identity::Scalar{space,..} if matches!(space.as_str(), "inductive"|"datatype"|"parameter"))
            {
                continue;
            }
            if let Some(inherited) = layout.get(&(identity.space().into(), *reference)) {
                relocation.insert_identity(identity.clone(), inherited.clone())?;
                continue;
            }
            let index = next.entry(identity.space().into()).or_insert(2);
            let normalized = match identity {
                Identity::Scalar { space, .. } => Identity::scalar(space, *index),
                Identity::Pair { space, .. } => {
                    Identity::pair(space, (1, u32::try_from(*index).map_err(error)?))
                }
            };
            *index += 1;
            relocation.insert_identity(identity.clone(), normalized)?;
        }
        for (identity, _) in &references {
            if let Identity::Scalar { space, value } = identity
                && matches!(space.as_str(), "inductive" | "datatype" | "parameter")
            {
                let module = relocation.id("raw.module", value >> 32)?;
                relocation.insert(space, *value, (module << 32) | (value & 0xffff_ffff))?;
            }
        }
        resolver.relocate(&mut relocation)?;
        workspace.relocate(&mut relocation)?;
        let source_modules: Vec<_> = resolver
            .owned_modules()
            .filter_map(|module| workspace.modules.get(&module).copied())
            .collect();
        workspace.canonicalize(&source_modules)?;
        let mut header: Vec<_> = references
            .iter()
            .filter(|(identity, reference)| {
                reference.owner != input
                    || (retain_catalog
                        && identity.space() != "expression"
                        && !resolve::PackageExport::is_site_space(identity.space()))
            })
            .map(|(identity, reference)| {
                (
                    relocation
                        .lookup(identity)
                        .expect("all exported IDs normalized"),
                    *reference,
                )
            })
            .collect();
        drop(relocation);
        header.sort_by(|(a, _), (b, _)| a.cmp(b));
        let serialization_phase = crate::profiling::Phase::start("artifact.serialize");
        let environment = artifact::canonical::to_vec_detailed(&workspace, object_limit)
            .map_err(|error| Error(format!("workspace artifact serialization: {error}")))?;
        drop(workspace);
        let resolver_bytes = artifact::canonical::to_vec_detailed(
            &ResolverObject {
                version: ARTIFACT_VERSION,
                join_only,
                environment_digest: Sha256::digest(&environment).into(),
                supplies_catalog: retain_catalog,
                owner,
                input,
                dependencies: exact_dependencies,
                pending: self.pending,
                completed_steps: self
                    .steps
                    .checked_sub(boundary.steps)
                    .ok_or_else(|| Error("invalid checkpoint step boundary".into()))?,
                checked_steps: self
                    .completed
                    .range(boundary.steps..)
                    .map(|step| step - boundary.steps)
                    .collect(),
                references: header,
                resolver,
            },
            object_limit,
        )
        .map_err(|error| Error(format!("resolver artifact serialization: {error}")))?;
        drop(serialization_phase);
        if !self.pending && retain_catalog {
            // Validate the delta before publication. Cloning the catalog copies
            // the identities of every dependency at each package boundary.
            let mut additions = rustc_hash::FxHashMap::default();
            for (runtime, reference) in &references {
                let previous = additions.insert(*reference, runtime);
                if catalog.agrees(reference, runtime) == Some(false)
                    || previous.is_some_and(|old| old != runtime)
                {
                    return Err(Error(format!(
                        "package identity registered with conflicting runtime ID: {reference:?}, {runtime:?}, previous={previous:?}, stored={:?}",
                        catalog.lookup(reference)
                    )));
                }
            }
            drop(additions);
            for (runtime, reference) in references {
                let source = (reference.owner == input).then_some(owner);
                catalog.register(reference, runtime, source)?;
            }
            catalog.packages.insert(owner);
            catalog.dependencies.insert(input, dependencies);
            snapshots.commit();
        }
        Ok(PackageArtifact {
            resolver: resolver_bytes,
            environment,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_references_reconstruct_the_complete_identity_catalog() {
        let mut checker = PackageChecker::default();
        let mut catalog = ArtifactCatalog::default();
        let artifact = export(&mut checker, &mut catalog, A, 1);
        let resolver: ResolverObject = postcard::from_bytes(&artifact.resolver).unwrap();
        let workspace: crate::elaborator::exports::Export =
            postcard::from_bytes(&artifact.environment).unwrap();
        assert!(!workspace.graph.nodes.is_empty());
        assert!(
            resolver
                .references
                .iter()
                .all(|(id, _)| id.space() != "expression")
        );
        assert!(
            resolver
                .references
                .iter()
                .all(|(id, _)| !resolve::PackageExport::is_site_space(id.space()))
        );
        let mut references = resolver.references.clone();
        identity::restore_expression_references(&workspace.graph, resolver.input, &mut references)
            .unwrap();
        assert_eq!(
            references
                .iter()
                .map(|(_, reference)| *reference)
                .chain(resolver.site_references().map(|(_, reference)| reference))
                .collect::<BTreeSet<_>>(),
            catalog
                .entries
                .iter()
                .map(|entry| catalog.wire_reference(entry.reference))
                .collect(),
        );
        // A duplicate graph entry must not silently change the catalog.
        let mut graph = workspace.graph;
        graph.nodes.push(graph.nodes[0].clone());
        let mut header = references
            .into_iter()
            .filter(|(id, _)| id.space() != "expression")
            .collect();
        assert!(
            identity::restore_expression_references(&graph, resolver.input, &mut header).is_err()
        );
    }

    const A: &str = r"\module A {
        \inductive Nat: \Set := | zero: Nat | succ: Nat -> Nat;
        \definition identity[x: Nat]: Nat := x;
        \macro identity($x) := $x;
        \module Box(T: \Set) { \definition apply[x: T]: T := x; }
    }";
    const NOISE: &str = r"\module Noise {
        \definition proof[P: \Prop][p: P]: P := p;
    }";
    const B: &str = r"\module B {
        \import { @A[] \as A, @A.Box[T := @A.Nat] \as Box };
        \definition b: @A.Nat := @A.identity @A.Nat::zero;
        \definition boxed: @A.Nat := @Box.apply b;
    }";
    const C: &str = r"\module C {
        \import { @A[] \as A, @A.Box[T := @A.Nat] \as Box };
        \use { @A.identity \as identity };
        \definition c: @A.Nat := identity!{@A.Nat::zero};
        \definition boxed: @A.Nat := @Box.apply c;
    }";
    fn append(checker: &mut PackageChecker, source: &str) {
        let module = syntax::parse::str_parse_modules(source).unwrap().remove(0);
        checker.append(&module, |_| {}).unwrap();
    }
    fn export(
        checker: &mut PackageChecker,
        catalog: &mut ArtifactCatalog,
        source: &str,
        key: u8,
    ) -> PackageArtifact {
        let boundary = checker.artifact_boundary();
        append(checker, source);
        checker
            .export_artifact([key; 32], &boundary, catalog)
            .unwrap()
    }
    #[test]
    fn query_output_order_survives_import_and_resume_across_varint_boundaries() {
        let mut text = r"\module Queries { \inductive Unit: \Set := | unit: Unit;".to_string();
        text.extend(std::iter::repeat_n(' ', 250 - text.len()));
        text.push_str(r"\infer Unit;");
        text.extend(std::iter::repeat_n(' ', 270 - text.len()));
        text.push_str(r"\infer Unit::unit; \module Later { \infer Unit; } }");
        let source = Arc::new(SourceFile {
            id: SourceId("/artifact-query-order.ref".into()),
            text,
        });
        let mut module = syntax::parse::str_parse_modules(&source.text)
            .unwrap()
            .remove(0);
        fn attach(module: &mut syntax::syntax::Module, source: &Arc<SourceFile>) {
            module.source = Some(source.clone());
            module.header_source = Some(source.clone());
            if let syntax::syntax::ModuleBody::Inline(items) = &mut module.body {
                for item in std::sync::Arc::make_mut(items) {
                    if let syntax::syntax::ModuleItem::ChildModule { module } = item {
                        attach(module, source);
                    }
                }
            }
        }
        attach(&mut module, &source);
        let observations = |checker: &PackageChecker| {
            checker
                .analysis()
                .outputs
                .iter()
                .map(|output| {
                    (
                        output.module.clone(),
                        output.location.span.start,
                        output.text.clone(),
                    )
                })
                .collect::<Vec<_>>()
        };
        let mut cold = PackageChecker::default();
        let boundary = cold.artifact_boundary();
        let mut checkpoints = Vec::new();
        cold.append_with_checkpoints(&module, Some(Duration::ZERO), |event| {
            if let PackageProgress::Checkpoint { bytes, .. } = event {
                checkpoints.push(bytes.unwrap());
            }
        })
        .unwrap();
        let analysis = |checker: &PackageChecker| {
            let value = checker.analysis();
            let declarations = value
                .declarations
                .iter()
                .map(|d| {
                    (
                        d.module.clone(),
                        d.name.clone(),
                        d.location.span.start,
                        d.ty.clone(),
                    )
                })
                .collect::<Vec<_>>();
            let references = value
                .references
                .iter()
                .map(|r| {
                    (
                        r.module.clone(),
                        r.location.span.start,
                        r.target_module.clone(),
                        r.target_name.clone(),
                    )
                })
                .collect::<Vec<_>>();
            (declarations, references)
        };
        let expected_analysis = analysis(&cold);
        assert!(!expected_analysis.0.is_empty());
        assert!(!expected_analysis.1.is_empty());
        let expected = observations(&cold);
        assert_eq!(expected.len(), 3);
        assert_eq!(expected[0].1, 250);
        assert_eq!(expected[1].1, 270);
        let artifact = cold
            .export_artifact([83; 32], &boundary, &mut ArtifactCatalog::default())
            .unwrap();
        let (imported, _) = PackageChecker::default()
            .import_artifact_owned(&artifact, ArtifactCatalog::default(), |_| {
                Some(source.clone())
            })
            .unwrap();
        assert_eq!(observations(&imported), expected);
        assert_eq!(analysis(&imported), expected_analysis);
        assert!(!checkpoints.is_empty());
        for checkpoint in checkpoints {
            let pending = PackageChecker::restore(&checkpoint, |_| Some(source.clone())).unwrap();
            let artifact = pending
                .export_resume([83; 32], &boundary, &mut ArtifactCatalog::default())
                .unwrap();
            let (mut resumed, _) = PackageChecker::default()
                .import_resume_owned(&artifact, ArtifactCatalog::default(), |_| {
                    Some(source.clone())
                })
                .unwrap();
            resumed.append(&module, |_| {}).unwrap();
            assert_eq!(observations(&resumed), expected);
            assert_eq!(analysis(&resumed), expected_analysis);
        }
    }

    #[test]
    fn temporary_checkpoints_release_snapshots_and_failed_exports_roll_back() {
        let mut checker = PackageChecker::default();
        let mut catalog = ArtifactCatalog::default();
        export(&mut checker, &mut catalog, A, 1);
        let boundary = checker.artifact_boundary();
        append(&mut checker, B);
        let baseline = checker.workspace.crate_env.snapshot_count();
        let pending = State {
            resolution: &checker.resolution,
            workspace: &checker.workspace,
            steps: checker.steps,
            pending: true,
            completed: &checker.completed,
        };
        let mut first: Option<PackageArtifact> = None;
        for _ in 0..32 {
            let artifact = pending
                .export_package_state([2; 32], [2; 32], &boundary, &mut catalog)
                .unwrap();
            assert_eq!(checker.workspace.crate_env.snapshot_count(), baseline);
            assert!(!catalog.contains(&[2; 32]));
            if let Some(previous) = &first {
                assert!(previous.environment == artifact.environment);
            } else {
                first = Some(artifact);
            }
        }
        let invalid = State {
            steps: 0,
            pending: false,
            ..pending
        };
        assert!(
            invalid
                .export_package_state([2; 32], [2; 32], &boundary, &mut catalog)
                .is_err()
        );
        assert_eq!(checker.workspace.crate_env.snapshot_count(), baseline);
        checker
            .export_artifact([2; 32], &boundary, &mut catalog)
            .unwrap();
        assert!(catalog.contains(&[2; 32]));
        assert!(checker.workspace.crate_env.snapshot_count() > baseline);
    }

    #[test]
    fn portable_package_objects_join_independent_diamond_branches() {
        let mut origin = PackageChecker::default();
        let mut catalog = ArtifactCatalog::default();
        let a = export(&mut origin, &mut catalog, A, 1);
        let b = export(&mut origin, &mut catalog, B, 2);
        let mut alternate = PackageChecker::default();
        let mut alternate_catalog = ArtifactCatalog::default();
        export(&mut alternate, &mut alternate_catalog, NOISE, 4);
        alternate
            .import_artifact(&a, &mut alternate_catalog, |_| None)
            .unwrap();
        let c = export(&mut alternate, &mut alternate_catalog, C, 3);
        let mut target = PackageChecker::default();
        let mut target_catalog = ArtifactCatalog::default();
        for artifact in [&a, &c, &b] {
            (target, target_catalog) = target
                .import_artifact_owned(artifact, target_catalog, |_| None)
                .unwrap();
        }
        append(
            &mut target,
            r"\module D {
            \import { @A[] \as A, @B[] \as B, @C[] \as C };
            \definition left: @A.Nat := @B.b;
            \definition right: @A.Nat := @C.c;
        }",
        );
        assert_eq!(target.resolution.project().modules.len(), 4);
    }

    #[test]
    fn package_roundtrip_keeps_specialized_lexical_scopes_distinct() {
        let provider = r"\module Provider {
            \inductive Bit: \Set := | zero: Bit | one: Bit;
            \module Fixed(value: Bit) {
                \definition selected: Bit := value;
                \module Nested {
                    \definition result: Bit := selected;
                }
            }
        }";
        let dependent = r"\module Choices {
            \import {
                @Provider[] \as Provider,
                @Provider.Fixed[value := @Provider.Bit::zero] \as Zero,
                @Provider.Fixed[value := @Provider.Bit::one] \as One,
            };
            \module Left {
                \import { @Zero.Nested[] \as Choice };
                \definition result: @Provider.Bit := @Choice.result;
            }
            \module Right {
                \import { @One.Nested[] \as Choice };
                \definition result: @Provider.Bit := @Choice.result;
            }
        }";
        let checks = r"\module Consumer {
            \import {
                @Provider[] \as Provider,
                @Choices[] \as Choices,
                @Choices.Left[] \as Left,
                @Choices.Right[] \as Right,
            };
            \definition left: @Left.result = @Provider.Bit::zero := \refl(@Provider.Bit::zero);
            \definition right: @Right.result = @Provider.Bit::one := \refl(@Provider.Bit::one);
        }";
        let mut origin = PackageChecker::default();
        let mut origin_catalog = ArtifactCatalog::default();
        let provider = export(&mut origin, &mut origin_catalog, provider, 1);
        let dependent = export(&mut origin, &mut origin_catalog, dependent, 2);
        append(&mut origin, checks);

        let mut restored = PackageChecker::default();
        let mut catalog = ArtifactCatalog::default();
        for artifact in [&provider, &dependent] {
            (restored, catalog) = restored
                .import_artifact_owned(artifact, catalog, |_| None)
                .unwrap();
        }
        append(&mut restored, checks);
        assert_eq!(restored.complete_prefix(), origin.complete_prefix());
    }

    #[test]
    fn package_roundtrip_preserves_preexisting_frontend_atoms() {
        let mut origin = PackageChecker::default();
        let mut catalog = ArtifactCatalog::default();
        let a = export(
            &mut origin,
            &mut catalog,
            r"\module A { \definition Alias[T: \Set]: \Set := T; }",
            1,
        );
        let env = &origin.workspace.crate_env;
        let alias = env.definition_ids().into_iter().next().unwrap();
        // A source view can be interned by diagnostics or namespace lookup
        // before the next package starts, without being part of A's export.
        env.arena()
            .alloc(crate::raw::exp::ExpNode::DefinitionInstance {
                definition: alias,
                arguments: vec![],
            });
        let b = export(
            &mut origin,
            &mut catalog,
            r"\module B {
                \import { @A[] \as A };
                \module With(T: \Set, x: @A.Alias[T]) {}
            }",
            2,
        );
        let mut target = PackageChecker::default();
        let mut target_catalog = ArtifactCatalog::default();
        target
            .import_artifact(&a, &mut target_catalog, |_| None)
            .unwrap();
        let mut damaged = b.clone();
        let mut workspace: crate::elaborator::exports::Export =
            postcard::from_bytes(&damaged.environment).unwrap();
        workspace.raw.arena.atoms.clear();
        damaged.environment = postcard::to_allocvec(&workspace).unwrap();
        assert!(
            target
                .import_artifact(&damaged, &mut target_catalog, |_| None)
                .is_err()
        );
        let (mut target, _) = target
            .import_artifact_owned(&b, target_catalog, |_| None)
            .unwrap();
        append(
            &mut target,
            r"\module C {
                \module Types { \inductive Nat: \Set := | zero: Nat; }
                \module Consumer {
                    \import { @Types[] \as T, @B[].With[T := @T.Nat, x := @T.Nat::zero] \as Value };
                }
            }",
        );
    }

    #[test]
    fn exports_are_identical_after_unrelated_package_allocations() {
        let mut direct = PackageChecker::default();
        let mut direct_catalog = ArtifactCatalog::default();
        let a = export(&mut direct, &mut direct_catalog, A, 1);
        let mut shifted = PackageChecker::default();
        let mut catalog = ArtifactCatalog::default();
        export(&mut shifted, &mut catalog, NOISE, 4);
        let shifted_a = export(&mut shifted, &mut catalog, A, 1);
        assert!(
            a.resolver == shifted_a.resolver,
            "resolver objects differ after unrelated allocations"
        );
        assert!(
            a.environment == shifted_a.environment,
            "environment objects differ after unrelated allocations"
        );
        let c = export(&mut direct, &mut direct_catalog, C, 3);
        let shifted_c = export(&mut shifted, &mut catalog, C, 3);
        assert!(
            c.resolver == shifted_c.resolver,
            "dependency references must be independent of unrelated interned nodes"
        );
        assert!(
            c.environment == shifted_c.environment,
            "shared primitive ownership must be chosen from actual dependencies"
        );
    }
    #[test]
    fn package_checkpoint_resumes_after_dependency_relocation() {
        let source = r"\module Pending {
            \module First { \import { @A[] \as A }; \definition x: @A.Nat := @A.Nat::zero; }
            \module Second { \import { @A[] \as A }; \definition y: @A.Nat := @A.Nat::zero; }
        }";
        let module = syntax::parse::str_parse_modules(source).unwrap().remove(0);
        let mut original = PackageChecker::default();
        let mut catalog = ArtifactCatalog::default();
        let a = export(&mut original, &mut catalog, A, 1);
        let boundary = original.artifact_boundary();
        let mut checkpoints = Vec::new();
        original
            .append_with_checkpoints(&module, Some(Duration::ZERO), |event| {
                if let PackageProgress::Checkpoint {
                    bytes: Ok(bytes), ..
                } = event
                {
                    checkpoints.push(bytes);
                }
            })
            .unwrap();
        assert!(!checkpoints.is_empty());
        let mut legacy = Vec::new();
        for checkpoint in checkpoints {
            let pending = PackageChecker::restore(&checkpoint, |_| None).unwrap();
            let artifact = pending
                .export_resume([9; 32], &boundary, &mut catalog.clone())
                .unwrap();
            legacy.push(artifact);
        }
        let (mut direct, mut direct_catalog) = PackageChecker::default()
            .import_artifact_owned(&a, ArtifactCatalog::default(), |_| None)
            .unwrap();
        let direct_boundary = direct.artifact_boundary();
        let mut checkpoints = Vec::new();
        direct
            .append_selected_with_artifact_checkpoints(
                &module,
                &BTreeSet::from([
                    vec!["Pending".into(), "First".into()],
                    vec!["Pending".into(), "Second".into()],
                ]),
                Some(Duration::ZERO),
                [9; 32],
                [9; 32],
                &direct_boundary,
                &mut direct_catalog,
                |event| {
                    if let PackageProgress::ArtifactCheckpoint { artifact, .. } = event {
                        checkpoints.push(artifact.unwrap());
                    }
                },
            )
            .unwrap();
        assert_eq!(legacy.len(), checkpoints.len());
        for (expected, artifact) in legacy.iter().zip(&checkpoints) {
            assert!(
                expected.resolver == artifact.resolver,
                "borrowed checkpoint resolver differs"
            );
            assert!(
                expected.environment == artifact.environment,
                "borrowed checkpoint environment differs"
            );
        }
        for artifact in checkpoints {
            let mut target = PackageChecker::default();
            let mut target_catalog = ArtifactCatalog::default();
            export(&mut target, &mut target_catalog, NOISE, 4);
            target
                .import_artifact(&a, &mut target_catalog, |_| None)
                .unwrap();
            let target_boundary = target.artifact_boundary();
            target
                .import_resume(&artifact, &mut target_catalog, |_| None)
                .unwrap();
            assert!(target.is_pending());
            target.append(&module, |_| {}).unwrap();
            assert!(!target.is_pending());
            target
                .export_artifact([9; 32], &target_boundary, &mut target_catalog)
                .unwrap();
        }
    }

    #[test]
    fn reject_old_headers_and_explicit_duplicates_of_reconstructed_sites() {
        let mut origin = PackageChecker::default();
        let mut package = export(&mut origin, &mut ArtifactCatalog::default(), A, 1);
        let mut resolver: ResolverObject = postcard::from_bytes(&package.resolver).unwrap();
        let mut checker = PackageChecker::default();
        let mut catalog = ArtifactCatalog::default();
        resolver.version = ARTIFACT_VERSION - 1;
        package.resolver = postcard::to_allocvec(&resolver).unwrap();
        assert!(!package.matches_unit(resolver.input, resolver.owner));
        assert!(
            checker
                .import_artifact(&package, &mut catalog, |_| None)
                .is_err()
        );
        resolver.version = ARTIFACT_VERSION;
        let duplicate = resolver.site_references().next().unwrap();
        resolver.references.push(duplicate);
        package.resolver = postcard::to_allocvec(&resolver).unwrap();
        let error = checker
            .import_artifact(&package, &mut catalog, |_| None)
            .unwrap_err();
        assert_eq!(error.0, "duplicate portable identity");
        assert!(catalog.entries.is_empty());
    }

    #[test]
    fn unverified_steps_cannot_be_published_as_a_complete_unit() {
        let source = r"\module Parts { \definition P: \Prop := \forall (T: \Prop) -> T -> T; }";
        let module = syntax::parse::str_parse_modules(source).unwrap().remove(0);
        let mut checker = PackageChecker::default();
        let boundary = checker.artifact_boundary();
        checker
            .resolve_selection(&module, &BTreeSet::from([vec!["Parts".into()]]))
            .unwrap();
        assert!(
            checker
                .export_verified_unit(
                    [1; 32],
                    [2; 32],
                    true,
                    &boundary,
                    &mut Default::default(),
                    MAX_PACKAGE_BYTES
                )
                .is_err()
        );
    }
}

#[path = "package_identity.rs"]
mod identity;
