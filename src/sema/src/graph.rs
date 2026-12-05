//! Resolution dependencies, including scopes, imports and macro environments.
use crate::cache::{Fingerprint, fingerprint};
use ::syntax::syntax::{Module, ModuleBody, ModuleItem};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct Unit<'a> {
    pub path: Vec<String>,
    pub opening: std::sync::Arc<::syntax::opening::Opening>,
    pub module: &'a Module,
    pub dependencies: BTreeSet<usize>,
    pub local_key: Fingerprint,
}

pub(crate) struct ModuleGraph<'a> {
    pub roots: &'a [Module],
    pub scopes: Vec<::syntax::opening::ScopedModule<'a>>,
    pub units: Vec<Unit<'a>>,
    pub indices: BTreeMap<Vec<String>, usize>,
    topology: Fingerprint,
}

impl<'a> ModuleGraph<'a> {
    pub fn new(roots: &'a [Module]) -> Self {
        let mut graph = Self::structure(roots);
        graph.populate();
        graph
    }

    /// Enumerate source scopes without inspecting expressions or hashing syntax.
    pub fn structure(roots: &'a [Module]) -> Self {
        let mut graph = Self {
            roots,
            scopes: Vec::new(),
            units: Vec::new(),
            indices: BTreeMap::new(),
            topology: fingerprint(&[]),
        };
        let scopes = ::syntax::opening::bind_roots(roots, []);
        for scope in &scopes {
            graph.collect(scope);
        }
        graph.scopes = scopes;
        graph
    }

    fn populate(&mut self) {
        let graph = self;
        // Header and scope membership changes can affect negative name lookups.
        graph.topology =
            fingerprint(format!("{:?}", graph.indices.keys().collect::<Vec<_>>()).as_bytes());
        for index in 0..graph.units.len() {
            let _time = timing::Scope::module(|| graph.units[index].path.clone());
            let path = graph.units[index].path.clone();
            let parent = &path[..path.len() - 1];
            let mut dependencies = BTreeSet::new();
            if let Some(parent) = graph.indices.get(parent) {
                dependencies.insert(*parent);
            }
            let module = graph.units[index].module;
            // Preserve the source-order identity of repeated module names.
            for (earlier, sibling) in graph.units[..index].iter().enumerate() {
                if sibling.module.name == module.name
                    && sibling.path[..sibling.path.len() - 1] == *parent
                {
                    dependencies.insert(earlier);
                }
            }
            let mut local = postcard::to_allocvec(&(
                &module.parameters,
                module
                    .header_source
                    .as_ref()
                    .map(|s| s.id.0.as_os_str().as_encoded_bytes()),
                (!module.parameters.is_empty()).then_some(module.span),
            ))
            .expect("surface syntax serializes");
            if let ModuleBody::Inline(items) = &module.body {
                for (item_index, item) in items.iter().enumerate() {
                    if let ModuleItem::ChildModule { module } = item {
                        local.push(0);
                        local = postcard::to_extend(&(&module.name, &module.parameters), local)
                            .expect("child header serializes");
                        continue;
                    }
                    local.push(1);
                    local = postcard::to_extend(
                        &(
                            item,
                            module.declaration_spans.get(item_index),
                            module
                                .declaration_spans
                                .get(item_index)
                                .zip(module.source.as_ref())
                                .and_then(|(span, source)| source.text.get(span.start..span.end)),
                            module
                                .source
                                .as_ref()
                                .map(|s| s.id.0.as_os_str().as_encoded_bytes()),
                        ),
                        local,
                    )
                    .expect("surface declaration serializes");
                }
            }
            for target in graph.units[index].opening.source_dependencies() {
                graph.include_path(target, &mut dependencies);
            }
            dependencies.remove(&index);
            graph.units[index].dependencies = dependencies;
            graph.units[index].local_key = fingerprint(&local);
        }
    }

    fn collect(&mut self, scope: &::syntax::opening::ScopedModule<'a>) {
        let path = scope.opening.path.clone();
        self.indices.insert(path.clone(), self.units.len());
        self.units.push(Unit {
            path,
            module: scope.source,
            opening: scope.opening.clone(),
            dependencies: BTreeSet::new(),
            local_key: fingerprint(&[]),
        });
        for child in &scope.children {
            self.collect(child);
        }
    }

    fn include_path(&self, target: &[String], dependencies: &mut BTreeSet<usize>) {
        // Instantiating a namespace uses its declarations and inherited scope.
        // Descendants become dependencies when their paths are actually used;
        // importing a namespace must not pull in every unrelated construction.
        for length in 1..=target.len() {
            if let Some(&ancestor) = self.indices.get(&target[..length]) {
                dependencies.insert(ancestor);
            }
        }
    }

    pub fn closure(&self, roots: impl IntoIterator<Item = usize>) -> BTreeSet<usize> {
        let mut result = BTreeSet::new();
        let mut pending: Vec<_> = roots.into_iter().collect();
        while let Some(index) = pending.pop() {
            if result.insert(index) {
                pending.extend(&self.units[index].dependencies);
            }
        }
        result
    }

    pub fn key(&self, index: usize, settings: &Fingerprint) -> Fingerprint {
        let _time = timing::Scope::module(|| self.units[index].path.clone());
        let mut bytes = settings.to_vec();
        bytes.extend(self.topology);
        for dependency in self.closure([index]) {
            bytes.extend(self.units[dependency].local_key);
        }
        bytes.extend(format!("{:?}", self.units[index].path).as_bytes());
        fingerprint(&bytes)
    }

    pub fn resolve(
        &self,
        selected: &BTreeSet<usize>,
    ) -> Result<resolve::Project, resolve::Diagnostic> {
        let mut session = resolve::Session::default();
        for root in &self.scopes {
            session.reserve_scoped_root(root);
        }
        session.resolve_reserved(|path| {
            self.indices
                .get(path)
                .is_some_and(|index| selected.contains(index))
        })
    }
}
