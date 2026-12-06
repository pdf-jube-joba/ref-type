use crate::syntax::{Module, ModuleBody, ModuleInstantiatePath, ModuleItem};
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, Default)]
pub struct Opening {
    pub path: Vec<String>,
    pub position: usize,
    pub invalid_at: Option<usize>,
    pub imports: Vec<ImportEdge>,
    pub uses: Vec<Option<AliasEdge>>,
}

#[derive(serde::Serialize, serde::Deserialize, Debug, Clone)]
pub struct ImportEdge {
    pub target: Option<Vec<String>>,
    pub origin: ImportOrigin,
}

#[derive(serde::Serialize, serde::Deserialize, Debug, Clone)]
pub enum ImportOrigin {
    Package(String),
    Alias(String, Option<usize>),
    Enclosing(usize),
    MissingSibling(String),
    UndeclaredPackage(String),
}

#[derive(serde::Serialize, serde::Deserialize, Debug, Clone)]
pub struct AliasEdge {
    pub levels: usize,
    pub target: Vec<String>,
}

impl Opening {
    pub fn source_dependencies(&self) -> impl Iterator<Item = &[String]> {
        self.imports
            .iter()
            .filter_map(|edge| edge.target.as_deref())
            .chain(
                self.uses
                    .iter()
                    .flatten()
                    .map(|edge| edge.target.as_slice()),
            )
    }
}

type Paths = BTreeMap<String, Vec<String>>;
type Aliases = BTreeMap<String, (usize, Vec<String>)>;

fn alias_edge(aliases: &Aliases, name: &str, depth: usize) -> Option<AliasEdge> {
    let (owner, target) = aliases.get(name)?;
    Some(AliasEdge {
        levels: depth - owner,
        target: target.clone(),
    })
}

pub struct ScopedModule<'a> {
    pub source: &'a Module,
    pub opening: Arc<Opening>,
    pub children: Vec<ScopedModule<'a>>,
}

pub fn bind_roots<'a>(
    modules: &'a [Module],
    earlier_roots: impl IntoIterator<Item = String>,
) -> Vec<ScopedModule<'a>> {
    let mut siblings = Paths::new();
    let mut occurrences = BTreeMap::new();
    for name in earlier_roots {
        *occurrences.entry(name.clone()).or_default() += 1;
        siblings.entry(name.clone()).or_insert_with(|| vec![name]);
    }
    modules
        .iter()
        .map(|module| {
            let path = child_path(&[], &module.name.0, &mut occurrences);
            let enclosing = if module.header_source.is_some() || module.span != Default::default() {
                vec![&siblings]
            } else {
                Vec::new()
            };
            let scoped = bind(module, path.clone(), 0, &enclosing, &Aliases::new());
            siblings.entry(module.name.0.clone()).or_insert(path);
            scoped
        })
        .collect()
}

fn child_path(parent: &[String], name: &str, counts: &mut BTreeMap<String, usize>) -> Vec<String> {
    let count = counts.entry(name.to_owned()).or_default();
    *count += 1;
    let mut path = parent.to_vec();
    path.push(if *count == 1 {
        name.to_owned()
    } else {
        format!("{name}#{count}")
    });
    path
}

fn bind<'a>(
    module: &'a Module,
    path: Vec<String>,
    position: usize,
    enclosing: &[&Paths],
    inherited: &Aliases,
) -> ScopedModule<'a> {
    let mut children = Vec::new();
    let mut opening = Opening {
        path,
        position,
        ..Default::default()
    };
    let depth = opening.path.len();
    if let ModuleBody::Inline(items) = &module.body {
        let mut aliases = inherited.clone();
        let mut siblings = Paths::new();
        let mut occurrences = BTreeMap::new();
        for (index, item) in items.iter().enumerate() {
            match item {
                ModuleItem::Import {
                    path: selection,
                    import_name,
                } if opening.imports.len() == index => {
                    let edge = import_edge(selection, enclosing, &aliases, depth);
                    if let Some(target) = &edge.target {
                        aliases.insert(import_name.0.clone(), (depth, target.clone()));
                    }
                    opening.imports.push(edge);
                }
                ModuleItem::UseMacro { import_name, .. }
                    if opening.imports.len() + opening.uses.len() == index =>
                {
                    opening
                        .uses
                        .push(alias_edge(&aliases, &import_name.0, depth))
                }
                ModuleItem::Import { .. } | ModuleItem::UseMacro { .. } => {
                    opening.invalid_at.get_or_insert(index);
                }
                ModuleItem::ChildModule { module: child } => {
                    let path = child_path(&opening.path, &child.name.0, &mut occurrences);
                    let mut frames = enclosing.to_vec();
                    frames.push(&siblings);
                    children.push(bind(child, path.clone(), index, &frames, &aliases));
                    siblings.entry(child.name.0.clone()).or_insert(path);
                }
                _ => {}
            }
        }
    }
    ScopedModule {
        source: module,
        opening: Arc::new(opening),
        children,
    }
}

fn import_edge(
    path: &ModuleInstantiatePath,
    enclosing: &[&Paths],
    aliases: &Aliases,
    depth: usize,
) -> ImportEdge {
    let (origin, target) = match path {
        ModuleInstantiatePath::Package {
            declared: true,
            package,
            calls,
        } => (
            ImportOrigin::Package(package.0.clone()),
            Some(extend(std::slice::from_ref(&package.0), calls)),
        ),
        ModuleInstantiatePath::Package { package, .. } => {
            (ImportOrigin::UndeclaredPackage(package.0.clone()), None)
        }
        ModuleInstantiatePath::Alias { import_name, calls } => {
            let alias = alias_edge(aliases, &import_name.0, depth);
            (
                ImportOrigin::Alias(
                    import_name.0.clone(),
                    alias.as_ref().map(|edge| edge.levels),
                ),
                alias.map(|edge| extend(&edge.target, calls)),
            )
        }
        ModuleInstantiatePath::Visible { calls } => {
            let Some(((name, _), rest)) = calls.split_first() else {
                return ImportEdge {
                    origin: ImportOrigin::MissingSibling(String::new()),
                    target: None,
                };
            };
            enclosing
                .iter()
                .rev()
                .enumerate()
                .find_map(|(level, siblings)| {
                    siblings
                        .get(&name.0)
                        .map(|base| (ImportOrigin::Enclosing(level + 1), Some(extend(base, rest))))
                })
                .unwrap_or_else(|| (ImportOrigin::MissingSibling(name.0.clone()), None))
        }
    };
    ImportEdge { origin, target }
}

fn extend(base: &[String], calls: &[crate::syntax::ModuleCall]) -> Vec<String> {
    base.iter()
        .cloned()
        .chain(calls.iter().map(|(name, _)| name.0.clone()))
        .collect()
}
