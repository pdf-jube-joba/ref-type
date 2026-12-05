//! Structural conversion before resolution.
use crate::hir;
use std::sync::Arc;
use syntax::{sort::Sort, syntax::*};

trait Extend {
    type Output;
    fn extend(self) -> Self::Output;
}

fn extend<T: Extend>(value: T) -> T::Output {
    value.extend()
}

macro_rules! identity {
    ($($ty:ty),* $(,)?) => {$(
        impl Extend for $ty {
            type Output = Self;
            fn extend(self) -> Self { self }
        }
    )*};
}
identity!(
    MacroToken,
    SourceSpan,
    SurfaceMeta,
    u32,
    Sort,
    Arc<SourceFile>,
    usize,
    u16,
    u64,
    String
);

impl<T: Extend> Extend for Vec<T> {
    type Output = Vec<T::Output>;
    fn extend(self) -> Self::Output {
        self.into_iter().map(extend).collect()
    }
}
impl<T: Extend + Clone> Extend for Arc<Vec<T>> {
    type Output = Arc<Vec<T::Output>>;
    fn extend(self) -> Self::Output {
        Arc::unwrap_or_clone(self)
            .into_iter()
            .map(extend)
            .collect::<Vec<_>>()
            .into()
    }
}
impl<T: Extend> Extend for Option<T> {
    type Output = Option<T::Output>;
    fn extend(self) -> Self::Output {
        self.map(extend)
    }
}
impl<T: Extend> Extend for Box<T> {
    type Output = Box<T::Output>;
    fn extend(self) -> Self::Output {
        Box::new(extend(*self))
    }
}
macro_rules! tuple {
    ($($ty:ident : $value:ident),+) => {
        impl<$($ty: Extend),+> Extend for ($($ty,)+) {
            type Output = ($($ty::Output,)+);
            fn extend(self) -> Self::Output {
                let ($($value,)+) = self;
                ($(extend($value),)+)
            }
        }
    };
}
tuple!(A: a, B: b);
tuple!(A: a, B: b, C: c);

macro_rules! extend_struct {
    ($name:ident { $($field:ident),* $(,)? }) => {
        impl Extend for $name {
            type Output = hir::$name;
            fn extend(self) -> Self::Output {
                hir::$name { $($field: extend(self.$field)),* }
            }
        }
    };
}
macro_rules! extend_field {
    ($extension:ident, $field:ident) => {
        extend($field)
    };
    ($extension:ident, $field:ident => $value:expr) => {
        $value
    };
}
macro_rules! extend_enum {
    ($name:ident {
        $($variant:ident $( ( $($argument:ident),* ) )?
            $( { $($field:ident $(=> $value:expr)?),* $(,)? } )?),* $(,)?
    } $(special { $($pattern:pat => $body:expr),* $(,)? })?) => {
        impl Extend for $name {
            type Output = hir::$name;
            fn extend(self) -> Self::Output {
                match self {
                    $(Self::$variant $( ($($argument),*) )? $( { $($field),* } )? =>
                        hir::$name::$variant $( ($(extend($argument)),*) )?
                        $( { $($field: extend_field!(Unused, $field $(=> $value)?)),* } )?,)*
                    $($($pattern => $body,)*)?
                }
            }
        }
    };
}

fn module_with_items(
    module: Module,
    opening: hir::OpeningBoundary,
    lower_items: impl FnOnce(Arc<Vec<ModuleItem>>) -> Arc<Vec<hir::ModuleItem>>,
) -> hir::Module {
    hir::Module {
        opening,
        id: hir::ModuleId::default(),
        name: extend(module.name),
        parameters: extend(module.parameters),
        parameter_checks: Vec::new(),
        parameter_sources: Default::default(),
        body: match module.body {
            ModuleBody::Inline(items) => hir::ModuleBody::Inline(lower_items(items)),
            ModuleBody::External => hir::ModuleBody::External,
        },
        span: module.span,
        declaration_spans: module.declaration_spans,
        source: module.source,
        header_source: module.header_source,
    }
}

pub(crate) fn module_headers(module: &syntax::opening::ScopedModule<'_>) -> hir::Module {
    let header = hir::OpeningBoundary {
        position: Some(module.opening.position),
        ..Default::default()
    };
    module_with_items(module.source.clone(), header, |_| {
        module
            .children
            .iter()
            .map(|child| hir::ModuleItem::ChildModule {
                module: Box::new(module_headers(child)),
            })
            .collect::<Vec<_>>()
            .into()
    })
}

pub(crate) fn deferred_module(
    module: Module,
    opening: &syntax::opening::Opening,
    reserved: &hir::ModuleBody,
) -> hir::Module {
    let mut children = match reserved {
        hir::ModuleBody::Inline(headers) => Some(
            headers
                .iter()
                .filter(|item| matches!(item, hir::ModuleItem::ChildModule { .. })),
        ),
        hir::ModuleBody::External => None,
    };
    let boundary = hir::OpeningBoundary {
        position: Some(opening.position),
        imports_end: opening.imports.len(),
        invalid_at: opening.invalid_at,
    };
    module_with_items(module, boundary, |items| {
        Arc::unwrap_or_clone(items)
            .into_iter()
            .enumerate()
            .map(|(index, item)| {
                if matches!(item, ModuleItem::ChildModule { .. }) {
                    return children
                        .as_mut()
                        .and_then(Iterator::next)
                        .expect("reserved child header")
                        .clone();
                }
                lower_item(item, index, opening)
            })
            .collect::<Vec<_>>()
            .into()
    })
}

impl Extend for Identifier {
    type Output = hir::Identifier;
    fn extend(self) -> Self::Output {
        hir::Identifier(self.0)
    }
}
extend_enum!(InductiveKind { Pts(sort), Program });
extend_enum!(MacroSeqAtom { Capture(name), TokenCapture(name), Rest(name), Tok(token), Quoted(text), Seq(items) });
extend_enum!(TokenMatchPattern { Token(atom), Sequence(items), Default });

extend_enum!(ModuleItem {
    Definition { owner, name, binders, ty, body },
    Inductive { type_name, parameters, indices, kind, constructors },
    Structure { name, kind, parameters, fields, field_spans },
    Record { type_name, parameters, kind, fields },
    MathMacro { name, before, after },
    UserMacro { name, before, after },
    Eval { exp },
    Normalize { exp },
    ValueTypeCheck { ty },
    Check { exp, ty },
    Infer { exp },
} special {
    ModuleItem::ChildModule { .. } => unreachable!("child has a reserved header"),
    ModuleItem::UseMacro { .. } | ModuleItem::Import { .. } => unreachable!("opening import lowered with its lexical edge")

});

extend_struct!(AssociatedOwner {
    type_name,
    parameters
});

fn lower_item(
    item: ModuleItem,
    index: usize,
    opening: &syntax::opening::Opening,
) -> hir::ModuleItem {
    if let ModuleItem::UseMacro {
        import_name,
        macro_name,
        name,
    } = item
    {
        let alias_depth = index
            .checked_sub(opening.imports.len())
            .and_then(|i| opening.uses.get(i)?.as_ref())
            .map(|edge| edge.levels);
        return hir::ModuleItem::UseMacro {
            alias_depth,
            import_name: extend(import_name),
            macro_name: extend(macro_name),
            name: extend(name),
        };
    }
    let ModuleItem::Import { path, import_name } = item else {
        return extend(item);
    };
    use syntax::opening::ImportOrigin;
    let calls = match path {
        ModuleInstantiatePath::Visible { calls }
        | ModuleInstantiatePath::Alias { calls, .. }
        | ModuleInstantiatePath::Package { calls, .. } => extend(calls),
    };
    let bound = match opening.imports.get(index).map(|edge| &edge.origin) {
        Some(ImportOrigin::Enclosing(levels)) => Ok(hir::ModuleInstantiatePath::FromCurrent {
            back_parent: *levels,
            calls,
        }),
        Some(ImportOrigin::Alias(name, depth)) => Ok(hir::ModuleInstantiatePath::FromImport {
            alias_depth: *depth,
            import_name: hir::Identifier(name.clone()),
            calls,
        }),
        Some(ImportOrigin::Package(name)) => Ok(hir::ModuleInstantiatePath::FromRoot {
            calls: std::iter::once((hir::Identifier(name.clone()), Vec::new()))
                .chain(calls)
                .collect(),
        }),
        Some(ImportOrigin::MissingSibling(name)) => {
            Err(crate::error::Error::UnknownChildModule { name: name.clone() })
        }
        Some(ImportOrigin::UndeclaredPackage(name)) => {
            Err(crate::error::Error::UndeclaredDependency { name: name.clone() })
        }
        None => Err(crate::error::Error::Invalid(
            crate::error::Invalid::LateModuleOpening,
        )),
    };
    let (path, opening_error) = match bound {
        Ok(path) => (path, None),
        Err(error) => (
            hir::ModuleInstantiatePath::FromRoot { calls: Vec::new() },
            Some(Box::new(error)),
        ),
    };
    hir::ModuleItem::Import {
        path,
        import_name: extend(import_name),
        checks: Vec::new(),
        opening_error,
    }
}

extend_enum!(MacroExp {
    RawExp(value0),
    TemplateName(value0),
    TokenParameter(value0),
    Splice(value0),
    Tok(value0),
    Quoted(value0),
    Seq(value0),
});

extend_struct!(RightBind { vars, ty });

extend_enum!(ValueTypeExp {
    Assign { value, kind, span },
    Deferred { expression },
    Meta { kind, span },
    Access { access, parameters },
    Thunk(value0),
    RunStep { state_ty, result_ty },
});

extend_enum!(ComputationTypeExp {
    Assign { value, kind, span },
    Deferred { expression },
    Meta { kind, span },
    Return(value0),
    Function { domain, codomain },
});

extend_enum!(ValueTermExp {
    Assign { value, kind, span },
    Deferred { expression },
    Ascribe { term, ty },
    Meta { kind, span },
    Access(value0),
    Record { datatype, parameters, fields },
    Constructor { span, datatype, constructor, parameters, fields },
    Thunk(value0),
    Continue { state_ty, result_ty, next },
    Finish { state_ty, result_ty, output },
});

extend_enum!(ComputationTermExp {
    Assign { value, kind, span },
    Deferred { expression },
    Ascribe { term, ty },
    Meta { kind, span },
    Access(value0),
    Associated { span, datatype, item, parameters },
    InferredProjection { value, field, span },
    Return(value0),
    Force(value0),
    Lambda { var, value_ty, body },
    Application { function, arguments },
    Sequence { computation, var, value_ty, body },
    ValueLet { var, value_ty, value, body },
    Case { datatype, scrutinee, branches },
    Run { state_ty, result_ty, step, initial, accessibility },
    RunCase { state_ty, result_ty, step, initial, transition, accessibility, transition_equality },
});

extend_enum!(ProgramFunctionExp {
    Assign { function, kind, span },
    Access(value0),
    Associated { span, datatype, item, parameters },
    Value(value0),
    Computation(value0),
});

extend_enum!(Bind {
    Named(value0),
    Subset { var, ty, predicate },
    SubsetWithProof { var, ty, predicate, proof_var },
});

extend_enum!(LocalAccess {
    Current { span, access },
    Named { span, access, child },
});

extend_enum!(SExp {
    MemberAccess { base, field, parameters, span },
    MemberLiteral { ty, fields },
    Ascribe { term, ty },
    Assign { value, kind, span },
    Meta { kind, span },
    AccessPath { access, parameters },
    AssociatedAccess { span, base, field },
    InferredProjection { value, field, span },
    MacroParameter(value0),
    TokenMatch { target, branches },
    Where { exp, clauses, span },
    Sort(value0),
    ValueType,
    Prod { bind, body },
    Lam { bind, body },
    App { func, arg },
    SubsetIntro { superset, subset, element, proof },
    IndCase { path, scrutinee, return_type, branches },
    Induction { binders, return_type, cases },
    ThunkType { computation_ty },
    ReturnType { value_ty },
    ComputationFunction { domain, codomain },
    Thunk { computation },
    Return { value },
    Force { value },
    ComputationLam { var, value_ty, body },
    Sequence { computation, var, value_ty, body },
    ValueLet { var, value_ty, value, body },
    ProgramCase { path, scrutinee, branches },
    ProgramStepMatch { state_ty, result_ty, computation_ty, on_continue, on_finish, scrutinee },
    RunStep { state_ty, result_ty },
    Continue { state_ty, result_ty, next },
    Finish { state_ty, result_ty, output },
    Run { state_ty, result_ty, step, initial, accessibility },
    RunCase { state_ty, result_ty, step, initial, transition, accessibility, transition_equality },
    SetStepMatch { state_ty, result_ty, motive, on_continue, on_finish },
    BoxType { program_ty },
    BoxProgram { program_ty, program },
    ForceBox { program_ty, boxed },
    BoxApp { function, argument },
    RecordTypeCtor { access, parameters, fields },
    PowerSet { set },
    SubSet { var, set, predicate },
    Pred { superset, subset, element },
    TypeLift { superset, subset },
    Equal { left, right },
    Exists { bind },
    Choice { set, existence, uniqueness },
    TakeProp { bind, body, existence },
    ExistsIntro { element, set },
    SubsetElim { element, subset, superset },
    IdRefl { element },
    IdElim { left, right, var, ty, family, base, equality },
    TransportEq { var, ty, index, family, base },
    AxiomSetExt { left, right, left_to_right, right_to_left },
    AxiomFunExt { left, right, pointwise },
    AxiomClassicalIndefiniteChoice { domain, family, inhabited },
    ChoiceEq { set, element, existence, uniqueness },
    Block(value0),
    Program(value0),
} special {
    Self::MathMacro { tokens } => hir::SExp::MathMacro { tokens: extend(tokens), scope: None, depth: 0 },
    Self::NamedMacro { name, tokens } => hir::SExp::NamedMacro { name: extend(name), tokens: extend(tokens), scope: None, depth: 0 }
});

extend_struct!(Block { statements, result });

extend_enum!(Statement {
    Fun(value0),
    Let { span, var, ty, body },
    Bind { var, ty, computation },
    Sufficient { map, map_ty },
    TakeFrom { var, ty, existence },
});
