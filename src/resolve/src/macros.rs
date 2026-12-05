use crate::hir::*;
use std::collections::HashMap;

pub const MAX_MACRO_EXPANSION_DEPTH: u16 = 128;

#[derive(
    artifact::Relocate, serde::Serialize, serde::Deserialize, Debug, Clone, Copy, PartialEq, Eq,
)]
pub enum MacroKind {
    Math,
    Named,
}

#[derive(artifact::Relocate, serde::Serialize, serde::Deserialize, Debug, Clone)]
pub struct MacroDefinition {
    pub id: MacroDefinitionId,
    pub kind: MacroKind,
    pub pattern: Vec<MacroSeqAtom>,
    pub template: SExp,
    pub definition_scope: ModuleId,
    pub definition_name: String,
    pub prepared: bool,
    pub location: Option<SourceLocation>,
}

/// Definition identity is preserved across aliases and specializations.
#[derive(serde::Serialize, serde::Deserialize, Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MacroDefinitionId(pub u64);
artifact::identity!(MacroDefinitionId, "resolve.macro");

#[derive(artifact::Relocate, serde::Serialize, serde::Deserialize, Debug, Clone)]
pub struct MacroBinding {
    pub name: Identifier,
    pub definition: std::sync::Arc<MacroDefinition>,
    pub instance: ModuleId,
    pub declaration_order: (usize, usize),
    pub introduction_location: Option<SourceLocation>,
}
impl std::ops::Deref for MacroBinding {
    type Target = MacroDefinition;
    fn deref(&self) -> &MacroDefinition {
        &self.definition
    }
}
impl std::ops::DerefMut for MacroBinding {
    fn deref_mut(&mut self) -> &mut MacroDefinition {
        std::sync::Arc::make_mut(&mut self.definition)
    }
}

pub(crate) use crate::error::CaptureKind;

#[derive(artifact::Relocate, serde::Serialize, serde::Deserialize, Debug, Clone)]
pub(crate) enum CaptureValue {
    Expression(SExp),
    Token(MacroExp),
    Sequence(Vec<MacroExp>),
}

pub(crate) type CaptureKinds = HashMap<String, CaptureKind>;
pub(crate) type Captures = HashMap<String, CaptureValue>;

pub(crate) fn pattern_captures(
    atoms: &[MacroSeqAtom],
    captures: &mut CaptureKinds,
    fixed: &mut usize,
    kind: MacroKind,
) -> Result<(), crate::error::Error> {
    for (position, atom) in atoms.iter().enumerate() {
        match atom {
            MacroSeqAtom::Capture(name)
            | MacroSeqAtom::TokenCapture(name)
            | MacroSeqAtom::Rest(name) => {
                let capture_kind = match atom {
                    MacroSeqAtom::Capture(_) => CaptureKind::Expression,
                    MacroSeqAtom::TokenCapture(_) => CaptureKind::Token,
                    _ => CaptureKind::Sequence,
                };
                if kind == MacroKind::Math && capture_kind != CaptureKind::Expression {
                    return Err(crate::error::Error::Invalid(
                        crate::error::Invalid::TokenAndRestCapturesAreOnlyValidInNamedMacros,
                    ));
                }
                if capture_kind == CaptureKind::Sequence && position + 1 != atoms.len() {
                    return Err(crate::error::Error::Invalid(
                        crate::error::Invalid::RestCaptureMustBeTheLastElementOfItsPatternSequence,
                    ));
                }
                if captures.insert(name.0.clone(), capture_kind).is_some() {
                    return Err(crate::error::Error::DuplicateCapture {
                        name: (name.0).to_owned(),
                    });
                }
            }
            MacroSeqAtom::Tok(token) => {
                if matches!(
                    token.0.as_str(),
                    "~>" | "<-"
                        | "->"
                        | "=>"
                        | ":="
                        | "|"
                        | ":"
                        | ";"
                        | "."
                        | ","
                        | "="
                        | "!"
                        | "::"
                        | "^"
                        | "@"
                ) {
                    return Err(crate::error::Error::ReservedMacroToken {
                        token: (token.0).to_owned(),
                    });
                }
                *fixed += 1;
            }
            MacroSeqAtom::Quoted(_) => *fixed += 1,
            MacroSeqAtom::Seq(inner) => pattern_captures(inner, captures, fixed, kind)?,
        }
    }
    Ok(())
}

pub(crate) fn first_fixed_position(atoms: &[MacroSeqAtom]) -> usize {
    fn visit(atoms: &[MacroSeqAtom], position: &mut usize) -> Option<usize> {
        for atom in atoms {
            match atom {
                MacroSeqAtom::Capture(_)
                | MacroSeqAtom::TokenCapture(_)
                | MacroSeqAtom::Rest(_) => *position += 1,
                MacroSeqAtom::Tok(_) | MacroSeqAtom::Quoted(_) => return Some(*position),
                MacroSeqAtom::Seq(inner) => {
                    if let Some(found) = visit(inner, position) {
                        return Some(found);
                    }
                }
            }
        }
        None
    }
    visit(atoms, &mut 0).unwrap_or(usize::MAX)
}

pub(crate) fn match_pattern(
    pattern: &[MacroSeqAtom],
    input: &[MacroExp],
    captures: &mut Captures,
) -> bool {
    let has_rest = matches!(pattern.last(), Some(MacroSeqAtom::Rest(_)));
    let prefix_len = pattern.len() - usize::from(has_rest);
    if input.len() < prefix_len || (!has_rest && input.len() != prefix_len) {
        return false;
    }
    for (pattern, input) in pattern[..prefix_len].iter().zip(input) {
        let matched = match (pattern, input) {
            (MacroSeqAtom::Capture(name), MacroExp::RawExp(exp)) => {
                captures.insert(name.0.clone(), CaptureValue::Expression(exp.clone()));
                true
            }
            (
                MacroSeqAtom::TokenCapture(name),
                token @ (MacroExp::Tok(_) | MacroExp::Quoted(_)),
            ) => {
                captures.insert(name.0.clone(), CaptureValue::Token(token.clone()));
                true
            }
            (MacroSeqAtom::Tok(left), MacroExp::Tok(right)) => left == right,
            (MacroSeqAtom::Quoted(left), MacroExp::Quoted(right)) => left == right,
            (MacroSeqAtom::Seq(left), MacroExp::Seq(right)) => match_pattern(left, right, captures),
            _ => false,
        };
        if !matched {
            return false;
        }
    }
    if let Some(MacroSeqAtom::Rest(name)) = pattern.last() {
        captures.insert(
            name.0.clone(),
            CaptureValue::Sequence(input[prefix_len..].to_vec()),
        );
    }
    true
}

pub(crate) fn rename_template_binders(exp: &mut SExp, identity: u64) {
    crate::bindings::alpha_rename(
        exp,
        crate::bindings::Mode::Hygienic(identity),
        &mut 0,
        &mut Vec::new(),
    );
}

fn require_capture(
    kinds: &CaptureKinds,
    name: &Identifier,
    expected: CaptureKind,
) -> Result<(), crate::error::Error> {
    match kinds.get(name.as_str()) {
        Some(actual) if *actual == expected => Ok(()),
        Some(actual) => Err(crate::error::Error::CaptureKindMismatch {
            name: (name.as_str()).to_owned(),
            actual: *actual,
            expected,
        }),
        None => Err(crate::error::Error::UndeclaredCapture {
            name: (name.as_str()).to_owned(),
        }),
    }
}

fn validate_macro_tokens(
    tokens: &mut [MacroExp],
    kinds: &CaptureKinds,
) -> Result<(), crate::error::Error> {
    for token in tokens {
        match token {
            MacroExp::TemplateName(name) => {
                *token = if kinds.get(name.as_str()) == Some(&CaptureKind::Token) {
                    MacroExp::TokenParameter(name.clone())
                } else {
                    MacroExp::RawExp(SExp::AccessPath {
                        access: LocalAccess::Current {
                            span: Default::default(),
                            access: name.clone(),
                        },
                        parameters: Vec::new(),
                    })
                };
            }
            MacroExp::RawExp(exp) => validate_template(exp, kinds)?,
            MacroExp::Seq(inner) => validate_macro_tokens(inner, kinds)?,
            MacroExp::Splice(name) => require_capture(kinds, name, CaptureKind::Sequence)?,
            MacroExp::TokenParameter(name) => require_capture(kinds, name, CaptureKind::Token)?,
            MacroExp::Tok(_) | MacroExp::Quoted(_) => {}
        }
    }
    Ok(())
}

pub(crate) fn validate_template(
    template: &mut SExp,
    kinds: &CaptureKinds,
) -> Result<(), crate::error::Error> {
    let mut result = Ok(());
    walk_sexp_control(template, &mut |node| {
        if result.is_err() {
            return false;
        }
        match node {
            SExp::MacroParameter(name) => {
                result = require_capture(kinds, name, CaptureKind::Expression);
                false
            }
            SExp::NamedMacro { tokens, .. } | SExp::MathMacro { tokens, .. } => {
                result = validate_macro_tokens(tokens, kinds);
                false
            }
            SExp::TokenMatch { target, branches } => {
                result = (|| {
                    let target_kind = kinds.get(target.as_str()).ok_or_else(|| {
                        crate::error::Error::UndeclaredTokenMatchCapture {
                            name: (target.as_str()).to_owned(),
                        }
                    })?;
                    if *target_kind == CaptureKind::Expression {
                        return Err(crate::error::Error::Invalid(
                            crate::error::Invalid::TokenMatchRequiresATokenOrSequenceCapture,
                        ));
                    }
                    for (pattern, body) in branches {
                        let mut local = kinds.clone();
                        match pattern {
                            TokenMatchPattern::Default => {}
                            TokenMatchPattern::Token(atom) => {
                                require_capture(kinds, target, CaptureKind::Token)?;
                                pattern_captures(
                                    std::slice::from_ref(atom),
                                    &mut local,
                                    &mut 0,
                                    MacroKind::Named,
                                )?;
                            }
                            TokenMatchPattern::Sequence(atoms) => {
                                require_capture(kinds, target, CaptureKind::Sequence)?;
                                pattern_captures(atoms, &mut local, &mut 0, MacroKind::Named)?;
                            }
                        }
                        validate_template(body, &local)?;
                    }
                    Ok(())
                })();
                false
            }
            _ => true,
        }
    });
    result
}

pub(crate) fn instantiate_template(
    definition: &MacroDefinition,
    captures: &Captures,
    depth: u16,
    identity: u64,
) -> Result<SExp, crate::error::Error> {
    let mut captures = captures.clone();
    let mut index = 0;
    let mut ordered: Vec<_> = captures.iter_mut().collect();
    ordered.sort_by_key(|(name, _)| *name);
    for (_, capture) in ordered {
        share_capture_holes(capture, identity, &mut index);
    }
    let mut result = definition.template.clone();
    rename_template_binders(&mut result, identity);
    instantiate_exp(&mut result, &captures, depth)?;
    Ok(result)
}

fn share_capture_holes(capture: &mut CaptureValue, expansion: u64, index: &mut u32) {
    let mut share = |node: &mut SExp| {
        // A forwarded capture already has its identity. Share the entire value:
        // holes under its binders must be compared through those binders, rather
        // than by intersecting the contexts of independently copied lambdas.
        if matches!(
            node,
            SExp::Assign {
                kind: SurfaceMeta::Captured { .. },
                ..
            }
        ) {
            return false;
        }
        let mut span = None;
        walk_sexp_mut(node, &mut |child| {
            if let SExp::Meta {
                kind: SurfaceMeta::Implicit,
                span: location,
            } = child
            {
                span.get_or_insert(*location);
            }
        });
        if let Some(span) = span {
            let value = std::mem::replace(
                node,
                SExp::Meta {
                    kind: SurfaceMeta::Implicit,
                    span,
                },
            );
            *node = SExp::Assign {
                value: Box::new(value),
                kind: SurfaceMeta::Captured {
                    expansion,
                    index: *index,
                },
                span,
            };
            *index += 1;
        }
        false
    };
    match capture {
        CaptureValue::Expression(exp) => {
            share(exp);
        }
        CaptureValue::Token(token) => {
            walk_macro_exps_mut(std::slice::from_mut(token), &mut share, WalkOrder::Pre)
        }
        CaptureValue::Sequence(tokens) => walk_macro_exps_mut(tokens, &mut share, WalkOrder::Pre),
    }
}

fn instantiate_tokens(
    tokens: &mut Vec<MacroExp>,
    captures: &Captures,
    depth: u16,
) -> Result<(), crate::error::Error> {
    let mut output = Vec::new();
    for token in std::mem::take(tokens) {
        match token {
            MacroExp::Splice(name) => match captures.get(name.as_str()) {
                Some(CaptureValue::Sequence(items)) => output.extend(items.clone()),
                _ => {
                    return Err(crate::error::Error::UnmatchedSequenceCapture {
                        name: (name.as_str()).to_owned(),
                    });
                }
            },
            MacroExp::TokenParameter(name) => match captures.get(name.as_str()) {
                Some(CaptureValue::Token(token)) => output.push(token.clone()),
                _ => {
                    return Err(crate::error::Error::UnmatchedTokenCapture {
                        name: (name.as_str()).to_owned(),
                    });
                }
            },
            MacroExp::RawExp(mut exp) => {
                instantiate_exp(&mut exp, captures, depth)?;
                output.push(MacroExp::RawExp(exp));
            }
            MacroExp::Seq(mut items) => {
                instantiate_tokens(&mut items, captures, depth)?;
                output.push(MacroExp::Seq(items));
            }
            other => output.push(other),
        }
    }
    *tokens = output;
    Ok(())
}

fn instantiate_exp(
    exp: &mut SExp,
    captures: &Captures,
    depth: u16,
) -> Result<(), crate::error::Error> {
    let mut result = Ok(());
    walk_sexp_control(exp, &mut |node| {
        if result.is_err() {
            return false;
        }
        match node {
            SExp::MacroParameter(name) => {
                match captures.get(name.as_str()) {
                    Some(CaptureValue::Expression(replacement)) => *node = replacement.clone(),
                    _ => {
                        result = Err(crate::error::Error::UnmatchedExpressionCapture {
                            name: (name.as_str()).to_owned(),
                        })
                    }
                }
                // Caller syntax is opaque: never substitute into an inserted expression.
                false
            }
            SExp::MathMacro {
                tokens,
                depth: nested,
                ..
            }
            | SExp::NamedMacro {
                tokens,
                depth: nested,
                ..
            } => {
                *nested = depth + 1;
                result = instantiate_tokens(tokens, captures, depth);
                false
            }
            SExp::TokenMatch { target, branches } => {
                let selected = (|| {
                    let value = captures.get(target.as_str()).ok_or_else(|| {
                        crate::error::Error::UnmatchedTokenMatchCapture {
                            name: (target.as_str()).to_owned(),
                        }
                    })?;
                    for (pattern, body) in branches {
                        let mut local = captures.clone();
                        let matches = match (pattern, value) {
                            (TokenMatchPattern::Default, _) => true,
                            (TokenMatchPattern::Token(atom), CaptureValue::Token(token)) => {
                                match_pattern(
                                    std::slice::from_ref(atom),
                                    std::slice::from_ref(token),
                                    &mut local,
                                )
                            }
                            (TokenMatchPattern::Sequence(atoms), CaptureValue::Sequence(items)) => {
                                match_pattern(atoms, items, &mut local)
                            }
                            _ => false,
                        };
                        if matches {
                            let mut selected = body.clone();
                            instantiate_exp(&mut selected, &local, depth)?;
                            return Ok(selected);
                        }
                    }
                    Err(crate::error::Error::TokenMatchWithoutBranch {
                        name: (target.as_str()).to_owned(),
                    })
                })();
                match selected {
                    Ok(selected) => *node = selected,
                    Err(error) => result = Err(error),
                }
                false
            }
            _ => true,
        }
    });
    result
}

pub fn walk_sexp_mut(exp: &mut SExp, action: &mut impl FnMut(&mut SExp)) {
    walk_sexp_control(exp, &mut |node| {
        action(node);
        true
    });
}

/// Visit a node before its children; returning false skips that subtree.
pub fn walk_sexp_control(exp: &mut SExp, action: &mut impl FnMut(&mut SExp) -> bool) {
    walk_sexp_order(exp, action, WalkOrder::Pre);
}

/// Transform only the original children before transforming their parent.
/// Arguments introduced by the transformation are not revisited.
pub fn walk_sexp_postorder(exp: &mut SExp, action: &mut impl FnMut(&mut SExp)) {
    walk_sexp_order(
        exp,
        &mut |node| {
            action(node);
            true
        },
        WalkOrder::Post,
    );
}

#[derive(Clone, Copy)]
enum WalkOrder {
    Pre,
    Post,
}

fn walk_sexp_order(exp: &mut SExp, action: &mut impl FnMut(&mut SExp) -> bool, order: WalkOrder) {
    if matches!(order, WalkOrder::Pre) && !action(exp) {
        return;
    }
    let access = match exp {
        SExp::AccessPath { access, .. }
        | SExp::RecordTypeCtor { access, .. }
        | SExp::ProgramValueReference { access }
        | SExp::IndCase { path: access, .. }
        | SExp::ProgramCase { path: access, .. } => Some(access),
        _ => None,
    };
    if let Some(LocalAccess::Instantiated { path, .. }) = access {
        let calls = match path.as_mut() {
            ModuleInstantiatePath::FromModule { calls, .. }
            | ModuleInstantiatePath::FromCurrent { calls, .. }
            | ModuleInstantiatePath::FromRoot { calls }
            | ModuleInstantiatePath::FromImport { calls, .. } => calls,
        };
        for (_, arguments) in calls {
            for (_, argument) in arguments {
                walk_sexp_order(argument, action, order);
            }
        }
    }
    match exp {
        SExp::ModuleInstance { path, .. } => {
            let calls = match path.as_mut() {
                ModuleInstantiatePath::FromModule { calls, .. }
                | ModuleInstantiatePath::FromCurrent { calls, .. }
                | ModuleInstantiatePath::FromRoot { calls }
                | ModuleInstantiatePath::FromImport { calls, .. } => calls,
            };
            for (_, arguments) in calls {
                for (_, argument) in arguments {
                    walk_sexp_order(argument, action, order);
                }
            }
        }
        SExp::MemberAccess {
            base, parameters, ..
        } => {
            walk_sexp_order(base, action, order);
            for parameter in parameters {
                walk_sexp_order(parameter, action, order);
            }
        }
        SExp::MemberLiteral { ty, fields } => {
            walk_sexp_order(ty, action, order);
            for (_, value) in fields {
                walk_sexp_order(value, action, order);
            }
        }
        SExp::Checked { checks, body } => {
            for (value, ty) in checks {
                walk_sexp_order(value, action, order);
                walk_sexp_order(ty, action, order);
            }
            walk_sexp_order(body, action, order);
        }
        SExp::Meta { .. }
        | SExp::Sort(_)
        | SExp::ValueType
        | SExp::MacroParameter(_)
        | SExp::ProgramValueReference { .. } => {}
        SExp::AccessPath { parameters, .. } => {
            for parameter in parameters {
                walk_sexp_order(parameter, action, order);
            }
        }
        SExp::Assign { value: base, .. }
        | SExp::ReflectTerm { expression: base }
        | SExp::ConversionTarget { expression: base }
        | SExp::Reflect {
            expression: base, ..
        }
        | SExp::AssociatedAccess { base, .. }
        | SExp::InferredProjection { value: base, .. }
        | SExp::ThunkType {
            computation_ty: base,
        }
        | SExp::ReturnType { value_ty: base }
        | SExp::Thunk { computation: base }
        | SExp::Return { value: base }
        | SExp::Force { value: base }
        | SExp::PowerSet { set: base }
        | SExp::BoxType { program_ty: base }
        | SExp::IdRefl { element: base } => walk_sexp_order(base, action, order),
        SExp::MathMacro { tokens, .. } | SExp::NamedMacro { tokens, .. } => {
            walk_macro_exps_mut(tokens, action, order);
        }
        SExp::TokenMatch { branches, .. } => {
            for (_, body) in branches {
                walk_sexp_order(body, action, order);
            }
        }
        SExp::Where { exp, clauses, .. } => {
            walk_sexp_order(exp, action, order);
            for (_, ty, body) in clauses {
                walk_sexp_order(ty, action, order);
                walk_sexp_order(body, action, order);
            }
        }
        SExp::Prod { bind, body }
        | SExp::Lam { bind, body }
        | SExp::TakeProp {
            bind,
            body,
            existence: _,
        } => {
            walk_bind_mut(bind, action, order);
            walk_sexp_order(body, action, order);
            if let SExp::TakeProp { existence, .. } = exp {
                walk_sexp_order(existence, action, order);
            }
        }
        SExp::Exists { bind } => walk_bind_mut(bind, action, order),
        SExp::Ascribe {
            term: func,
            ty: arg,
        }
        | SExp::App { func, arg }
        | SExp::ComputationFunction {
            domain: func,
            codomain: arg,
        }
        | SExp::Equal {
            left: func,
            right: arg,
        }
        | SExp::ExistsIntro {
            element: func,
            set: arg,
        }
        | SExp::BoxProgram {
            program_ty: func,
            program: arg,
        }
        | SExp::ForceBox {
            program_ty: func,
            boxed: arg,
        }
        | SExp::BoxApp {
            function: func,
            argument: arg,
        } => {
            walk_sexp_order(func, action, order);
            walk_sexp_order(arg, action, order);
        }
        SExp::SubsetIntro {
            superset,
            subset,
            element,
            proof,
        } => walk_many_mut([superset, subset, element, proof], action, order),
        SExp::IndCase {
            scrutinee,
            return_type,
            branches,
            ..
        } => {
            walk_sexp_order(scrutinee, action, order);
            walk_sexp_order(return_type, action, order);
            for (_, _, branch) in branches {
                walk_sexp_order(branch, action, order);
            }
        }
        SExp::Induction {
            binders,
            return_type,
            cases,
        } => {
            for binder in binders {
                walk_sexp_order(&mut binder.ty, action, order);
            }
            walk_sexp_order(return_type, action, order);
            for (_, case) in cases {
                walk_sexp_order(case, action, order);
            }
        }
        SExp::ValueLet {
            value_ty,
            value,
            body,
            ..
        } => {
            walk_many_mut([value_ty, value, body], action, order);
        }
        SExp::ComputationLam { value_ty, body, .. } => {
            walk_sexp_order(value_ty, action, order);
            walk_sexp_order(body, action, order);
        }
        SExp::Sequence {
            computation,
            value_ty,
            body,
            ..
        } => walk_many_mut([computation, value_ty, body], action, order),
        SExp::ProgramCase {
            scrutinee,
            branches,
            ..
        } => {
            walk_sexp_order(scrutinee, action, order);
            for (_, _, body) in branches {
                walk_sexp_order(body, action, order);
            }
        }
        SExp::RunStep {
            state_ty,
            result_ty,
        }
        | SExp::Pred {
            superset: state_ty,
            subset: result_ty,
            element: _,
        }
        | SExp::TypeLift {
            superset: state_ty,
            subset: result_ty,
        }
        | SExp::SubsetElim {
            element: state_ty,
            subset: result_ty,
            superset: _,
        } => {
            walk_sexp_order(state_ty, action, order);
            walk_sexp_order(result_ty, action, order);
            match exp {
                SExp::Pred { element, .. } => walk_sexp_order(element, action, order),
                SExp::SubsetElim { superset, .. } => walk_sexp_order(superset, action, order),
                _ => {}
            }
        }
        SExp::Continue {
            state_ty,
            result_ty,
            next,
        }
        | SExp::Finish {
            state_ty,
            result_ty,
            output: next,
        } => walk_many_mut([state_ty, result_ty, next], action, order),
        SExp::Run {
            state_ty,
            result_ty,
            step,
            initial,
            accessibility,
        } => walk_many_mut(
            [state_ty, result_ty, step, initial, accessibility],
            action,
            order,
        ),
        SExp::RunCase {
            state_ty,
            result_ty,
            step,
            initial,
            transition,
            accessibility,
            transition_equality,
        } => walk_many_mut(
            [
                state_ty,
                result_ty,
                step,
                initial,
                transition,
                accessibility,
                transition_equality,
            ],
            action,
            order,
        ),
        SExp::SetStepMatch {
            state_ty,
            result_ty,
            motive,
            on_continue,
            on_finish,
        } => walk_many_mut(
            [state_ty, result_ty, motive, on_continue, on_finish],
            action,
            order,
        ),
        SExp::ProgramStepMatch {
            state_ty,
            result_ty,
            computation_ty,
            on_continue,
            on_finish,
            scrutinee,
        } => walk_many_mut(
            [
                state_ty,
                result_ty,
                computation_ty,
                on_continue,
                on_finish,
                scrutinee,
            ],
            action,
            order,
        ),
        SExp::RecordTypeCtor {
            parameters, fields, ..
        } => {
            for parameter in parameters {
                walk_sexp_order(parameter, action, order);
            }
            for (_, field) in fields {
                walk_sexp_order(field, action, order);
            }
        }
        SExp::SubSet { set, predicate, .. } => {
            walk_sexp_order(set, action, order);
            walk_sexp_order(predicate, action, order);
        }
        SExp::Choice {
            set,
            existence,
            uniqueness,
        } => walk_many_mut([set, existence, uniqueness], action, order),
        SExp::TransportEq {
            ty,
            index,
            family,
            base,
            ..
        } => walk_many_mut([ty, index, family, base], action, order),
        SExp::IdElim {
            left,
            right,
            ty,
            family,
            base,
            equality,
            ..
        } => walk_many_mut([left, right, ty, family, base, equality], action, order),
        SExp::AxiomSetExt {
            left,
            right,
            left_to_right,
            right_to_left,
        } => walk_many_mut([left, right, left_to_right, right_to_left], action, order),
        SExp::AxiomFunExt {
            left,
            right,
            pointwise,
        } => walk_many_mut([left, right, pointwise], action, order),
        SExp::AxiomClassicalIndefiniteChoice {
            domain,
            family,
            inhabited,
        } => walk_many_mut([domain, family, inhabited], action, order),
        SExp::ChoiceEq {
            set,
            element,
            existence,
            uniqueness,
        } => walk_many_mut([set, element, existence, uniqueness], action, order),
        SExp::Block(block) | SExp::Program(block) => {
            for statement in &mut block.statements {
                walk_statement_mut(statement, action, order);
            }
            walk_sexp_order(&mut block.result, action, order);
        }
    }
    if matches!(order, WalkOrder::Post) {
        action(exp);
    }
}

fn walk_many_mut<const N: usize>(
    exps: [&mut Box<SExp>; N],
    action: &mut impl FnMut(&mut SExp) -> bool,
    order: WalkOrder,
) {
    for exp in exps {
        walk_sexp_order(exp, action, order);
    }
}

fn walk_macro_exps_mut(
    tokens: &mut [MacroExp],
    action: &mut impl FnMut(&mut SExp) -> bool,
    order: WalkOrder,
) {
    for token in tokens {
        match token {
            MacroExp::RawExp(exp) => walk_sexp_order(exp, action, order),
            MacroExp::Seq(tokens) => walk_macro_exps_mut(tokens, action, order),
            MacroExp::Tok(_)
            | MacroExp::Quoted(_)
            | MacroExp::TemplateName(_)
            | MacroExp::TokenParameter(_)
            | MacroExp::Splice(_) => {}
        }
    }
}

fn walk_bind_mut(bind: &mut Bind, action: &mut impl FnMut(&mut SExp) -> bool, order: WalkOrder) {
    match bind {
        Bind::Named(bind) => walk_sexp_order(&mut bind.ty, action, order),
        Bind::Subset { ty, predicate, .. } | Bind::SubsetWithProof { ty, predicate, .. } => {
            walk_sexp_order(ty, action, order);
            walk_sexp_order(predicate, action, order);
        }
    }
}

fn walk_statement_mut(
    statement: &mut Statement,
    action: &mut impl FnMut(&mut SExp) -> bool,
    order: WalkOrder,
) {
    match statement {
        Statement::Fun(binds) => {
            for bind in binds {
                walk_sexp_order(&mut bind.ty, action, order);
            }
        }
        Statement::Let { ty, body, .. } => {
            walk_sexp_order(ty, action, order);
            walk_sexp_order(body, action, order);
        }
        Statement::Bind {
            ty, computation, ..
        } => {
            walk_sexp_order(ty, action, order);
            walk_sexp_order(computation, action, order);
        }
        Statement::Sufficient { map, map_ty } => {
            walk_sexp_order(map, action, order);
            walk_sexp_order(map_ty, action, order);
        }
        Statement::TakeFrom { ty, existence, .. } => {
            walk_sexp_order(ty, action, order);
            walk_sexp_order(existence, action, order);
        }
    }
}
