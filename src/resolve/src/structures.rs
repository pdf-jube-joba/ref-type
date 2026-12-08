//! Structure signatures share the module telescope checker, while their
//! public bindings denote frontend declarations rather than kernel terms.
use super::*;
use std::borrow::Borrow;

#[path = "structures/declarations.rs"]
mod declarations;
#[path = "structures/existence.rs"]
mod existence;
#[path = "structures/normalization.rs"]
mod normalization;
#[path = "structures/parameters.rs"]
mod parameters;
#[cfg(test)]
#[path = "structures/tests.rs"]
mod tests;

#[derive(artifact::Relocate, serde::Serialize, serde::Deserialize, Clone)]
pub(super) struct Structure {
    pub ambient: HashMap<BindingId, SExp>,
    pub parameters: Vec<RightBind>,
    pub inputs: Vec<Input>,
    pub checks: Vec<(SExp, SExp)>,
    pub fields: Vec<(Identifier, SExp, Option<SExp>)>,
}

#[derive(artifact::Relocate, serde::Serialize, serde::Deserialize, Clone)]
pub(super) struct ParameterSignature {
    pub parameters: Vec<RightBind>,
    pub inputs: Vec<Input>,
    pub checks: Vec<(SExp, SExp)>,
}

#[derive(artifact::Relocate, serde::Serialize, serde::Deserialize, Clone)]
pub(super) struct Value {
    pub arguments: HashMap<BindingId, SExp>,
    pub signature: BindingId,
    pub parameters: Vec<RightBind>,
    pub fields: Vec<(String, SExp)>,
    pub inputs: Vec<Input>,
    pub checks: Vec<(SExp, SExp)>,
}

#[derive(artifact::Relocate, serde::Serialize, serde::Deserialize, Clone)]
pub(super) struct Definition {
    pub parameters: Vec<RightBind>,
    pub inputs: Vec<Input>,
    pub ty: SExp,
    pub body: SExp,
}

#[derive(artifact::Relocate, serde::Serialize, serde::Deserialize, Clone)]
pub(super) struct Input {
    pub binding: BindingId,
    pub callback_parameters: Vec<RightBind>,
    pub arguments: HashMap<BindingId, SExp>,
    pub name: String,
    pub callback: bool,
    pub signature: Option<BindingId>,
    pub fields: Vec<String>,
    pub computation: bool,
    #[serde(serialize_with = "artifact::canonical::serialize_set")]
    pub thunks: HashSet<String>,
}

fn application_head(mut expression: &SExp) -> &SExp {
    while let SExp::App { func, .. } = expression {
        expression = func;
    }
    expression
}

fn application_arguments(mut expression: &SExp) -> Vec<&SExp> {
    let mut arguments = Vec::new();
    while let SExp::App { func, arg } = expression {
        arguments.push(arg.as_ref());
        expression = func;
    }
    arguments.reverse();
    arguments
}

pub(super) fn variable(name: Identifier) -> SExp {
    SExp::AccessPath {
        access: LocalAccess::Current {
            span: SourceSpan::default(),
            access: name,
        },
        parameters: Vec::new(),
    }
}

fn ordered_arguments(values: &HashMap<BindingId, SExp>) -> Vec<(BindingId, SExp)> {
    let mut values: Vec<_> = values
        .iter()
        .map(|(id, value)| (*id, value.clone()))
        .collect();
    values.sort_by_key(|(id, _)| *id);
    values
}

pub(in crate::resolver) fn substitute<T: Borrow<SExp>>(
    expression: &SExp,
    values: &HashMap<BindingId, T>,
) -> SExp {
    let mut expression = expression.clone();
    substitute_in_place(&mut expression, values);
    expression
}

pub(in crate::resolver) fn specialize_shared<T: Borrow<SExp>>(
    expression: &Arc<SExp>,
    values: &HashMap<BindingId, T>,
    remapping: &ModuleMap,
) -> Arc<SExp> {
    if values.is_empty() && remapping.is_empty() {
        return expression.clone();
    }
    let mut result = (**expression).clone();
    // Existing arguments can refer to another namespace in the same imported
    // graph. Remap those references before inserting the caller's arguments.
    let remapped = remap_modules(&mut result, remapping);
    if substitute_in_place(&mut result, values) || remapped {
        Arc::new(result)
    } else {
        expression.clone()
    }
}

pub(in crate::resolver) fn substitute_in_place<T: Borrow<SExp>>(
    expression: &mut SExp,
    values: &HashMap<BindingId, T>,
) -> bool {
    if values.is_empty() {
        return false;
    }
    let mut changed = false;
    macros::walk_sexp_control(expression, &mut |node| {
        let replaced = substitute_node(node, values);
        changed |= replaced;
        !replaced
    });
    changed
}

fn substitute_node<T: Borrow<SExp>>(node: &mut SExp, values: &HashMap<BindingId, T>) -> bool {
    if let SExp::ProgramValueReference {
        access: LocalAccess::Current { access, .. } | LocalAccess::Resolved { access, .. },
    } = node
        && let Some(value) = access.1.and_then(|id| values.get(&id)).map(Borrow::borrow)
    {
        *node = value.clone();
        return true;
    }
    if let SExp::AccessPath {
        access: LocalAccess::Current { access, .. } | LocalAccess::Resolved { access, .. },
        parameters,
    } = node
        && parameters.is_empty()
        && let Some(value) = access.1.and_then(|id| values.get(&id)).map(Borrow::borrow)
    {
        *node = if access.as_str().ends_with('^') {
            SExp::ReflectTerm {
                expression: Box::new(value.clone()),
            }
        } else {
            value.clone()
        };
        return true;
    }
    false
}

pub(in crate::resolver) fn remap_modules(expression: &mut SExp, remapping: &ModuleMap) -> bool {
    let mut changed = false;
    macros::walk_sexp_mut(expression, &mut |node| {
        changed |= remap_module_node(node, remapping);
    });
    changed
}

fn remap_module_node(node: &mut SExp, remapping: &ModuleMap) -> bool {
    let mut changed = false;
    let path = match node {
        SExp::ModuleInstance { path, .. } => Some(path),
        SExp::AccessPath {
            access: LocalAccess::Instantiated { path, .. },
            ..
        }
        | SExp::ProgramValueReference {
            access: LocalAccess::Instantiated { path, .. },
        }
        | SExp::RecordTypeCtor {
            access: LocalAccess::Instantiated { path, .. },
            ..
        }
        | SExp::IndCase {
            path: LocalAccess::Instantiated { path, .. },
            ..
        }
        | SExp::ProgramCase {
            path: LocalAccess::Instantiated { path, .. },
            ..
        } => Some(path),
        _ => None,
    };
    if let Some(path) = path
        && let ModuleInstantiatePath::FromModule { module, .. } = path.as_mut()
    {
        let target = remapping.get(module).copied().unwrap_or(*module);
        changed |= *module != target;
        *module = target;
    }
    let module = match node {
        SExp::ProgramValueReference {
            access: LocalAccess::Resolved { module, .. },
        }
        | SExp::AccessPath {
            access: LocalAccess::Resolved { module, .. },
            ..
        }
        | SExp::RecordTypeCtor {
            access: LocalAccess::Resolved { module, .. },
            ..
        }
        | SExp::IndCase {
            path: LocalAccess::Resolved { module, .. },
            ..
        }
        | SExp::ProgramCase {
            path: LocalAccess::Resolved { module, .. },
            ..
        } => Some(module),
        _ => None,
    };
    if let Some(module) = module {
        let target = remapping.get(module).copied().unwrap_or(*module);
        changed |= *module != target;
        *module = target;
    }
    changed
}

fn abstract_parameters(parameters: &[RightBind], mut expression: SExp) -> SExp {
    for bind in parameters.iter().rev() {
        expression = SExp::Lam {
            bind: Bind::Named(bind.clone()),
            body: Box::new(expression),
        };
    }
    let local_ids: HashSet<_> = parameters
        .iter()
        .flat_map(|bind| bind.vars.iter())
        .filter_map(|name| name.1)
        .collect();
    if local_ids.is_empty() {
        return expression;
    }
    macros::walk_sexp_mut(&mut expression, &mut |node| {
        if let SExp::AccessPath { access, .. } | SExp::ProgramValueReference { access } = node
            && let LocalAccess::Resolved {
                access: name, span, ..
            } = access
            && name.1.is_some_and(|id| local_ids.contains(&id))
        {
            *access = LocalAccess::Current {
                access: name.clone(),
                span: *span,
            };
        }
    });
    expression
}

fn computation_type(ty: &SExp) -> bool {
    matches!(
        ty,
        SExp::ReturnType { .. } | SExp::ComputationFunction { .. }
    )
}
fn thunk(value: SExp) -> SExp {
    SExp::Thunk {
        computation: Box::new(value),
    }
}
fn force_reference(name: Identifier) -> SExp {
    SExp::Force {
        value: Box::new(SExp::ProgramValueReference {
            access: LocalAccess::Current {
                access: name,
                span: SourceSpan::default(),
            },
        }),
    }
}

impl Resolver {
    fn respecialize_front_access<T: Borrow<SExp>>(
        &self,
        access: &LocalAccess,
        substitutions: &HashMap<BindingId, T>,
    ) -> Option<LocalAccess> {
        let LocalAccess::Resolved {
            module,
            access: name,
            span,
            ..
        } = access
        else {
            return None;
        };
        if self.global_bindings.get(&name.1?)?.parameter.is_some()
            || self.structures.contains_key(&name.1?)
        {
            return None;
        }
        let calls = self.front_specialization_path(
            *module,
            substitutions,
            *span,
            !self.structure_values.contains_key(&name.1?),
        )?;
        Some(LocalAccess::Instantiated {
            span: *span,
            path: Box::new(ModuleInstantiatePath::FromRoot { calls }),
            child: name.clone(),
        })
    }

    fn front_specialization_path<T: Borrow<SExp>>(
        &self,
        module: ModuleId,
        substitutions: &HashMap<BindingId, T>,
        span: SourceSpan,
        include_lexical_parameters: bool,
    ) -> Option<Vec<ModuleCall>> {
        let scope = &self.scopes[module.0 as usize];
        let is_identity = |id, value: &SExp| {
            matches!(value,
            SExp::AccessPath {
                access: LocalAccess::Current { access, .. }
                    | LocalAccess::Resolved { access, .. },
                parameters,
            } if parameters.is_empty() && access.1 == Some(id))
        };
        let mut changed = false;
        for argument in scope.substitutions.materialize().values() {
            let mut argument = (**argument).clone();
            macros::walk_sexp_mut(&mut argument, &mut |node| {
                if let SExp::AccessPath {
                    access:
                        LocalAccess::Current { access, .. } | LocalAccess::Resolved { access, .. },
                    parameters,
                } = node
                    && parameters.is_empty()
                    && let Some(id) = access.1
                    && let Some(value) = substitutions.get(&id)
                {
                    changed |= !is_identity(id, value.borrow());
                }
            });
        }
        // Structure values specialize their fields through structure_value.
        // Ordinary references must also expose lexical parameters which have
        // no explicit entry in the selected namespace's argument environment.
        if !changed && include_lexical_parameters {
            let mut ancestor = Some(self.origins.get(&module).copied().unwrap_or(module));
            while let Some(current) = ancestor {
                if let Some(parameters) = self.module_parameters.get(&current) {
                    for name in parameters.iter().flat_map(|bind| &bind.vars) {
                        if let Some(id) = name.1
                            && scope.substitutions.get(&id).is_none()
                            && let Some(value) = substitutions.get(&id)
                        {
                            changed |= !is_identity(id, value.borrow());
                        }
                    }
                }
                ancestor = self.scopes[current.0 as usize].parent;
            }
        }
        if !changed {
            return None;
        }
        let mut current = self.origins.get(&module).copied().unwrap_or(module);
        let mut calls = Vec::new();
        while let Some(parent) = self.scopes[current.0 as usize].parent {
            let declaration = self
                .output
                .get(&current)
                .or_else(|| self.input.get(&current))?;
            let parameters = self
                .module_parameters
                .get(&current)
                .unwrap_or(&declaration.parameters);
            let mut arguments = Vec::new();
            for parameter in parameters {
                for name in &parameter.vars {
                    // Imported aliases may record only their own arguments.
                    // Recover omitted parent arguments from the new environment.
                    let argument = if let Some(argument) = scope.substitutions.get(&name.1?) {
                        self.substitute_front_expression(&argument, substitutions)
                    } else if let Some(argument) = substitutions.get(&name.1?) {
                        // This value already belongs to the caller environment.
                        argument.borrow().clone()
                    } else if self.in_current_module_chain(current) {
                        SExp::AccessPath {
                            access: LocalAccess::Resolved {
                                module: current,
                                access: name.clone(),
                                display: name.0.clone(),
                                span: span,
                            },
                            parameters: Vec::new(),
                        }
                    } else {
                        return None;
                    };
                    arguments.push((name.clone(), argument));
                }
            }
            calls.push((declaration.name.clone(), arguments));
            current = parent;
        }
        calls.reverse();
        Some(calls)
    }

    fn respecialize_front_guard<T: Borrow<SExp>>(
        &self,
        path: &mut ModuleInstantiatePath,
        substitutions: &HashMap<BindingId, T>,
    ) -> bool {
        let ModuleInstantiatePath::FromModule { module, calls } = path else {
            return false;
        };
        let Some(mut prefix) = self.front_specialization_path(
            *module,
            substitutions,
            SourceSpan::default(),
            true,
        ) else {
            return false;
        };
        prefix.append(calls);
        *path = ModuleInstantiatePath::FromRoot { calls: prefix };
        true
    }

    pub(super) fn substitute_front_expression<T: Borrow<SExp>>(
        &self,
        expression: &SExp,
        substitutions: &HashMap<BindingId, T>,
    ) -> SExp {
        let mut expression = expression.clone();
        if substitutions.is_empty() {
            return expression;
        }
        macros::walk_sexp_postorder(&mut expression, &mut |node| {
            if substitute_node(node, substitutions) {
                return;
            }
            if let SExp::AccessPath { access, .. }
            | SExp::RecordTypeCtor { access, .. }
            | SExp::ProgramValueReference { access }
            | SExp::IndCase { path: access, .. }
            | SExp::ProgramCase { path: access, .. } = node
                && let Some(specialized) = self.respecialize_front_access(access, substitutions)
            {
                *access = specialized;
            } else if let SExp::ModuleInstance { path, .. } = node {
                self.respecialize_front_guard(path, substitutions);
            }
        });
        expression
    }

    pub(super) fn front_binding(
        &self,
        access: &LocalAccess,
        locals: &[LocalScope],
    ) -> Option<BindingId> {
        let _cost = timing::costs::Scope::enter("resolve.front-binding");
        if let LocalAccess::Current { access: name, .. }
        | LocalAccess::Resolved { access: name, .. } = access
            && name.1.is_some()
        {
            return name.1;
        }
        if let LocalAccess::Current { access: name, .. } = access
            && let Some(name) = locals.iter().rev().find_map(|s| s.get(name.as_str()))
        {
            return name.1;
        }
        let (module, name, inherit, span) = match access {
            LocalAccess::Current { access, span } => (self.current, access, true, *span),
            LocalAccess::Named {
                access,
                child,
                span,
            } => (
                self.import(self.current, access.as_str())?,
                child,
                false,
                *span,
            ),
            LocalAccess::Resolved { .. } | LocalAccess::Instantiated { .. } => return None,
        };
        let (module, id) = self.find_name(module, name.as_str(), inherit)?;
        self.record_reference(module, id, name.as_str(), span);
        Some(id)
    }

    fn instantiate_front_expression(&mut self, expression: &SExp, access: &LocalAccess) -> SExp {
        let mut resolved = access.clone();
        let module = if self.access(self.current, &mut resolved).is_ok()
            && let LocalAccess::Resolved { module, .. } = resolved
        {
            module
        } else {
            self.current
        };
        let scope = &self.scopes[module.0 as usize];
        let substitutions = scope.substitutions.materialize();
        let remapping = scope.remapping.clone();
        let mut expression = expression.clone();
        if std::env::var("REF_TYPE_DEBUG_FRONT_INSTANTIATION")
            .is_ok_and(|filter| self.path(self.current).join(".").contains(&filter))
        {
            macros::walk_sexp_mut(&mut expression, &mut |node| {
                if let SExp::AccessPath {
                    access: LocalAccess::Instantiated { path, child, .. },
                    ..
                } = node
                    && let ModuleInstantiatePath::FromModule {
                        module: base,
                        calls,
                    } = path.as_ref()
                {
                    eprintln!(
                        "front {} via {resolved:?}: {} {:?}.{} -> {:?}; keys={:?}",
                        self.path(self.current).join("."),
                        self.path(*base).join("."),
                        calls.iter().map(|(n, _)| &n.0).collect::<Vec<_>>(),
                        child.0,
                        remapping
                            .get(base)
                            .map(|id| (id.0, self.path(*id).join("."))),
                        substitutions.keys().collect::<Vec<_>>()
                    );
                }
            });
        }
        // Rewrite the original children first. Caller arguments introduced by
        // substitution or respecialization must not be visited again.
        macros::walk_sexp_postorder(&mut expression, &mut |node| {
            if substitute_node(node, &substitutions) {
                return;
            }
            if let SExp::AccessPath { access, .. }
            | SExp::RecordTypeCtor { access, .. }
            | SExp::ProgramValueReference { access }
            | SExp::IndCase { path: access, .. }
            | SExp::ProgramCase { path: access, .. } = node
                && let Some(specialized) = self.respecialize_front_access(access, &substitutions)
            {
                *access = specialized;
                return;
            }
            if let SExp::ModuleInstance { path, import_name } = node
                && let Some(mut import) =
                    import_name.1.and_then(|id| self.imports.get(&id)).cloned()
            {
                if !self.respecialize_front_guard(path, &substitutions) {
                    if let ModuleInstantiatePath::FromImport {
                        calls, import_name, ..
                    } = path.as_mut()
                        && let Some(base) = import_name.1.and_then(|id| self.imports.get(&id))
                        && let Some(&module) = remapping.get(&base.target)
                    {
                        **path = ModuleInstantiatePath::FromModule {
                            module,
                            calls: std::mem::take(calls),
                        };
                    } else {
                        remap_module_node(node, &remapping);
                    }
                }
                if std::iter::once(&import.target)
                    .chain(import.remapping.iter().map(|(_, target)| target))
                    .any(|id| remapping.get(id).is_some_and(|target| target != id))
                {
                    import.target = remapping
                        .get(&import.target)
                        .copied()
                        .unwrap_or(import.target);
                    for target in import.remapping.values_mut() {
                        *target = remapping.get(target).copied().unwrap_or(*target);
                    }
                    let SExp::ModuleInstance { import_name, .. } = node else {
                        unreachable!()
                    };
                    import_name.1 = None;
                    let binding = self.binding(import_name);
                    Arc::make_mut(&mut self.imports).insert(binding, import);
                }
            } else {
                remap_module_node(node, &remapping);
            }
        });
        expression
    }

    fn expose_namespace_arguments(&self, expression: &mut SExp, bindings: &HashSet<BindingId>) {
        self.expose_unguarded_namespace_arguments(expression, bindings, &HashSet::new());
    }

    fn expose_unguarded_namespace_arguments(
        &self,
        expression: &mut SExp,
        bindings: &HashSet<BindingId>,
        guarded: &HashSet<ModuleId>,
    ) {
        if bindings.is_empty() {
            return;
        }
        // A selected namespace hides its arguments in the resolver's scope.
        // Templates must expose those arguments again so applying a structure
        // family substitutes into the selection as well as its visible fields.
        macros::walk_sexp_control(expression, &mut |node| {
            if let SExp::Checked { checks, body } = node {
                let mut guarded = guarded.clone();
                for (value, ty) in checks {
                    self.expose_unguarded_namespace_arguments(value, bindings, &guarded);
                    self.expose_unguarded_namespace_arguments(ty, bindings, &guarded);
                    if let SExp::ModuleInstance { import_name, .. } = value
                        && let Some(import) = import_name.1.and_then(|id| self.imports.get(&id))
                    {
                        guarded.insert(import.target);
                    }
                }
                // The explicit guard already carries the specialized arguments.
                // Re-exposing its body would resurrect the original selection.
                self.expose_unguarded_namespace_arguments(body, bindings, &guarded);
                return false;
            }
            let access = match node {
                SExp::AccessPath { access, .. }
                | SExp::ProgramValueReference { access }
                | SExp::RecordTypeCtor { access, .. }
                | SExp::IndCase { path: access, .. }
                | SExp::ProgramCase { path: access, .. } => access,
                _ => return true,
            };
            if let LocalAccess::Resolved {
                module,
                access: name,
                span,
                ..
            } = access
                && !guarded.contains(module)
                && let Some(path) = self.module_selections.get(module)
            {
                let mut selection = SExp::ModuleInstance {
                    path: Box::new(path.path()),
                    import_name: Identifier("<selection>".into()),
                };
                let mut depends = false;
                macros::walk_sexp_mut(&mut selection, &mut |node| {
                    if let SExp::AccessPath {
                        access:
                            LocalAccess::Current { access, .. } | LocalAccess::Resolved { access, .. },
                        ..
                    } = node
                    {
                        depends |= access.1.is_some_and(|id| bindings.contains(&id));
                    }
                });
                if !depends {
                    return true;
                }
                let SExp::ModuleInstance { path, .. } = selection else {
                    unreachable!()
                };
                *access = LocalAccess::Instantiated {
                    span: *span,
                    path,
                    child: name.clone(),
                };
            }
            true
        });
    }

    fn instantiate_input(&mut self, input: &mut Input, access: &LocalAccess) {
        for argument in input.arguments.values_mut() {
            *argument = self.instantiate_front_expression(argument, access);
        }
        for bind in &mut input.callback_parameters {
            *bind.ty = self.instantiate_front_expression(&bind.ty, access);
        }
    }

    fn structure_type(
        &mut self,
        expression: &SExp,
        locals: &[LocalScope],
    ) -> Result<Option<(BindingId, Structure, HashMap<BindingId, SExp>)>, Diagnostic> {
        let SExp::AccessPath { access, parameters } = expression else {
            return Ok(None);
        };
        let Some(mut signature) = self
            .front_binding(access, locals)
            .and_then(|id| self.structures.get(&id))
            .cloned()
        else {
            return Ok(None);
        };
        let id = self.front_binding(access, locals).unwrap();
        for input in &mut signature.inputs {
            self.instantiate_input(input, access);
        }
        let bindings = signature
            .parameters
            .iter()
            .flat_map(|bind| &bind.vars)
            .chain(signature.fields.iter().map(|(name, _, _)| name))
            .filter_map(|name| name.1)
            .collect();
        for bind in &mut signature.parameters {
            *bind.ty = self.instantiate_front_expression(&bind.ty, access);
        }
        for (_, ty, default) in &mut signature.fields {
            *ty = self.instantiate_front_expression(ty, access);
            if let Some(body) = default {
                *body = self.instantiate_front_expression(body, access);
            }
        }
        for (value, ty) in &mut signature.checks {
            *value = self.instantiate_front_expression(value, access);
            *ty = self.instantiate_front_expression(ty, access);
        }
        for bind in &mut signature.parameters {
            self.expose_namespace_arguments(&mut bind.ty, &bindings);
        }
        for (_, ty, default) in &mut signature.fields {
            self.expose_namespace_arguments(ty, &bindings);
            if let Some(body) = default {
                self.expose_namespace_arguments(body, &bindings);
            }
        }
        for (value, ty) in &mut signature.checks {
            self.expose_namespace_arguments(value, &bindings);
            self.expose_namespace_arguments(ty, &bindings);
        }
        let (parameters, checks) = self.expand_type_arguments(
            &signature.parameters,
            &signature.inputs,
            parameters,
            access,
            locals,
        )?;
        signature.checks.extend(checks);
        let names = signature
            .parameters
            .iter()
            .flat_map(|b| &b.vars)
            .collect::<Vec<_>>();
        let mut substitutions: HashMap<_, _> = names
            .into_iter()
            .zip(parameters)
            .map(|(n, v)| (n.1.unwrap(), v))
            .collect();
        for (id, expression) in &signature.ambient {
            substitutions.insert(*id, self.instantiate_front_expression(expression, access));
        }
        Ok(Some((id, signature, substitutions)))
    }

    fn bind_structure_field(
        &mut self,
        field: BindingId,
        value: SExp,
        substitutions: &mut HashMap<BindingId, SExp>,
    ) -> Result<(), Diagnostic> {
        if self.structure_values.contains_key(&field)
            && let Some(actual) = self.structure_value(&value, &[])?
        {
            for (name, expression) in &self.structure_values[&field].fields {
                if let SExp::AccessPath {
                    access: LocalAccess::Current { access, .. },
                    ..
                } = expression
                    && let Some(id) = access.1
                    && let Some((_, expression)) =
                        actual.fields.iter().find(|(path, _)| path == name)
                {
                    substitutions.insert(id, expression.clone());
                }
                if let SExp::Force { value } = expression
                    && let SExp::ProgramValueReference {
                        access: LocalAccess::Current { access, .. },
                    } = value.as_ref()
                    && let Some(id) = access.1
                    && let Some((_, expression)) =
                        actual.fields.iter().find(|(path, _)| path == name)
                {
                    substitutions.insert(id, thunk(expression.clone()));
                }
            }
        }
        substitutions.insert(
            field,
            if self.computation_bindings.contains(&field) {
                thunk(value)
            } else {
                value
            },
        );
        Ok(())
    }

    fn signature_checks(
        &self,
        shape: &Structure,
        arguments: &HashMap<BindingId, SExp>,
    ) -> Vec<(SExp, SExp)> {
        shape
            .parameters
            .iter()
            .flat_map(|bind| {
                bind.vars.iter().map(|name| {
                    (
                        arguments[&name.1.unwrap()].clone(),
                        self.substitute_front_expression(&bind.ty, arguments),
                    )
                })
            })
            .chain(shape.checks.iter().map(|(value, ty)| {
                (
                    self.substitute_front_expression(value, arguments),
                    self.substitute_front_expression(ty, arguments),
                )
            }))
            .collect()
    }

    fn structure_value(
        &mut self,
        expression: &SExp,
        locals: &[LocalScope],
    ) -> Result<Option<Value>, Diagnostic> {
        // Inline module selection preserves argument checks around its value.
        // A structure still denotes its fields inside that wrapper; retain all
        // guards so declaration compilation checks the selected instance too.
        if let SExp::Checked { checks, body } = expression {
            let mut value = self.structure_value(body, locals)?;
            if let Some(value) = &mut value {
                value.checks.extend(checks.iter().cloned());
            }
            return Ok(value);
        }
        let projection = match expression {
            SExp::InferredProjection { value, field, .. } => Some(((**value).clone(), field)),
            SExp::MemberAccess {
                base,
                field,
                parameters,
                ..
            } if parameters.is_empty() => Some(((**base).clone(), field)),
            _ => None,
        };
        if let Some((base, field)) = projection
            && let Some(value) = self.structure_value(&base, locals)?
            && let Some((_, field_value)) = value
                .fields
                .iter()
                .find(|(name, _)| name == field.as_str().trim_end_matches('^'))
        {
            let mut result = self.structure_value(field_value, locals)?;
            if let Some(result) = &mut result {
                result.checks.extend(value.checks);
            }
            return Ok(result);
        }
        let head = application_head(expression);
        if let SExp::AccessPath { access, parameters } = head
            && let Some(id) = self.front_binding(access, locals)
            && let Some(template) = self.structure_values.get(&id)
        {
            let mut template = template.clone();
            for input in &mut template.inputs {
                self.instantiate_input(input, access);
            }
            for expression in template.arguments.values_mut() {
                *expression = self.instantiate_front_expression(expression, access);
            }
            for bind in &mut template.parameters {
                *bind.ty = self.instantiate_front_expression(&bind.ty, access);
            }
            for (_, expression) in &mut template.fields {
                *expression = self.instantiate_front_expression(expression, access);
            }
            for (value, ty) in &mut template.checks {
                *value = self.instantiate_front_expression(value, access);
                *ty = self.instantiate_front_expression(ty, access);
            }
            let bindings = template
                .parameters
                .iter()
                .flat_map(|bind| &bind.vars)
                .filter_map(|name| name.1)
                .collect();
            for expression in template.arguments.values_mut() {
                self.expose_namespace_arguments(expression, &bindings);
            }
            for bind in &mut template.parameters {
                self.expose_namespace_arguments(&mut bind.ty, &bindings);
            }
            for (_, expression) in &mut template.fields {
                self.expose_namespace_arguments(expression, &bindings);
            }
            for (value, ty) in &mut template.checks {
                self.expose_namespace_arguments(value, &bindings);
                self.expose_namespace_arguments(ty, &bindings);
            }
            let mut supplied = parameters.clone();
            supplied.extend(application_arguments(expression).into_iter().cloned());
            if supplied.len() > template.inputs.len() {
                return Err(self.error(crate::error::Error::Invalid(
                    crate::error::Invalid::StructureDeclarationArgumentCountMismatch,
                )));
            }
            let supplied_count = supplied.len();
            let mut actual = Vec::new();
            let mut checks = Vec::new();
            let mut substitutions = HashMap::new();
            for (input, argument) in template.inputs.iter().zip(supplied) {
                if input.signature.is_some() {
                    let (fields, guards) = self.callback_arguments(input, &argument, locals)?;
                    checks.extend(guards);
                    actual.extend(fields);
                    self.bind_structure_field(input.binding, argument, &mut substitutions)?;
                } else {
                    actual.push(if input.computation {
                        thunk(argument)
                    } else {
                        argument
                    });
                }
            }
            let consumed = actual.len();
            for (bind, value) in template.parameters.iter().zip(actual) {
                let ty = self.substitute_front_expression(&bind.ty, &substitutions);
                checks.push((value.clone(), ty));
                substitutions.insert(bind.vars[0].1.unwrap(), value);
            }
            checks = checks
                .into_iter()
                .map(|(value, ty)| {
                    (
                        self.substitute_front_expression(&value, &substitutions),
                        self.substitute_front_expression(&ty, &substitutions),
                    )
                })
                .collect();
            checks.extend(template.checks.iter().map(|(value, ty)| {
                (
                    self.substitute_front_expression(value, &substitutions),
                    self.substitute_front_expression(ty, &substitutions),
                )
            }));
            return Ok(Some(Value {
                arguments: template
                    .arguments
                    .iter()
                    .map(|(id, expression)| {
                        (
                            *id,
                            self.substitute_front_expression(expression, &substitutions),
                        )
                    })
                    .collect(),
                signature: template.signature,
                parameters: template
                    .parameters
                    .iter()
                    .skip(consumed)
                    .map(|bind| RightBind {
                        vars: bind.vars.clone(),
                        ty: Box::new(self.substitute_front_expression(&bind.ty, &substitutions)),
                    })
                    .collect(),
                inputs: template.inputs.into_iter().skip(supplied_count).collect(),
                checks,
                fields: template
                    .fields
                    .iter()
                    .map(|(name, value)| {
                        (
                            name.clone(),
                            self.substitute_front_expression(value, &substitutions),
                        )
                    })
                    .collect(),
            }));
        }
        match expression {
            SExp::RecordTypeCtor {
                access,
                parameters,
                fields,
            } => {
                let ty = SExp::AccessPath {
                    access: access.clone(),
                    parameters: parameters.clone(),
                };
                let Some((signature, shape, mut substitutions)) =
                    self.structure_type(&ty, locals)?
                else {
                    return Ok(None);
                };
                let mut supplied = HashMap::new();
                for (name, value) in fields {
                    if supplied.insert(name.0.clone(), value.clone()).is_some() {
                        return Err(self.error(crate::error::Error::DuplicateStructureField {
                            name: (name.0).to_owned(),
                        }));
                    }
                }
                let mut result = Vec::new();
                let mut checks = self.signature_checks(&shape, &substitutions);
                for (name, ty, default) in &shape.fields {
                    let value = supplied
                        .remove(&name.0)
                        .or_else(|| {
                            default
                                .as_ref()
                                .map(|v| self.substitute_front_expression(v, &substitutions))
                        })
                        .ok_or_else(|| {
                            self.error(crate::error::Error::MissingStructureField {
                                name: (name.0).to_owned(),
                            })
                        })?;
                    let expected = self.substitute_front_expression(ty, &substitutions);
                    if let Some((signature, _, _)) = self.structure_type(&expected, locals)? {
                        let nested = self
                            .structure_value(&value, locals)?
                            .filter(|value| value.signature == signature)
                            .ok_or_else(|| {
                                self.error(crate::error::Error::Invalid(crate::error::Invalid::NestedFieldDoesNotSatisfyStructureSignature))
                            })?;
                        checks.extend(nested.checks);
                        for (id, expected) in
                            ordered_arguments(&self.structure_type(&expected, locals)?.unwrap().2)
                        {
                            if let Some(actual) = nested.arguments.get(&id) {
                                checks.push((
                                    actual.clone(),
                                    SExp::ConversionTarget {
                                        expression: Box::new(expected),
                                    },
                                ));
                            }
                        }
                        result.extend(nested.fields.into_iter().map(|(path, expression)| {
                            (format!("{}.{}", name.0, path), expression)
                        }));
                    } else {
                        checks.push((value.clone(), expected));
                    }
                    let value = if self
                        .structure_type(
                            &self.substitute_front_expression(ty, &substitutions),
                            locals,
                        )?
                        .is_some()
                        || matches!(ty, SExp::ValueType)
                    {
                        value
                    } else {
                        let expected = checks.last().unwrap().1.clone();
                        SExp::Ascribe {
                            term: Box::new(value),
                            ty: Box::new(expected),
                        }
                    };
                    self.bind_structure_field(name.1.unwrap(), value.clone(), &mut substitutions)?;
                    result.push((name.0.clone(), value));
                }
                if !supplied.is_empty() {
                    return Err(self.error(crate::error::Error::Invalid(
                        crate::error::Invalid::UnknownStructureField,
                    )));
                }
                Ok(Some(Value {
                    arguments: self.structure_type(&ty, locals)?.unwrap().2,
                    signature,
                    parameters: Vec::new(),
                    fields: result,
                    inputs: Vec::new(),
                    checks,
                }))
            }
            _ => Ok(None),
        }
    }
}
