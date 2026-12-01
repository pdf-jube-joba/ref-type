//! Contextual metavariables and transactional unification on shared PTS terms.
use crate::{calculus::*, environment::Environment, syntax::*};
use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::Rc;

pub use crate::error::{Error, TypeMismatch};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct OriginId(pub u64);

#[derive(Debug, Clone)]
pub struct Entry {
    pub origin: Option<OriginId>,
    pub context: Context,
    pub expected: Option<Expression>,
    pub assignment: Option<Expression>,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Constraint {
    Equal {
        context: Rc<[Binding]>,
        left: Expression,
        right: Expression,
    },
    HasType {
        context: Rc<[Binding]>,
        term: Expression,
        expected: Expression,
    },
    IsSort {
        context: Rc<[Binding]>,
        term: Expression,
    },
    Validate {
        context: Rc<[Binding]>,
        term: Expression,
        expected: Option<Expression>,
    },
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    Solved,
    Blocked,
}
#[derive(Debug, Clone)]
pub struct Snapshot {
    session: u64,
    revision: u64,
    history_len: usize,
    discharged_len: usize,
    entries: Vec<Option<Entry>>,
    constraints: Vec<Constraint>,
}
#[derive(Debug, Default)]
struct SolvedExpressions {
    arena: Option<ArenaGeneration>,
    entries: crate::sharing::Cache<Expression, (), 4096>,
}

#[derive(Debug)]
pub struct MetaContext {
    solved: std::cell::RefCell<SolvedExpressions>,
    session: u64,
    history: Vec<Constraint>,
    recorded: FxHashSet<Constraint>,
    discharged: FxHashSet<Constraint>,
    discharge_log: Vec<Constraint>,
    entries: Vec<Option<Entry>>,
    constraints: Vec<Constraint>,
    revision: u64,
    zonked: std::cell::RefCell<FxHashMap<Expression, Expression>>,
    pub(crate) inferred: FxHashMap<(crate::sharing::ContextId, Expression), Expression>,
}
impl Default for MetaContext {
    fn default() -> Self {
        Self {
            session: crate::ids::fresh_identity(),
            entries: Vec::new(),
            history: Vec::new(),
            recorded: FxHashSet::default(),
            discharged: FxHashSet::default(),
            discharge_log: Vec::new(),
            constraints: Vec::new(),
            revision: 0,
            zonked: Default::default(),
            solved: Default::default(),
            inferred: Default::default(),
        }
    }
}
impl MetaContext {
    /// Retain solutions for diagnostic zonking without copying solver work or caches.
    pub fn diagnostic_snapshot(&self) -> Self {
        Self {
            session: self.session,
            entries: self.entries.clone(),
            revision: self.revision,
            ..Self::default()
        }
    }
    pub fn new() -> Self {
        Self::default()
    }
    fn changed(&mut self) {
        self.revision += 1;
        self.clear_caches();
    }
    fn clear_caches(&mut self) {
        self.solved.get_mut().entries.clear();
        self.zonked.get_mut().clear();
        self.inferred.clear();
    }
    pub fn history(&self) -> &[Constraint] {
        &self.history
    }
    pub fn is_discharged(&self, constraint: &Constraint) -> bool {
        self.discharged.contains(constraint)
    }
    fn discharge(&mut self, constraint: Constraint) {
        if self.discharged.insert(constraint.clone()) {
            self.discharge_log.push(constraint);
        }
    }
    fn record(&mut self, constraint: Constraint) {
        if self.recorded.insert(constraint.clone()) {
            self.history.push(constraint);
        }
    }
    pub(crate) fn roots(&self) -> Vec<Expression> {
        let mut roots = vec![];
        for entry in self.entries.iter().flatten() {
            roots.extend(entry.context.iter().map(|b| b.ty));
            roots.extend(entry.expected);
            roots.extend(entry.assignment);
        }
        for constraint in self.constraints.iter().chain(&self.history) {
            match constraint {
                Constraint::Equal {
                    context,
                    left,
                    right,
                } => {
                    roots.extend(context.iter().map(|b| b.ty));
                    roots.extend([*left, *right]);
                }
                Constraint::HasType {
                    context,
                    term,
                    expected,
                } => {
                    roots.extend(context.iter().map(|b| b.ty));
                    roots.extend([*term, *expected]);
                }
                Constraint::Validate {
                    context,
                    term,
                    expected,
                } => {
                    roots.extend(context.iter().map(|b| b.ty));
                    roots.push(*term);
                    roots.extend(*expected);
                }
                Constraint::IsSort { context, term } => {
                    roots.extend(context.iter().map(|b| b.ty));
                    roots.push(*term);
                }
            }
        }
        roots
    }
    pub(crate) fn retain_caches(&mut self, arena: &Arena, contexts: usize) {
        self.zonked
            .get_mut()
            .retain(|key, value| arena.is_live(*key) && arena.is_live(*value));
        self.inferred.retain(|(context, key), value| {
            context.within(contexts) && arena.is_live(*key) && arena.is_live(*value)
        });
    }
    pub fn entries(&self) -> impl Iterator<Item = (MetaId, &Entry)> {
        self.entries
            .iter()
            .enumerate()
            .filter_map(|(index, entry)| {
                entry.as_ref().map(|entry| {
                    (
                        MetaId {
                            session: self.session,
                            index: index as u32,
                        },
                        entry,
                    )
                })
            })
    }
    pub fn entry(&self, id: MetaId) -> Result<&Entry, Error> {
        if id.session != self.session {
            return Err(Error::InvalidMeta(id));
        }
        self.entries
            .get(id.index as usize)
            .and_then(Option::as_ref)
            .ok_or(Error::InvalidMeta(id))
    }
    pub fn fresh(
        &mut self,
        arena: &Arena,
        context: Context,
        expected: Option<Expression>,
    ) -> Expression {
        let id = MetaId {
            session: self.session,
            index: u32::try_from(self.entries.len()).expect("metavariable arena exhausted"),
        };
        let arguments = (0..context.len())
            .rev()
            .map(|index| arena.bound(index))
            .collect();
        self.entries.push(Some(Entry {
            origin: None,
            context,
            expected,
            assignment: None,
        }));
        arena.alloc(Node::Meta { id, arguments })
    }
    pub fn set_origin(&mut self, id: MetaId, origin: OriginId) -> Result<(), Error> {
        self.entry(id)?;
        self.entries[id.index as usize].as_mut().unwrap().origin = Some(origin);
        Ok(())
    }
    pub fn constraint_origins(
        &self,
        arena: &Arena,
        constraint: &Constraint,
    ) -> Result<Vec<OriginId>, Error> {
        let mut origins = self
            .dependencies(arena, constraint)?
            .into_iter()
            .filter_map(|(id, _, _)| self.entry(id).ok().and_then(|e| e.origin))
            .collect::<Vec<_>>();
        origins.sort_by_key(|id| id.0);
        origins.dedup();
        Ok(origins)
    }
    fn dependencies(
        &self,
        arena: &Arena,
        constraint: &Constraint,
    ) -> Result<Vec<(MetaId, Option<Expression>, Option<Expression>)>, Error> {
        let (context, mut pending) = match constraint {
            Constraint::Equal {
                context,
                left,
                right,
            } => (context, vec![*left, *right]),
            Constraint::HasType {
                context,
                term,
                expected,
            } => (context, vec![*term, *expected]),
            Constraint::Validate {
                context,
                term,
                expected,
            } => (context, std::iter::once(*term).chain(*expected).collect()),
            Constraint::IsSort { context, term } => (context, vec![*term]),
        };
        pending.extend(context.iter().map(|b| b.ty));
        let mut seen = FxHashSet::default();
        let mut ids = FxHashSet::default();
        let mut result = vec![];
        while let Some(e) = pending.pop() {
            if !arena.contains_meta(e) || !seen.insert(e) {
                continue;
            }
            if let Node::Meta { id, .. } = arena.get(e)
                && ids.insert(id)
            {
                let entry = self.entry(id)?;
                result.push((id, entry.expected, entry.assignment));
                pending.extend(entry.expected);
                pending.extend(entry.assignment);
                pending.extend(entry.context.iter().map(|b| b.ty));
            }
            pending.extend(arena.children(e).into_iter().map(|(e, _)| e));
        }
        result.sort_by_key(|(id, _, _)| id.index);
        Ok(result)
    }
    pub fn snapshot(&self) -> Snapshot {
        Snapshot {
            session: self.session,
            revision: self.revision,
            history_len: self.history.len(),
            discharged_len: self.discharge_log.len(),
            entries: self.entries.clone(),
            constraints: self.constraints.clone(),
        }
    }
    /// Restrict a contextual hole to the shared outer prefix of two scopes.
    pub fn restrict(
        &mut self,
        env: &Environment,
        id: MetaId,
        keep: usize,
    ) -> Result<Expression, Error> {
        let entry = self.entry(id)?.clone();
        if keep > entry.context.len() {
            return Err(crate::error::Error::InvalidMetavariableScopeRestriction);
        }
        let removed = entry.context.len() - keep;
        let arguments = (removed..entry.context.len())
            .rev()
            .map(|i| env.arena.bound(i))
            .collect::<Vec<_>>();
        let strengthen = |e| {
            abstract_pattern(&env.arena, e, &arguments)
                .map_err(|_| Error::EscapingSharedVariable)?
                .ok_or_else(|| Error::EscapingSharedVariable)
        };
        let expected = entry.expected.map(strengthen).transpose()?;
        let assignment = entry.assignment.map(strengthen).transpose()?;
        let fresh = self.fresh(&env.arena, entry.context[..keep].to_vec(), expected);
        let Node::Meta { id: next, .. } = env.arena.get(fresh) else {
            unreachable!()
        };
        let restricted = self.entries[next.index as usize].as_mut().unwrap();
        restricted.assignment = assignment;
        restricted.origin = entry.origin;
        self.entries[id.index as usize].as_mut().unwrap().assignment =
            Some(env.arena.alloc(Node::Meta {
                id: next,
                arguments,
            }));
        self.changed();
        Ok(fresh)
    }
    pub fn rollback(&mut self, snapshot: Snapshot) -> Result<(), Error> {
        if snapshot.session != self.session {
            return Err(crate::error::Error::SnapshotBelongsToADifferentMetavariableSession);
        }
        let len = self.entries.len().max(snapshot.entries.len());
        self.entries = snapshot.entries;
        self.entries.resize_with(len, || None);
        self.constraints = snapshot.constraints;
        self.revision = snapshot.revision;
        for constraint in self.discharge_log.drain(snapshot.discharged_len..) {
            self.discharged.remove(&constraint);
        }
        for constraint in self.history.drain(snapshot.history_len..) {
            self.recorded.remove(&constraint);
        }
        self.clear_caches();
        Ok(())
    }
    pub fn constrain(&mut self, constraint: Constraint) {
        self.record(constraint.clone());
        if !self.constraints.contains(&constraint) {
            self.constraints.push(constraint);
        }
    }
    pub fn constraints(&self) -> &[Constraint] {
        &self.constraints
    }

    pub fn zonk(&self, arena: &Arena, e: Expression) -> Result<Expression, Error> {
        fn visit(
            metas: &MetaContext,
            arena: &Arena,
            e: Expression,
            cache: &mut FxHashMap<Expression, Expression>,
            active: &mut FxHashSet<MetaId>,
        ) -> Result<Expression, Error> {
            if !arena.contains_meta(e) {
                return Ok(e);
            }
            if let Some(&e) = cache.get(&e) {
                return Ok(e);
            }
            let mapped =
                arena.map_children(e, |child, _| visit(metas, arena, child, cache, active))?;
            let result = if let Node::Meta { id, arguments } = arena.get(mapped) {
                let entry = metas.entry(id)?;
                if arguments.len() != entry.context.len() {
                    return Err(crate::error::Error::MetavariableArgumentCountMismatch);
                }
                if let Some(value) = entry.assignment {
                    if !active.insert(id) {
                        return Err(crate::error::Error::CyclicMetavariableAssignment);
                    }
                    let value = instantiate(arena, value, &arguments)?;
                    let result = visit(metas, arena, value, cache, active)?;
                    active.remove(&id);
                    result
                } else {
                    mapped
                }
            } else {
                mapped
            };
            cache.insert(e, result);
            Ok(result)
        }
        visit(
            self,
            arena,
            e,
            &mut self.zonked.borrow_mut(),
            &mut FxHashSet::default(),
        )
    }

    pub fn unresolved(
        &self,
        arena: &Arena,
        roots: impl IntoIterator<Item = Expression>,
    ) -> Result<Vec<MetaId>, Error> {
        let mut pending = roots.into_iter().collect::<Vec<_>>();
        let mut solved = self.solved.borrow_mut();
        let generation = arena.generation();
        if solved.arena != Some(generation) {
            solved.entries.clear();
            solved.arena = Some(generation);
        }
        let mut nodes = FxHashSet::default();
        let mut metas = FxHashSet::default();
        let mut lookups = 0;
        let mut hits = 0;
        while let Some(e) = pending.pop() {
            if !arena.contains_meta(e) {
                continue;
            }
            lookups += 1;
            if solved.entries.get(&e).is_some() {
                hits += 1;
                continue;
            }
            if !nodes.insert(e) {
                continue;
            }
            let node = arena.read(e);
            if let Node::Meta { id, .. } = *node {
                let entry = self.entry(id)?;
                if metas.insert(id) {
                    if let Some(ty) = entry.expected {
                        pending.push(ty);
                    }
                    pending.extend(entry.context.iter().map(|b| b.ty));
                    if let Some(value) = entry.assignment {
                        pending.push(value);
                    }
                }
            }
            node.try_for_each_child(|child, _| {
                pending.push(child);
                Ok::<_, Error>(())
            })?;
        }
        timing::costs::count("kernel.unresolved-lookups", || lookups);
        timing::costs::count("kernel.unresolved-hits", || hits);
        let mut ids = metas
            .into_iter()
            .filter(|&id| self.entry(id).is_ok_and(|e| e.assignment.is_none()))
            .collect::<Vec<_>>();
        if ids.is_empty() {
            for expression in nodes {
                solved.entries.insert(expression, ());
            }
        } else {
            ids.sort_by_key(|id| id.index);
        }
        Ok(ids)
    }

    pub fn require_solved(
        &self,
        arena: &Arena,
        roots: impl IntoIterator<Item = Expression>,
    ) -> Result<(), Error> {
        let metas = self.unresolved(arena, roots)?;
        if metas.is_empty() {
            Ok(())
        } else {
            Err(Error::Unresolved {
                metas,
                constraints: 0,
            })
        }
    }

    fn occurs(&self, arena: &Arena, needle: MetaId, expression: Expression) -> Result<bool, Error> {
        let mut terms = vec![expression];
        let mut seen = FxHashSet::default();
        let mut entries = FxHashSet::default();
        while let Some(e) = terms.pop() {
            if !seen.insert(e) {
                continue;
            }
            if let Node::Meta { id, .. } = arena.get(e) {
                if id == needle {
                    return Ok(true);
                }
                if entries.insert(id) {
                    let entry = self.entry(id)?;
                    terms.extend(entry.assignment);
                    terms.extend(entry.expected);
                    terms.extend(entry.context.iter().map(|b| b.ty));
                }
            }
            terms.extend(arena.children(e).into_iter().map(|(child, _)| child));
        }
        Ok(false)
    }

    fn assign(
        &mut self,
        env: &Environment,
        id: MetaId,
        arguments: &[Expression],
        value: Expression,
    ) -> Result<Outcome, Error> {
        if self.occurs(&env.arena, id, value)? {
            if std::env::var_os("REF_TYPE_DEBUG_CONSTRAINTS").is_some() {
                eprintln!("occurs check: {id:?} := {:?}", env.arena.get(value));
            }
            return Err(crate::error::Error::OccursCheck);
        }
        let entry = self.entry(id)?;
        if entry.context.len() != arguments.len() {
            return Err(crate::error::Error::MetavariableArgumentCountMismatch);
        }
        let Some(value) = abstract_pattern(&env.arena, value, arguments)? else {
            return Ok(Outcome::Blocked);
        };
        let entry = self.entries[id.index as usize]
            .as_mut()
            .ok_or(Error::InvalidMeta(id))?;
        entry.assignment = Some(value);
        let context = Rc::from(entry.context.as_slice());
        let expected = entry.expected;
        self.constrain(Constraint::Validate {
            context: Rc::clone(&context),
            term: value,
            expected,
        });
        if let Some(expected) = expected {
            self.constrain(Constraint::HasType {
                context,
                term: value,
                expected,
            });
        }
        self.changed();
        Ok(Outcome::Solved)
    }

    pub fn unify(
        &mut self,
        env: &Environment,
        context: &Context,
        left: Expression,
        right: Expression,
    ) -> Result<Outcome, Error> {
        let _cost = timing::costs::Scope::enter("kernel.meta-unify");
        if !env.arena.contains_meta(left) && !env.arena.contains_meta(right) {
            return if crate::reduction::erased_convertible(env, left, right)? {
                Ok(Outcome::Solved)
            } else {
                Err(rigid_mismatch(env, left, right))
            };
        }
        let equality = Constraint::Equal {
            context: context.as_slice().into(),
            left,
            right,
        };
        self.record(equality.clone());
        let snapshot = self.snapshot();
        match self.unify_inner(env, context, left, right, &mut FxHashSet::default()) {
            Ok(Outcome::Blocked) => {
                self.constrain(equality);
                Ok(Outcome::Blocked)
            }
            Ok(Outcome::Solved) => Ok(Outcome::Solved),
            Err(error) => {
                self.rollback(snapshot)?;
                Err(error)
            }
        }
    }
    fn unify_inner(
        &mut self,
        env: &Environment,
        context: &[Binding],
        left: Expression,
        right: Expression,
        active: &mut FxHashSet<(Expression, Expression)>,
    ) -> Result<Outcome, Error> {
        for term in [left, right] {
            if let Node::Meta { id, arguments } = env.arena.get(term) {
                let declaration = self.entry(id)?.context.clone();
                if declaration.len() != arguments.len() {
                    return Err(crate::error::Error::MetavariableArgumentCountMismatch);
                }
                for (i, binding) in declaration.iter().enumerate() {
                    let expected = instantiate(&env.arena, binding.ty, &arguments[..i])?;
                    self.check(env, context.to_vec(), arguments[i], expected)?;
                }
            }
        }
        let left = self.zonk(&env.arena, left)?;
        let right = self.zonk(&env.arena, right)?;
        if !env.arena.contains_meta(left) && !env.arena.contains_meta(right) {
            return if crate::reduction::erased_convertible(env, left, right)? {
                Ok(Outcome::Solved)
            } else {
                Err(rigid_mismatch(env, left, right))
            };
        }
        if alpha_equal(&env.arena, left, right) {
            return Ok(Outcome::Solved);
        }
        match (env.arena.get(left), env.arena.get(right)) {
            (Node::Meta { id, .. }, Node::Meta { id: other, .. }) if id == other => {}
            (
                Node::Meta { id, arguments },
                Node::Meta {
                    id: other,
                    arguments: other_arguments,
                },
            ) => {
                let left_first = self.entry(id)?.context.len() >= self.entry(other)?.context.len();
                let options = if left_first {
                    [(id, &arguments, right), (other, &other_arguments, left)]
                } else {
                    [(other, &other_arguments, left), (id, &arguments, right)]
                };
                for (id, arguments, value) in options {
                    let snapshot = self.snapshot();
                    match self.assign(env, id, arguments, value) {
                        Ok(Outcome::Solved) => return Ok(Outcome::Solved),
                        Ok(Outcome::Blocked) => self.rollback(snapshot)?,
                        Err(error)
                            if matches!(
                                error.root(),
                                Error::EscapingVariable | Error::OccursCheck
                            ) =>
                        {
                            // Either orientation can be blocked by the other
                            // hole's context; later constraints may resolve it.
                            self.rollback(snapshot)?
                        }
                        Err(error) => {
                            self.rollback(snapshot)?;
                            return Err(error);
                        }
                    }
                }
                return Ok(Outcome::Blocked);
            }
            (Node::Meta { id, arguments }, _) => return self.assign(env, id, &arguments, right),
            (_, Node::Meta { id, arguments }) => return self.assign(env, id, &arguments, left),
            _ => {}
        }
        // Prefer congruence before unfolding; it exposes contextual holes in
        // arguments even when a definition's body eliminates its arguments.
        if skeleton(&env.arena, left) == skeleton(&env.arena, right) {
            let snapshot = self.snapshot();
            let attempt = (|| {
                let mut solved = true;
                for (slot, ((l, ld), (r, rd))) in comparison_children(&env.arena, left)
                    .into_iter()
                    .zip(comparison_children(&env.arena, right))
                    .enumerate()
                {
                    if ld != rd {
                        return Err(Error::IncompatibleBinderStructure);
                    }
                    solved &= self.unify_child(env, context, left, slot, ld, l, r, active)?
                        == Outcome::Solved;
                }
                Ok(solved)
            })();
            match attempt {
                Ok(true) => return Ok(Outcome::Solved),
                // A blocked comparison of application heads does not justify
                // equating their arguments: beta reduction can change the
                // application spine. Discard speculative assignments before
                // comparing the reduced terms.
                Ok(false) | Err(_) => self.rollback(snapshot)?,
            }
        }
        let left = env.erased_head(self.zonk(&env.arena, left)?)?;
        let right = env.erased_head(self.zonk(&env.arena, right)?)?;
        if alpha_equal(&env.arena, left, right) {
            return Ok(Outcome::Solved);
        }
        if !active.insert((left, right)) {
            return Ok(Outcome::Blocked);
        }
        let result = match (env.arena.get(left), env.arena.get(right)) {
            (Node::Meta { id, .. }, Node::Meta { id: other, .. }) if id == other => {
                Ok(Outcome::Blocked)
            }
            (Node::Meta { id, arguments }, _) => self.assign(env, id, &arguments, right),
            (_, Node::Meta { id, arguments }) => self.assign(env, id, &arguments, left),
            _ => {
                if skeleton(&env.arena, left) != skeleton(&env.arena, right) {
                    if !self.unresolved(&env.arena, [left, right])?.is_empty() {
                        Ok(Outcome::Blocked)
                    } else {
                        Err(rigid_mismatch(env, left, right))
                    }
                } else {
                    let mut solved = true;
                    for (slot, ((l, ld), (r, rd))) in comparison_children(&env.arena, left)
                        .into_iter()
                        .zip(comparison_children(&env.arena, right))
                        .enumerate()
                    {
                        if ld != rd {
                            return Err(crate::error::Error::IncompatibleBinderStructure);
                        }
                        solved &= self.unify_child(env, context, left, slot, ld, l, r, active)?
                            == Outcome::Solved;
                    }
                    Ok(if solved {
                        Outcome::Solved
                    } else {
                        Outcome::Blocked
                    })
                }
            }
        };
        active.remove(&(left, right));
        result
    }
    #[allow(clippy::too_many_arguments)]
    fn unify_child(
        &mut self,
        env: &Environment,
        context: &[Binding],
        parent: Expression,
        slot: usize,
        depth: usize,
        left: Expression,
        right: Expression,
        active: &mut FxHashSet<(Expression, Expression)>,
    ) -> Result<Outcome, Error> {
        if depth == 0 {
            return self.unify_inner(env, context, left, right, active);
        }
        let mut checker = crate::check::Checker::new(env, self, context.to_vec());
        checker.solving = true;
        let context = checker.child_context(parent, slot)?;
        self.unify_inner(env, &context, left, right, active)
    }
    pub(crate) fn ensure_type(&mut self, arena: &Arena, id: MetaId) -> Result<Expression, Error> {
        let entry = self.entry(id)?;
        if let Some(ty) = entry.expected {
            return Ok(ty);
        }
        let context = entry.context.clone();
        let ty = self.fresh(arena, context, None);
        self.entries[id.index as usize].as_mut().unwrap().expected = Some(ty);
        self.changed();
        Ok(ty)
    }
    pub(crate) fn expect(
        &mut self,
        env: &Environment,
        id: MetaId,
        arguments: &[Expression],
        expected: Expression,
    ) -> Result<(), Error> {
        let entry = self.entry(id)?;
        if entry.expected.is_some() {
            return Ok(());
        }
        if self.occurs(&env.arena, id, expected)? {
            return Err(crate::error::Error::CyclicMetavariableType);
        }
        if let Some(expected) = abstract_pattern(&env.arena, expected, arguments)? {
            self.entries[id.index as usize].as_mut().unwrap().expected = Some(expected);
            self.changed();
        }
        Ok(())
    }
    /// Generate constraints using the same rules as strict checking.
    pub fn check(
        &mut self,
        env: &Environment,
        context: Context,
        term: Expression,
        expected: Expression,
    ) -> Result<Outcome, Error> {
        let _cost = timing::costs::Scope::enter("kernel.meta-check");
        if [term, expected]
            .into_iter()
            .chain(context.iter().map(|b| b.ty))
            .all(|e| !env.arena.contains_meta(e))
        {
            crate::check::Checker::new(env, self, context).check(term, expected)?;
            return Ok(Outcome::Solved);
        }
        let snapshot = self.snapshot();
        let result = self.attempt_type(env, &context, term, Some(expected), true);
        match result {
            Ok(Outcome::Solved) => {
                self.constrain(Constraint::Validate {
                    context: context.into(),
                    term,
                    expected: Some(expected),
                });
                Ok(Outcome::Solved)
            }
            Ok(Outcome::Blocked) => {
                self.constrain(Constraint::HasType {
                    context: context.into(),
                    term,
                    expected,
                });
                Ok(Outcome::Blocked)
            }
            Err(error) => {
                self.rollback(snapshot)?;
                Err(error)
            }
        }
    }
    fn attempt_type(
        &mut self,
        env: &Environment,
        context: &[Binding],
        term: Expression,
        expected: Option<Expression>,
        solving: bool,
    ) -> Result<Outcome, Error> {
        let result = {
            let mut checker = crate::check::Checker::new(env, self, context.to_vec());
            checker.solving = solving;
            if solving {
                match expected {
                    Some(ty) => checker.check_open(term, ty),
                    None => checker.infer_open(term).map(|_| ()),
                }
            } else {
                match expected {
                    Some(ty) => checker.check(term, ty),
                    None => checker.validate(term),
                }
            }
        };
        if std::env::var_os("REF_TYPE_DEBUG_CONSTRAINTS").is_some()
            && let Err(error) = &result
        {
            eprintln!("type judgement result: {error}");
        }
        match result {
            Ok(()) => Ok(Outcome::Solved),
            Err(error) if matches!(error.root(), Error::Unresolved { .. }) => Ok(Outcome::Blocked),
            Err(error @ Error::TypeMismatch(_)) => Err(error),
            Err(error) if error.is_rigid_failure() => Err(error),
            Err(error) => {
                // A rule may need the head of a still unknown type to proceed.
                let roots = std::iter::once(term)
                    .chain(expected)
                    .chain(context.iter().map(|b| b.ty));
                if self.unresolved(&env.arena, roots)?.is_empty() {
                    Err(error)
                } else {
                    Ok(Outcome::Blocked)
                }
            }
        }
    }
    pub fn infer(
        &mut self,
        env: &Environment,
        context: Context,
        term: Expression,
    ) -> Result<Expression, Error> {
        let _cost = timing::costs::Scope::enter("kernel.meta-infer");
        if std::iter::once(term)
            .chain(context.iter().map(|b| b.ty))
            .all(|e| !env.arena.contains_meta(e))
        {
            return crate::check::Checker::new(env, self, context).infer(term);
        }
        let snapshot = self.snapshot();
        let result = {
            let mut checker = crate::check::Checker::new(env, self, context.clone());
            checker.solving = true;
            checker.infer_open(term)
        };
        match result {
            Ok(ty) => {
                self.constrain(Constraint::Validate {
                    context: context.into(),
                    term,
                    expected: Some(ty),
                });
                Ok(ty)
            }
            Err(error) => {
                if error.is_rigid_failure() {
                    self.rollback(snapshot)?;
                    return Err(error);
                }
                if self
                    .unresolved(
                        &env.arena,
                        std::iter::once(term).chain(context.iter().map(|b| b.ty)),
                    )?
                    .is_empty()
                {
                    self.rollback(snapshot)?;
                    return Err(error);
                }
                let ty = self.fresh(&env.arena, context.clone(), None);
                self.constrain(Constraint::HasType {
                    context: context.into(),
                    term,
                    expected: ty,
                });
                Ok(ty)
            }
        }
    }
    pub fn solve_pending(&mut self, env: &Environment) -> Result<Outcome, Error> {
        let _cost = timing::costs::Scope::enter("kernel.meta-solve_pending");
        let snapshot = self.snapshot();
        let result = (|| {
            let mut waiting = FxHashMap::default();
            loop {
                let revision = self.revision;
                let mut pending = std::mem::take(&mut self.constraints);
                let mut blocked = Vec::new();
                while let Some(constraint) = pending.pop() {
                    let dependencies = self.dependencies(&env.arena, &constraint)?;
                    if waiting.get(&constraint) == Some(&dependencies) {
                        blocked.push(constraint);
                        continue;
                    }
                    let outcome = match &constraint {
                        Constraint::Equal {
                            context,
                            left,
                            right,
                        } => self.unify_inner(
                            env,
                            context,
                            *left,
                            *right,
                            &mut FxHashSet::default(),
                        )?,
                        Constraint::HasType {
                            context,
                            term,
                            expected,
                        } => self.attempt_type(env, context, *term, Some(*expected), true)?,
                        Constraint::Validate {
                            context,
                            term,
                            expected,
                        } => self.attempt_type(env, context, *term, *expected, false)?,
                        Constraint::IsSort { context, term } => {
                            let result = crate::check::Checker::new(env, self, context.to_vec())
                                .formation(*term);
                            match result {
                                Ok(_) => Outcome::Solved,
                                Err(error) if matches!(error.root(), Error::Unresolved { .. }) => {
                                    Outcome::Blocked
                                }
                                Err(error) => {
                                    if self.unresolved(&env.arena, [*term])?.is_empty() {
                                        return Err(error);
                                    }
                                    Outcome::Blocked
                                }
                            }
                        }
                    };
                    if outcome == Outcome::Blocked {
                        waiting.insert(
                            constraint.clone(),
                            self.dependencies(&env.arena, &constraint)?,
                        );
                        blocked.push(constraint);
                    } else {
                        waiting.remove(&constraint);
                        self.discharge(constraint);
                    }
                    pending.append(&mut self.constraints);
                }
                self.constraints = blocked;
                if self.revision == revision {
                    return Ok(if self.constraints.is_empty() {
                        Outcome::Solved
                    } else {
                        Outcome::Blocked
                    });
                }
            }
        })();
        if result.is_err() {
            self.rollback(snapshot)?;
        }
        result
    }
    fn endpoint_solution(
        &self,
        env: &Environment,
        id: MetaId,
        flexible: Expression,
        rigid: Expression,
    ) -> Result<Option<(Vec<Expression>, Expression)>, Error> {
        let arena = &env.arena;
        let Node::App {
            mode: Mode::Pure,
            function,
            argument,
        } = arena.get(env.erased_head(flexible)?)
        else {
            return Ok(None);
        };
        let Node::Meta {
            id: head,
            arguments,
        } = arena.get(function)
        else {
            return Ok(None);
        };
        let is_variable = |e| matches!(*arena.read(e), Node::Parameter(_) | Node::Bound(_));
        if head != id || !is_variable(argument) || arena.contains_meta(rigid) {
            return Ok(None);
        }
        let Some(expected) = self.entry(id)?.expected else {
            return Ok(None);
        };
        let expected = instantiate(arena, self.zonk(arena, expected)?, &arguments)?;
        let Node::Product { var, domain, .. } = arena.get(env.erased_head(expected)?) else {
            return Ok(None);
        };
        let mut functions = Vec::new();
        let mut body = rigid;
        while let Node::App {
            mode: Mode::Pure,
            function,
            argument,
        } = *arena.read(body)
        {
            if !is_variable(function) {
                return Ok(None);
            }
            functions.push(function);
            body = argument;
        }
        if body != argument || functions.is_empty() {
            return Ok(None);
        }
        body = arena.bound(0);
        for function in functions.into_iter().rev() {
            body = arena.alloc(Node::App {
                mode: Mode::Pure,
                function: shift(arena, function, 1, 0)?,
                argument: body,
            });
        }
        Ok(Some((
            arguments,
            arena.alloc(Node::Lambda {
                mode: Mode::Pure,
                var,
                domain,
                body,
            }),
        )))
    }

    fn infer_endpoint(&mut self, env: &Environment, id: MetaId) -> Result<bool, Error> {
        let arena = &env.arena;
        for constraint in &self.constraints {
            let Constraint::Equal { left, right, .. } = constraint else {
                continue;
            };
            let left = self.zonk(arena, *left)?;
            let right = self.zonk(arena, *right)?;
            let (Node::Equal { left: a, right: b }, Node::Equal { left: x, right: y }) =
                (arena.get(left), arena.get(right))
            else {
                continue;
            };
            for (lhs, rhs) in [(a, x), (b, y)] {
                let (flexible, rigid) = if arena.contains_meta(lhs) {
                    (lhs, rhs)
                } else {
                    (rhs, lhs)
                };
                if !arena.contains_meta(flexible) || arena.contains_meta(rigid) {
                    continue;
                }
                if let Some((arguments, candidate)) =
                    self.endpoint_solution(env, id, flexible, rigid)?
                {
                    return Ok(self.assign(env, id, &arguments, candidate)? == Outcome::Solved);
                }
            }
        }
        Ok(false)
    }

    /// A declaration succeeds only after every generated meta and obligation is solved.
    pub fn finish(&mut self, env: &Environment) -> Result<(), Error> {
        let _cost = timing::costs::Scope::enter("kernel.meta-finish");
        self.solve_pending(env)?;
        self.validate_solutions(env).or_else(|error| {
            let Error::Unresolved { metas, .. } = &error else {
                return Err(error);
            };
            let [id] = metas.as_slice() else {
                return Err(error);
            };
            if self.constraints.is_empty() {
                return Err(error);
            }
            let snapshot = self.snapshot();
            let attempt = (|| {
                if self.infer_endpoint(env, *id)? && self.solve_pending(env)? == Outcome::Solved {
                    self.validate_solutions(env)?;
                    return Ok(true);
                }
                Ok(false)
            })();
            if matches!(attempt, Ok::<_, Error>(true)) {
                Ok(())
            } else {
                self.rollback(snapshot)?;
                Err(error)
            }
        })
    }

    fn validate_solutions(&mut self, env: &Environment) -> Result<(), Error> {
        let metas = self
            .entries
            .iter()
            .enumerate()
            .filter_map(|(index, entry)| {
                entry
                    .as_ref()
                    .filter(|e| e.assignment.is_none())
                    .map(|_| MetaId {
                        session: self.session,
                        index: index as u32,
                    })
            })
            .collect::<Vec<_>>();
        if !metas.is_empty() || !self.constraints.is_empty() {
            return Err(Error::Unresolved {
                metas,
                constraints: self.constraints.len(),
            });
        }
        let entries = self.entries.iter().flatten().cloned().collect::<Vec<_>>();
        for entry in entries {
            let mut checker = crate::check::Checker::new(env, self, entry.context);
            let value = entry
                .assignment
                .ok_or(crate::error::Error::MissingMetaAssignment)?;
            match entry.expected {
                Some(ty) => checker.check(value, ty)?,
                None => {
                    checker.validate(value)?;
                }
            }
        }
        Ok(())
    }
}

fn rigid_mismatch(env: &Environment, left: Expression, right: Expression) -> Error {
    if std::env::var_os("REF_TYPE_DEBUG_CONSTRAINTS").is_some() {
        eprintln!(
            "rigid mismatch: {:?} != {:?}",
            env.arena.get(left),
            env.arena.get(right)
        );
    }
    Error::RigidMismatch
}
