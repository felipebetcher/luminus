//! The levels of the types the checker writes (`lang.md` 1.4).
//!
//! The constraints of a whole program form one graph, and a type the checker
//! writes is a type of the program as much as one the source wrote: the type
//! of a binding the source left to inference, and the type of the cell of a
//! local with an address (2.10). The elaborator collects the constraints of
//! what it checks; these types it builds, so their constraints are read here,
//! off the terms, the way the kernel reads them when it types each binding.

use std::collections::BTreeMap;

use crate::eval::Cx;
use crate::level::LevelGraph;
use crate::value::Value;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{GlobalId, Ix, LevelId, Origin, TermId, TypeConId};
use lus_term::term::{Binder, Form, Term};

/// Records the constraints of the type of every binding and of every cell,
/// and of every application, function type and tuple type, in the types and
/// the bodies of `group`: an argument for a binder declared at a `Type`
/// is a type at that level or below, and a tuple or a function type is at a
/// level at least that of each of its parts (`lang.md` 1.4).
///
/// # Cost
///
/// One walk of each body, each node read once, and for each type read one
/// walk of that type through its applications and its tuple and function
/// types, with a lookup of the telescope of each head. A variable that is a
/// type is not read: its level is the one its binder states.
///
/// # Called by
///
/// `lus_elab::generalize::written_levels`, as each statement closes, before
/// its levels are named at their least.
pub fn check_group<'r>(
    cx: &Cx<'r>,
    levels: &mut LevelGraph,
    group: &[GlobalId],
) -> Result<(), CoreError> {
    for &id in group {
        let Some(decl) = cx.signature().global(id) else {
            continue;
        };
        let roots: Vec<TermId> = [Some(decl.ty), decl.body()].into_iter().flatten().collect();
        for root in roots {
            let mut walk = Walk {
                cx,
                levels,
                bound: Vec::new(),
                scope: None,
                outer: &|_| None,
            };
            walk.body(root)?;
        }
    }
    Ok(())
}

/// The level of the type `ty`, with the constraints its parts owe recorded
/// (`lang.md` 1.4), or `None` where no declaration states it. `ty` stands
/// under binders the caller holds: `outer(n)` is the type of the `n`th of
/// them from the innermost, where the caller knows it.
///
/// # Cost
///
/// One walk of `ty` through its applications and its tuple and function
/// types, with a lookup of the telescope of each head.
///
/// # Called by
///
/// `lus_elab::unify::owe_levels`, `lus_elab::some::former`.
pub fn level_of_type<'r>(
    cx: &Cx<'r>,
    levels: &mut LevelGraph,
    ty: TermId,
    origin: Origin,
    outer: &dyn Fn(u32) -> Option<Value<'r>>,
) -> Result<Option<LevelId>, CoreError> {
    let mut walk = Walk {
        cx,
        levels,
        bound: Vec::new(),
        scope: None,
        outer,
    };
    walk.level(ty, origin, 0)
}

struct Walk<'a, 'r> {
    cx: &'a Cx<'r>,
    levels: &'a mut LevelGraph,
    /// The type of each binder of the tuple and function types the walk
    /// stands in, the innermost last.
    bound: Vec<TermId>,
    /// The type of each binder of the body around the node the walk reads,
    /// the innermost first, where the node that binds it writes it.
    scope: Option<std::rc::Rc<Scope>>,
    /// The type of a binder outside the term walked, by its index from the
    /// innermost, where it is known.
    outer: &'a dyn Fn(u32) -> Option<Value<'r>>,
}

/// One binder of a body around a node: its type, where the node that binds
/// it writes it, and the binders around it.
struct Scope {
    ty: Option<TermId>,
    up: Option<std::rc::Rc<Scope>>,
}

/// `scope` under `types`, the outermost first.
fn under(
    scope: &Option<std::rc::Rc<Scope>>,
    types: &[Option<TermId>],
) -> Option<std::rc::Rc<Scope>> {
    let mut at = scope.clone();
    for &ty in types {
        at = Some(std::rc::Rc::new(Scope { ty, up: at }));
    }
    at
}

/// What a walk reads of the type of a variable.
enum Of {
    /// A `Type` at this level: the variable is a type at it.
    Sort(LevelId),
    /// A type of this former, at the levels of the mention that names it:
    /// the variable is a value of it.
    Former(TypeConId, Reading),
    /// A function whose result is a `Type` at this level: the variable
    /// applied is a type at it.
    Family(LevelId),
}

/// How a mention reads the levels of its declaration (`lang.md` 1.4): each
/// level of its context at the level of its instance, and each inner level
/// at the inner level its mark names.
#[derive(Clone, Default)]
struct Reading {
    own: BTreeMap<LevelId, LevelId>,
    inner: Option<(Vec<LevelId>, LevelId)>,
}

impl Reading {
    /// The reading of a mention of a declaration of context `scheme` at the
    /// levels `levels`, one for each level of the context.
    fn of(scheme: Option<&lus_term::level::LevelContext>, levels: &[LevelId]) -> Reading {
        let Some(scheme) = scheme.filter(|scheme| !scheme.levels.is_empty()) else {
            return Reading::default();
        };
        let own = crate::instance::written_mention(scheme, levels);
        let inner = scheme
            .mark
            .and_then(|mark| own.get(&mark).copied())
            .map(|mark| (scheme.inner.clone(), mark));
        Reading { own, inner }
    }

    /// The level `level` of the declaration stands at in the mention.
    fn level(&self, cx: &crate::eval::Cx<'_>, level: LevelId) -> LevelId {
        if let Some(&to) = self.own.get(&level) {
            return to;
        }
        match &self.inner {
            Some((inner, mark)) if inner.binary_search(&level).is_ok() => {
                cx.inner_level(level, *mark)
            }
            _ => level,
        }
    }
}

impl<'r> Walk<'_, 'r> {
    /// Every binding and every cell of a body, each node once. A binding the
    /// checker wrote has no place of its own, and stands at its definition.
    fn body(&mut self, root: TermId) -> Result<(), CoreError> {
        let whole = self.cx.store().origin(root).unwrap_or(Origin::CHECKER);
        // A node is read once under each scope it stands in: a variable of it
        // names the binders of that scope.
        let mut done: lus_term::ids::IdSet<(TermId, usize)> = lus_term::ids::IdSet::default();
        let mut todo: Vec<(TermId, Option<std::rc::Rc<Scope>>)> = vec![(root, None)];
        while let Some((at, scope)) = todo.pop() {
            let key = (
                at,
                scope
                    .as_ref()
                    .map_or(0, |scope| std::rc::Rc::as_ptr(scope) as usize),
            );
            if !done.insert(key) {
                continue;
            }
            let store = self.cx.store();
            let node = store.term(at).ok_or(CoreError::BadId)?;
            let origin = match store.origin(at) {
                Some(origin) if !origin.is_checker() => origin,
                _ => whole,
            };
            self.scope = scope.clone();
            match node {
                // A decided hole is a leaf of the body, but the kernel types
                // its goal and its hypotheses: their types are read too. The
                // goal is closed, and a hypothesis stands under the binders of
                // the goal, which the walk does not know.
                Term::Decided(id) => {
                    let data = store.decided(id).ok_or(CoreError::BadId)?;
                    todo.push((data.goal, None));
                    todo.extend(
                        store
                            .terms(data.hypotheses)
                            .iter()
                            .map(|&term| (term, None)),
                    );
                }
                Term::Let(id) => {
                    let ty = store.let_data(id).ok_or(CoreError::BadId)?.ty;
                    self.level(ty, origin, 0)?;
                }
                Term::Form(id) => {
                    if let Some(Form::Cell(ty)) = store.form(id) {
                        self.level(ty, origin, 0)?;
                    }
                }
                // Every application and every tuple or function type the
                // body holds owes what its parts owe, as the kernel reads it:
                // an argument that is a type at most the level of its binder.
                Term::App(..) | Term::TupleTy(..) | Term::Pi(..) => {
                    self.level(at, origin, 0)?;
                }
                _ => {}
            }
            // The types of the binders the node writes, in the order its
            // children stand under them.
            let binders: Vec<Option<TermId>> = match node {
                Term::Lam(telescope, _)
                | Term::Pi(telescope, _, _)
                | Term::TupleTy(telescope, _) => store
                    .telescope(telescope)
                    .ok_or(CoreError::BadId)?
                    .iter()
                    .map(|binder| Some(binder.ty))
                    .collect(),
                Term::Let(id) => vec![Some(store.let_data(id).ok_or(CoreError::BadId)?.ty)],
                _ => Vec::new(),
            };
            let parts = lus_term::children::children(store, self.cx.signature(), node)?;
            for child in parts {
                let count = child.binders as usize;
                let types: Vec<Option<TermId>> = (0..count)
                    .map(|at| binders.get(at).copied().flatten())
                    .collect();
                todo.push((child.term, under(&scope, &types)));
            }
        }
        self.scope = None;
        Ok(())
    }

    /// The level of the type `ty`, with the constraints its parts owe
    /// recorded, or `None` where it is read from no declaration: a
    /// variable whose type is no `Type`, or what no head declares.
    fn level(
        &mut self,
        ty: TermId,
        origin: Origin,
        rec: u32,
    ) -> Result<Option<LevelId>, CoreError> {
        if rec >= MAX_DEPTH {
            return Ok(None);
        }
        let next = rec.saturating_add(1);
        let store = self.cx.store();
        let node = store.term(ty).ok_or(CoreError::BadId)?;
        Ok(match node {
            // A variable that is a type is at the level of the `Type` its
            // binder ranges over.
            Term::Var(ix) => match self.of_var(ix)? {
                Some(Of::Sort(level)) => Some(level),
                _ => None,
            },
            // A field of a record that is a type is at the level its
            // declaration states, which a level a field names keeps at every
            // mention of the former.
            Term::Proj(base, field, _) => {
                let of = match store.term(base) {
                    Some(Term::Var(ix)) => self.of_var(ix)?,
                    // A global's type is closed, and a former it names is
                    // read through the global that names it, at the levels of
                    // the mention.
                    Some(Term::Global(id, ..)) => {
                        let reading = self.mention(base)?;
                        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
                        let env = match self.cx.signature().level_context(id) {
                            Some(scheme) if !reading.own.is_empty() => {
                                let to: Vec<LevelId> = scheme
                                    .levels
                                    .iter()
                                    .map(|&l| reading.level(self.cx, l))
                                    .collect();
                                crate::value::Env::at_levels(
                                    self.cx.region(),
                                    &scheme.levels,
                                    self.cx.region().run_of(&to),
                                    &scheme.inner,
                                    scheme.mark,
                                )
                            }
                            _ => crate::value::Env::empty(),
                        };
                        let ty = crate::eval::eval(self.cx, &env, decl.ty)?;
                        match crate::eval::force(self.cx, ty)? {
                            Value::TypeCon(id, _, levels) => Some(self.former_at(id, levels)),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                match of {
                    Some(Of::Former(id, reading)) => self
                        .field_level(id, field)?
                        .map(|level| reading.level(self.cx, level)),
                    _ => None,
                }
            }
            // A hole that is a type is at the level of the `Type` it is of.
            Term::Meta(meta) => match self.cx.metas().ty(meta) {
                Some(&of) => match crate::eval::force(self.cx, of)? {
                    Value::Sort(level, _) => Some(level),
                    _ => None,
                },
                None => None,
            },
            // A `Type` that mentions `Type` lives one level up.
            Term::Sort(level, _) => {
                let level = self.levels.resolve(self.cx, level)?;
                Some(self.levels.above(&[(level, 1)], origin)?)
            }
            Term::TypeCon(id, ..) => {
                let renamed = self.mention(ty)?;
                Some(renamed.level(self.cx, self.former_level(id)?))
            }
            Term::Global(id, ..) => {
                let renamed = self.mention(ty)?;
                self.result_level(id, 0)?
                    .map(|level| renamed.level(self.cx, level))
            }
            // A variable that is a function into `Type`, applied, is a type
            // at the level of that `Type`.
            Term::App(head, _)
                if let Some(Term::Var(ix)) = store.term(head)
                    && let Some(Of::Family(level)) = self.of_var(ix)? =>
            {
                Some(level)
            }
            Term::App(head, args) => {
                let args = store.terms(args).to_vec();
                let renamed = self.mention(head)?;
                self.arguments(head, &args, &renamed, origin, next)?;
                match store.term(head) {
                    Some(Term::TypeCon(id, ..)) => {
                        Some(renamed.level(self.cx, self.former_level(id)?))
                    }
                    Some(Term::Global(id, ..)) => self
                        .result_level(id, args.len())?
                        .map(|level| renamed.level(self.cx, level)),
                    _ => None,
                }
            }
            Term::TupleTy(telescope, _) => {
                let binders = store.telescope(telescope).ok_or(CoreError::BadId)?.to_vec();
                Some(self.above(&binders, None, origin, next)?)
            }
            Term::Pi(telescope, result, _) => {
                let binders = store.telescope(telescope).ok_or(CoreError::BadId)?.to_vec();
                Some(self.above(&binders, Some(result), origin, next)?)
            }
            _ => None,
        })
    }

    /// The level of a function type or a tuple type: the greatest of the
    /// levels of each binder's type and of `result` (`lang.md` 1.4). Where a
    /// part has no level known here, a level at least those that are.
    fn above(
        &mut self,
        binders: &[Binder],
        result: Option<TermId>,
        origin: Origin,
        rec: u32,
    ) -> Result<LevelId, CoreError> {
        let mut levels = Vec::new();
        let mut all = true;
        let depth = self.bound.len();
        // Each binder's type stands under the binders before it, and the
        // result under all of them.
        for binder in binders {
            match self.level(binder.ty, origin, rec)? {
                Some(level) => levels.push(level),
                None => all = false,
            }
            self.bound.push(binder.ty);
        }
        if let Some(result) = result {
            match self.level(result, origin, rec)? {
                Some(level) => levels.push(level),
                None => all = false,
            }
        }
        self.bound.truncate(depth);
        for level in &mut levels {
            *level = self.levels.resolve(self.cx, *level)?;
        }
        if all {
            let parts: Vec<(LevelId, u32)> = levels.iter().map(|&level| (level, 0)).collect();
            return self.levels.above(&parts, origin);
        }
        let upper = self.levels.fresh();
        for level in levels {
            self.levels.add_le(level, upper, origin)?;
        }
        Ok(upper)
    }

    /// The constraints of the arguments of `head`: one for a binder declared
    /// at a `Type` is a type at that level or below, and each argument that
    /// is a type owes what its own parts owe.
    fn arguments(
        &mut self,
        head: TermId,
        args: &[TermId],
        renamed: &Reading,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let store = self.cx.store();
        let signature = self.cx.signature();
        let binders: Vec<Binder> = match store.term(head) {
            Some(Term::TypeCon(id, ..)) => {
                let decl = signature.type_con(id).ok_or(CoreError::BadId)?;
                let params = store.telescope(decl.own_params).ok_or(CoreError::BadId)?;
                let indices = store.telescope(decl.own_indices).ok_or(CoreError::BadId)?;
                params.iter().chain(indices.iter()).copied().collect()
            }
            // A constructor takes the parameters of its type, then its fields.
            Some(Term::Ctor(id, ..)) => {
                let ctor = signature.ctor(id).ok_or(CoreError::BadId)?;
                let decl = signature.type_con(ctor.type_con).ok_or(CoreError::BadId)?;
                let params = store.telescope(decl.own_params).ok_or(CoreError::BadId)?;
                let fields = store.telescope(ctor.own_fields).ok_or(CoreError::BadId)?;
                params.iter().chain(fields.iter()).copied().collect()
            }
            Some(Term::Global(id, ..)) => {
                let decl = signature.global(id).ok_or(CoreError::BadId)?;
                match store.term(decl.ty) {
                    Some(Term::Pi(telescope, _, _)) => {
                        store.telescope(telescope).ok_or(CoreError::BadId)?.to_vec()
                    }
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        };
        for (binder, &arg) in binders.iter().zip(args) {
            let declared = match store.term(binder.ty) {
                Some(Term::Sort(level, _)) => Some(renamed.level(self.cx, level)),
                _ => None,
            };
            let found = self.level(arg, origin, rec)?;
            if let (Some(declared), Some(found)) = (declared, found) {
                let found = self.levels.resolve(self.cx, found)?;
                let declared = self.levels.resolve(self.cx, declared)?;
                self.levels.add_le(found, declared, origin)?;
            }
        }
        Ok(())
    }

    /// The levels the mention `head` stands at, as a renaming of the levels
    /// of its declaration: the instance it writes (`lang.md` 1.4). The walk
    /// reads the terms of a block before its context is read, so a mention
    /// of a declaration with a context is of another block; one that writes
    /// no instance stands at a new one.
    fn mention(&mut self, head: TermId) -> Result<Reading, CoreError> {
        let signature = self.cx.signature();
        let store = self.cx.store();
        let (scheme, instance, owner, former) = match store.term(head) {
            Some(Term::TypeCon(id, instance)) => (
                signature.former_context(id),
                instance,
                signature.former_global(id),
                Some(id),
            ),
            Some(Term::Ctor(id, instance)) => {
                let former = signature.ctor(id).ok_or(CoreError::BadId)?.type_con;
                let owner = signature.former_global(former);
                (
                    signature.former_context(former),
                    instance,
                    owner,
                    Some(former),
                )
            }
            Some(Term::Global(id, instance)) => {
                (signature.level_context(id), instance, Some(id), None)
            }
            _ => return Ok(Reading::default()),
        };
        let Some(scheme) = scheme.filter(|scheme| !scheme.levels.is_empty()) else {
            return Ok(Reading::default());
        };
        // A mention of another block that writes no instance stands at a
        // new instance at each reading, as the kernel reads it.
        let written: Vec<LevelId> = match instance.is_empty() {
            true => {
                let fresh = crate::instance::mention_of(
                    self.levels,
                    scheme,
                    (owner, former),
                    Origin::CHECKER,
                )?;
                scheme
                    .levels
                    .iter()
                    .map(|level| fresh.get(level).copied().unwrap_or(*level))
                    .collect()
            }
            false => {
                let mut written = Vec::with_capacity(instance.len() as usize);
                for &sort in store.terms(instance) {
                    match store.term(sort) {
                        Some(Term::Sort(level, _)) => written.push(level),
                        _ => return Err(CoreError::Malformed),
                    }
                }
                written
            }
        };
        let scheme = scheme.clone();
        Ok(Reading::of(Some(&scheme), &written))
    }

    /// What a value of the former `id` at the levels `levels` is read at.
    fn former_at(&self, id: TypeConId, levels: crate::value::Levels<'_>) -> Of {
        let scheme = self.cx.signature().former_context(id);
        Of::Former(id, Reading::of(scheme, levels.as_slice()))
    }

    /// What the walk knows of the type of the variable `ix`: from its
    /// binder in the term walked, or from the caller beyond it.
    fn of_var(&self, ix: Ix) -> Result<Option<Of>, CoreError> {
        let inner = self.bound.len();
        let at = ix.0 as usize;
        if at < inner {
            return Ok(self.of_term(self.bound[inner - 1 - at]));
        }
        // A binder of the body around the type, where the walk knows it.
        if let Some(scope) = &self.scope {
            let mut here = Some(scope);
            for _ in 0..(at - inner) {
                here = here.and_then(|scope| scope.up.as_ref());
            }
            return Ok(here
                .and_then(|scope| scope.ty)
                .and_then(|ty| self.of_term(ty)));
        }
        let Some(ty) = u32::try_from(at - inner).ok().and_then(self.outer) else {
            return Ok(None);
        };
        Ok(match crate::eval::force(self.cx, ty)? {
            Value::Sort(level, _) => Some(Of::Sort(level)),
            Value::TypeCon(id, _, levels) => Some(self.former_at(id, levels)),
            _ => None,
        })
    }

    /// What the type `ty`, written as a term, says of a value of it.
    fn of_term(&self, ty: TermId) -> Option<Of> {
        let store = self.cx.store();
        let head = match store.term(ty) {
            Some(Term::App(head, _)) => head,
            _ => ty,
        };
        match (store.term(ty), store.term(head)) {
            (Some(Term::Sort(level, _)), _) => Some(Of::Sort(level)),
            (_, Some(Term::TypeCon(id, instance))) => {
                let written: Vec<LevelId> = store
                    .terms(instance)
                    .iter()
                    .filter_map(|&sort| match store.term(sort) {
                        Some(Term::Sort(level, _)) => Some(level),
                        _ => None,
                    })
                    .collect();
                let scheme = self.cx.signature().former_context(id);
                Some(Of::Former(id, Reading::of(scheme, &written)))
            }
            (Some(Term::Pi(_, result, _)), _) => {
                let mut at = result;
                while let Some(Term::Pi(_, inner, _)) = store.term(at) {
                    at = inner;
                }
                match store.term(at) {
                    Some(Term::Sort(level, _)) => Some(Of::Family(level)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The level of the field `field` of a record of the former `id` when
    /// the field is a type: the `Type` its declaration states.
    fn field_level(&self, id: TypeConId, field: u32) -> Result<Option<LevelId>, CoreError> {
        let signature = self.cx.signature();
        let store = self.cx.store();
        let decl = signature.type_con(id).ok_or(CoreError::BadId)?;
        let [ctor] = decl.ctors[..] else {
            return Ok(None);
        };
        let fields = signature.ctor(ctor).ok_or(CoreError::BadId)?.own_fields;
        let fields = store.telescope(fields).ok_or(CoreError::BadId)?;
        Ok(
            match fields
                .get(field as usize)
                .map(|binder| store.term(binder.ty))
            {
                Some(Some(Term::Sort(level, _))) => Some(level),
                _ => None,
            },
        )
    }

    /// The level a `type` is declared at.
    fn former_level(&self, id: lus_term::ids::TypeConId) -> Result<LevelId, CoreError> {
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        Ok(decl.own_level)
    }

    /// The level of a call of the global `id` with `count` arguments that is
    /// a type: the `Type` its declared type ends in after those binders.
    fn result_level(&self, id: GlobalId, count: usize) -> Result<Option<LevelId>, CoreError> {
        let store = self.cx.store();
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let result = match store.term(decl.ty) {
            Some(Term::Pi(telescope, result, _))
                if store.telescope_len(telescope) as usize == count =>
            {
                result
            }
            Some(Term::Sort(..)) if count == 0 => decl.ty,
            _ => return Ok(None),
        };
        Ok(match store.term(result) {
            Some(Term::Sort(level, _)) => Some(level),
            _ => None,
        })
    }
}
