//! The renaming pass of a solution: a value read as a term in the scope of
//! the metavariable it is about to solve.
//!
//! It is not `quote`. The scope check and the occurs check are part of the
//! same walk: a variable the meta reads becomes the local of its scope or
//! the binder of its solution it stands for, a local the meta keeps and no
//! value of its scope gives stands for itself, a variable it does not read
//! is replaced by what a `match` defined it as, and an occurrence of the meta
//! itself is refused. A glued call is kept as it was written and is unfolded
//! only when the folded form fails one of those checks, which is the rule
//! that keeps a solution readable.
//!
//! A solution names the locals of the scope by `Free`, so it needs no
//! binder for them: only the variables of a call of the meta are binders of
//! it, those of the lambda it is.
//!
//! A check that fails is not an error: the caller postpones the equation. Only
//! a [`CoreError`] ends the definition.
//!
//! The pass walks the same forms `lus_core::quote` walks, closures and spines
//! included, and it is built on the public API of `lus_core`: `apply_spine`,
//! `close_body`, `eval_at`, `force_at`, `open_telescope`, `Lazy::get` and
//! `TermStore`.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use lus_core::children::branch_fields;
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::eval::{Cx, apply_spine, close_body, eval_at, force_at, open_telescope};

use crate::unify::{Scope, Variable};
use lus_core::ids::{FixId, Ix, LetId, LocalId, Lvl, MatchId, MetaId, Origin, TelescopeId, TermId};
use lus_core::quote::{QuoteMode, quote_at};
use lus_core::term::{Binder, BranchData, FixData, Form, LetData, MatchData, ScopeArg, Term};
use lus_core::value::{Closure, Elim, Env, FormValue, Head, Spine, UnfoldHead, Value};

/// Why a renaming could not go on. Neither is an error yet.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Blocked {
    /// The value mentions the meta that is being solved.
    Occurs,
    /// The value mentions a variable that is no binder of the meta and that no
    /// `match` defined.
    Escapes,
}

/// What the pass fails with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RenameError {
    /// A check refused the value, so the equation waits.
    Blocked(Blocked),
    /// The core gave up: a value too deep, or an id nobody holds.
    Core(CoreError),
}

impl From<CoreError> for RenameError {
    fn from(error: CoreError) -> Self {
        RenameError::Core(error)
    }
}

impl From<Blocked> for RenameError {
    fn from(blocked: Blocked) -> Self {
        RenameError::Blocked(blocked)
    }
}

/// What a variable of the value becomes in the solution.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Target {
    /// A binder of the solution, by its level: the variables of a call of
    /// the meta first, then the binders the value opens.
    Binder(Lvl),
    /// A local of the scope of the meta.
    Local(LocalId),
}

/// The solution of `meta` as a term in its scope: `value`, which stands
/// under `outer` binders the comparison opened, written with each variable
/// the meta reads as the local of its scope it stands for (`scope`), each
/// local the meta keeps and no value of its scope gives as itself, and each
/// variable of `more` as one binder of the solution, in order.
///
/// # Cost
///
/// One walk of `value` ([`Rename::value`]), which reads each part once, builds
/// the map of the spine, and writes a term for each part: linear in the size of
/// the value as quote reads it, with a look in the tree of scopes, logarithmic
/// in its depth, for each local it names. A solved meta in it is applied to its
/// solution and that is walked too. A glued call is written folded first; when
/// a check (the occurs check or the scope check) refuses it, it is unfolded and
/// walked again, so a call that fails the check is read twice, and calls nested
/// in calls multiply that. Nothing is kept between calls: each solution is
/// renamed from scratch.
///
/// # Called by
///
/// `crate::unify::Solver::solve`, [`crate::unify::written_in_scope`].
pub fn rename<'r>(
    cx: &mut Cx<'r>,
    meta: MetaId,
    outer: Lvl,
    scope: &Scope,
    more: &[Variable],
    value: &Value<'r>,
) -> Result<TermId, RenameError> {
    let mut extra = BTreeMap::new();
    for (place, &variable) in more.iter().enumerate() {
        extra.insert(variable, Lvl(count(place)));
    }
    let listed = match scope {
        Scope::Own => BTreeSet::new(),
        Scope::Given(map) => map.values().copied().collect(),
    };
    let pass = Rename {
        meta,
        scope: scope.clone(),
        listed,
        more: extra,
        outer,
        binders: count(more.len()),
        bound: RefCell::new(Vec::new()),
    };
    // A solution is written with the names its meta sees (`lang.md` 4.2).
    cx.with_names(|cx| pass.value(cx, outer, value, 0))
}

/// One run of the pass: what it is solving, and where the variables it may
/// keep go.
struct Rename<'r> {
    /// The meta the solution is for, which the solution may not mention.
    meta: MetaId,
    /// How the meta reads the locals of its scope.
    scope: Scope,
    /// The locals of its scope a value is given for: they do not stand for
    /// themselves.
    listed: BTreeSet<LocalId>,
    /// The binder each variable of a call of the meta becomes.
    more: BTreeMap<Variable, Lvl>,
    /// The depth the equation stands at. A bound variable below it was
    /// opened by the comparison; one at it or above belongs to the value
    /// itself.
    outer: Lvl,
    /// How many binders the solution stands under: the variables of a call.
    binders: u32,
    /// Each binding with no definition written so far, with the environment it
    /// was made in, the depth it was written at and what it was written as.
    /// The same binding met again is one value (rule 6 of `lang.md` 1.3), so
    /// it is the same term, and it is written once.
    bound: RefCell<Vec<(LetId, Env<'r>, Lvl, TermId)>>,
}

impl<'r> Rename<'r> {
    /// The depth of the solution where the value stands at `depth`. The
    /// binders the value opens on the way are the same on both sides, so the
    /// two depths move together.
    fn target_depth(&self, depth: Lvl) -> Lvl {
        Lvl(self
            .binders
            .saturating_add(depth.0.saturating_sub(self.outer.0)))
    }

    /// What a variable becomes, and `None` for one the meta cannot see.
    fn target(&self, cx: &Cx<'r>, variable: Variable) -> Option<Target> {
        if let Variable::Bound(level) = variable
            && level.0 >= self.outer.0
        {
            return Some(Target::Binder(Lvl(self
                .binders
                .saturating_add(level.0 - self.outer.0))));
        }
        if let Some(found) = self.more.get(&variable) {
            return Some(Target::Binder(*found));
        }
        if let Scope::Given(map) = &self.scope
            && let Some(local) = map.get(&variable)
        {
            return Some(Target::Local(*local));
        }
        match variable {
            // A local the meta keeps stands for itself where no value of
            // its scope is given for it. A transparent binding that is no
            // name is no local a solution names: it is its value wherever
            // it is read.
            Variable::Free(local)
                if !self.listed.contains(&local) && cx.metas().keeps(self.meta, local) =>
            {
                Some(Target::Local(local))
            }
            _ => None,
        }
    }

    /// The term of a target where the value stands under `depth` binders.
    fn written(&self, cx: &mut Cx<'r>, depth: Lvl, target: Target) -> Result<TermId, RenameError> {
        match target {
            Target::Binder(level) => {
                let ix = level
                    .to_index(self.target_depth(depth))
                    .ok_or(Blocked::Escapes)?;
                Ok(add(cx, Term::Var(ix)))
            }
            Target::Local(local) => Ok(add(cx, Term::Free(local))),
        }
    }

    /// An unsolved meta other than the one solved, with what waits on it.
    /// Each local of its scope a solution may name is given what it stands
    /// for in the solution: the values its scope is given, renamed, and for
    /// the others the local itself, which has to be one the solution may
    /// name, or the value it has, for a binding this meta may not name
    /// (`lang.md` 2.3). Those that stand for themselves are not written.
    fn other_meta(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        meta: MetaId,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        let (given, rest) = match spine.as_slice() {
            [Elim::Scope(given), rest @ ..] => (Some(*given), Spine::of(cx.region(), rest)),
            _ => (None, *spine),
        };
        // Its scope is a part of the scope of this meta, where every local
        // stands for itself: it is written alone.
        if given.is_none()
            && self.scope == Scope::Own
            && cx.metas().scope_part_of(meta, self.meta)
            && (!cx.metas().names_definitions(meta) || cx.metas().names_definitions(self.meta))
        {
            let base = add(cx, Term::Meta(meta));
            return self.spine(cx, depth, base, &rest, rec);
        }
        let mut args = Vec::new();
        let mut listed = BTreeSet::new();
        if let Some(given) = given {
            for (local, value) in given.iter() {
                let term = self.value(cx, depth, value, rec)?;
                args.push(ScopeArg {
                    local: *local,
                    term,
                });
                listed.insert(*local);
            }
        }
        let kept = cx.metas().kept_locals(meta);
        for local in kept.iter().filter(|local| !listed.contains(*local)) {
            match self.target(cx, Variable::Free(*local)) {
                Some(Target::Local(same)) if same == *local => {}
                Some(target) => {
                    let term = self.written(cx, depth, target)?;
                    args.push(ScopeArg {
                        local: *local,
                        term,
                    });
                }
                // A binding the other meta may name and this one may not is
                // given the value it has, which is of this meta's scope.
                None => {
                    let value = cx.local_value(*local).ok_or(Blocked::Escapes)?;
                    if is_the_local(&value, *local) {
                        return Err(Blocked::Escapes.into());
                    }
                    let term = self.value(cx, depth, &value, rec)?;
                    args.push(ScopeArg {
                        local: *local,
                        term,
                    });
                }
            }
        }
        let base = match args.is_empty() {
            true => add(cx, Term::Meta(meta)),
            false => {
                let range = cx.store_mut().add_scope_args(&args);
                add(cx, Term::MetaIn(meta, range))
            }
        };
        self.spine(cx, depth, base, &rest, rec)
    }

    /// One value, where it stands under `depth` binders.
    fn value(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        value: &Value<'r>,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep.into());
        }
        let next = rec.saturating_add(1);
        // A value a name stands for is the name, where the meta sees it
        // (`lang.md` 4.2).
        if let Some(local) = cx.named(value).and_then(lus_core::eval::Var::local)
            && let Some(target) = self.target(cx, Variable::Free(local))
            && let Ok(term) = self.written(cx, depth, target)
        {
            return Ok(term);
        }
        match value {
            // A built-in form of memory is renamed part by part
            // (`lang.md` 2.10).
            Value::Rigid(Head::Form(form), spine) => {
                let base = self.form(cx, depth, form, next)?;
                self.spine(cx, depth, base, spine, next)
            }
            // An array type is renamed part by part (`lang.md` 2.10).
            Value::Array(parts) => {
                let elem = self.value(cx, depth, &parts.0, next)?;
                let len = self.value(cx, depth, &parts.1, next)?;
                Ok(add(cx, Term::Array(elem, len)))
            }
            Value::Rigid(Head::Var(level), spine) => {
                self.variable(cx, depth, Variable::Bound(*level), spine, next)
            }
            Value::Rigid(Head::Free(local), spine) => {
                self.variable(cx, depth, Variable::Free(*local), spine, next)
            }
            Value::Rigid(Head::Global(id), spine) => {
                let base = add(cx, Term::Global(*id));
                self.spine(cx, depth, base, spine, next)
            }
            // The goal of a decided hole is closed, so the head needs no
            // renaming and only its spine is moved.
            Value::Rigid(Head::Decided(id), spine) => {
                let base = add(cx, Term::Decided(*id));
                self.spine(cx, depth, base, spine, next)
            }
            Value::Rigid(Head::Fix(id, env), spine) => {
                let (id, env) = (*id, *env);
                let base = self.fix(cx, depth, id, &env, next)?;
                self.spine(cx, depth, base, spine, next)
            }
            Value::Rigid(Head::Bound(id, env), spine) => {
                let (id, env) = (*id, *env);
                let base = self.bound(cx, depth, id, &env, next)?;
                self.spine(cx, depth, base, spine, next)
            }
            Value::Flex(meta, spine) => {
                // A solved meta stands for its solution, as it does everywhere
                // elsewhere.
                if let Some(value) = lus_core::eval::solved(cx, *meta, spine, rec)? {
                    return self.value(cx, depth, &value, next);
                }
                if *meta == self.meta {
                    return Err(Blocked::Occurs.into());
                }
                self.other_meta(cx, depth, *meta, spine, next)
            }
            // A binding a meta that stands for a term of the source names is
            // written as the binding (`lang.md` 3.4).
            Value::Unfold(UnfoldHead::Free(local), spine, _)
                if let Some(target) = self.target(cx, Variable::Free(*local)) =>
            {
                let base = self.written(cx, depth, target)?;
                self.spine(cx, depth, base, spine, next)
            }
            // Any other binding is renamed as what it stands for.
            Value::Unfold(UnfoldHead::Local(_) | UnfoldHead::Free(_), _, _) => {
                let value = lus_core::eval::see_through_local(cx, *value, next)?;
                self.value(cx, depth, &value, next)
            }
            Value::Unfold(head, spine, _) => {
                let folded = self.folded(cx, depth, head, spine, next);
                match folded {
                    // A glued call is kept as it was written. Only a check it
                    // fails makes the pass look at what it unfolds to.
                    Err(RenameError::Blocked(blocked)) => {
                        let forced = force_at(cx, *value, rec)?;
                        // A local function that is waiting for its arguments
                        // is a value: forcing gives it back, and
                        // the folded form was all there was to look at.
                        if matches!(forced, Value::Unfold(..)) {
                            return Err(blocked.into());
                        }
                        self.value(cx, depth, &forced, next)
                    }
                    other => other,
                }
            }
            Value::Sort(level, class) => Ok(add(cx, Term::Sort(*level, *class))),
            Value::Pi(closure, class) => {
                let (telescope, fresh, under) = self.telescope(cx, depth, closure, next)?;
                let body = close_body(cx, closure, &fresh, rec)?;
                let body = self.value(cx, under, &body, next)?;
                Ok(add(cx, Term::Pi(telescope, body, *class)))
            }
            Value::Lam(closure) => {
                let (telescope, fresh, under) = self.telescope(cx, depth, closure, next)?;
                let body = close_body(cx, closure, &fresh, rec)?;
                let body = self.value(cx, under, &body, next)?;
                Ok(add(cx, Term::Lam(telescope, body)))
            }
            // A tuple type is its telescope: its closure has no body of its own.
            Value::TupleTy(closure, class) => {
                let (telescope, _, _) = self.telescope(cx, depth, closure, next)?;
                Ok(add(cx, Term::TupleTy(telescope, *class)))
            }
            Value::Tuple(ty, fields) => {
                // Every core term has a type that can be read off it, so
                // the type a tuple was written with is part of the solution.
                let ty = ty.get(cx, rec)?;
                let ty = self.value(cx, depth, &ty, next)?;
                let fields = self.values(cx, depth, fields, next)?;
                let range = cx.store_mut().add_terms(&fields);
                Ok(add(cx, Term::Tuple(ty, range)))
            }
            Value::TypeCon(id, args) => {
                let base = add(cx, Term::TypeCon(*id));
                self.call(cx, depth, base, args, next)
            }
            Value::Ctor(id, args) => {
                let base = add(cx, Term::Ctor(*id));
                self.call(cx, depth, base, args, next)
            }
            Value::Nat(number) => {
                let id = cx.store_mut().add_nat((*number).clone());
                Ok(add(cx, Term::Nat(id)))
            }
            Value::Integer(ty, bits) => Ok(add(cx, Term::Integer(*ty, *bits))),
            Value::Str(id) => Ok(add(cx, Term::Str(*id))),
        }
    }

    /// A variable with what waits on it. One the meta can see becomes its
    /// local or its binder; one it cannot is replaced by what a `match`
    /// defined it as, and without a definition it escapes.
    fn variable(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        variable: Variable,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if let Some(target) = self.target(cx, variable) {
            let base = self.written(cx, depth, target)?;
            return self.spine(cx, depth, base, spine, rec);
        }
        let definition = match variable {
            Variable::Bound(level) => cx.def(level).cloned(),
            // What a local stands for here, when it is no longer the local
            // itself: a branch defined it (`lang.md` 2.6).
            Variable::Free(local) => cx
                .local_value(local)
                .filter(|value| !is_the_local(value, local)),
        };
        let Some(definition) = definition else {
            return Err(Blocked::Escapes.into());
        };
        let value = apply_spine(cx, definition, *spine, rec)?;
        self.value(cx, depth, &value, rec)
    }

    /// A built-in form of memory, with each value it holds renamed.
    fn form(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        form: &FormValue<'r>,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        // The form is written out as it stands, which gives it its shape,
        // and each part is then written again under the binders of the
        // solution.
        let written = match form {
            FormValue::Bytes(_)
            | FormValue::Frozen(_)
            | FormValue::ConstantRef(_)
            | FormValue::ConstantFrozen(_) => {
                let value = Value::Rigid(Head::Form(cx.region().alloc(*form)), Spine::new());
                return Ok(quote_at(cx, depth, &value, QuoteMode::Folded, rec)?);
            }
            FormValue::Cell(_) => Form::Cell(TermId::new(0)),
            FormValue::Frame(_) => Form::Frame(TermId::new(0)),
            FormValue::End(..) => Form::End(TermId::new(0), TermId::new(0)),
            FormValue::Field(_, field, name) => Form::Field(TermId::new(0), *field, *name),
            FormValue::Arm(_, ctor, field) => Form::Arm(TermId::new(0), *ctor, *field),
            FormValue::Cut(_) => Form::Cut(TermId::new(0)),
            FormValue::ValueRef(..) => Form::ValueRef(TermId::new(0), TermId::new(0)),
            FormValue::ValueFrozen(..) => Form::ValueFrozen(TermId::new(0), TermId::new(0)),
            FormValue::Sized(..) => Form::Sized(TermId::new(0), TermId::new(0)),
            FormValue::Mend(_, parts) => {
                let holes = vec![TermId::new(0); parts.len()];
                Form::Mend(TermId::new(0), cx.store_mut().add_terms(&holes))
            }
            FormValue::Empty(_, parts) => {
                let holes = vec![TermId::new(0); parts.len()];
                Form::Empty(TermId::new(0), cx.store_mut().add_terms(&holes))
            }
        };
        let parts = self.values(cx, depth, &form.values(), rec)?;
        let made = cx
            .store_mut()
            .form_with_parts(written, &parts)
            .ok_or(CoreError::Malformed)?;
        let id = cx.store_mut().add_form(made);
        Ok(add(cx, Term::Form(id)))
    }

    /// A glued call as it was written: its head, then its spine.
    fn folded(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        head: &UnfoldHead<'r>,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        let base = match head {
            UnfoldHead::Global(id) => add(cx, Term::Global(*id)),
            UnfoldHead::Fix(id, env) => {
                let (id, env) = (*id, *env);
                self.fix(cx, depth, id, &env, rec)?
            }
            UnfoldHead::Local(_) | UnfoldHead::Free(_) => return Err(CoreError::Malformed.into()),
        };
        self.spine(cx, depth, base, spine, rec)
    }

    /// Every value of a list, in order.
    fn values(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        values: &[Value<'r>],
        rec: u32,
    ) -> Result<Vec<TermId>, RenameError> {
        let mut terms = Vec::with_capacity(values.len());
        for value in values {
            terms.push(self.value(cx, depth, value, rec)?);
        }
        Ok(terms)
    }

    /// A head applied to what it holds, or the head alone when it holds
    /// nothing.
    fn call(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        base: TermId,
        args: &[Value<'r>],
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if args.is_empty() {
            return Ok(base);
        }
        let args = self.values(cx, depth, args, rec)?;
        let range = cx.store_mut().add_terms(&args);
        Ok(add(cx, Term::App(base, range)))
    }

    /// Every elimination that waits on a stuck value, the first one first.
    fn spine(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        base: TermId,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        let mut current = base;
        for elim in spine {
            current = match elim {
                Elim::App(args) => {
                    let args = self.values(cx, depth, args, rec)?;
                    let range = cx.store_mut().add_terms(&args);
                    add(cx, Term::App(current, range))
                }
                Elim::Proj(field, name) => add(cx, Term::Proj(current, *field, *name)),
                Elim::Match(id, env) => {
                    let (id, env) = (*id, *env);
                    self.match_elim(cx, depth, current, id, &env, rec)?
                }
                // The values of a scope only follow a meta, which
                // `other_meta` writes with them.
                Elim::Scope(_) => return Err(CoreError::Malformed.into()),
            };
        }
        Ok(current)
    }

    /// The binders of a closure's telescope over fresh variables, each type
    /// under the ones before it. It gives the new telescope, the fresh
    /// variables and the depth under all of them, as quoting does.
    fn telescope(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        closure: &Closure<'r>,
        rec: u32,
    ) -> Result<(TelescopeId, Vec<Value<'r>>, Lvl), RenameError> {
        let count = cx.store().telescope_len(closure.telescope);
        let fresh: Vec<Value> = (0..count)
            .map(|step| Value::var(Lvl(depth.0.saturating_add(step))))
            .collect();
        let open = open_telescope(cx, closure, &fresh, rec)?;
        let mut out = Vec::with_capacity(open.len());
        let mut level = depth;
        for binder in open {
            let ty = self.value(cx, level, &binder.ty, rec)?;
            let default = match &binder.default {
                Some(default) => Some(self.value(cx, level, default, rec)?),
                None => None,
            };
            out.push(Binder {
                name: binder.name,
                ty,
                written: binder.written,
                implicit: binder.implicit,
                role: binder.role,
                key: binder.key,
                default,
            });
            level = Lvl(level.0.saturating_add(1));
        }
        let id = cx.store_mut().add_telescope(&out);
        Ok((id, fresh, level))
    }

    /// A local function, built again over a fresh variable for each of its
    /// binders and one for itself.
    /// What a binding with no definition names (rule 6 of `lang.md` 1.3),
    /// written again as that binding around its own name, as quoting writes
    /// it: the type and the value are read where the binding was made.
    fn bound(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        id: LetId,
        made_in: &Env<'r>,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep.into());
        }
        let next = rec.saturating_add(1);
        let written = self
            .bound
            .borrow()
            .iter()
            .find_map(|(at, env, level, term)| {
                (*at == id && *level == depth && env.is_same(made_in)).then_some(*term)
            });
        if let Some(term) = written {
            return Ok(term);
        }
        let data = cx.store().let_data(id).ok_or(CoreError::BadId)?;
        let ty = eval_at(cx, made_in, data.ty, rec)?;
        let ty = self.value(cx, depth, &ty, next)?;
        let value = eval_at(cx, made_in, data.value, rec)?;
        let value = self.value(cx, depth, &value, next)?;
        let body = add(cx, Term::Var(Ix(0)));
        let made = cx.store_mut().add_let(LetData {
            ty,
            value,
            body,
            ..data
        });
        let term = add(cx, Term::Let(made));
        self.bound.borrow_mut().push((id, *made_in, depth, term));
        Ok(term)
    }

    fn fix(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        id: FixId,
        made_in: &Env<'r>,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep.into());
        }
        let next = rec.saturating_add(1);
        let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
        let closure = Closure {
            env: *made_in,
            telescope: data.telescope,
            body: data.body,
        };
        let (telescope, fresh, level) = self.telescope(cx, depth, &closure, next)?;
        let result = close_body(
            cx,
            &Closure {
                body: data.result,
                ..closure
            },
            &fresh,
            rec,
        )?;
        let result = self.value(cx, level, &result, next)?;
        // The body sees the function itself, innermost.
        let mut under = fresh;
        under.push(Value::var(level));
        let body = close_body(cx, &closure, &under, rec)?;
        let body = self.value(cx, Lvl(level.0.saturating_add(1)), &body, next)?;
        let made = cx.store_mut().add_fix(FixData {
            name: data.name,
            kind: data.kind,
            telescope,
            result,
            body,
            unfold: data.unfold,
        });
        Ok(add(cx, Term::Fix(made)))
    }

    /// A `match` that is stuck on `scrutinee`, built again: the motive under
    /// one binder, each branch under the fields it binds, the catch-all under
    /// none.
    fn match_elim(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        scrutinee: TermId,
        id: MatchId,
        made_in: &Env<'r>,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep.into());
        }
        let next = rec.saturating_add(1);
        let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
        let under_one = made_in.push(cx.region(), Value::var(depth));
        let motive = eval_at(cx, &under_one, data.motive, rec)?;
        let motive = self.value(cx, Lvl(depth.0.saturating_add(1)), &motive, next)?;
        let branches: Vec<BranchData> = cx.store().branches(data.branches).to_vec();
        let mut out = Vec::with_capacity(branches.len());
        for branch in branches {
            let fields = branch_fields(cx.store(), cx.signature(), &branch)?;
            let mut env = *made_in;
            let mut level = depth;
            for _ in 0..fields {
                env = env.push(cx.region(), Value::var(level));
                level = Lvl(level.0.saturating_add(1));
            }
            // The hypotheses stand under the fields, and the body under both.
            let hypotheses = Closure {
                env,
                telescope: branch.hypotheses,
                body: branch.body,
            };
            let (hypotheses, fresh, level) = self.telescope(cx, level, &hypotheses, next)?;
            let env = env.extend(cx.region(), fresh);
            let body = eval_at(cx, &env, branch.body, rec)?;
            let body = self.value(cx, level, &body, next)?;
            out.push(BranchData {
                ctor: branch.ctor,
                // The names point into this same store, so they are kept as
                // they are: the core never reads one.
                names: branch.names,
                hypotheses,
                body,
            });
        }
        let range = cx.store_mut().add_branches(&out);
        let default = match data.default {
            Some(body) => {
                let value = eval_at(cx, made_in, body, rec)?;
                Some(self.value(cx, depth, &value, next)?)
            }
            None => None,
        };
        let place = match data.place {
            Some(place) => {
                let at = eval_at(cx, made_in, place.at, rec)?;
                let access = eval_at(cx, made_in, place.access, rec)?;
                Some(lus_core::term::InPlace {
                    at: self.value(cx, depth, &at, next)?,
                    access: self.value(cx, depth, &access, next)?,
                })
            }
            None => None,
        };
        let made = cx.store_mut().add_match(MatchData {
            scrutinee,
            type_con: data.type_con,
            motive_name: data.motive_name,
            motive,
            branches: range,
            default,
            on_a_binding: false,
            place,
        });
        Ok(add(cx, Term::Match(made)))
    }
}

/// Adds a node the checker made. A solution stands at no place in the source;
/// the meta node it replaces keeps the origin of the hole, and `zonk` puts the
/// solution there.
fn add<'r>(cx: &mut Cx<'r>, term: Term) -> TermId {
    cx.store_mut().add(term, Origin::CHECKER)
}

/// True when a value is the local itself, with nothing applied: what a
/// local with no definition in force stands for.
fn is_the_local(value: &Value<'_>, local: LocalId) -> bool {
    matches!(value, Value::Rigid(Head::Free(found), spine) if *found == local && spine.is_empty())
}

/// A length as a `u32`. A context never holds more variables than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
