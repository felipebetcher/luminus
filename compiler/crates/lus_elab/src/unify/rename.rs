//! The renaming pass of a solution: a value read as a term in the scope of
//! the metavariable it is about to solve.
//!
//! It is not `quote`. The scope check and the occurs check are part of the
//! same walk: a variable the meta reads becomes the variable of its scope it
//! stands for, a variable it does not read is replaced by what a `match`
//! defined it as, and an occurrence of the meta itself is refused. A glued call is kept
//! as it was written and is unfolded only when the folded form fails one of
//! those checks, which is the rule that keeps a solution readable.
//!
//! A check that fails is not an error: the caller postpones the equation. Only
//! a [`CoreError`] ends the definition.
//!
//! The pass walks the same forms `lus_core::quote` walks, closures and spines
//! included, and it is built on the public API of `lus_core`: `apply_spine`,
//! `close_body`, `eval_at`, `force_at`, `open_telescope`, `Lazy::get` and
//! `TermStore`.

use std::cell::RefCell;
use std::collections::BTreeMap;

use lus_core::eval::{Cx, apply_spine, close_body, eval_at, force_at, open_telescope};
use lus_term::children::branch_fields;
use lus_term::error::{CoreError, MAX_DEPTH};

use crate::unify::Scope;
use lus_core::quote::{QuoteMode, quote_at};
use lus_core::value::{Closure, Elim, Env, FormValue, Head, Levels, Spine, UnfoldHead, Value};
use lus_term::ids::{
    FixId, GlobalId, Ix, LetId, Lvl, MatchId, MetaId, Origin, TelescopeId, TermId,
};
use lus_term::term::{Binder, BranchData, FixData, Form, LetData, MatchData, SortClass, Term};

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

/// The solution of `meta` as a term in its scope: `value`, which stands
/// under `outer` binders, written with each variable the meta reads as the
/// variable of its scope it stands for (`scope`), and each variable of
/// `more` as one binder after the scope, in order.
///
/// # Cost
///
/// One walk of `value` ([`Rename::value`]), which reads each part once, builds
/// the map of the spine, and writes a term for each part: linear in the size of
/// the value as quote reads it. A solved meta in it is applied to its solution and
/// that is walked too. A glued call is written folded first; when a check
/// (the occurs check or the scope check) refuses it, it is unfolded and walked
/// again, so a call that fails the check is read twice, and calls nested in
/// calls multiply that. Nothing is kept between calls: each solution is renamed
/// from scratch.
///
/// # Called by
///
/// `crate::unify::Solver::solve`.
pub fn rename<'r>(
    cx: &mut Cx<'r>,
    meta: MetaId,
    outer: Lvl,
    scope: &Scope,
    more: &[Lvl],
    value: &Value<'r>,
) -> Result<TermId, RenameError> {
    let depth = cx.metas().depth(meta);
    let mut extra = BTreeMap::new();
    for (place, &level) in more.iter().enumerate() {
        extra.insert(level, Lvl(depth.0.saturating_add(count(place))));
    }
    let pass = Rename {
        meta,
        scope: scope.clone(),
        depth,
        more: extra,
        outer,
        binders: depth.0.saturating_add(count(more.len())),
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
    /// How the meta reads the variables of its scope.
    scope: Scope,
    /// How many binders its scope has.
    depth: Lvl,
    /// The binder each variable of a call of the meta becomes, after its
    /// scope.
    more: BTreeMap<Lvl, Lvl>,
    /// The depth the equation stands at. A variable below it belongs to the
    /// context; one at it or above belongs to the value itself.
    outer: Lvl,
    /// How many binders the solution stands under: the scope, then the
    /// variables of a call.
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

    /// The binder a variable becomes, and `None` for one the meta cannot see.
    fn target(&self, cx: &Cx<'r>, level: Lvl) -> Option<Lvl> {
        if level.0 >= self.outer.0 {
            return Some(Lvl(self.binders.saturating_add(level.0 - self.outer.0)));
        }
        if let Some(found) = self.more.get(&level) {
            return Some(*found);
        }
        match &self.scope {
            // A transparent binding that is no name is no variable a
            // solution names: read in another scope, it would be given no
            // value there.
            Scope::Own => cx.metas().keeps_level(self.meta, level).then_some(level),
            Scope::Given(map) => map.get(&level).copied(),
        }
    }

    /// An unsolved meta other than the one solved, with what waits on it:
    /// alone where it reads its scope and every level of it stands for
    /// itself in the solution, and otherwise with the variables of its
    /// scope written out, each of which has to be one the solution may
    /// name (`lang.md` 2.3).
    fn other_meta(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        meta: MetaId,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        let (given, rest) = match spine.as_slice() {
            [Elim::Scope(args), rest @ ..] => (Some(args), Spine::of(cx.region(), rest)),
            _ => (None, *spine),
        };
        let scope = cx.metas().depth(meta);
        let base = match given {
            Some(args) => {
                let args = self.values(cx, depth, args, rec)?;
                let range = cx.store_mut().add_terms(&args);
                add(cx, Term::MetaIn(meta, range))
            }
            None if self.scope == Scope::Own
                && scope.0 <= self.depth.0
                && self.more.is_empty()
                && (!cx.metas().names_definitions(meta)
                    || cx.metas().names_definitions(self.meta)) =>
            {
                add(cx, Term::Meta(meta))
            }
            None => {
                let kept = cx.metas().kept(meta);
                let target_depth = self.target_depth(depth);
                let mut args = Vec::with_capacity(kept.len());
                for level in kept.iter() {
                    match self.target(cx, *level) {
                        Some(target) => {
                            let ix = target.to_index(target_depth).ok_or(Blocked::Escapes)?;
                            args.push(add(cx, Term::Var(ix)));
                        }
                        // A binding the other meta may name and this one
                        // may not is given the value it has where this meta
                        // was made, which is of this meta's scope.
                        None if self.scope == Scope::Own && level.0 < self.depth.0 => {
                            let given = cx
                                .metas()
                                .scope(self.meta)
                                .and_then(|scope| scope.env.at_level(*level).cloned())
                                .ok_or(Blocked::Escapes)?;
                            args.push(self.value(cx, depth, &given, rec)?);
                        }
                        None => return Err(Blocked::Escapes.into()),
                    }
                }
                let range = cx.store_mut().add_terms(&args);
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
        if let Some(level) = cx.named(value)
            && let Some(target) = self.target(cx, level)
            && let Some(ix) = target.to_index(self.target_depth(depth))
        {
            return Ok(add(cx, Term::Var(ix)));
        }
        match value {
            // A built-in form of memory is renamed part by part
            // (`lang.md` 2.10).
            Value::Rigid(Head::Form(form), spine) => {
                let base = self.form(cx, depth, form, next)?;
                self.spine(cx, depth, base, spine, next)
            }
            // A cast that does not compute is renamed part by part
            // (`lang.md` 1.5).
            Value::Rigid(Head::Cast(cast), spine) => {
                let mut parts = Vec::with_capacity(4);
                for part in [cast.from, cast.to, cast.eq, cast.value] {
                    parts.push(self.value(cx, depth, &part, next)?);
                }
                let run = cx.store_mut().add_terms(&parts);
                let base = add(cx, Term::Cast(run));
                self.spine(cx, depth, base, spine, next)
            }
            Value::Rigid(Head::Ap(ap), spine) => {
                let mut parts = Vec::with_capacity(4);
                for part in [ap.family, ap.left, ap.right, ap.eq] {
                    parts.push(self.value(cx, depth, &part, next)?);
                }
                let run = cx.store_mut().add_terms(&parts);
                let base = add(cx, Term::Ap(run));
                self.spine(cx, depth, base, spine, next)
            }
            // An array type is renamed part by part (`lang.md` 2.10).
            Value::Array(parts) => {
                let elem = self.value(cx, depth, &parts.0, next)?;
                let len = self.value(cx, depth, &parts.1, next)?;
                Ok(add(cx, Term::Array(elem, len)))
            }
            Value::Rigid(Head::Var(level), spine) => self.variable(cx, depth, *level, spine, next),
            Value::Rigid(Head::Global(id, levels), spine) => {
                let base = mention(cx, *id, *levels);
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
            // A binding is renamed as what it stands for: no term names it.
            Value::Unfold(UnfoldHead::Local(_), _, _) => {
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
            Value::TypeCon(id, args, ..) => {
                let base = {
                    let made = lus_core::make::type_con(cx, *id);
                    add(cx, made)
                };
                self.call(cx, depth, base, args, next)
            }
            Value::Ctor(id, args, ..) => {
                let base = {
                    let made = lus_core::make::ctor(cx, *id);
                    add(cx, made)
                };
                self.call(cx, depth, base, args, next)
            }
            Value::Nat(number) => {
                let id = cx.store_mut().add_nat((**number).clone());
                Ok(add(cx, Term::Nat(id)))
            }
            Value::Integer(..) => {
                let (ty, bits) = value.as_integer().ok_or(CoreError::Malformed)?;
                Ok(add(cx, Term::Integer(ty, bits)))
            }
            Value::Str(id) => Ok(add(cx, Term::Str(*id))),
        }
    }

    /// A variable with what waits on it. One the meta can see becomes its
    /// binder; one it cannot is replaced by what a `match` defined it as, and
    /// without a definition it escapes.
    fn variable(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        level: Lvl,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if let Some(target) = self.target(cx, level) {
            let ix = target
                .to_index(self.target_depth(depth))
                .ok_or(CoreError::BadId)?;
            let base = add(cx, Term::Var(ix));
            return self.spine(cx, depth, base, spine, rec);
        }
        let Some(definition) = cx.def(level).cloned() else {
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
            FormValue::Begin(.., ctor) => Form::Begin(TermId::new(0), TermId::new(0), *ctor),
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
            UnfoldHead::Global(id, levels) => mention(cx, *id, *levels),
            UnfoldHead::Fix(id, env) => {
                let (id, env) = (*id, *env);
                self.fix(cx, depth, id, &env, rec)?
            }
            UnfoldHead::Local(_) => return Err(CoreError::Malformed.into()),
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
                default_found: binder.default_found,
                declared: binder.declared,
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
                // A step names equations by number and no node of the store.
                trace: branch.trace,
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
                Some(lus_term::term::InPlace {
                    at: self.value(cx, depth, &at, next)?,
                    access: self.value(cx, depth, &access, next)?,
                })
            }
            None => None,
        };
        let of = match data.of {
            Some(of) => {
                let ty = eval_at(cx, made_in, of, rec)?;
                Some(self.value(cx, depth, &ty, next)?)
            }
            None => None,
        };
        let respects = match data.respects {
            Some(proof) => {
                let proof = eval_at(cx, made_in, proof, rec)?;
                Some(self.value(cx, depth, &proof, next)?)
            }
            None => None,
        };
        // The arguments of the scrutinee's type stand where it does.
        let invert = match data.invert {
            Some(invert) => {
                let written: Vec<TermId> = cx.store().terms(invert).to_vec();
                let mut made = Vec::with_capacity(written.len());
                for term in written {
                    let value = eval_at(cx, made_in, term, rec)?;
                    made.push(self.value(cx, depth, &value, next)?);
                }
                Some(cx.store_mut().add_terms(&made))
            }
            None => None,
        };
        let made = cx.store_mut().add_match(MatchData {
            omitted: data.omitted,
            scrutinee,
            type_con: data.type_con,
            motive_name: data.motive_name,
            motive,
            branches: range,
            default,
            place,
            of,
            respects,
            invert,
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

/// A mention of `id` at the levels a value of it stands at: one sort for
/// each, and none for its own levels (`lang.md` 1.4). Levels name no
/// variable, so they stand in any scope as they are.
fn mention<'r>(cx: &mut Cx<'r>, id: GlobalId, levels: Levels<'r>) -> TermId {
    let sorts: Vec<TermId> = levels
        .as_slice()
        .iter()
        .map(|&level| add(cx, Term::Sort(level, SortClass::Any)))
        .collect();
    let instance = cx.store_mut().add_terms(&sorts);
    add(cx, Term::Global(id, instance))
}

/// A length as a `u32`. A context never holds more variables than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
