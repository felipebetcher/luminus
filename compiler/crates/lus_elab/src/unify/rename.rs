//! The renaming pass of a solution: a value read as a term under
//! the binders of the metavariable it is about to solve.
//!
//! It is not `quote`. The scope check and the occurs check are part of the
//! same walk: a variable of the spine becomes the binder it stands for, a
//! variable that is not in the spine is replaced by what a `match` defined it
//! as, and an occurrence of the meta itself is refused. A glued call is kept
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

use std::collections::BTreeMap;

use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::eval::{Cx, apply_spine, close_body, eval_at, force_at, open_telescope};
use lus_core::ids::{FixId, Ix, LetId, Lvl, MatchId, MetaId, Origin, PlaceId, TelescopeId, TermId};
use lus_core::quote::{QuoteMode, quote_at};
use lus_core::term::{
    Binder, BranchData, FixData, Form, LendKind, LetData, MatchData, Place, Term,
};
use lus_core::value::{
    Closure, Elim, Env, FormValue, Head, MemoryHead, PlaceValue, Spine, UnfoldHead, Value,
};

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

/// The body of the solution of `meta`: `value`, which stands under `outer`
/// binders, written under one binder for each variable of `spine`.
///
/// The variables of `spine` are distinct and in the order the meta is applied
/// to them, so the variable at place `i` becomes the binder at level `i`.
pub fn rename(
    cx: &mut Cx,
    meta: MetaId,
    outer: Lvl,
    spine: &[Lvl],
    value: &Value,
) -> Result<TermId, RenameError> {
    let mut map = BTreeMap::new();
    for (place, &level) in spine.iter().enumerate() {
        map.insert(level, Lvl(count(place)));
    }
    let pass = Rename {
        meta,
        map,
        outer,
        binders: count(spine.len()),
    };
    pass.value(cx, outer, value, 0)
}

/// One run of the pass: what it is solving, and where the variables it may
/// keep go.
struct Rename {
    /// The meta the solution is for, which the solution may not mention.
    meta: MetaId,
    /// The binder each variable of the spine becomes.
    map: BTreeMap<Lvl, Lvl>,
    /// The depth the equation stands at. A variable below it belongs to the
    /// context; one at it or above belongs to the value itself.
    outer: Lvl,
    /// How many binders the solution has.
    binders: u32,
}

impl Rename {
    /// The depth of the solution where the value stands at `depth`. The
    /// binders the value opens on the way are the same on both sides, so the
    /// two depths move together.
    fn target_depth(&self, depth: Lvl) -> Lvl {
        Lvl(self
            .binders
            .saturating_add(depth.0.saturating_sub(self.outer.0)))
    }

    /// The binder a variable becomes, and `None` for one the meta cannot see.
    fn target(&self, level: Lvl) -> Option<Lvl> {
        if level.0 < self.outer.0 {
            self.map.get(&level).copied()
        } else {
            Some(Lvl(self.binders.saturating_add(level.0 - self.outer.0)))
        }
    }

    /// One value, where it stands under `depth` binders.
    fn value(
        &self,
        cx: &mut Cx,
        depth: Lvl,
        value: &Value,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep.into());
        }
        let next = rec.saturating_add(1);
        match value {
            // A built-in form of memory is renamed part by part
            // (`lang.md` 2.10).
            Value::Rigid(Head::Form(form), spine) => {
                let base = self.form(cx, depth, form, next)?;
                self.spine(cx, depth, base, spine, next)
            }
            // The terms of cells (`lang.md` 2.10 and 4.6) are renamed part
            // by part, a place by its variables.
            Value::Array(parts) => {
                let elem = self.value(cx, depth, &parts.0, next)?;
                let len = self.value(cx, depth, &parts.1, next)?;
                Ok(add(cx, Term::Array(elem, len)))
            }
            Value::Lent(kind, parts) => {
                let ty = self.value(cx, depth, &parts.0, next)?;
                let place = self.place(cx, depth, &parts.1, next)?;
                Ok(add(
                    cx,
                    match kind {
                        LendKind::Ref => Term::Ref(ty, place),
                        LendKind::Mut => Term::Mut(ty, place),
                    },
                ))
            }
            // A variable of type `Place` is no cell: it is renamed as the
            // variable it is (`lang.md` 4.6).
            Value::Place(place) => match &**place {
                PlaceValue::Abstract(value) => self.value(cx, depth, value, next),
                _ => {
                    let place = self.place(cx, depth, place, next)?;
                    Ok(add(cx, Term::Place(place)))
                }
            },
            // A stuck operation on a cell is rigid: it is its place, whose
            // variables are renamed like any other (`lang.md` 2.10).
            Value::Rigid(Head::Memory(stuck), spine) => {
                let base = self.memory(cx, depth, stuck, next)?;
                self.spine(cx, depth, base, spine, next)
            }
            Value::Rigid(Head::Var(level), spine) => self.variable(cx, depth, *level, spine, next),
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
                let (id, env) = (*id, env.clone());
                let base = self.fix(cx, depth, id, &env, next)?;
                self.spine(cx, depth, base, spine, next)
            }
            Value::Rigid(Head::Bound(id, env), spine) => {
                let (id, env) = (*id, env.clone());
                let base = self.bound(cx, depth, id, &env, next)?;
                self.spine(cx, depth, base, spine, next)
            }
            Value::Flex(meta, spine) => {
                // A solved meta stands for its solution, as it does everywhere
                // elsewhere.
                if let Some(solution) = cx.metas().lookup(*meta).cloned() {
                    let value = apply_spine(cx, solution, spine.clone(), rec)?;
                    return self.value(cx, depth, &value, next);
                }
                if *meta == self.meta {
                    return Err(Blocked::Occurs.into());
                }
                let base = add(cx, Term::Meta(*meta));
                self.spine(cx, depth, base, spine, next)
            }
            Value::Unfold(head, spine, _) => {
                let folded = self.folded(cx, depth, head, spine, next);
                match folded {
                    // A glued call is kept as it was written. Only a check it
                    // fails makes the pass look at what it unfolds to.
                    Err(RenameError::Blocked(blocked)) => {
                        let forced = force_at(cx, value.clone(), rec)?;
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
                let id = cx.store_mut().add_nat(number.clone());
                Ok(add(cx, Term::Nat(id)))
            }
            Value::U64(number) => Ok(add(cx, Term::U64(*number))),
            Value::Integer(ty, bits) => Ok(add(cx, Term::Integer(*ty, *bits))),
            Value::Str(id) => Ok(add(cx, Term::Str(*id))),
        }
    }

    /// A variable with what waits on it. One the meta can see becomes its
    /// binder; one it cannot is replaced by what a `match` defined it as, and
    /// without a definition it escapes.
    fn variable(
        &self,
        cx: &mut Cx,
        depth: Lvl,
        level: Lvl,
        spine: &Spine,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if let Some(target) = self.target(level) {
            let ix = target
                .to_index(self.target_depth(depth))
                .ok_or(CoreError::BadId)?;
            let base = add(cx, Term::Var(ix));
            return self.spine(cx, depth, base, spine, rec);
        }
        let Some(definition) = cx.def(level).cloned() else {
            return Err(Blocked::Escapes.into());
        };
        let value = apply_spine(cx, definition, spine.clone(), rec)?;
        self.value(cx, depth, &value, rec)
    }

    /// A built-in form of memory, with each value it holds renamed.
    fn form(
        &self,
        cx: &mut Cx,
        depth: Lvl,
        form: &FormValue,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        // The form is written out as it stands, which gives it its shape,
        // and each part is then written again under the binders of the
        // solution.
        let written = match form {
            FormValue::Part(_) | FormValue::Bytes(_) | FormValue::Frozen(_) => {
                let value = Value::Rigid(Head::Form(std::rc::Rc::new(form.clone())), Vec::new());
                return Ok(quote_at(cx, depth, &value, QuoteMode::Folded, rec)?);
            }
            FormValue::Cell(_) => Form::Cell(TermId::new(0)),
            FormValue::Frame(_) => Form::Frame(TermId::new(0)),
            FormValue::End(..) => Form::End(TermId::new(0), TermId::new(0)),
            FormValue::Field(_, field, name) => Form::Field(TermId::new(0), *field, *name),
            FormValue::Cut(_) => Form::Cut(TermId::new(0)),
            FormValue::Mend(_, parts) => {
                let holes = vec![TermId::new(0); parts.len()];
                Form::Mend(TermId::new(0), cx.store_mut().add_terms(&holes))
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

    /// A stuck operation on a cell, with its place renamed.
    fn memory(
        &self,
        cx: &mut Cx,
        depth: Lvl,
        stuck: &MemoryHead,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        Ok(match stuck {
            // A term names no time: the operation waits again on the
            // innermost twin of its cell where the solution is read.
            MemoryHead::Val(pointer) | MemoryHead::ValAt(pointer, _) => {
                let pointer = self.place(cx, depth, pointer, rec)?;
                add(cx, Term::Val(pointer))
            }
            MemoryHead::Read(place) | MemoryHead::ReadAt(place, _) => {
                let place = self.place(cx, depth, place, rec)?;
                add(cx, Term::Read(place))
            }
            MemoryHead::Write(place, value) => {
                let place = self.place(cx, depth, place, rec)?;
                let value = self.value(cx, depth, value, rec)?;
                add(cx, Term::Write(place, value))
            }
            MemoryHead::Lend(kind, place) => {
                let place = self.place(cx, depth, place, rec)?;
                add(cx, Term::Lend(*kind, place))
            }
        })
    }

    /// A place, with each variable it starts at renamed. A cell is its
    /// binder and never what the binder holds (`lang.md` 4.6), so a cell
    /// the solution cannot see escapes, whatever a `match` defined it as.
    fn place(
        &self,
        cx: &mut Cx,
        depth: Lvl,
        place: &PlaceValue,
        rec: u32,
    ) -> Result<PlaceId, RenameError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep.into());
        }
        let next = rec.saturating_add(1);
        let parts = match place {
            PlaceValue::Cell(level) => Place::Cell(self.index_of(depth, *level)?),
            PlaceValue::Abstract(Value::Rigid(Head::Var(level), spine)) if spine.is_empty() => {
                Place::Abstract(self.index_of(depth, *level)?)
            }
            PlaceValue::Abstract(_) => return Err(CoreError::Malformed.into()),
            PlaceValue::Term(value) => Place::Term(self.value(cx, depth, value, next)?),
            PlaceValue::Static => Place::Static,
            PlaceValue::Val(inner) => Place::Val(self.place(cx, depth, inner, next)?),
            PlaceValue::Proj(inner, field, name) => {
                Place::Proj(self.place(cx, depth, inner, next)?, *field, *name)
            }
            PlaceValue::Index(inner, index) => {
                let inner = self.place(cx, depth, inner, next)?;
                let index = self.value(cx, depth, index, next)?;
                Place::Index(inner, index)
            }
        };
        Ok(cx.store_mut().add_place(parts))
    }

    /// The index a variable of a place becomes, or the escape of one the
    /// solution cannot see.
    fn index_of(&self, depth: Lvl, level: Lvl) -> Result<Ix, RenameError> {
        let target = self.target(level).ok_or(Blocked::Escapes)?;
        Ok(target
            .to_index(self.target_depth(depth))
            .ok_or(CoreError::BadId)?)
    }

    /// A glued call as it was written: its head, then its spine.
    fn folded(
        &self,
        cx: &mut Cx,
        depth: Lvl,
        head: &UnfoldHead,
        spine: &Spine,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        let base = match head {
            UnfoldHead::Global(id) => add(cx, Term::Global(*id)),
            UnfoldHead::Fix(id, env) => {
                let (id, env) = (*id, env.clone());
                self.fix(cx, depth, id, &env, rec)?
            }
        };
        self.spine(cx, depth, base, spine, rec)
    }

    /// Every value of a list, in order.
    fn values(
        &self,
        cx: &mut Cx,
        depth: Lvl,
        values: &[Value],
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
        cx: &mut Cx,
        depth: Lvl,
        base: TermId,
        args: &[Value],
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
        cx: &mut Cx,
        depth: Lvl,
        base: TermId,
        spine: &Spine,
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
                    let (id, env) = (*id, env.clone());
                    self.match_elim(cx, depth, current, id, &env, rec)?
                }
            };
        }
        Ok(current)
    }

    /// The binders of a closure's telescope over fresh variables, each type
    /// under the ones before it. It gives the new telescope, the fresh
    /// variables and the depth under all of them, as quoting does.
    fn telescope(
        &self,
        cx: &mut Cx,
        depth: Lvl,
        closure: &Closure,
        rec: u32,
    ) -> Result<(TelescopeId, Vec<Value>, Lvl), RenameError> {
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
                twin_of: binder.twin_of,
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
        cx: &mut Cx,
        depth: Lvl,
        id: LetId,
        made_in: &Env,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep.into());
        }
        let next = rec.saturating_add(1);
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
            twin_of: None,
            ..data
        });
        Ok(add(cx, Term::Let(made)))
    }

    fn fix(
        &self,
        cx: &mut Cx,
        depth: Lvl,
        id: FixId,
        made_in: &Env,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep.into());
        }
        let next = rec.saturating_add(1);
        let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
        let closure = Closure {
            env: made_in.clone(),
            telescope: data.telescope,
            body: data.body,
        };
        let (telescope, fresh, level) = self.telescope(cx, depth, &closure, next)?;
        let result = close_body(
            cx,
            &Closure {
                body: data.result,
                ..closure.clone()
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
        cx: &mut Cx,
        depth: Lvl,
        scrutinee: TermId,
        id: MatchId,
        made_in: &Env,
        rec: u32,
    ) -> Result<TermId, RenameError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep.into());
        }
        let next = rec.saturating_add(1);
        let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
        let under_one = made_in.push(Value::var(depth));
        let motive = eval_at(cx, &under_one, data.motive, rec)?;
        let motive = self.value(cx, Lvl(depth.0.saturating_add(1)), &motive, next)?;
        let branches: Vec<BranchData> = cx.store().branches(data.branches).to_vec();
        let mut out = Vec::with_capacity(branches.len());
        for branch in branches {
            let fields = branch_fields(cx, &branch);
            let mut env = made_in.clone();
            let mut level = depth;
            for _ in 0..fields {
                env = env.push(Value::var(level));
                level = Lvl(level.0.saturating_add(1));
            }
            // The hypotheses stand under the fields, and the body under both.
            let hypotheses = Closure {
                env: env.clone(),
                telescope: branch.hypotheses,
                body: branch.body,
            };
            let (hypotheses, fresh, level) = self.telescope(cx, level, &hypotheses, next)?;
            let env = env.extend(fresh);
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
        let made = cx.store_mut().add_match(MatchData {
            scrutinee,
            type_con: data.type_con,
            motive_name: data.motive_name,
            motive,
            branches: range,
            default,
        });
        Ok(add(cx, Term::Match(made)))
    }
}

/// Adds a node the checker made. A solution stands at no place in the source;
/// the meta node it replaces keeps the origin of the hole, and `zonk` puts the
/// solution there.
fn add(cx: &mut Cx, term: Term) -> TermId {
    cx.store_mut().add(term, Origin::CHECKER)
}

/// How many variables a branch binds: the fields its constructor declares, or,
/// for the branch of a tuple, the names the pattern wrote. It is the rule
/// quoting follows, so the two agree on every term.
fn branch_fields(cx: &Cx, branch: &BranchData) -> u32 {
    match branch.ctor {
        Some(ctor) => cx
            .signature()
            .ctor(ctor)
            .map_or(0, |decl| cx.store().telescope_len(decl.fields)),
        None => count(cx.store().names(branch.names).len()),
    }
}

/// A length as a `u32`. A context never holds more variables than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
