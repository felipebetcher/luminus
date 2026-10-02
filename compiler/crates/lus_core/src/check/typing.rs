//! Typing of core terms.
//!
//! Every core term has a type that can be found from the term alone, and this
//! is where that is done. It *finds* a type and never compares two: the
//! elaborator already checked what it built and a later checking layer checks
//! it again, so a pass that only has to know the type of a position — the
//! classes of a call, the type of a field, what a branch learns — asks here and
//! nothing more. The comparisons are few: the hypotheses of a branch, which a
//! pass that enters a branch binds, so it checks that they are the ones the
//! branch owes (`lang.md` 2.6); and the memory terms (`lang.md` 2.10, 4.6),
//! whose type is read off their place, so the place has to name a cell of
//! the type written, a write has to fit its cell, the elements of a list its
//! element type, and the out twin of a `mut` parameter the layout of the
//! cell it lends. The class of a binder at the instance where
//! it stands (`lang.md` 1.3, rule 2) is asked here too, since the passes that
//! count ask it of the same binders.
//!
//! Nothing here changes a term. Writing the type of a `Lam`, of a constructor
//! or of a type former adds new nodes, as quoting does, and the term that was
//! typed is left as it was.
//!
//! Every function counts how deep it has gone, so a term nested past
//! `MAX_DEPTH` answers `CoreError::TooDeep`. A term that cannot be — a call
//! whose callee is no function, a function of no parameter, a field past the
//! end of a tuple, a `match` on a value with no constructors — is
//! `CoreError::Malformed` or `BadId`, and never a panic.

use std::collections::VecDeque;

use std::rc::Rc;

use num_bigint::BigUint;

use super::count::held_in;
use crate::class::{self, Class4, class_held_tracked, class_of};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::force_at_with;
use crate::eval::{Cx, Unfolding, close_body, eval_at, eval_place, force_at, open_telescope};
use crate::eval::{apply, global_value, number_of, place_value, project_at};
use crate::ids::{Class, CtorId, GlobalId, Ix, Lvl, Origin, PlaceId, TelescopeId};
use crate::ids::{TermId, TypeConId};
use crate::index_unify::{Indices, unify_indices_at};
use crate::integer::integer_type_value;
use crate::level::LevelGraph;
use crate::nat;
use crate::quote::{QuoteMode, quote_at};
use crate::term::{
    Binder, BranchData, FixKind, LendKind, MatchData, PiClass, Place, Role, SortClass, Term,
    Written,
};
use crate::value::{Args, Elim, Env, Head, Lazy, PlaceValue, UnfoldHead, Value};

// ---- the context ------------------------------------------------------------

/// One binder in scope while a term is typed.
#[derive(Clone, Debug)]
struct Entry {
    /// Its type.
    ty: Value,
    /// What it is bound to, when a `Let` bound it.
    value: Option<Value>,
    /// The environment as it was before this binder. Leaving a scope puts it
    /// back, which costs one pointer copy.
    env_before: Env,
    /// The place this binder is the twin of, when it is one: the key the
    /// apartness of the cells of one array is checked against.
    twin_of: Option<PlaceValue>,
}

/// The binders a term stands under: for each level, its type as a value, and
/// its definition when a `Let` gave it one. A binder has the class of its
/// type (`lang.md` 1.3, rule 2), so nothing else is kept.
///
/// A binder of a `Lam`, of a `Fix` or of a branch is a variable; a `Let` is
/// transparent, so the environment holds its value and a use of it computes
/// (`lang.md` 2.2).
#[derive(Clone, Default, Debug)]
pub struct Locals {
    /// One for each level, the outermost first.
    entries: Vec<Entry>,
    /// What the binders stand for, which is what a term of this scope is
    /// evaluated in.
    env: Env,
}

impl Locals {
    /// A scope with no binder in it, which is where a closed term stands.
    pub fn new() -> Locals {
        Locals::default()
    }

    /// How many binders are in scope, which is what a caller gives back to
    /// [`Locals::truncate`].
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True when no binder is in scope.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// How many binders are in scope, as a de Bruijn level: the level the next
    /// binder takes.
    pub fn depth(&self) -> Lvl {
        Lvl(count(self.entries.len()))
    }

    /// What the binders in scope stand for.
    pub fn env(&self) -> &Env {
        &self.env
    }

    /// The type of the binder at a level, or `None` when no binder is there.
    pub fn ty(&self, level: Lvl) -> Option<&Value> {
        self.entries.get(level.0 as usize).map(|entry| &entry.ty)
    }

    /// What the binder at a level is bound to, when a `Let` bound it.
    pub fn definition(&self, level: Lvl) -> Option<&Value> {
        self.entries.get(level.0 as usize)?.value.as_ref()
    }

    /// Brings a variable into scope and gives its level: a parameter, a field
    /// of a branch, the self name of a local function.
    pub fn push_bound(&mut self, ty: Value) -> Lvl {
        let level = self.depth();
        // The environment keeps the type too: a call through the variable
        // is read by it (rule 6 of `lang.md` 1.3).
        let env = self.env.push_typed(Value::var(level), ty.clone());
        self.entries.push(Entry {
            ty,
            value: None,
            env_before: self.env.clone(),
            twin_of: None,
        });
        self.env = env;
        level
    }

    /// Brings a transparent binding into scope and gives its level. The
    /// environment holds its value, so a use of it unfolds to that value.
    pub fn push_defined(&mut self, ty: Value, value: Value) -> Lvl {
        let level = self.depth();
        self.entries.push(Entry {
            ty,
            value: Some(value.clone()),
            env_before: self.env.clone(),
            twin_of: None,
        });
        self.env = self.env.push(value);
        level
    }

    /// Brings a variable into scope as a binder of a telescope does: when the
    /// binder is the twin of a place, the environment knows it as that
    /// place's content, as evaluation does (`lang.md` 2.10). The place is read
    /// under the binders before this one.
    pub fn push_bound_twin(
        &mut self,
        cx: &Cx,
        ty: Value,
        twin_of: Option<Place>,
        rec: u32,
    ) -> Result<Lvl, CoreError> {
        let Some(place) = twin_of else {
            return Ok(self.push_bound(ty));
        };
        let place = Self::static_refused(&self.env, place_value(cx, &self.env, place, rec)?)?;
        let level = self.depth();
        let held = crate::eval::held_content(cx, &ty, Value::var(level), rec)?;
        self.entries.push(Entry {
            ty,
            value: None,
            env_before: self.env.clone(),
            twin_of: Some(place.clone()),
        });
        self.env = match held {
            Some(content) => self
                .env
                .push_twin_holding(Value::var(level), content, place),
            None => self.env.push_twin(Value::var(level), place),
        };
        Ok(level)
    }

    /// Brings a transparent binding into scope as a `Let` does: when it is the
    /// twin of a place, the environment knows its value as that place's
    /// content from here on (`lang.md` 2.10).
    pub fn push_defined_twin(
        &mut self,
        cx: &Cx,
        ty: Value,
        value: Value,
        twin_of: Option<Place>,
        rec: u32,
    ) -> Result<Lvl, CoreError> {
        let Some(place) = twin_of else {
            return Ok(self.push_defined(ty, value));
        };
        let place = Self::static_refused(&self.env, place_value(cx, &self.env, place, rec)?)?;
        let level = self.depth();
        self.entries.push(Entry {
            ty,
            value: Some(value.clone()),
            env_before: self.env.clone(),
            twin_of: Some(place.clone()),
        });
        self.env = self.env.push_twin(value, place);
        Ok(level)
    }

    /// The place a twin is keyed at, which names a cell: static data names none
    /// and overlaps nothing, so no twin stands for it (`lang.md` 4.6).
    fn static_refused(env: &Env, place: PlaceValue) -> Result<PlaceValue, CoreError> {
        let place = env.resolved(&place).unwrap_or(place);
        match place.root() {
            PlaceValue::Static => Err(CoreError::Malformed),
            _ => Ok(place),
        }
    }

    /// Leaves a scope: every binder past `len` goes away, and the environment
    /// is the one that stood before the first of them.
    pub fn truncate(&mut self, len: usize) {
        if self.entries.len() <= len {
            return;
        }
        if let Some(entry) = self.entries.get(len) {
            self.env = entry.env_before.clone();
        }
        self.entries.truncate(len);
    }
}

// ---- the type of a term -----------------------------------------------------

/// The type of a term, under the binders it stands in.
///
/// It writes the types it has to build into the store, and index unification
/// inside [`enter_branch`] records level edges, which is why it takes the
/// context and the level graph to change.
pub fn type_of(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    term: TermId,
) -> Result<Value, CoreError> {
    type_of_at(cx, levels, locals, term, 0)
}

/// The same, counting from a depth a caller already reached. A pass that walks
/// a term and asks for types as it goes uses this, so that one count bounds
/// the whole stack.
pub fn type_of_at(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    term: TermId,
    rec: u32,
) -> Result<Value, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    match node {
        Term::Array(elem, len) => array_type(cx, levels, locals, elem, len, next),
        Term::Ref(ty, place) | Term::Mut(ty, place) => {
            lent_type(cx, levels, locals, ty, place, next)
        }
        // A lend has the lend type of its place: what the cell holds, and the
        // cell (`lang.md` 4.6). A variable of type `Place` names no cell to
        // lend.
        Term::Lend(kind, place) => {
            runs(cx, levels, locals, place, next)?;
            let held = held_type(cx, levels, locals, place, next)?.ok_or(CoreError::Malformed)?;
            let place = eval_place(cx, locals.env(), place, next)?;
            Ok(Value::Lent(kind, Rc::new((held, place))))
        }
        // A read has the type its cell holds (`lang.md` 2.10).
        Term::Read(place) => {
            runs(cx, levels, locals, place, next)?;
            held_type(cx, levels, locals, place, next)?.ok_or(CoreError::Malformed)
        }
        Term::Write(place, value) => write_type(cx, levels, locals, place, value, next),
        Term::Val(pointer) => content_type(cx, levels, locals, pointer, next),
        // A concrete place is a term of the prelude's `Place`, and it has to
        // name a cell in scope. A variable of type `Place` is no cell, and is
        // written as the variable (`lang.md` 4.6).
        Term::Place(place) => {
            let held = held_type(cx, levels, locals, place, next)?;
            // Static data and a place a term gives name no one cell to hold.
            let names_no_cell = matches!(
                cx.store().place(place),
                Some(Place::Static | Place::Term(_))
            );
            if held.is_none() && !names_no_cell {
                return Err(CoreError::Malformed);
            }
            let place_type = cx.signature().builtins().place.ok_or(CoreError::BadId)?;
            global_value(cx, place_type)
        }
        Term::List(elem, items) => {
            let elem = type_value(cx, levels, locals, elem, next)?;
            for item in cx.store().terms(items).to_vec() {
                of_type(cx, levels, locals, item, &elem, next)?;
            }
            list_of(cx, elem)
        }
        Term::Repeat(elem, item, count) => {
            let elem = type_value(cx, levels, locals, elem, next)?;
            of_type(cx, levels, locals, item, &elem, next)?;
            is_nat(cx, levels, locals, count, next)?;
            list_of(cx, elem)
        }
        // The term written and its value form have one type. The term is only
        // typed: it is erased, and the value form is what runs (`lang.md`
        // 2.15).
        Term::Const(written, value) => {
            let ty = type_of_at(cx, levels, locals, written, next)?;
            of_type(cx, levels, locals, value, &ty, next)?;
            Ok(ty)
        }
        Term::Var(ix) => {
            let level = Lvl::of_index(locals.depth(), ix).ok_or(CoreError::BadId)?;
            locals.ty(level).cloned().ok_or(CoreError::BadId)
        }
        Term::Global(id) => {
            let ty = cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
            eval_at(cx, &Env::empty(), ty, next)
        }
        Term::TypeCon(id) => type_con_type(cx, id, next),
        Term::Ctor(id) => ctor_type(cx, id, next),
        // No metavariable should reach the core, so one here is a malformed
        // term rather than a term with a type.
        Term::Meta(_) => Err(CoreError::BadId),
        // The level of the sort is inferred by the universe rules
        // (`lang.md` 1.4), so a fresh one is right and cheap here.
        Term::Sort(..) | Term::TupleTy(_, _) => Ok(Value::Sort(levels.fresh(), SortClass::Any)),
        Term::Pi(telescope, result, _) => {
            out_twins(cx, levels, locals, telescope, result, next)?;
            Ok(Value::Sort(levels.fresh(), SortClass::Any))
        }
        Term::Lam(telescope, body) => lam_type(cx, levels, locals, telescope, body, next),
        Term::App(fun, args) => {
            let callee = type_of_at(cx, levels, locals, fun, next)?;
            let Value::Pi(closure, _) = force_at(cx, callee, next)? else {
                return Err(CoreError::Malformed);
            };
            let terms = cx.store().terms(args).to_vec();
            if cx.store().telescope_len(closure.telescope) as usize != terms.len() {
                return Err(CoreError::Arity);
            }
            let env = locals.env().clone();
            let mut values = Vec::with_capacity(terms.len());
            for argument in terms {
                values.push(eval_at(cx, &env, argument, next)?);
            }
            close_body(cx, &closure, &values, next)
        }
        Term::Let(id) => {
            let data = cx.store().let_data(id).ok_or(CoreError::BadId)?;
            let env = locals.env().clone();
            let ty = eval_at(cx, &env, data.ty, next)?;
            if let Some(place) = data.twin_of {
                twin_key_apart(cx, levels, locals, place, next)?;
            }
            let here = locals.len();
            let bound = (ty, data.written, data.value);
            let made = push_let(cx, locals, bound, data.twin_of, next)
                .and_then(|_| type_of_at(cx, levels, locals, data.body, next));
            locals.truncate(here);
            cx.leave_program(locals.depth());
            made
        }
        // A tuple carries the term of its type, so that its type is read off
        // it and the usage pass finds the class of each field (`lang.md` 2.13).
        Term::Tuple(ty, _) => {
            let env = locals.env().clone();
            eval_at(cx, &env, ty, next)
        }
        Term::Proj(base, field, _) => {
            let base_type = type_of_at(cx, levels, locals, base, next)?;
            // The type of a field stands on the fields before it, so the base
            // is needed and not only its type.
            let env = locals.env().clone();
            let value = eval_at(cx, &env, base, next)?;
            let (_, ty) = field_type_at(cx, &value, &base_type, field, next)?;
            Ok(ty)
        }
        Term::Match(id) => {
            let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
            let scrutinee_ty = type_of_at(cx, levels, locals, data.scrutinee, next)?;
            check_scrutinee(cx, &data, &scrutinee_ty, next)?;
            let env = locals.env().clone();
            let scrutinee = eval_at(cx, &env, data.scrutinee, next)?;
            eval_at(cx, &env.push(scrutinee), data.motive, next)
        }
        Term::Fix(id) => {
            let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
            let env = locals.env().clone();
            // A `loop` of no state is called where it is written
            // (`lang.md` 2.14), so it is a value of its result type. A local
            // function of no parameter is a function like any other, called
            // with `()` (`lang.md` 2.3).
            if data.kind == FixKind::Loop && cx.store().telescope_len(data.telescope) == 0 {
                return eval_at(cx, &env, data.result, next);
            }
            out_twins(cx, levels, locals, data.telescope, data.result, next)?;
            let pi = cx.store_mut().add(
                Term::Pi(data.telescope, data.result, PiClass::Computed),
                Origin::CHECKER,
            );
            eval_at(cx, &env, pi, next)
        }
        // A literal has the type the checker knows by name (`lang.md` 2.11).
        // A builtin the signature never got is a declaration the core does not
        // hold, which is `BadId`.
        Term::Nat(_) => {
            let id = cx.signature().builtins().nat.ok_or(CoreError::BadId)?;
            Ok(Value::TypeCon(id, Args::from(Vec::new())))
        }
        Term::U64(_) => {
            let id = cx.signature().builtins().u64_type.ok_or(CoreError::BadId)?;
            global_type(cx, id, next)
        }
        // A literal of another integer type carries it: `Integer` of
        // `machine.lus` at the two constructors of its keys.
        Term::Integer(ty, _) => integer_type_value(cx, ty, next),
        // A string literal is the address of its bytes, a `Ref(Str)`
        // (`lang.md` 2.11). Where the library declares no `Ref`, it is a
        // reader of static data, `Ref Const Str`.
        Term::Str(_) => {
            let id = cx.signature().builtins().str_type.ok_or(CoreError::BadId)?;
            let text = global_type(cx, id, next)?;
            if cx.signature().builtins().ref_type.is_some() {
                return super::tokens::ref_of(cx, text, next);
            }
            Ok(Value::Lent(
                LendKind::Ref,
                Rc::new((text, PlaceValue::Static)),
            ))
        }
        // A decided hole has the type it says it proves. The goal is closed,
        // so it is read in no environment (`lang.md` 3).
        Term::Decided(id) => {
            let data = cx.store().decided(id).ok_or(CoreError::BadId)?;
            eval_at(cx, &Env::empty(), data.goal, next)
        }
        // A built-in form of memory that is refused where it stands has no
        // type: the pass that counts says why (`check::usage`).
        Term::Form(id) => {
            let form = cx.store().form(id).ok_or(CoreError::BadId)?;
            super::tokens::form_type(cx, levels, locals, form, next)?
                .map_err(|_| CoreError::Malformed)
        }
    }
}

/// Brings a binding into scope, with its value as its definition. A binding
/// whose value is a call that is no term has none: its name is a new value
/// that only its type speaks of, and nothing unfolds it (`lang.md` 2.7 and
/// rule 6 of 1.3). The value is a term under the binders of `locals`.
pub fn push_let(
    cx: &mut Cx,
    locals: &mut Locals,
    (ty, written, value): (Value, Written, TermId),
    twin_of: Option<Place>,
    rec: u32,
) -> Result<Lvl, CoreError> {
    if super::action::binds_a_new_value(cx, locals, value, rec)? {
        // What it names is in the program unless the binding holds it out
        // of it, and then a function it holds is not known (`lang.md` 2.15).
        let held = class_at(cx, locals, written, &ty)?;
        let level = locals.push_bound_twin(cx, ty, twin_of, rec)?;
        if held.in_program() {
            cx.hold_in_program(level);
        }
        return Ok(level);
    }
    let env = locals.env().clone();
    let value = eval_at(cx, &env, value, rec)?;
    locals.push_defined_twin(cx, ty, value, twin_of, rec)
}

/// The value of a global that a builtin names: the type of a `u64` or of a
/// string literal. It is what evaluating that name would give, so a declared
/// type former is stuck and a definition is glued to its body.
fn global_type(cx: &mut Cx, id: GlobalId, rec: u32) -> Result<Value, CoreError> {
    let global = cx.store_mut().add(Term::Global(id), Origin::CHECKER);
    eval_at(cx, &Env::empty(), global, rec)
}

/// The type of a function: the `Pi` of its telescope and the type of its body.
///
/// A `Lam` of no binder is `function () { body }`, a function of no
/// parameter (`lang.md` 2.3): its type is the `Pi` of no binder over the type
/// of its body, and a call with no argument runs the body.
fn lam_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    telescope: TelescopeId,
    body: TermId,
    rec: u32,
) -> Result<Value, CoreError> {
    let outer = locals.env().clone();
    let here = locals.len();
    let made = lam_result(cx, levels, locals, telescope, body, rec);
    locals.truncate(here);
    cx.leave_program(locals.depth());
    let result = made?;
    let pi = cx.store_mut().add(
        Term::Pi(telescope, result, PiClass::Computed),
        Origin::CHECKER,
    );
    eval_at(cx, &outer, pi, rec)
}

/// The type of the body of a function, written out under its binders so that
/// it can stand as the result of a `Pi`.
fn lam_result(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    telescope: TelescopeId,
    body: TermId,
    rec: u32,
) -> Result<TermId, CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    for binder in &binders {
        let env = locals.env().clone();
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        if let Some(place) = binder.twin_of {
            twin_key_apart(cx, levels, locals, place, rec)?;
        }
        // A binder declared `1` or `*` that is no key is a variable of the
        // program: a function it holds is not known (`lang.md` 2.15).
        let held = class_at(cx, locals, binder.written, &ty)?;
        let level = locals.push_bound_twin(cx, ty, binder.twin_of, rec)?;
        if held.in_program() && !binder.key {
            cx.hold_in_program(level);
        }
    }
    let result = type_of_at(cx, levels, locals, body, rec)?;
    let depth = locals.depth();
    quote_at(cx, depth, &result, QuoteMode::Folded, rec)
}

/// The type of an inductive type former: a `Pi` over its parameters and then
/// its indices, to `Type` at its level.
fn type_con_type(cx: &mut Cx, id: TypeConId, rec: u32) -> Result<Value, CoreError> {
    let (params, indices, level) = {
        let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        (decl.params, decl.indices, decl.level)
    };
    let mut binders = cx
        .store()
        .telescope(params)
        .ok_or(CoreError::BadId)?
        .to_vec();
    binders.extend_from_slice(cx.store().telescope(indices).ok_or(CoreError::BadId)?);
    if binders.is_empty() {
        return Ok(Value::Sort(level, SortClass::Any));
    }
    let sort = cx
        .store_mut()
        .add(Term::Sort(level, SortClass::Any), Origin::CHECKER);
    let telescope = cx.store_mut().add_telescope(&binders);
    let pi = cx.store_mut().add(
        Term::Pi(telescope, sort, PiClass::Computed),
        Origin::CHECKER,
    );
    eval_at(cx, &Env::empty(), pi, rec)
}

/// The type of a constructor: a `Pi` over the parameters of its type, erased
/// and implicit, then its fields, to the type applied to the parameters and
/// the result indices (`lang.md` 2.4).
fn ctor_type(cx: &mut Cx, id: CtorId, rec: u32) -> Result<Value, CoreError> {
    let decl = *cx.signature().ctor(id).ok_or(CoreError::BadId)?;
    let params_id = cx
        .signature()
        .type_con(decl.type_con)
        .ok_or(CoreError::BadId)?
        .params;
    let params = cx
        .store()
        .telescope(params_id)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let fields = cx
        .store()
        .telescope(decl.fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let indices = cx.store().terms(decl.result_indices).to_vec();
    // The result stands under the parameters and then the fields, and the
    // indices the constructor declares are written there already.
    let under = count(params.len()).saturating_add(count(fields.len()));
    let head = cx
        .store_mut()
        .add(Term::TypeCon(decl.type_con), Origin::CHECKER);
    let mut args = Vec::with_capacity(params.len().saturating_add(indices.len()));
    for at in 0..count(params.len()) {
        let ix = under.saturating_sub(1).saturating_sub(at);
        args.push(cx.store_mut().add(Term::Var(Ix(ix)), Origin::CHECKER));
    }
    args.extend(indices);
    let result = if args.is_empty() {
        head
    } else {
        let range = cx.store_mut().add_terms(&args);
        cx.store_mut().add(Term::App(head, range), Origin::CHECKER)
    };
    if under == 0 {
        return eval_at(cx, &Env::empty(), result, rec);
    }
    let mut binders: Vec<Binder> = params
        .iter()
        .map(|binder| Binder {
            written: Written::Ghost,
            implicit: true,
            role: Role::Implicit,
            ..*binder
        })
        .collect();
    binders.extend(fields);
    let telescope = cx.store_mut().add_telescope(&binders);
    let pi = cx.store_mut().add(
        Term::Pi(telescope, result, PiClass::Computed),
        Origin::CHECKER,
    );
    eval_at(cx, &Env::empty(), pi, rec)
}

/// What a `match` takes apart is a value of the inductive type it names, or of
/// a tuple type when it names none (`lang.md` 2.6 and 2.13). It gives that
/// type forced,
/// which is what a branch then reads, so that typing the `match` and going
/// into one of its branches ask the one question.
fn check_scrutinee(cx: &Cx, data: &MatchData, ty: &Value, rec: u32) -> Result<Value, CoreError> {
    let forced = force_at(cx, ty.clone(), rec)?;
    match &forced {
        Value::TypeCon(found, _) if data.type_con == Some(*found) => Ok(forced),
        Value::TupleTy(_, _) if data.type_con.is_none() => Ok(forced),
        _ => Err(CoreError::Malformed),
    }
}

// ---- memory -----------------------------------------------------------------

/// The value of a term that has to be a type: its own type is a sort.
fn type_value(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    ty: TermId,
    rec: u32,
) -> Result<Value, CoreError> {
    let sort = type_of_at(cx, levels, locals, ty, rec)?;
    if !matches!(force_at(cx, sort, rec)?, Value::Sort(..)) {
        return Err(CoreError::Malformed);
    }
    let env = locals.env().clone();
    eval_at(cx, &env, ty, rec)
}

/// The class of a type that stands under the binders of `locals`, with a
/// class that is not known kept apart from `1`.
fn class4_at(cx: &Cx, locals: &Locals, ty: &Value) -> Result<Class4, CoreError> {
    let depth = locals.depth();
    let lookup = |level: Lvl| locals.ty(level).cloned();
    class_of(cx, class::Locals::Lookup(depth, &lookup), ty)
}

/// Checks that a term has the type `expected`, by conversion.
fn of_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    term: TermId,
    expected: &Value,
    rec: u32,
) -> Result<(), CoreError> {
    if let Some(fits) = array_literal(cx, levels, locals, term, expected, rec)? {
        return if fits {
            Ok(())
        } else {
            Err(CoreError::Malformed)
        };
    }
    let found = type_of_at(cx, levels, locals, term, rec)?;
    let depth = locals.depth();
    if same(cx, levels, depth, &found, expected, rec)?
        || is_content_of_array(cx, levels, locals, term, &found, expected, rec)?
        || is_array_as_content(cx, levels, depth, &found, expected, rec)?
    {
        Ok(())
    } else {
        Err(CoreError::Malformed)
    }
}

/// Whether a term of type `found` is the content of an array of type
/// `expected`: an erased value of `Array(T, n)` is the list of the contents
/// of its cells, a `List(Content(T))` of length `n` (`lang.md` 2.10), so
/// the list stands for the array when its length is decided equal to `n`.
/// Such a list is of class `0`, so it stands for an array in no position
/// that runs.
fn is_content_of_array(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    term: TermId,
    found: &Value,
    expected: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    let Value::Array(parts) = force_at(cx, expected.clone(), rec)? else {
        return Ok(false);
    };
    let builtins = *cx.signature().builtins();
    let (Some(list), Some(content)) = (builtins.list, builtins.content) else {
        return Ok(false);
    };
    let depth = locals.depth();
    let cell = Value::TypeCon(content, Rc::from(vec![parts.0.clone()]));
    let cells = Value::TypeCon(list, Rc::from(vec![cell.clone()]));
    if !same(cx, levels, depth, found, &cells, rec)? {
        return Ok(false);
    }
    let env = locals.env().clone();
    let value = eval_at(cx, &env, term, rec)?;
    has_length(cx, levels, locals, &value, &cell, &parts.1, rec)
}

/// Whether a list of items of type `item` is decided to have `len` items
/// (`lang.md` 2.10): its length as [`content_length`] reads it converts
/// with `len`, or a local in scope is an `Eq` between the two; and so for
/// `length` of the list as it stands, which is what a proof in scope is
/// most often about.
pub fn has_length(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    list: &Value,
    item: &Value,
    len: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    if let Some(read) = content_length(cx, levels, locals, list, item, rec)?
        && decided_equal(cx, levels, locals, &read, len, rec)?
    {
        return Ok(true);
    }
    let Some(length) = cx.signature().builtins().length else {
        return Ok(false);
    };
    let length = global_value(cx, length)?;
    let plain = apply(cx, length, Args::from(vec![item.clone(), list.clone()]))?;
    decided_equal(cx, levels, locals, &plain, len, rec)
}

/// The length of a list, read through what builds it, by the equations of
/// the prelude for each (`lang.md` 2.10): `.Nil` and `.Cons`, `[e; k]`,
/// `append`, `take`, `drop`, `update`, `set_nth` and `contents`, and a term
/// of type `Array(T, m)`, whose content has `m` items. `take` and `drop`
/// truncate, as `sub` does. Anything else is `length` of it. `None` in a
/// library that lacks the function of the prelude a reading needs.
pub fn content_length(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    list: &Value,
    item: &Value,
    rec: u32,
) -> Result<Option<Value>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let builtins = *cx.signature().builtins();
    let call = |cx: &mut Cx, global: Option<GlobalId>, args: Vec<Value>| {
        let Some(global) = global else {
            return Ok(None);
        };
        let head = global_value(cx, global)?;
        apply(cx, head, Args::from(args)).map(Some)
    };
    // The items written out, counted down to what they end in.
    let mut written = 0u32;
    let mut rest = force_at_with(cx, list.clone(), rec, Unfolding::No)?;
    loop {
        let tail = match &rest {
            Value::Ctor(id, fields) if Some(*id) == builtins.cons => fields.last().cloned(),
            _ => None,
        };
        let Some(tail) = tail else {
            break;
        };
        written = written.checked_add(1).ok_or(CoreError::TooDeep)?;
        rest = force_at_with(cx, tail, rec, Unfolding::No)?;
    }
    let of_rest = 'read: {
        if matches!(&rest, Value::Ctor(id, _) if Some(*id) == builtins.nil) {
            break 'read Some(Value::Nat(BigUint::ZERO));
        }
        let args_of = |global: Option<GlobalId>| global.and_then(|id| call_args(&rest, id));
        if let Some(args) = args_of(builtins.replicate)
            && let [_, count, _] = args.as_ref()
        {
            break 'read Some(count.clone());
        }
        if let Some(args) = args_of(builtins.append)
            && let [of, left, right] = args.as_ref()
        {
            let left = content_length(cx, levels, locals, left, of, next)?;
            let right = content_length(cx, levels, locals, right, of, next)?;
            let (Some(left), Some(right)) = (left, right) else {
                return Ok(None);
            };
            break 'read call(cx, builtins.add, vec![left, right])?;
        }
        if let Some(args) = args_of(builtins.take)
            && let [of, count, items] = args.as_ref()
        {
            // The lesser of the two: `count - (count - length)`.
            let all = content_length(cx, levels, locals, items, of, next)?;
            let Some(all) = all else {
                return Ok(None);
            };
            let Some(over) = call(cx, builtins.sub, vec![count.clone(), all])? else {
                return Ok(None);
            };
            break 'read call(cx, builtins.sub, vec![count.clone(), over])?;
        }
        if let Some(args) = args_of(builtins.drop)
            && let [of, count, items] = args.as_ref()
        {
            let all = content_length(cx, levels, locals, items, of, next)?;
            let Some(all) = all else {
                return Ok(None);
            };
            break 'read call(cx, builtins.sub, vec![all, count.clone()])?;
        }
        if let Some(args) = args_of(builtins.update)
            && let [of, cells, _, _] = args.as_ref()
        {
            let cell = cell_of(cx, of.clone())?;
            break 'read content_length(cx, levels, locals, cells, &cell, next)?;
        }
        if let Some(args) = args_of(builtins.set_nth)
            && let [of, items, _, _] = args.as_ref()
        {
            break 'read content_length(cx, levels, locals, items, of, next)?;
        }
        if let Some(args) = args_of(builtins.contents)
            && let [of, items] = args.as_ref()
        {
            break 'read content_length(cx, levels, locals, items, of, next)?;
        }
        // A term of type `Array(T, m)` is a content of `m` cells.
        let depth = locals.depth();
        let term = quote_at(cx, depth, &rest, QuoteMode::Folded, next)?;
        if let Ok(ty) = type_of_at(cx, levels, locals, term, next)
            && let Value::Array(parts) = force_at(cx, ty, next)?
        {
            break 'read Some(parts.1.clone());
        }
        call(cx, builtins.length, vec![item.clone(), rest.clone()])?
    };
    let Some(of_rest) = of_rest else {
        return Ok(None);
    };
    if written == 0 {
        return Ok(Some(of_rest));
    }
    if let Value::Nat(counted) = &of_rest {
        return Ok(Some(Value::Nat(counted + BigUint::from(written))));
    }
    call(
        cx,
        builtins.add,
        vec![Value::Nat(BigUint::from(written)), of_rest],
    )
}

/// Whether `found` is an array type and `expected` the type of its content:
/// an erased value of `Array(T, n)` is a `List(Content(T))` (`lang.md`
/// 2.10). The length is forgotten, so nothing is owed.
fn is_array_as_content(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    found: &Value,
    expected: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    let Value::Array(parts) = force_at(cx, found.clone(), rec)? else {
        return Ok(false);
    };
    let builtins = *cx.signature().builtins();
    let (Some(list), Some(content)) = (builtins.list, builtins.content) else {
        return Ok(false);
    };
    let cell = Value::TypeCon(content, Rc::from(vec![parts.0.clone()]));
    let cells = Value::TypeCon(list, Rc::from(vec![cell]));
    same(cx, levels, depth, expected, &cells, rec)
}

/// Whether a list literal fits an array type: `[a, b]` fits `[T; n]` when
/// each element is a `T` and the number of elements converts with `n`, and
/// `[e; m]` when `e` is a `T` and `m` converts with `n` (`lang.md` 2.10,
/// 2.11). `None` when the term is no literal, the type no array, or the
/// literal is written at another element type, which the caller types as
/// it types anything else.
fn array_literal(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    term: TermId,
    expected: &Value,
    rec: u32,
) -> Result<Option<bool>, CoreError> {
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    if !matches!(node, Term::List(..) | Term::Repeat(..)) {
        return Ok(None);
    }
    let Value::Array(parts) = force_at(cx, expected.clone(), rec)? else {
        return Ok(None);
    };
    let (elem, len) = (parts.0.clone(), parts.1.clone());
    let depth = locals.depth();
    let (Term::List(written, _) | Term::Repeat(written, ..)) = node else {
        return Ok(None);
    };
    // A literal written at another element type is a list, which is typed
    // as any term is: a list of contents stands for an erased array.
    let written = type_value(cx, levels, locals, written, rec)?;
    if !same(cx, levels, depth, &written, &elem, rec)? {
        return Ok(None);
    }
    let count = match node {
        Term::List(_, items) => {
            let items = cx.store().terms(items).to_vec();
            for item in &items {
                of_type(cx, levels, locals, *item, &elem, rec)?;
            }
            Value::Nat(BigUint::from(items.len()))
        }
        Term::Repeat(_, item, count) => {
            of_type(cx, levels, locals, item, &elem, rec)?;
            is_nat(cx, levels, locals, count, rec)?;
            let env = locals.env().clone();
            eval_at(cx, &env, count, rec)?
        }
        _ => return Ok(None),
    };
    Ok(Some(same(cx, levels, depth, &count, &len, rec)?))
}

/// Checks that a term is a `Nat`: the length of an array, the count of a
/// `[e; n]`.
fn is_nat(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    term: TermId,
    rec: u32,
) -> Result<(), CoreError> {
    let ty = type_of_at(cx, levels, locals, term, rec)?;
    let nat = cx.signature().builtins().nat.ok_or(CoreError::BadId)?;
    match force_at(cx, ty, rec)? {
        Value::TypeCon(id, args) if id == nat && args.is_empty() => Ok(()),
        _ => Err(CoreError::Malformed),
    }
}

/// Checks that a term indexes an array: a `u64` at runtime, or a `Nat`
/// (`lang.md` 2.10). True for a `u64`, whose number is `nat(i)`.
fn is_index(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    term: TermId,
    rec: u32,
) -> Result<bool, CoreError> {
    let ty = type_of_at(cx, levels, locals, term, rec)?;
    let builtins = *cx.signature().builtins();
    match force_at(cx, ty, rec)? {
        Value::TypeCon(id, args) if Some(id) == builtins.nat && args.is_empty() => Ok(false),
        Value::Rigid(Head::Global(id), spine)
            if Some(id) == builtins.u64_type && spine.is_empty() =>
        {
            Ok(true)
        }
        _ => Err(CoreError::Malformed),
    }
}

/// `List(elem)`, the prelude's list.
fn list_of(cx: &Cx, elem: Value) -> Result<Value, CoreError> {
    let list = cx.signature().builtins().list.ok_or(CoreError::BadId)?;
    Ok(Value::TypeCon(list, Args::from(vec![elem])))
}

/// `Content(elem)`, the prelude's content of one cell.
fn cell_of(cx: &Cx, elem: Value) -> Result<Value, CoreError> {
    let cell = cx.signature().builtins().content.ok_or(CoreError::BadId)?;
    Ok(Value::TypeCon(cell, Args::from(vec![elem])))
}

/// The arguments of `Ptr` when a forced type is one.
fn ptr_args(cx: &Cx, forced: &Value) -> Option<Args> {
    let ptr = cx.signature().builtins().ptr?;
    match forced {
        Value::Rigid(Head::Global(id), spine) if *id == ptr => match spine.as_slice() {
            [Elim::App(args)] => Some(args.clone()),
            _ => None,
        },
        _ => None,
    }
}

/// What the cell a value of this type points to holds: `T` for a `Ptr(T,
/// ..)`, a `ref T` and a `mut T`, and `None` for any other type.
fn pointee(cx: &Cx, holder: &Value, rec: u32) -> Result<Option<Value>, CoreError> {
    Ok(match force_at(cx, holder.clone(), rec)? {
        Value::Lent(_, parts) => Some(parts.0.clone()),
        forced => ptr_args(cx, &forced).and_then(|args| args.first().cloned()),
    })
}

/// The type `[T; n]` is a type when `T` is a type of class `1` or `*` and `n`
/// a `Nat` (`lang.md` 2.10): a cell of a ghost holds nothing.
fn array_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    elem: TermId,
    len: TermId,
    rec: u32,
) -> Result<Value, CoreError> {
    let elem = type_value(cx, levels, locals, elem, rec)?;
    if class4_at(cx, locals, &elem)? == Class4::Zero {
        return Err(CoreError::Malformed);
    }
    is_nat(cx, levels, locals, len, rec)?;
    Ok(Value::Sort(levels.fresh(), SortClass::Any))
}

/// The types `ref T` and `mut T` are types when the place names a cell of `T`,
/// or is a variable of type `Place`, which names a cell but not what it holds
/// (`lang.md` 4.6). The type a `mut T -> U` leaves is in its out twin.
fn lent_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    ty: TermId,
    place: PlaceId,
    rec: u32,
) -> Result<Value, CoreError> {
    let content = type_value(cx, levels, locals, ty, rec)?;
    if let Some(held) = held_type(cx, levels, locals, place, rec)? {
        let depth = locals.depth();
        if !same(cx, levels, depth, &held, &content, rec)? {
            return Err(CoreError::Malformed);
        }
    }
    Ok(Value::Sort(levels.fresh(), SortClass::Any))
}

/// The type the cell at a place holds, or `None` for a variable of type
/// `Place`: an identity of a cell that says nothing of its content
/// (`lang.md` 2.10). A place that names no cell is `CoreError::Malformed`.
///
/// A local is a cell of its own type; `Val(p)` is the cell a `Ptr(T, ..)`, a
/// `ref T` or a `mut T` in `p` points to; a field of a record content is a
/// cell of the field's type when the field is not erased; a cell of an array
/// content is a cell of its element type.
///
/// A cell with a twin holds what its twin's content holds: a write may change
/// the type of a cell and keep its layout, and every later read sees the type
/// written (`lang.md` 2.10 and 4.6).
fn held_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    id: PlaceId,
    rec: u32,
) -> Result<Option<Value>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    match declared_type(cx, levels, locals, id, next)? {
        Some(declared) => twin_type(cx, levels, locals, id, declared, next).map(Some),
        None => Ok(None),
    }
}

/// The type a cell holds by its declaration: [`held_type`] before its twin.
fn declared_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    id: PlaceId,
    rec: u32,
) -> Result<Option<Value>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let place = cx.store().place(id).ok_or(CoreError::BadId)?;
    match place {
        Place::Cell(ix) => {
            let level = Lvl::of_index(locals.depth(), ix).ok_or(CoreError::BadId)?;
            locals.ty(level).cloned().map(Some).ok_or(CoreError::BadId)
        }
        Place::Abstract(ix) => {
            let level = Lvl::of_index(locals.depth(), ix).ok_or(CoreError::BadId)?;
            let ty = locals.ty(level).cloned().ok_or(CoreError::BadId)?;
            let place_type = cx.signature().builtins().place.ok_or(CoreError::BadId)?;
            match force_at(cx, ty, next)? {
                Value::Rigid(Head::Global(found), spine)
                    if found == place_type && spine.is_empty() =>
                {
                    Ok(None)
                }
                _ => Err(CoreError::Malformed),
            }
        }
        // Static data names no cell, and a place a `match` gives names one
        // per branch: neither says what its cell holds.
        Place::Static => Ok(None),
        Place::Term(term) => {
            check_place_term(cx, levels, locals, term, next)?;
            Ok(None)
        }
        Place::Val(inner) => {
            let holder = held_type(cx, levels, locals, inner, next)?.ok_or(CoreError::Malformed)?;
            pointee(cx, &holder, next)?
                .map(Some)
                .ok_or(CoreError::Malformed)
        }
        Place::Proj(inner, field, _) => {
            let holder = held_type(cx, levels, locals, inner, next)?.ok_or(CoreError::Malformed)?;
            let base = content_value(cx, locals, inner, next)?;
            let (written, ty) = field_type_at(cx, &base, &holder, field, next)?;
            // An erased field occupies no cell (`lang.md` 2.10): a path to it
            // is a projection of the content, and names no cell.
            if class_at(cx, locals, written, &ty)? == Class::Zero {
                return Err(CoreError::Malformed);
            }
            Ok(Some(ty))
        }
        Place::Index(inner, index) => {
            let holder = held_type(cx, levels, locals, inner, next)?.ok_or(CoreError::Malformed)?;
            let Value::Array(parts) = force_at(cx, holder, next)? else {
                return Err(CoreError::Malformed);
            };
            is_index(cx, levels, locals, index, next)?;
            Ok(Some(parts.0.clone()))
        }
    }
}

/// A place that runs, read, written or lent: each index in it is in the
/// bounds of its array (`lang.md` 2.10). An index and a length that are both
/// closed numbers are compared here; otherwise a local in scope proves
/// `Lt(nat(i), n)`.
fn runs(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    id: PlaceId,
    rec: u32,
) -> Result<(), CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    match cx.store().place(id).ok_or(CoreError::BadId)? {
        Place::Cell(_) | Place::Abstract(_) | Place::Static | Place::Term(_) => Ok(()),
        Place::Val(inner) | Place::Proj(inner, ..) => runs(cx, levels, locals, inner, next),
        Place::Index(inner, index) => {
            runs(cx, levels, locals, inner, next)?;
            let holder = held_type(cx, levels, locals, inner, next)?.ok_or(CoreError::Malformed)?;
            let Value::Array(parts) = force_at(cx, holder, next)? else {
                return Err(CoreError::Malformed);
            };
            let machine = is_index(cx, levels, locals, index, next)?;
            let env = locals.env().clone();
            let index = eval_at(cx, &env, index, next)?;
            let number = closed_number(cx, &index, next)?;
            let len = closed_number(cx, &parts.1, next)?;
            match (number, len) {
                (Some(number), Some(len)) if number < len => Ok(()),
                (Some(_), Some(_)) => Err(CoreError::Malformed),
                _ => {
                    let number = if machine {
                        nat_of_u64(cx, index)?
                    } else {
                        index
                    };
                    if has_bound(cx, levels, locals, number, &parts.1, next)? {
                        Ok(())
                    } else {
                        Err(CoreError::Malformed)
                    }
                }
            }
        }
    }
}

/// The number a value is when it is closed: a `u64` or a `Nat` literal.
fn closed_number(cx: &Cx, value: &Value, rec: u32) -> Result<Option<BigUint>, CoreError> {
    Ok(match force_at(cx, value.clone(), rec)? {
        Value::U64(value) => Some(BigUint::from(value)),
        other => number_of(cx, other, rec)?,
    })
}

/// `nat(i)`, the number of a `u64` (`lang.md` 2.11).
fn nat_of_u64(cx: &Cx, index: Value) -> Result<Value, CoreError> {
    let nat = cx
        .signature()
        .builtins()
        .nat_of_u64
        .ok_or(CoreError::Malformed)?;
    apply(cx, global_value(cx, nat)?, Args::from(vec![index]))
}

/// True when a local in scope proves `Lt(number, len)`: its type converts
/// with it, or it is `Lt(number, m)` with `m` decided equal to `len`
/// (`lang.md` 3.1).
fn has_bound(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &Locals,
    number: Value,
    len: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    let lt = cx.signature().builtins().lt.ok_or(CoreError::Malformed)?;
    let args = Args::from(vec![number.clone(), len.clone()]);
    let fact = apply(cx, global_value(cx, lt)?, args)?;
    if has_proof(cx, levels, locals, &fact, rec)? {
        return Ok(true);
    }
    let depth = locals.depth();
    let bounds: Vec<(Value, Value)> = locals
        .entries
        .iter()
        .filter_map(|entry| call_args(&entry.ty, lt))
        .filter_map(|args| match args.as_ref() {
            [of, bound] => Some((of.clone(), bound.clone())),
            _ => None,
        })
        .collect();
    for (of, bound) in bounds {
        if same(cx, levels, depth, &of, &number, rec)?
            && decided_equal(cx, levels, locals, &bound, len, rec)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The arguments of a call of the global, as the value stands, unfolded or
/// not: a fact is read by its head before its definition is opened.
fn call_args(value: &Value, global: GlobalId) -> Option<Args> {
    match value {
        Value::Rigid(Head::Global(id), spine) | Value::Unfold(UnfoldHead::Global(id), spine, _)
            if *id == global =>
        {
            match spine.as_slice() {
                [Elim::App(args)] => Some(args.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// True when two values are decided equal (`lang.md` 3.1): they convert, or
/// a local in scope is an `Eq` between them, either way round.
fn decided_equal(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &Locals,
    one: &Value,
    other: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    let depth = locals.depth();
    if same(cx, levels, depth, one, other, rec)? {
        return Ok(true);
    }
    let Some(eq) = cx.signature().builtins().eq else {
        return Ok(false);
    };
    let mut sides = Vec::new();
    for entry in &locals.entries {
        if let Value::TypeCon(id, args) = force_at(cx, entry.ty.clone(), rec)?
            && id == eq
            && let [_, left, right] = args.as_ref()
        {
            sides.push((left.clone(), right.clone()));
        }
    }
    for (left, right) in sides {
        if (same(cx, levels, depth, &left, one, rec)?
            && same(cx, levels, depth, &right, other, rec)?)
            || (same(cx, levels, depth, &left, other, rec)?
                && same(cx, levels, depth, &right, one, rec)?)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// True when a local in scope has a type that converts with `fact`: a proof
/// of it is at hand.
fn has_proof(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &Locals,
    fact: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    let depth = locals.depth();
    let types: Vec<Value> = locals
        .entries
        .iter()
        .map(|entry| entry.ty.clone())
        .collect();
    for ty in types {
        if same(cx, levels, depth, &ty, fact, rec)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The twins of the cells of one array sit side by side, so a twin whose
/// key has an index step is made only where that index is decided apart
/// from the index of each live twin keyed by a step on the same array: two
/// closed numbers that differ, or a local of type `Not(Eq(Nat, i, j))`
/// (`lang.md` 2.10).
pub fn twin_key_apart(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &Locals,
    place: Place,
    rec: u32,
) -> Result<(), CoreError> {
    let env = locals.env().clone();
    let key = place_value(cx, &env, place, rec)?;
    let key = env.resolved(&key).unwrap_or(key);
    for (array, index) in index_steps(&key) {
        let here = PlaceValue::Index(Rc::new(array.clone()), index.clone());
        for other in locals.index_twins(&array) {
            let there = PlaceValue::Index(Rc::new(array.clone()), other.clone());
            if here.same_cell(&there) {
                continue;
            }
            if !decided_apart(cx, levels, locals, &index, &other, rec)? {
                return Err(CoreError::Malformed);
            }
        }
    }
    Ok(())
}

/// True when two indices are decided apart: two closed numbers that differ,
/// or a local whose type is `Not(Eq(Nat, i, j))` either way round, each
/// index as a `Nat` or as `nat` of a `u64`.
pub(crate) fn decided_apart(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &Locals,
    one: &Value,
    other: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    if let (Some(a), Some(b)) = (closed_number(cx, one, rec)?, closed_number(cx, other, rec)?) {
        return Ok(a != b);
    }
    let builtins = *cx.signature().builtins();
    let (Some(nat), Some(eq), Some(not)) = (builtins.nat, builtins.eq, builtins.not) else {
        return Ok(false);
    };
    // An index of a place is a `u64` where the program runs and a `Nat` in a
    // ghost, and the fact is about numbers, so both readings are tried.
    let forms = |cx: &Cx, value: &Value| -> Result<Vec<Value>, CoreError> {
        let mut found = vec![value.clone()];
        if builtins.nat_of_u64.is_some() {
            found.push(nat_of_u64(cx, value.clone())?);
        }
        Ok(found)
    };
    let firsts = forms(cx, one)?;
    let seconds = forms(cx, other)?;
    for left in &firsts {
        for right in &seconds {
            for (a, b) in [(left, right), (right, left)] {
                let nat_ty = Value::TypeCon(nat, Args::from(Vec::new()));
                let equal = Value::TypeCon(eq, Args::from(vec![nat_ty, a.clone(), b.clone()]));
                let apart = apply(cx, global_value(cx, not)?, Args::from(vec![equal]))?;
                if has_proof(cx, levels, locals, &apart, rec)? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// Every index step of a place, as the array it is on and the index.
fn index_steps(key: &PlaceValue) -> Vec<(PlaceValue, Value)> {
    let mut out = Vec::new();
    let mut current = key;
    loop {
        current = match current {
            PlaceValue::Val(inner) | PlaceValue::Proj(inner, ..) => inner,
            PlaceValue::Index(inner, index) => {
                out.push(((**inner).clone(), index.clone()));
                inner
            }
            PlaceValue::Cell(_)
            | PlaceValue::Abstract(_)
            | PlaceValue::Term(_)
            | PlaceValue::Static => break,
        };
    }
    out
}

impl Locals {
    /// The indices of the steps on `array` in the keys of the live twins. The
    /// walk stops at a newer twin of the array or of a place it lies under,
    /// which a write left, and at a key a stuck term gives, which may be any
    /// cell.
    fn index_twins(&self, array: &PlaceValue) -> Vec<Value> {
        let mut out = Vec::new();
        for entry in self.entries.iter().rev() {
            let Some(of) = &entry.twin_of else {
                continue;
            };
            if of.same_cell(array) || of.is_under(array) || of.is_unknown() {
                break;
            }
            for (on, index) in index_steps(of) {
                if on.same_cell(array) {
                    out.push(index);
                }
            }
        }
        out
    }
}

/// The type the cell at a place holds now, given the type it was declared
/// with: the declared type when it has no twin, and the type its twin's
/// content holds when it has one, `U` of a `Content(U)` or `[U; n]` of a
/// `List(Content(U))`. The two have one layout, or the twin is malformed
/// (`lang.md` 2.10 and 4.6).
fn twin_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    id: PlaceId,
    declared: Value,
    rec: u32,
) -> Result<Value, CoreError> {
    let env = locals.env().clone();
    let place = eval_place(cx, &env, id, rec)?;
    let Some((level, _, holds)) = env.twin_entry(&place) else {
        return Ok(declared);
    };
    let twin = locals.ty(level).cloned().ok_or(CoreError::BadId)?;
    // A binder that holds the value of a full cell has the cell's type.
    let twin = match holds {
        true => {
            let builtins = *cx.signature().builtins();
            let content = builtins.content.ok_or(CoreError::BadId)?;
            Value::TypeCon(content, crate::value::Args::from(vec![twin]))
        }
        false => twin,
    };
    let builtins = *cx.signature().builtins();
    let (Some(content), Some(list)) = (builtins.content, builtins.list) else {
        return Err(CoreError::BadId);
    };
    let inside = |cx: &Cx, value: Value, of: TypeConId| -> Result<Option<Value>, CoreError> {
        Ok(match force_at(cx, value, rec)? {
            Value::TypeCon(found, args) if found == of && args.len() == 1 => args.first().cloned(),
            _ => None,
        })
    };
    match force_at(cx, declared.clone(), rec)? {
        Value::Array(parts) => {
            let item = inside(cx, twin, list)?.ok_or(CoreError::Malformed)?;
            let elem = inside(cx, item, content)?.ok_or(CoreError::Malformed)?;
            if !layout_at(cx, levels, locals, &parts.0, &elem, Layout::TOP, rec)? {
                return Err(CoreError::Malformed);
            }
            Ok(Value::Array(Rc::new((elem, parts.1.clone()))))
        }
        _ => {
            let held = inside(cx, twin, content)?.ok_or(CoreError::Malformed)?;
            if !layout_at(cx, levels, locals, &declared, &held, Layout::TOP, rec)? {
                return Err(CoreError::Malformed);
            }
            Ok(held)
        }
    }
}

/// A term that gives a place has the type `Place`, and when it is a `match`,
/// every branch gives one too: a concrete place names a cell that is in scope
/// under the fields of its branch (`lang.md` 4.6).
fn check_place_term(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    term: TermId,
    rec: u32,
) -> Result<(), CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let found = type_of_at(cx, levels, locals, term, next)?;
    let place_type = cx.signature().builtins().place.ok_or(CoreError::BadId)?;
    match force_at(cx, found, next)? {
        Value::Rigid(Head::Global(id), spine) if id == place_type && spine.is_empty() => {}
        _ => return Err(CoreError::Malformed),
    }
    let Some(Term::Match(id)) = cx.store().term(term) else {
        return Ok(());
    };
    let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
    for branch in cx.store().branches(data.branches).to_vec() {
        let entered = enter_branch_at(cx, levels, locals, data, branch, next)?;
        let checked = check_place_term(cx, levels, locals, branch.body, next);
        leave_branch(cx, locals, entered);
        checked?;
    }
    match data.default {
        Some(body) => check_place_term(cx, levels, locals, body, next),
        None => Ok(()),
    }
}

/// What the cell at a place holds, as an erased position reads it: a local is
/// its value (`lang.md` 1.3, rule 1), and any other cell is the read of it,
/// which is its value when its twin is full and stuck otherwise. A field of a
/// record content stands on the fields before it, so its type needs this.
fn content_value(cx: &mut Cx, locals: &Locals, id: PlaceId, rec: u32) -> Result<Value, CoreError> {
    let env = locals.env().clone();
    if let Some(Place::Cell(ix)) = cx.store().place(id) {
        return env.lookup(ix).cloned().ok_or(CoreError::BadId);
    }
    let read = cx.store_mut().add(Term::Read(id), Origin::CHECKER);
    eval_at(cx, &env, read, rec)
}

/// A write is of type `Unit` (`lang.md` 2.10). The value has the type the cell
/// holds, or another type of the same layout: a write may change the type of
/// a cell and keep its layout, as the cell of a `mut T -> U` parameter does
/// (`lang.md` 4.6).
fn write_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    place: PlaceId,
    value: TermId,
    rec: u32,
) -> Result<Value, CoreError> {
    runs(cx, levels, locals, place, rec)?;
    let held = held_type(cx, levels, locals, place, rec)?.ok_or(CoreError::Malformed)?;
    // A list literal written into an array cell fills it: its type is the
    // array's when its length is (`lang.md` 2.10).
    let fits = match array_literal(cx, levels, locals, value, &held, rec)? {
        Some(fits) => fits,
        None => {
            let found = type_of_at(cx, levels, locals, value, rec)?;
            layout_at(cx, levels, locals, &held, &found, Layout::TOP, rec)?
        }
    };
    if !fits {
        return Err(CoreError::Malformed);
    }
    let unit = cx.signature().builtins().unit.ok_or(CoreError::BadId)?;
    Ok(Value::TypeCon(unit, Args::from(Vec::new())))
}

/// `Val(p)`, the erased content of the cell `p` points to, is a `Content(T)`
/// for a `p` of type `Ptr(T, ..)`, `ref T` or `mut T`, and a
/// `List(Content(T))` when what it points to is an array `[T; n]` (`lang.md`
/// 2.10).
fn content_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    pointer: PlaceId,
    rec: u32,
) -> Result<Value, CoreError> {
    // The content has the type the cell holds now, which its twin says when
    // it has one (`lang.md` 2.10).
    let target = cx.store_mut().add_place(Place::Val(pointer));
    let inner = held_type(cx, levels, locals, target, rec)?.ok_or(CoreError::Malformed)?;
    match force_at(cx, inner.clone(), rec)? {
        Value::Array(parts) => {
            let cell = cell_of(cx, parts.0.clone())?;
            list_of(cx, cell)
        }
        _ => cell_of(cx, inner),
    }
}

/// Each `mut` parameter of a function type leaves in its cell what its out
/// twin holds: a hidden field at the head of the result tuple, of type
/// `Content(U)`, or `List(Content(U))` for an array, where `U` has the layout of the
/// `T` it was lent with (`lang.md` 4.6). An out twin is a field of the result
/// that is the twin of a place on that parameter.
fn out_twins(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    telescope: TelescopeId,
    result: TermId,
    rec: u32,
) -> Result<(), CoreError> {
    let Some(Term::TupleTy(fields, _)) = cx.store().term(result) else {
        return Ok(());
    };
    let fields = cx
        .store()
        .telescope(fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if fields.iter().all(|field| field.twin_of.is_none()) {
        return Ok(());
    }
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let here = locals.len();
    let checked = check_out_twins(cx, levels, locals, &binders, &fields, rec);
    locals.truncate(here);
    checked
}

/// The walk of [`out_twins`], with the binders left pushed: its caller takes
/// them back.
fn check_out_twins(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    binders: &[Binder],
    fields: &[Binder],
    rec: u32,
) -> Result<(), CoreError> {
    let mut writers: Vec<Option<Value>> = Vec::with_capacity(binders.len());
    for binder in binders {
        let env = locals.env().clone();
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        writers.push(match force_at(cx, ty.clone(), rec)? {
            Value::Lent(LendKind::Mut, parts) => Some(parts.0.clone()),
            _ => None,
        });
        locals.push_bound_twin(cx, ty, binder.twin_of, rec)?;
    }
    for (at, field) in fields.iter().enumerate() {
        let env = locals.env().clone();
        let ty = eval_at(cx, &env, field.ty, rec)?;
        // The root of the place counts back past the fields before this one
        // to the parameter it stands on.
        let lent = field
            .twin_of
            .and_then(|place| root_of(cx, place, 0))
            .and_then(|ix| (ix.0 as usize).checked_sub(at))
            .and_then(|back| writers.len().checked_sub(back.saturating_add(1)))
            .and_then(|param| writers.get(param).cloned().flatten());
        if let Some(lent) = lent
            && !out_twin_fits(cx, levels, locals, &lent, &ty, rec)?
        {
            return Err(CoreError::Malformed);
        }
        locals.push_bound(ty);
    }
    Ok(())
}

/// Whether the type of an out twin is the content of a cell of the layout of
/// `lent`: `Content(U)`, or `List(Content(U))` for an array.
fn out_twin_fits(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    lent: &Value,
    twin: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(cell), Some(list)) = (builtins.content, builtins.list) else {
        return Err(CoreError::BadId);
    };
    let cell_content = |value: Value| -> Result<Option<Value>, CoreError> {
        Ok(match force_at(cx, value, rec)? {
            Value::TypeCon(id, args) if id == cell => args.first().cloned(),
            _ => None,
        })
    };
    let (lent, left) = match force_at(cx, lent.clone(), rec)? {
        // An array's content is a list of cells, so its out twin says the
        // element each cell is left with.
        Value::Array(parts) => {
            let Value::TypeCon(id, args) = force_at(cx, twin.clone(), rec)? else {
                return Ok(false);
            };
            let item = match args.first() {
                Some(item) if id == list => item.clone(),
                _ => return Ok(false),
            };
            (parts.0.clone(), cell_content(item)?)
        }
        other => (other, cell_content(twin.clone())?),
    };
    match left {
        Some(left) => layout_at(cx, levels, locals, &lent, &left, Layout::TOP, rec),
        None => Ok(false),
    }
}

/// The variable a place stands on, by its index, when it is a cell.
fn root_of(cx: &Cx, place: Place, rec: u32) -> Option<Ix> {
    if rec >= MAX_DEPTH {
        return None;
    }
    match place {
        Place::Cell(ix) => Some(ix),
        Place::Abstract(_) | Place::Static | Place::Term(_) => None,
        Place::Val(inner) | Place::Proj(inner, ..) | Place::Index(inner, _) => {
            root_of(cx, cx.store().place(inner)?, rec.saturating_add(1))
        }
    }
}

/// Whether two types have one layout (`lang.md` 4.6): the same type once the
/// erased parameters that size nothing are removed, with every array length
/// in them that is not behind a `Ptr` decided equal: the two convert, or an
/// `Eq` in scope says so (`lang.md` 3.1). Two types that convert have one
/// layout. Both types stand under the binders of `locals`.
pub fn same_layout(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    one: &Value,
    other: &Value,
) -> Result<bool, CoreError> {
    layout_at(cx, levels, locals, one, other, Layout::TOP, 0)
}

/// Where a walk of [`same_layout`] stands: under a `Ptr` or not, and the
/// types whose constructors it is reading, outermost first.
#[derive(Clone, Copy)]
struct Layout<'a> {
    /// True under a `Ptr`, where an array length is no part of the layout.
    behind: bool,
    /// The types whose fields are being read to find which of their
    /// parameters their layout depends on.
    visiting: &'a [TypeConId],
}

impl Layout<'_> {
    /// The start of a walk: no `Ptr` and no type being read.
    const TOP: Layout<'static> = Layout {
        behind: false,
        visiting: &[],
    };
}

/// The former whose arguments [`args_layout`] reads: a type, whose
/// constructors say which erased parameter is part of its layout; a `Ptr`,
/// none of whose erased parameters is; or a global with no constructors to
/// read, all of whose parameters are.
#[derive(Clone, Copy)]
enum Former {
    Type(TypeConId),
    Ptr,
    Opaque,
}

/// The walk of [`same_layout`].
fn layout_at(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    one: &Value,
    other: &Value,
    walk: Layout<'_>,
    rec: u32,
) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let depth = locals.depth();
    if same(cx, levels, depth, one, other, next)? {
        return Ok(true);
    }
    let one = force_at(cx, one.clone(), next)?;
    let other = force_at(cx, other.clone(), next)?;
    match (&one, &other) {
        (Value::Array(left), Value::Array(right)) => Ok(layout_at(
            cx, levels, locals, &left.0, &right.0, walk, next,
        )? && (walk.behind
            || decided_equal(cx, levels, locals, &left.1, &right.1, next)?)),
        (Value::Lent(left_kind, left), Value::Lent(right_kind, right)) => Ok(left_kind
            == right_kind
            && layout_at(cx, levels, locals, &left.0, &right.0, walk, next)?),
        (Value::TypeCon(left_id, left), Value::TypeCon(right_id, right)) if left_id == right_id => {
            let (params, indices) = {
                let decl = cx.signature().type_con(*left_id).ok_or(CoreError::BadId)?;
                (decl.params, decl.indices)
            };
            let mut binders = cx
                .store()
                .telescope(params)
                .ok_or(CoreError::BadId)?
                .to_vec();
            binders.extend_from_slice(cx.store().telescope(indices).ok_or(CoreError::BadId)?);
            let args = (left.as_ref(), right.as_ref());
            let former = (Former::Type(*left_id), binders.as_slice(), Env::empty());
            args_layout(cx, levels, locals, former, args, walk, next)
        }
        (
            Value::Rigid(Head::Global(left_id), left),
            Value::Rigid(Head::Global(right_id), right),
        ) if left_id == right_id => {
            let (left, right) = match (left.as_slice(), right.as_slice()) {
                ([Elim::App(left)], [Elim::App(right)]) => (left.clone(), right.clone()),
                _ => return Ok(false),
            };
            let declared = cx.signature().global(*left_id).ok_or(CoreError::BadId)?.ty;
            let ty = eval_at(cx, &Env::empty(), declared, next)?;
            let Value::Pi(closure, _) = force_at(cx, ty, next)? else {
                return Ok(false);
            };
            let binders = cx
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            // A `Ptr` is one word whatever it points to, and a length behind
            // it is no part of the layout (`lang.md` 4.6).
            let ptr = cx.signature().builtins().ptr == Some(*left_id);
            let walk = Layout {
                behind: walk.behind || ptr,
                ..walk
            };
            let kind = if ptr { Former::Ptr } else { Former::Opaque };
            let args = (left.as_ref(), right.as_ref());
            let former = (kind, binders.as_slice(), closure.env);
            args_layout(cx, levels, locals, former, args, walk, next)
        }
        (Value::TupleTy(left, _), Value::TupleTy(right, _)) => {
            let here = locals.len();
            let made = tuple_layout(cx, levels, locals, (left, right), walk, next);
            locals.truncate(here);
            made
        }
        _ => Ok(false),
    }
}

/// The arguments of one former on both sides, each binder read at the
/// arguments before it on the left. A type argument has one layout on both.
/// An erased one is part of the layout only when the former's layout depends
/// on it, and is then decided equal (`lang.md` 4.6 and 3.1). Any other is
/// decided equal.
fn args_layout(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    (former, binders, mut env): (Former, &[Binder], Env),
    (left, right): (&[Value], &[Value]),
    walk: Layout<'_>,
    rec: u32,
) -> Result<bool, CoreError> {
    if left.len() != right.len() || left.len() != binders.len() {
        return Ok(false);
    }
    for (position, ((binder, one), other)) in binders.iter().zip(left).zip(right).enumerate() {
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        env = env.push(one.clone());
        let fits = if matches!(force_at(cx, ty.clone(), rec)?, Value::Sort(..)) {
            layout_at(cx, levels, locals, one, other, walk, rec)?
        } else if class_at(cx, locals, binder.written, &ty)? == Class::Zero
            && !ends_in_sort(cx, locals.depth(), ty, rec)?
        {
            let depth = locals.depth();
            same(cx, levels, depth, one, other, rec)?
                || !sizes(cx, levels, locals, former, position, walk, rec)?
                || decided_equal(cx, levels, locals, one, other, rec)?
        } else {
            decided_equal(cx, levels, locals, one, other, rec)?
        };
        if !fits {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether the layout of the former depends on its erased parameter at the
/// position (`lang.md` 4.6): the parameter sizes an array outside a `Ptr` in
/// a runtime field of one of the type's constructors, directly or through a
/// type that takes it as such a parameter. A type read inside itself counts
/// all its parameters, which may ask too much but never too little.
fn sizes(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    former: Former,
    position: usize,
    walk: Layout<'_>,
    rec: u32,
) -> Result<bool, CoreError> {
    let id = match former {
        Former::Type(id) => id,
        Former::Ptr => return Ok(false),
        Former::Opaque => return Ok(true),
    };
    if walk.visiting.contains(&id) {
        return Ok(true);
    }
    let mut visiting = walk.visiting.to_vec();
    visiting.push(id);
    let inner = Layout {
        behind: false,
        visiting: &visiting,
    };
    let here = locals.len();
    let found = fields_move(cx, levels, locals, id, position, inner, rec);
    locals.truncate(here);
    found
}

/// Whether some runtime field of a constructor of the type changes its
/// layout when the parameter at the position is another value. Each field
/// is read twice: under fresh variables, and with that parameter fresh on
/// its own. A position past the parameters is an index, which no field
/// names; its value can only pick the earlier fields, so each field is read
/// under two fresh sets of earlier fields instead. The fresh variables are
/// pushed on `locals`, and the caller takes them back.
fn fields_move(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    id: TypeConId,
    position: usize,
    walk: Layout<'_>,
    rec: u32,
) -> Result<bool, CoreError> {
    let (params, ctors) = {
        let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        (decl.params, decl.ctors.clone())
    };
    let params = cx
        .store()
        .telescope(params)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let on_index = position >= params.len();
    let (mut left, mut right) = (Env::empty(), Env::empty());
    for (at, binder) in params.iter().enumerate() {
        let ty = eval_at(cx, &left, binder.ty, rec)?;
        let level = locals.push_bound(ty.clone());
        left = left.push(Value::var(level));
        if at == position {
            let apart = locals.push_bound(ty);
            right = right.push(Value::var(apart));
        } else {
            right = right.push(Value::var(level));
        }
    }
    for ctor in ctors {
        let fields = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?.fields;
        let fields = cx
            .store()
            .telescope(fields)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let (mut one, mut other) = (left.clone(), right.clone());
        for binder in &fields {
            let one_ty = eval_at(cx, &one, binder.ty, rec)?;
            let other_ty = eval_at(cx, &other, binder.ty, rec)?;
            if !is_erased(cx, locals, binder, &one_ty)?
                && !layout_at(cx, levels, locals, &one_ty, &other_ty, walk, rec)?
            {
                return Ok(true);
            }
            let level = locals.push_bound(one_ty);
            one = one.push(Value::var(level));
            if on_index {
                let apart = locals.push_bound(other_ty);
                other = other.push(Value::var(apart));
            } else {
                other = other.push(Value::var(level));
            }
        }
    }
    Ok(false)
}

/// Whether a type ends in a sort after its parameters: a family of types,
/// such as `function (Nat) -> Type`, picks the type of what a former holds,
/// so it is part of the layout even where it is erased (`lang.md` 4.6).
fn ends_in_sort(cx: &Cx, depth: Lvl, ty: Value, rec: u32) -> Result<bool, CoreError> {
    let mut ty = ty;
    let mut depth = depth.0;
    for _ in 0..MAX_DEPTH {
        match force_at(cx, ty, rec)? {
            Value::Sort(..) => return Ok(true),
            Value::Pi(closure, _) => {
                let len = cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..len)
                    .map(|at| Value::var(Lvl(depth.saturating_add(at))))
                    .collect();
                ty = close_body(cx, &closure, &fresh, rec)?;
                depth = depth.saturating_add(len);
            }
            _ => return Ok(false),
        }
    }
    Err(CoreError::TooDeep)
}

/// Two tuple types field by field, each field under the same fresh variables
/// for the fields before it. The fields are left pushed: the caller takes
/// them back.
fn tuple_layout(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    (left, right): (&crate::value::Closure, &crate::value::Closure),
    walk: Layout<'_>,
    rec: u32,
) -> Result<bool, CoreError> {
    let left_binders = cx
        .store()
        .telescope(left.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let right_binders = cx
        .store()
        .telescope(right.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let (mut left_env, mut right_env) = (left.env.clone(), right.env.clone());
    let (mut left_at, mut right_at) = (left_binders.iter(), right_binders.iter());
    let (mut one, mut other) = (left_at.next(), right_at.next());
    // An erased field is no part of the layout: each side drops its own, and
    // the fields left are compared in order (`lang.md` 4.6 and 5).
    loop {
        let one_field = match one {
            Some(binder) => {
                let ty = eval_at(cx, &left_env, binder.ty, rec)?;
                let erased = is_erased(cx, locals, binder, &ty)?;
                Some((binder, ty, erased))
            }
            None => None,
        };
        let other_field = match other {
            Some(binder) => {
                let ty = eval_at(cx, &right_env, binder.ty, rec)?;
                let erased = is_erased(cx, locals, binder, &ty)?;
                Some((binder, ty, erased))
            }
            None => None,
        };
        match (one_field, other_field) {
            (None, None) => return Ok(true),
            (Some((_, one_ty, true)), Some((_, _, true))) => {
                let level = locals.push_bound(one_ty);
                left_env = left_env.push(Value::var(level));
                right_env = right_env.push(Value::var(level));
                (one, other) = (left_at.next(), right_at.next());
            }
            (Some((_, one_ty, true)), _) => {
                let level = locals.push_bound(one_ty);
                left_env = left_env.push(Value::var(level));
                one = left_at.next();
            }
            (_, Some((_, other_ty, true))) => {
                let level = locals.push_bound(other_ty);
                right_env = right_env.push(Value::var(level));
                other = right_at.next();
            }
            (Some((one_binder, one_ty, false)), Some((other_binder, other_ty, false))) => {
                if one_binder.written != other_binder.written
                    || !layout_at(cx, levels, locals, &one_ty, &other_ty, walk, rec)?
                {
                    return Ok(false);
                }
                let level = locals.push_bound(one_ty);
                left_env = left_env.push(Value::var(level));
                right_env = right_env.push(Value::var(level));
                (one, other) = (left_at.next(), right_at.next());
            }
            _ => return Ok(false),
        }
    }
}

/// Whether a field of a tuple is erased: written `0`, or of a type of class
/// `0`. It occupies no bits.
fn is_erased(cx: &Cx, locals: &Locals, binder: &Binder, ty: &Value) -> Result<bool, CoreError> {
    Ok(
        binder.written == Written::Ghost
            || class_at(cx, locals, binder.written, ty)? == Class::Zero,
    )
}

/// The twin a field of a branch is, when it is one: the place it is the
/// content of, when that place stands on the fields before it, which are the
/// binders just below it in the branch. A place that reaches past them names
/// a parameter of the type, which is no binder of the branch.
fn field_twin(cx: &Cx, twin_of: Option<Place>, before: u32) -> Option<Place> {
    let place = twin_of?;
    within(cx, place, before, 0).then_some(place)
}

/// Whether a place stands on a variable among the `before` innermost ones,
/// with no index, which could mention anything.
fn within(cx: &Cx, place: Place, before: u32, rec: u32) -> bool {
    if rec >= MAX_DEPTH {
        return false;
    }
    match place {
        Place::Cell(ix) | Place::Abstract(ix) => ix.0 < before,
        Place::Val(inner) | Place::Proj(inner, ..) => cx
            .store()
            .place(inner)
            .is_some_and(|inner| within(cx, inner, before, rec.saturating_add(1))),
        Place::Index(..) | Place::Term(_) | Place::Static => false,
    }
}

// ---- fields and binders -----------------------------------------------------

/// The mark written on one field of a tuple or of a value of a type with one
/// constructor, and its type (`lang.md` 2.10). [`class_at`] gives its class.
///
/// The type of field `n` stands under the parameters of the type and the
/// projections `base.0 ... base.(n - 1)`, so the base is needed and not only
/// its type.
///
/// A path on an inductive type asks for the whole condition of `lang.md` 2.10:
/// exactly one constructor, and that constructor's result is the type applied
/// to its own parameters, so no index is refined. A constructor that refines
/// one says more about the value than a projection gives back, and the
/// elaborator declines the same path (`lus_elab/src/path.rs`).
pub fn field_type(
    cx: &Cx,
    base: &Value,
    base_type: &Value,
    field: u32,
) -> Result<(Written, Value), CoreError> {
    field_type_at(cx, base, base_type, field, 0)
}

/// The same, counting from a depth a caller already reached.
pub fn field_type_at(
    cx: &Cx,
    base: &Value,
    base_type: &Value,
    field: u32,
    rec: u32,
) -> Result<(Written, Value), CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let forced = force_at(cx, base_type.clone(), next)?;
    match forced {
        Value::TupleTy(closure, _) => {
            let binders = cx
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            field_under(cx, closure.env.clone(), &binders, base, field, next)
        }
        Value::TypeCon(id, args) => {
            let (only, params_id) = {
                let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                // A path is allowed on a type with exactly one constructor.
                let [only] = decl.ctors.as_slice() else {
                    return Err(CoreError::Malformed);
                };
                (*only, decl.params)
            };
            let params = cx.store().telescope_len(params_id) as usize;
            let decl = *cx.signature().ctor(only).ok_or(CoreError::BadId)?;
            // ...and that constructor refines no index.
            if !decl.result_indices.is_empty() {
                return Err(CoreError::Malformed);
            }
            let binders = cx
                .store()
                .telescope(decl.fields)
                .ok_or(CoreError::BadId)?
                .to_vec();
            // The fields of the constructor stand under the parameters of the
            // type, which the scrutinee's type holds first.
            let given = args.get(..params).ok_or(CoreError::Malformed)?.to_vec();
            let env = Env::empty().extend(given);
            field_under(cx, env, &binders, base, field, next)
        }
        // A field of anything else is a term that cannot be.
        _ => Err(CoreError::Malformed),
    }
}

/// One binder of a list of fields, with the fields before it standing for the
/// projections of the base.
fn field_under(
    cx: &Cx,
    mut env: Env,
    binders: &[Binder],
    base: &Value,
    field: u32,
    rec: u32,
) -> Result<(Written, Value), CoreError> {
    let wanted = field as usize;
    for (at, binder) in binders.iter().enumerate() {
        if at == wanted {
            let ty = eval_at(cx, &env, binder.ty, rec)?;
            return Ok((binder.written, ty));
        }
        let value = project_at(cx, base.clone(), count(at), binder.name, rec)?;
        env = env.push(value);
    }
    // A field past the last one is a term that cannot be.
    Err(CoreError::Malformed)
}

/// The class a binder is declared of, from what is written on it and the
/// class of its type where it stands (`lang.md` 1.1 and 1.2): `0 T` is `0`,
/// `1 T` is `1`, `tracked T` is `tracked`, or `0` where `T` is of class `0`
/// there and holds nothing used once, and otherwise the class of `T`, where
/// a class that is not known counts as `1`. `ty` stands under the
/// binders of `locals`.
pub fn class_at(
    cx: &Cx,
    locals: &Locals,
    written: Written,
    ty: &Value,
) -> Result<Class, CoreError> {
    class_above(cx, locals, &[], written, ty)
}

/// The same, for a type that stands under the binders of `locals` and then
/// under variables whose types are `above`, the first at the level just past
/// `locals`.
pub fn class_above(
    cx: &Cx,
    locals: &Locals,
    above: &[Value],
    written: Written,
    ty: &Value,
) -> Result<Class, CoreError> {
    match written {
        Written::Ghost => return Ok(Class::Zero),
        // `1` stands only on a type of class `*` (`lang.md` 1.2), and there
        // it asks for exactly one use.
        Written::Once => return Ok(Class::One),
        Written::Tracked | Written::None => {}
    }
    let depth = locals.depth();
    let lookup = |level: Lvl| match level.0.checked_sub(depth.0) {
        None => locals.ty(level).cloned(),
        Some(at) => above.get(at as usize).cloned(),
    };
    let top = Lvl(depth.0.saturating_add(count(above.len())));
    let seen = class::Locals::Lookup(top, &lookup);
    if written == Written::Tracked {
        // `tracked` owns the value out of the program. The mark is read at
        // each instance: where the type is of class `0` there, with no field
        // that may be used once, the binder holds a fact and nothing is
        // counted (`lang.md` 1.2).
        return Ok(match class_held_tracked(cx, seen, ty)? {
            Class4::Zero => Class::Zero,
            _ => Class::Tracked,
        });
    }
    let found = class_of(cx, seen, ty)?;
    Ok(found.counts_as())
}

/// The class a field is held at in a value held at `holder`, by the table of
/// `lang.md` 2.4, from the mark written on the field and its type where it
/// stands. A value held `tracked` reads a field with nothing written whose
/// type is a `0 type` as what the fields of that type give, so that the tail
/// of a list of tokens holds its tokens too. An argument of a constructor is
/// counted at the same class where the value is built.
pub fn held_at(
    cx: &Cx,
    locals: &Locals,
    holder: Class,
    written: Written,
    ty: &Value,
) -> Result<Class, CoreError> {
    let field = match (holder, written) {
        (Class::Tracked, Written::None) => {
            let lookup = |level: Lvl| locals.ty(level).cloned();
            let seen = class::Locals::Lookup(locals.depth(), &lookup);
            class_held_tracked(cx, seen, ty)?.counts_as()
        }
        _ => class_at(cx, locals, written, ty)?,
    };
    Ok(held_in(holder, field))
}

/// The class each argument of a call stands at: the class of each binder of
/// the callee with the telescope opened on the arguments, so that a binder
/// whose type mentions an earlier one has the class of its instance
/// (`lang.md` 1.3, rule 2). The callee's type and the arguments stand under
/// the binders of `locals`.
pub fn callee_binders(
    cx: &Cx,
    locals: &Locals,
    callee_type: &Value,
    args: &[Value],
) -> Result<Vec<Class>, CoreError> {
    callee_binders_at(cx, locals, callee_type, args, 0)
}

/// The same, counting from a depth a caller already reached: the type of a
/// callee that stands under binders was found at that depth, and forcing it
/// here is one step more and not a walk of its own.
pub fn callee_binders_at(
    cx: &Cx,
    locals: &Locals,
    callee_type: &Value,
    args: &[Value],
    depth: u32,
) -> Result<Vec<Class>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let Value::Pi(closure, _) = force_at(cx, callee_type.clone(), depth)? else {
        return Err(CoreError::Malformed);
    };
    let opened = open_telescope(cx, &closure, args, depth)?;
    let mut classes = Vec::with_capacity(opened.len());
    for binder in &opened {
        classes.push(class_at(cx, locals, binder.written, &binder.ty)?);
    }
    Ok(classes)
}

// ---- branches ---------------------------------------------------------------

/// What [`enter_branch`] pushed, so that [`leave_branch`] takes back exactly
/// that.
#[derive(Clone, Debug)]
pub struct Entered {
    /// How many local definitions the context held before the branch.
    pub defs: u32,
    /// How many binders `Locals` held before the branch.
    pub locals: usize,
    /// The fields the branch brought into scope, in order, each with its
    /// class at the instance the scrutinee's type gives (`lang.md` 1.3,
    /// rule 2).
    pub fields: Vec<(Lvl, Class)>,
    /// The mark written on each of those fields, in the same order. The
    /// class a field is held at is read off it, its type and the class the
    /// scrutinee is held at ([`held_at`]).
    pub marks: Vec<Written>,
    /// The level the scrutinee's own definition was pushed at, when the branch
    /// gave it one.
    pub scrutinee: Option<Lvl>,
    /// The hypotheses of the branch, after its fields, in order. Each is an
    /// `Eq`, erased, of class `Zero`, and bound with no definition (`lang.md`
    /// 2.6).
    pub hypotheses: Vec<Lvl>,
}

/// Goes into one branch of a `match`: its fields come into scope with their
/// types, and what the branch teaches becomes local definitions (`lang.md`
/// 2.6), so
/// that a type which only reduces under the equations of the branch reduces
/// here too.
///
/// It replays the match equations in source order: the fields first, then the
/// definitions index unification found, then the scrutinee's own,
/// last, when the scrutinee is a variable that nothing has defined yet. The
/// equations are the constructor's result indices against the indices of the
/// scrutinee's type. The hypotheses of the branch come into scope after all
/// of that, each an erased `Eq` with no definition.
///
/// Every branch in the term was already checked to fit, so a `No` here is a
/// term that cannot be: `CoreError::Malformed`. At an `Open` the scrutinee
/// keeps no definition, as it and the constructor have types with different
/// indices. The hypotheses are exactly the ones the branch owes, in order:
/// `Eq(T, e, .C(fields))` when every equation held, `Eq(T, e, (fields))` for
/// a tuple, and the equations left open, up to the first whose two sides have
/// two types, when one stayed open; a program with no `Eq` states none. Any
/// other list is `CoreError::Malformed` too. Nothing is left pushed on any
/// error path.
///
/// A catch-all is not a branch: `default` stands under no binder and takes no
/// definition (`lang.md` 2.6), so a caller types it where the
/// `match` itself stands.
pub fn enter_branch(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    data: MatchData,
    branch: BranchData,
) -> Result<Entered, CoreError> {
    enter_branch_at(cx, levels, locals, data, branch, 0)
}

/// The same, counting from a depth a caller already reached. A pass that types
/// the branches of a `match` it met deep inside a term uses this, so that one
/// count bounds the whole stack.
pub fn enter_branch_at(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    data: MatchData,
    branch: BranchData,
    rec: u32,
) -> Result<Entered, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let mut entered = Entered {
        defs: cx.def_count(),
        locals: locals.len(),
        fields: Vec::new(),
        marks: Vec::new(),
        scrutinee: None,
        hypotheses: Vec::new(),
    };
    match open_branch(cx, levels, locals, &data, &branch, &mut entered, rec) {
        Ok(()) => Ok(entered),
        Err(error) => {
            cx.truncate_defs(entered.defs);
            locals.truncate(entered.locals);
            Err(error)
        }
    }
}

/// Leaves a branch: every local definition and every binder it pushed goes
/// away, and the scope is the one the `match` stands in.
pub fn leave_branch(cx: &mut Cx, locals: &mut Locals, entered: Entered) {
    cx.truncate_defs(entered.defs);
    locals.truncate(entered.locals);
}

/// What a branch needs to know about what is taken apart.
struct Subject {
    /// Its type as typing found it.
    written: Value,
    /// The same, forced: a `TypeCon` or a `TupleTy`.
    forced: Value,
    /// The type the `match` names, which a constructor branch has to agree
    /// with.
    type_con: Option<TypeConId>,
    /// Where the scrutinee is written, which goes on the level edges that
    /// index unification records.
    origin: Origin,
}

/// The walk of [`enter_branch_at`], with nothing put back on an error: its
/// caller does that.
fn open_branch(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    data: &MatchData,
    branch: &BranchData,
    entered: &mut Entered,
    rec: u32,
) -> Result<(), CoreError> {
    let written = type_of_at(cx, levels, locals, data.scrutinee, rec)?;
    // The same question typing the `match` asks, so that neither entry point
    // takes a scrutinee the other refuses.
    let forced = check_scrutinee(cx, data, &written, rec)?;
    let env = locals.env().clone();
    let scrutinee = eval_at(cx, &env, data.scrutinee, rec)?;
    // The scrutinee is a path (`lang.md` 2.10), and only a bare variable that
    // nothing has defined learns what the branch says it is.
    let variable = match &scrutinee {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => Some(*level),
        _ => None,
    };
    let subject = Subject {
        written,
        forced,
        type_con: data.type_con,
        origin: cx.store().origin(data.scrutinee).unwrap_or(Origin::CHECKER),
    };
    let taken = match branch.ctor {
        Some(_) => ctor_branch(cx, levels, locals, &subject, branch, entered, rec)?,
        None => Taken::Whole(tuple_branch(cx, locals, &subject, branch, entered, rec)?),
    };
    let owed = match taken {
        // The one hypothesis `Eq(e, .C(fields))`, or `Eq(e, (fields))` for a
        // tuple, at the scrutinee's type (`lang.md` 2.6). Its left side is
        // the value the scrutinee had or the name the branch refines: under
        // the definition pushed here the two convert.
        Taken::Whole(applied) => {
            let owed = Owed {
                ty: subject.written.clone(),
                left: scrutinee,
                right: applied.clone(),
            };
            if let Some(level) = variable
                && cx.def(level).is_none()
            {
                cx.push_def(level, applied);
                entered.scrutinee = Some(level);
            }
            vec![owed]
        }
        // The equations left open, each at the type of its sides.
        Taken::Open(kept) => kept
            .into_iter()
            .map(|equation| Owed {
                ty: equation.scrutinee_ty,
                left: equation.scrutinee,
                right: equation.ctor,
            })
            .collect(),
    };
    branch_hypotheses(cx, levels, locals, branch.hypotheses, owed, entered, rec)
}

/// What a branch takes the scrutinee to be.
enum Taken {
    /// Every index equation held: the constructor applied to the parameters
    /// and the fields, or the tuple of the fields.
    Whole(Value),
    /// An equation stayed open: the ones the branch keeps as its hypotheses,
    /// in order (`lang.md` 2.6).
    Open(Vec<Equation>),
}

/// One hypothesis a branch owes: `Eq(ty, left, right)`.
struct Owed {
    ty: Value,
    left: Value,
    right: Value,
}

/// One equation of indices: the side of the scrutinee's type and the side of
/// the constructor's result type, each with its own type, read where its
/// telescope puts it. Once an equation stays open, a later one whose type
/// mentions it can have two sides of two types (`lang.md` 2.6).
struct Equation {
    scrutinee: Value,
    scrutinee_ty: Value,
    ctor: Value,
    ctor_ty: Value,
}

/// The hypotheses of a branch come into scope after its fields, each under
/// the fields and the hypotheses before it (`lang.md` 2.6). Each has to be a
/// type, and that type exactly the `Eq` the branch owes, in order: `owed`.
/// Evaluation gives each the proof `.Refl` when a constructor reaches the
/// branch, which only an `Eq` has. A hypothesis is a proof, erased, so it is
/// bound with no definition and nothing runs it. A program with no `Eq` can
/// state none, and its branches have none.
fn branch_hypotheses(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    hypotheses: TelescopeId,
    owed: Vec<Owed>,
    entered: &mut Entered,
    rec: u32,
) -> Result<(), CoreError> {
    let binders = cx
        .store()
        .telescope(hypotheses)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let Some(eq) = cx.signature().builtins().eq else {
        if binders.is_empty() {
            return Ok(());
        }
        return Err(CoreError::Malformed);
    };
    if binders.len() != owed.len() {
        return Err(CoreError::Malformed);
    }
    for (binder, owed) in binders.iter().zip(owed) {
        let sort = type_of_at(cx, levels, locals, binder.ty, rec)?;
        if !matches!(force_at(cx, sort, rec)?, Value::Sort(..)) {
            return Err(CoreError::Malformed);
        }
        let env = locals.env().clone();
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        let Value::TypeCon(id, args) = force_at(cx, ty.clone(), rec)? else {
            return Err(CoreError::Malformed);
        };
        let [of, left, right] = args.as_ref() else {
            return Err(CoreError::Malformed);
        };
        let depth = locals.depth();
        let holds = id == eq
            && same(cx, levels, depth, of, &owed.ty, rec)?
            && same(cx, levels, depth, left, &owed.left, rec)?
            && same(cx, levels, depth, right, &owed.right, rec)?;
        if !holds {
            return Err(CoreError::Malformed);
        }
        let level = locals.push_bound(ty);
        entered.hypotheses.push(level);
    }
    Ok(())
}

/// Whether two values at `depth` convert, with nothing unknown solved by the
/// question.
fn same(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    one: &Value,
    other: &Value,
    rec: u32,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    Ok(convert_at(cx, levels, at, one, other, &mut NoSolving, rec)?.is_equal())
}

/// The branch of a constructor: its fields, and then the equations between its
/// result indices and the indices of the scrutinee's type. It gives the
/// constructor applied to the parameters and the fields, which the scrutinee
/// is in the branch, or the equations the branch keeps when one stayed open.
fn ctor_branch(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    subject: &Subject,
    branch: &BranchData,
    entered: &mut Entered,
    rec: u32,
) -> Result<Taken, CoreError> {
    let (Value::TypeCon(type_con, applied), Some(ctor)) = (&subject.forced, branch.ctor) else {
        return Err(CoreError::Malformed);
    };
    let decl = *cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
    // A branch of a constructor of another type, or of a type the `match` does
    // not name, is a term that cannot be.
    if decl.type_con != *type_con || subject.type_con != Some(*type_con) {
        return Err(CoreError::Malformed);
    }
    let (params_id, indices_id) = {
        let owner = cx.signature().type_con(*type_con).ok_or(CoreError::BadId)?;
        (owner.params, owner.indices)
    };
    let arity = cx.store().telescope_len(params_id) as usize;
    if applied.len() < arity {
        return Err(CoreError::Malformed);
    }
    let params: Vec<Value> = applied.iter().take(arity).cloned().collect();
    let indices: Vec<Value> = applied.iter().skip(arity).cloned().collect();
    let written = cx.store().terms(decl.result_indices).to_vec();
    let index_binders = cx
        .store()
        .telescope(indices_id)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if written.len() != indices.len() || index_binders.len() != indices.len() {
        return Err(CoreError::Malformed);
    }

    let binders = cx
        .store()
        .telescope(decl.fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    // The body of a constructor's branch stands under the fields the
    // constructor declares, which is what evaluation and quoting count too, so
    // the names are for printing only: a term the checker made may give fewer,
    // and the declared name stands in (`lang.md` 2.6). More names than the
    // constructor has fields is a term that cannot be.
    if cx.store().names(branch.names).len() > binders.len() {
        return Err(CoreError::Malformed);
    }
    let mut env = Env::empty().extend(params.iter().cloned());
    let mut fields = Vec::with_capacity(binders.len());
    for binder in &binders {
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        let class = class_at(cx, locals, binder.written, &ty)?;
        let twin = field_twin(cx, binder.twin_of, count(fields.len()));
        let level = locals.push_bound_twin(cx, ty, twin, rec)?;
        entered.fields.push((level, class));
        entered.marks.push(binder.written);
        let value = Value::var(level);
        env = env.push(value.clone());
        fields.push(value);
    }

    // The type of an index is read at the indices before it, where the
    // telescope of the type former puts it: the scrutinee's side at the
    // scrutinee's indices, the constructor's side at its own.
    let mut scrutinee_env = Env::empty().extend(params.iter().cloned());
    let mut ctor_env = scrutinee_env.clone();
    let mut queue: VecDeque<Equation> = VecDeque::with_capacity(written.len());
    for ((term, index), binder) in written.iter().zip(indices.iter()).zip(&index_binders) {
        let ctor_side = eval_at(cx, &env, *term, rec)?;
        let scrutinee_ty = eval_at(cx, &scrutinee_env, binder.ty, rec)?;
        let ctor_ty = eval_at(cx, &ctor_env, binder.ty, rec)?;
        scrutinee_env = scrutinee_env.push(index.clone());
        ctor_env = ctor_env.push(ctor_side.clone());
        queue.push_back(Equation {
            scrutinee: index.clone(),
            scrutinee_ty,
            ctor: ctor_side,
            ctor_ty,
        });
    }
    let depth = locals.depth();
    // The equations go one at a time, and two applications of one
    // constructor, or two tuples, are split into their fields here, so that
    // what the equations before an open one solved stays in force for the
    // branch, as the kernel keeps it (`lang.md` 2.6).
    let mut steps: u32 = rec;
    while let Some(equation) = queue.pop_front() {
        steps = steps.saturating_add(1);
        if steps >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if let Some(pairs) = split(cx, &equation, rec)? {
            for pair in pairs.into_iter().rev() {
                queue.push_front(pair);
            }
            continue;
        }
        let one = [(equation.ctor.clone(), equation.scrutinee.clone())];
        match unify_indices_at(cx, levels, depth, subject.origin, &one, rec)? {
            Indices::Yes(_) => {}
            // An equation no rule decides stops the unification: it and the
            // ones after it are what the branch's hypotheses hold, up to the
            // first whose two sides have two types (`lang.md` 2.6).
            Indices::Open { .. } => {
                let mut kept = Vec::with_capacity(queue.len().saturating_add(1));
                for one in std::iter::once(equation).chain(queue) {
                    if !same(cx, levels, depth, &one.scrutinee_ty, &one.ctor_ty, rec)? {
                        break;
                    }
                    kept.push(one);
                }
                return Ok(Taken::Open(kept));
            }
            // The constructor was already checked to fit, and the same
            // question is asked again here, so the two answers cannot differ.
            Indices::No { .. } => return Err(CoreError::Malformed),
        }
    }

    let mut whole = params;
    whole.extend(fields);
    Ok(Taken::Whole(Value::Ctor(ctor, Args::from(whole))))
}

/// The equations of the fields when both sides of `equation` are one
/// constructor applied to all its fields, or two tuples of one length, each
/// side typed by its own telescope; a closed number counts as `succ` against
/// that constructor (`lang.md` 2.6). `None` for anything else, which the
/// unifier then reads whole.
fn split(cx: &Cx, equation: &Equation, rec: u32) -> Result<Option<Vec<Equation>>, CoreError> {
    let scrutinee = force_at(cx, equation.scrutinee.clone(), rec)?;
    let other = force_at(cx, equation.ctor.clone(), rec)?;
    let builtins = *cx.signature().builtins();
    match (&scrutinee, &other) {
        (Value::Ctor(one, mine), Value::Ctor(two, theirs)) if one == two => {
            let Some(decl) = cx.signature().ctor(*one) else {
                return Ok(None);
            };
            let Some(owner) = cx.signature().type_con(decl.type_con) else {
                return Ok(None);
            };
            let params = cx.store().telescope_len(owner.params) as usize;
            let Some(binders) = cx.store().telescope(decl.fields).map(<[Binder]>::to_vec) else {
                return Ok(None);
            };
            let whole = params.saturating_add(binders.len());
            let (Some(left_fields), Some(right_fields)) =
                (mine.get(params..), theirs.get(params..))
            else {
                return Ok(None);
            };
            if mine.len() != whole || theirs.len() != whole {
                return Ok(None);
            }
            // Each side's fields stand under its own parameters.
            let envs = (
                Env::empty().extend(mine.iter().take(params).cloned()),
                Env::empty().extend(theirs.iter().take(params).cloned()),
            );
            let binders = (binders.as_slice(), binders.as_slice());
            Ok(Some(pairs_of(
                cx,
                envs,
                binders,
                (left_fields, right_fields),
                rec,
            )?))
        }
        (Value::Tuple(_, mine), Value::Tuple(_, theirs)) if mine.len() == theirs.len() => {
            let left_ty = force_at(cx, equation.scrutinee_ty.clone(), rec)?;
            let right_ty = force_at(cx, equation.ctor_ty.clone(), rec)?;
            let (Value::TupleTy(left, _), Value::TupleTy(right, _)) = (&left_ty, &right_ty) else {
                return Ok(None);
            };
            let (Some(left_binders), Some(right_binders)) = (
                cx.store().telescope(left.telescope),
                cx.store().telescope(right.telescope),
            ) else {
                return Ok(None);
            };
            if left_binders.len() != mine.len() || right_binders.len() != theirs.len() {
                return Ok(None);
            }
            let envs = (left.env.clone(), right.env.clone());
            let binders = (left_binders.to_vec(), right_binders.to_vec());
            let binders = (binders.0.as_slice(), binders.1.as_slice());
            Ok(Some(pairs_of(cx, envs, binders, (mine, theirs), rec)?))
        }
        (Value::Nat(number), Value::Ctor(id, args))
        | (Value::Ctor(id, args), Value::Nat(number))
            if builtins.succ == Some(*id) =>
        {
            let (Some(before), Some(nat), [inner]) =
                (nat::pred(number), builtins.nat, args.as_ref())
            else {
                return Ok(None);
            };
            let before = Value::Nat(before);
            let (left, right) = if matches!(scrutinee, Value::Nat(_)) {
                (before, inner.clone())
            } else {
                (inner.clone(), before)
            };
            let ty = Value::TypeCon(nat, Args::from(Vec::new()));
            Ok(Some(vec![Equation {
                scrutinee: left,
                scrutinee_ty: ty.clone(),
                ctor: right,
                ctor_ty: ty,
            }]))
        }
        _ => Ok(None),
    }
}

/// One equation for each pair of fields, each side typed by its own
/// telescope under its own fields before it.
fn pairs_of(
    cx: &Cx,
    (mut left_env, mut right_env): (Env, Env),
    (left_binders, right_binders): (&[Binder], &[Binder]),
    (mine, theirs): (&[Value], &[Value]),
    rec: u32,
) -> Result<Vec<Equation>, CoreError> {
    let mut pairs = Vec::with_capacity(mine.len());
    let binders = left_binders.iter().zip(right_binders);
    for ((left_binder, right_binder), (left, right)) in binders.zip(mine.iter().zip(theirs)) {
        let scrutinee_ty = eval_at(cx, &left_env, left_binder.ty, rec)?;
        let ctor_ty = eval_at(cx, &right_env, right_binder.ty, rec)?;
        left_env = left_env.push(left.clone());
        right_env = right_env.push(right.clone());
        pairs.push(Equation {
            scrutinee: left.clone(),
            scrutinee_ty,
            ctor: right.clone(),
            ctor_ty,
        });
    }
    Ok(pairs)
}

/// The one branch of a tuple: every field comes into scope, and the scrutinee
/// is the tuple of them. A tuple type has no index, so there is nothing to
/// unify.
fn tuple_branch(
    cx: &mut Cx,
    locals: &mut Locals,
    subject: &Subject,
    branch: &BranchData,
    entered: &mut Entered,
    rec: u32,
) -> Result<Value, CoreError> {
    let Value::TupleTy(closure, _) = &subject.forced else {
        return Err(CoreError::Malformed);
    };
    let binders = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    // For the branch of a tuple the names are the count (`lang.md` 2.13): quoting
    // reads the body under that many binders. So they have to agree with the
    // telescope, or the body would stand in a shifted context.
    if cx.store().names(branch.names).len() != binders.len() {
        return Err(CoreError::Malformed);
    }
    let mut env = closure.env.clone();
    let mut fields = Vec::with_capacity(binders.len());
    for binder in &binders {
        let ty = eval_at(cx, &env, binder.ty, rec)?;
        let class = class_at(cx, locals, binder.written, &ty)?;
        let twin = field_twin(cx, binder.twin_of, count(fields.len()));
        let level = locals.push_bound_twin(cx, ty, twin, rec)?;
        entered.fields.push((level, class));
        entered.marks.push(binder.written);
        let value = Value::var(level);
        env = env.push(value.clone());
        fields.push(value);
    }
    // The type the tuple carries is the one typing found, as the elaborator
    // wrote it and not the forced form (`lang.md` 2.6).
    Ok(Value::Tuple(
        Lazy::ready(subject.written.clone()),
        Args::from(fields),
    ))
}

/// A length as a `u32`. No term holds more of anything than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_scope_that_holds_nothing_is_where_a_closed_term_stands() {
        let locals = Locals::new();
        assert!(locals.is_empty());
        assert_eq!(locals.len(), 0);
        assert_eq!(locals.depth(), Lvl(0));
        assert!(locals.env().is_empty());
        assert!(locals.ty(Lvl(0)).is_none());
    }

    #[test]
    fn a_binder_takes_the_next_level_and_its_type_comes_back() {
        let mut locals = Locals::new();
        let first = locals.push_bound(Value::U64(1));
        let second = locals.push_bound(Value::U64(2));
        assert_eq!((first, second), (Lvl(0), Lvl(1)));
        assert!(matches!(locals.ty(Lvl(0)), Some(Value::U64(1))));
        assert!(matches!(locals.ty(Lvl(1)), Some(Value::U64(2))));
        assert_eq!(locals.depth(), Lvl(2));
        assert_eq!(locals.env().len(), 2);
        // A variable has no definition.
        assert!(locals.definition(Lvl(0)).is_none());
        assert!(locals.definition(Lvl(2)).is_none());
    }

    #[test]
    fn a_transparent_binding_keeps_its_value() {
        let mut locals = Locals::new();
        let level = locals.push_defined(Value::U64(1), Value::U64(7));
        assert_eq!(level, Lvl(0));
        assert!(matches!(locals.definition(Lvl(0)), Some(Value::U64(7))));
        // The environment holds the value and not a variable.
        assert!(matches!(locals.env().lookup(Ix(0)), Some(Value::U64(7))));
    }

    #[test]
    fn leaving_a_scope_puts_the_environment_back() {
        let mut locals = Locals::new();
        locals.push_bound(Value::U64(1));
        let here = locals.len();
        locals.push_bound(Value::U64(2));
        locals.push_defined(Value::U64(3), Value::U64(9));
        assert_eq!(locals.depth(), Lvl(3));
        locals.truncate(here);
        assert_eq!(locals.depth(), Lvl(1));
        assert_eq!(locals.env().len(), 1);
        assert!(locals.ty(Lvl(1)).is_none());
        assert!(locals.definition(Lvl(2)).is_none());
        // Truncating past the end changes nothing.
        locals.truncate(9);
        assert_eq!(locals.len(), 1);
    }

    #[test]
    fn nothing_is_typed_past_the_depth_limit() {
        let mut cx = Cx::default();
        let mut levels = LevelGraph::new();
        let mut locals = Locals::new();
        assert_eq!(
            type_of_at(&mut cx, &mut levels, &mut locals, TermId::new(0), MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
        assert_eq!(
            field_type_at(&cx, &Value::U64(1), &Value::U64(1), 0, MAX_DEPTH).err(),
            Some(CoreError::TooDeep)
        );
    }

    #[test]
    fn a_term_the_store_does_not_hold_is_an_error_and_not_a_panic() {
        let mut cx = Cx::default();
        let mut levels = LevelGraph::new();
        let mut locals = Locals::new();
        assert_eq!(
            type_of(&mut cx, &mut levels, &mut locals, TermId::new(0)).err(),
            Some(CoreError::BadId)
        );
    }
}
