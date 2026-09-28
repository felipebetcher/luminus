//! Typing of core terms.
//!
//! Every core term has a type that can be found from the term alone, and this
//! is where that is done. It *finds* a type and never compares two: the
//! elaborator already checked what it built and a later checking layer checks
//! it again, so a pass that only has to know the type of a position — the
//! classes of a call, the type of a field, what a branch learns — asks here and
//! nothing more. The one comparison is the hypotheses of a branch: a pass
//! that enters a branch binds them, so it checks that they are the ones the
//! branch owes (`lang.md` 2.6). The class of a binder at the instance where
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

use crate::check::memory::{self, memory_of};
use crate::class::{self, class_of};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, close_body, eval_at, force_at, open_telescope, project_at};
use crate::ids::{Class, CtorId, GlobalId, Ix, JoinId, Lvl, Origin, TelescopeId};
use crate::ids::{TermId, TypeConId};
use crate::index_unify::{Indices, unify_indices_at};
use crate::level::LevelGraph;
use crate::nat;
use crate::quote::{QuoteMode, quote_at};
use crate::term::{
    Binder, BranchData, FixKind, MatchData, PiClass, Role, SortClass, Term, Written,
};
use crate::value::{Args, Env, Head, Lazy, Value};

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
        self.entries.push(Entry {
            ty,
            value: None,
            env_before: self.env.clone(),
        });
        self.env = self.env.push(Value::var(level));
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
        });
        self.env = self.env.push(value);
        level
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
        // The memory terms of `lang.md` 2.10 and `const` are not checked here yet.
        Term::Array(..)
        | Term::Ref(..)
        | Term::Mut(..)
        | Term::Lend(..)
        | Term::Read(_)
        | Term::Write(..)
        | Term::Val(_)
        | Term::List(..)
        | Term::Repeat(..)
        | Term::Const(..) => Err(CoreError::Malformed),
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
        Term::Sort(..) | Term::Pi(_, _, _) | Term::TupleTy(_, _) => {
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
            let value = eval_at(cx, &env, data.value, next)?;
            let here = locals.len();
            locals.push_defined(ty, value);
            let made = type_of_at(cx, levels, locals, data.body, next);
            locals.truncate(here);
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
            // A field of a pointer or of a permission is the field in memory,
            // and it needs a path (`lang.md` 2.10).
            let forced = force_at(cx, base_type.clone(), next)?;
            if let Some(memory) = memory_of(cx, &forced) {
                return memory_field(cx, levels, locals.depth(), &memory, field, next);
            }
            // The type of a field stands on the fields before it, so the base
            // is needed and not only its type.
            let env = locals.env().clone();
            let value = eval_at(cx, &env, base, next)?;
            let (_, ty) = field_type_at(cx, &value, &base_type, field, next)?;
            Ok(ty)
        }
        Term::Join(id) => join_type(cx, levels, locals, id, next),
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
        Term::Str(_) => {
            let id = cx.signature().builtins().str_type.ok_or(CoreError::BadId)?;
            global_type(cx, id, next)
        }
        // A decided hole has the type it says it proves. The goal is closed,
        // so it is read in no environment (`lang.md` 3).
        Term::Decided(id) => {
            let data = cx.store().decided(id).ok_or(CoreError::BadId)?;
            eval_at(cx, &Env::empty(), data.goal, next)
        }
    }
}

/// The type of `base.field` where the type of `base` is `Ptr(T)` or
/// `CellPerm(T, ptr, state, part)` (`lang.md` 2.10).
///
/// The field has to have a path: a field that is erased or whose type has no
/// size occupies no cell, and a field whose type mentions an earlier field
/// cannot be typed from an address alone.
fn memory_field(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    memory: &memory::Memory,
    field: u32,
    rec: u32,
) -> Result<Value, CoreError> {
    let record = match memory {
        memory::Memory::Pointer(record) => record.clone(),
        memory::Memory::Permission(cell) => cell.record.clone(),
    };
    let fields = memory::fields_of(cx, levels, depth, &record, rec)?.ok_or(CoreError::Malformed)?;
    let found = fields
        .get(field as usize)
        .ok_or(CoreError::Malformed)?
        .clone();
    if found.path().is_none() {
        return Err(CoreError::Malformed);
    }
    let (_, ty) = memory::field_at(cx, memory, field, rec)?;
    Ok(ty)
}

/// The type of a permission over a record, from the permissions over its
/// fields (`lang.md` 2.10).
fn join_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &mut Locals,
    id: JoinId,
    rec: u32,
) -> Result<Value, CoreError> {
    let data = cx.store().join_data(id).ok_or(CoreError::BadId)?;
    let terms = cx.store().terms(data.perms).to_vec();
    let numbers = cx.store().numbers(data.cells).to_vec();
    if terms.len() != numbers.len() {
        return Err(CoreError::Malformed);
    }
    let env = locals.env().clone();
    let cell = memory::Opened {
        record: eval_at(cx, &env, data.record, rec)?,
        ptr: eval_at(cx, &env, data.ptr, rec)?,
        state: eval_at(cx, &env, data.state, rec)?,
    };
    let mut perms = Vec::with_capacity(terms.len());
    for (term, number) in terms.into_iter().zip(numbers) {
        perms.push((number, type_of_at(cx, levels, locals, term, rec)?));
    }
    let depth = locals.depth();
    match memory::whole_of(cx, levels, depth, &cell, &perms, rec)? {
        memory::Whole::Type(ty) => Ok(ty),
        // A mixture of states and a record that no longer holds together are
        // ill typed terms, which the elaborator reports before it builds one.
        memory::Whole::Mixed(_) | memory::Whole::DoesNotFit(_) => Err(CoreError::Malformed),
    }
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
        locals.push_bound(ty);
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
    // A record in memory is its fields in memory (`lang.md` 2.10). Whether
    // the field occupies a cell is asked where the term is typed; here the
    // term is read as it stands, so that a pass that wants the class of a
    // path does not walk the size judgment again. The field of an address or
    // of a permission has the class of its own type, and nothing is written
    // on it.
    if let Some(memory) = memory_of(cx, &forced) {
        let (_, ty) = memory::field_at(cx, &memory, field, next)?;
        return Ok((Written::None, ty));
    }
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

/// The class a binder counts at, from what is written on it and the class of
/// its type where it stands (`lang.md` 1.1 and 1.2): `0 T` is `0`, `1 T` is
/// `1`, and otherwise the class of `T`, where a class that is not known
/// counts as `1`. `ty` stands under the binders of `locals`.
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
        Written::None => {}
    }
    let depth = locals.depth();
    let lookup = |level: Lvl| match level.0.checked_sub(depth.0) {
        None => locals.ty(level).cloned(),
        Some(at) => above.get(at as usize).cloned(),
    };
    let top = Lvl(depth.0.saturating_add(count(above.len())));
    let found = class_of(cx, class::Locals::Lookup(top, &lookup), ty)?;
    Ok(found.counts_as())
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
        let level = locals.push_bound(ty);
        entered.fields.push((level, class));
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
        let level = locals.push_bound(ty);
        entered.fields.push((level, class));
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
