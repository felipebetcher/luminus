//! Roles: how a call gives the argument of each binder (`lang.md` 2.3).
//!
//! The role is decided once, where a telescope is written. A binder is
//! implicit when its declaration writes a default, `= e`, or `= _`, which the
//! checker finds at each call; every other binder is written. The class of
//! the callee's type, read at the declaration, says how a written binder is
//! written: by name at a counted callee, by position at an erased one. A
//! `= _` binder of class `tracked` is found among the tokens in scope.

use lus_core::class::{Class4, Locals, class_held_tracked, class_of};
use lus_core::nat::BigUint;
use lus_core::value::{Env, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_term::children::children;
use lus_term::ids::{Class, Ix, TelescopeId, TermId, TypeConId};
use lus_term::term::{Binder, PiClass, Role, Term, Written};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// How deep the walks over terms go. The parser stops at a nesting of 256.
const MAX_WALK: u32 = 512;

/// Whether what a list of entries is applied to is counted (`lang.md` 2.3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Callee {
    /// A counted callee: a function that runs or is tracked, a constructor
    /// or a tuple of a type that is not of class `ghost`, a `loop`. Its binders
    /// declared `linear` or `free` are named, and its tokens found.
    Runtime,
    /// A callee of class `ghost`: its binders are positional.
    Erased,
}

impl Callee {
    /// The callee a type of this class makes. A class that is not known
    /// counts as `linear`, which runs, and a type of tokens is not of class `ghost`.
    pub fn of_class(class: Class4) -> Callee {
        match class {
            Class4::Zero => Callee::Erased,
            Class4::One | Class4::Many | Class4::Unknown | Class4::Tracked => Callee::Runtime,
        }
    }

    /// The callee a function of this type is: a tracked function is a
    /// counted callee though its type is of class `ghost`, and any other is what
    /// the class of its type says (`lang.md` 2.3 and 2.5).
    pub fn of_function<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Callee> {
        if let Value::Pi(_, PiClass::Tracked) = ty {
            return Ok(Callee::Runtime);
        }
        Ok(Callee::of_class(class_here(ctx, ty)?))
    }
}

/// What a telescope's roles are read from, one entry for each binder.
pub struct Entry<'r> {
    /// The class of the binder's type, with a written `ghost` as `ghost`.
    pub class: Class4,
    /// Where its default is written, when it has one.
    pub default_at: Option<Loc>,
    /// Its type, for the message of a default that runs.
    pub ty: Value<'r>,
}

/// The class of a type that stands in the scope of the context.
pub fn class_here<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Class4> {
    let types = ctx.types_in_scope();
    Ok(class_of(ctx.cx(), Locals::Types(&types), ty)?)
}

/// Whether a type that stands in the scope of the context is known to be
/// used once: its class is `linear` or `tracked` whatever its type variables
/// stand for, or a field of it is of such a type (rule 2 of `lang.md` 1.3).
pub fn known_once<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let types = ctx.types_in_scope();
    let known = lus_core::class::known_class_of(ctx.cx(), Locals::Types(&types), ty)?;
    Ok(known.used_once())
}

/// Whether a type of class `ghost` holds something used once when a binder
/// holds it `tracked`: a `ghost type` whose fields may be used once
/// (`lang.md` 1.2 and 2.4).
pub fn held_once<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let types = ctx.types_in_scope();
    let held = class_held_tracked(ctx.cx(), Locals::Types(&types), ty)?;
    Ok(matches!(
        held,
        Class4::One | Class4::Tracked | Class4::Unknown
    ))
}

/// The class a binder is declared of: a written `ghost` is `ghost`, a written `linear`
/// is `linear`, a written `tracked` is `tracked`, and otherwise the class of its
/// type (`lang.md` 1.2).
pub fn effective(written: Written, class: Class4) -> Class4 {
    match written {
        Written::Ghost => Class4::Zero,
        Written::Once => Class4::One,
        Written::None => class,
        Written::Tracked => Class4::Tracked,
    }
}

/// Gives the binders of a declared function or a type former their roles,
/// read off the declaration alone (`lang.md` 2.3). A binder with a default is
/// implicit: `= e` puts `e` in, and `= _` has the checker find it at each
/// call, a token by the search for tokens. Every other binder is written: by
/// name at a counted callee, whatever its class, and by position at an
/// erased one. A default on a binder that runs is LUS2022, and so is `= e` on
/// a token, which the search finds or the call names.
///
/// # Cost
///
/// One look at each binder and its entry.
///
/// # Called by
///
/// `crate::function`, `crate::inductive`, `crate::tuple`, `crate::some` and
/// the readings of a function type and a constructor in this module.
pub fn assign<'r>(
    ctx: &mut Ctx<'_, 'r>,
    callee: Callee,
    binders: &mut [Binder],
    entries: &[Entry<'r>],
) -> Elab<'r, ()> {
    assign_or_wait(ctx, callee, binders, entries, false)
}

/// The roles as [`assign`] gives them, for a type whose class is not known
/// yet: a default on a binder that runs is left for the reading that knows
/// the class, and the binder is implicit until then.
///
/// # Cost
///
/// One look at each binder and its entry.
///
/// # Called by
///
/// `crate::function`.
pub fn assign_waiting<'r>(
    ctx: &mut Ctx<'_, 'r>,
    callee: Callee,
    binders: &mut [Binder],
    entries: &[Entry<'r>],
) -> Elab<'r, ()> {
    assign_or_wait(ctx, callee, binders, entries, true)
}

/// [`assign`], and [`assign_waiting`] where `waiting` is set.
fn assign_or_wait<'r>(
    ctx: &mut Ctx<'_, 'r>,
    callee: Callee,
    binders: &mut [Binder],
    entries: &[Entry<'r>],
    waiting: bool,
) -> Elab<'r, ()> {
    for (at, binder) in binders.iter_mut().enumerate() {
        let Some(entry) = entries.get(at) else {
            continue;
        };
        let role = match callee {
            Callee::Runtime => {
                let token = !binder.key && entry.class == Class4::Tracked;
                let runs = !binder.key && !token && entry.class != Class4::Zero;
                match entry.default_at {
                    Some(_) if runs && waiting => Role::Implicit,
                    Some(loc) if runs || (token && binder.default.given().is_some()) => {
                        return Err(default_that_runs(ctx, loc, binder, &entry.ty, token));
                    }
                    Some(_) if token => Role::Found,
                    Some(_) if binder.default.given().is_some() => Role::Defaulted,
                    Some(_) => Role::Implicit,
                    None if runs => Role::Named,
                    None => Role::Written { token },
                }
            }
            Callee::Erased if entry.default_at.is_some() => Role::Implicit,
            Callee::Erased => Role::Positional,
        };
        binder.role = role;
    }
    Ok(())
}

/// The binders of a function type as a runtime callee has them: a runtime
/// binder named, an erased one found (`lang.md` 2.3). A definition that may
/// not end runs whatever its result (`lang.md` 2.2), so its call reads its
/// binders so.
pub fn runtime_roles<'r>(
    ctx: &mut Ctx<'_, 'r>,
    env: &Env<'r>,
    telescope: lus_term::ids::TelescopeId,
) -> Elab<'r, lus_term::ids::TelescopeId> {
    let mut binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .ok_or(lus_term::error::CoreError::BadId)?
        .to_vec();
    let mut env = *env;
    let mut entries = Vec::with_capacity(binders.len());
    let depth = ctx.depth().0;
    for (at, binder) in binders.iter().enumerate() {
        let ty = ctx.eval_in(&env, binder.ty)?;
        let class = class_here(ctx, &ty)?;
        let class = effective(binder.written, class);
        // A binder that runs is named, whatever default its erased reading
        // gave it; any other keeps what its declaration leaves out. A
        // default `_` has no term: the binder's type says where it is.
        let runs = !binder.key && !matches!(class, Class4::Zero | Class4::Tracked);
        let default_at = binder
            .default
            .given()
            .or(binder.default.is_found().then_some(binder.ty))
            .filter(|_| !runs)
            .map(|default| {
                let origin = ctx.cx().store().origin(default).unwrap_or_default();
                ctx.loc(origin)
            });
        entries.push(Entry {
            class,
            default_at,
            ty,
        });
        env = env.push(
            ctx.cx().region(),
            Value::var(lus_term::ids::Lvl(depth.saturating_add(to_u32(at)))),
        );
    }
    assign(ctx, Callee::Runtime, &mut binders, &entries)?;
    Ok(ctx.cx_mut().store_mut().add_telescope(&binders))
}

/// LUS2022: a default on a binder the call cannot leave out (`lang.md` 2.3).
fn default_that_runs<'r>(
    ctx: &mut Ctx<'_, 'r>,
    loc: Loc,
    binder: &Binder,
    ty: &Value<'r>,
    token: bool,
) -> ElabError<'r> {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    let name = ctx.text_of(binder.name);
    let message = match token {
        true => {
            format!("`{text}` is a token; a token is found where the call stands, or written there")
        }
        false => format!("`{text}` runs; a value that runs is written at the call"),
    };
    let mut diagnostic = Diagnostic::new(codes::DEFAULT_THE_CALL_CANNOT_LEAVE_OUT, loc, message)
        .with_data("binder", Data::str(name))
        .with_data("type", Data::str(text));
    // The one spelling of a value that runs is the value at each call: the
    // fix takes the default off.
    if let Some(edit) = crate::edits::declared(ctx, binder).and_then(|declared| {
        declared.without_default().filter(|_| {
            declared
                .default
                .map(|default| Loc::new(declared.file, default))
                == Some(loc)
        })
    }) {
        diagnostic.edits.push(edit);
    }
    ElabError::of(diagnostic)
}

/// LUS2053 for each binder declared `= _` that nothing finds (`lang.md`
/// 2.3): no later binder and no result fixes it where unification inverts,
/// and it is no proof, token or key that the checker decides or searches.
/// Every call would have to write it, so it is written, and the fix takes
/// the `= _` off. The declaration is checked as it is written.
///
/// `results` stand under every binder: the result type of the function.
/// It is asked of functions whose result is no type alone: a constructor, a
/// type former, a function whose result is a type and a tuple type are
/// applied in the types the checker unifies, and their application gives
/// every binder back.
///
/// # Cost
///
/// For each binder declared `= _`, a walk of the types of the binders after
/// it and of the results, and a look at its own type.
///
/// # Called by
///
/// `crate::function` and [`function_type_again`].
pub fn check_found<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &[Binder],
    entries: &[Entry<'r>],
    results: &[TermId],
) -> Elab<'r, ()> {
    // A function whose result is a type is a former: its calls are compared
    // in the types the checker unifies, which gives each binder back.
    if results.iter().any(|result| ends_in_sort(ctx, *result)) {
        return Ok(());
    }
    for (at, binder) in binders.iter().enumerate() {
        if !binder.default.is_found() || binder.role != Role::Implicit {
            continue;
        }
        let Some(entry) = entries.get(at) else {
            continue;
        };
        if finds(ctx, binders, results, at, entry)? {
            continue;
        }
        let Some(loc) = entry.default_at else {
            continue;
        };
        let name = ctx.text_of(binder.name);
        let mut diagnostic = Diagnostic::new(
            codes::FOUND_DEFAULT_THAT_NOTHING_FINDS,
            loc,
            format!(
                "nothing finds `{name}`: no binder after it and no result fixes it, and it is no proof, token or key the checker finds; take `= _` off, and every call writes it"
            ),
        )
        .with_data("binder", Data::str(name));
        if let Some(edit) =
            crate::edits::declared(ctx, binder).and_then(|declared| declared.without_default())
        {
            diagnostic.edits.push(edit);
        }
        ctx.spell(diagnostic);
    }
    Ok(())
}

/// Whether something finds the binder at `at` at a call that leaves it out:
/// a later binder or a result fixes it where unification inverts, or it is
/// a token the search finds, a key the table gives, a fact or a goal that
/// the checker decides or answers from a hypothesis, or a `Unit`.
fn finds<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &[Binder],
    results: &[TermId],
    at: usize,
    entry: &Entry<'r>,
) -> Elab<'r, bool> {
    let later = binders.iter().enumerate().skip(at.saturating_add(1));
    for (other, binder) in later {
        let target = to_u32(other.saturating_sub(at).saturating_sub(1));
        if mentions(ctx, binder.ty, target, 0, false) {
            return Ok(true);
        }
    }
    let target = to_u32(binders.len().saturating_sub(at).saturating_sub(1));
    if results
        .iter()
        .any(|result| mentions(ctx, *result, target, 0, false))
    {
        return Ok(true);
    }
    let Some(binder) = binders.get(at) else {
        return Ok(true);
    };
    let ty = &entry.ty;
    if !binder.key && entry.class == Class4::Tracked {
        return Ok(true);
    }
    if binder.key {
        return crate::table::is_trait(ctx, ty);
    }
    if entry.class != Class4::Zero {
        return Ok(true);
    }
    let unit = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(lus_term::library::Known::PreludeUnit);
    if let Value::TypeCon(found, ..) = ctx.force(ty)?
        && Some(found) == unit
    {
        return Ok(true);
    }
    Ok(!is_data(ctx, ty)?)
}

/// Whether a type is data, which no proof stands for and the checker never
/// searches: a sort, or a former applied that takes no value, as `Natural`,
/// `List(T)` and `MemoryOrder` (`lang.md` 2.3). Any other type of class
/// `ghost` may be a proposition at a call, a variable or a field of a
/// trait applied included, and the checker decides it, answers it from a
/// hypothesis or builds it there.
fn is_data<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    if crate::holes::decides_a_hole(ctx.cx(), ty, 0).is_some() || ctx.reads_fact(ty)? {
        return Ok(false);
    }
    Ok(match ctx.force(ty)? {
        Value::Sort(..) => true,
        Value::TypeCon(..) => !states_a_fact(ctx, ty, 0)?,
        Value::Rigid(lus_core::value::Head::Global(id, ..), _) => {
            is_former(ctx, id, 0) && !states_a_fact(ctx, ty, 0)?
        }
        _ => false,
    })
}

/// Whether the signature mentions a binder beside its own declaration: its
/// variable occurs in the type or the default of a later binder, or in the
/// result type, which stands under every binder. A binder that nothing
/// mentions gives the call the same type whatever its value is
/// (`lang.md` 2.3).
pub fn mentioned<'r>(ctx: &Ctx<'_, 'r>, binders: &[Binder], results: &[TermId], at: usize) -> bool {
    let later = binders.iter().enumerate().skip(at.saturating_add(1));
    for (other, binder) in later {
        // The type of binder `other` stands under the binders before it.
        let target = to_u32(other.saturating_sub(at).saturating_sub(1));
        if mentions(ctx, binder.ty, target, 0, true)
            || binder
                .default
                .given()
                .is_some_and(|default| mentions(ctx, default, target, 0, true))
        {
            return true;
        }
    }
    let target = to_u32(binders.len().saturating_sub(at).saturating_sub(1));
    results
        .iter()
        .any(|result| mentions(ctx, *result, target, 0, true))
}

/// Whether the result of a telescope of `count` binders mentions the binder
/// at `at`: its variable occurs in one of `results`, which stand under every
/// binder.
pub fn result_mentions<'r>(ctx: &Ctx<'_, 'r>, count: usize, results: &[TermId], at: usize) -> bool {
    let target = to_u32(count.saturating_sub(at).saturating_sub(1));
    results
        .iter()
        .any(|result| mentions(ctx, *result, target, 0, false))
}

/// Whether a type is stated of values: a `type` or a declared former that
/// takes a value, applied; a `type` with no constructor; or a function type
/// to one of these (`lang.md` 2.3). A type that takes no value, `Natural` or
/// `List(T)`, is data, and so is a type that does not compute to a former.
pub fn states_a_fact<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>, rec: u32) -> Elab<'r, bool> {
    if rec >= MAX_WALK {
        return Ok(false);
    }
    let takes_a_value = |telescope: TelescopeId| {
        ctx.cx()
            .store()
            .telescope(telescope)
            .is_some_and(|binders| binders.iter().any(|binder| !ends_in_sort(ctx, binder.ty)))
    };
    // A call that does not reduce, of a function declared `-> proposition
    // Type` that takes a value, is stated of values as its result would be.
    // A goal form of section 3 is decided there, before any hypothesis is
    // asked (`lang.md` 2.3), so it is no proposition of a call by this rule.
    if crate::holes::decides_a_hole(ctx.cx(), ty, 0).is_none()
        && let Some(id) = lus_core::class::stuck_proposition_call(ctx.cx(), ty)?
    {
        let declared = ctx.cx().signature().global(id).map(|decl| decl.ty);
        return Ok(declared.is_some_and(|declared| {
            matches!(
                ctx.cx().store().term(declared),
                Some(Term::Pi(telescope, _, _)) if takes_a_value(telescope)
            )
        }));
    }
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, ..) => ctx.cx().signature().type_con(id).is_some_and(|decl| {
            decl.ctors.is_empty()
                || takes_a_value(decl.own_params)
                || takes_a_value(decl.own_indices)
        }),
        Value::Rigid(lus_core::value::Head::Global(id, ..), _) => {
            let Some(decl) = ctx.cx().signature().global(id) else {
                return Ok(false);
            };
            decl.lacks_body()
                && ends_in_sort(ctx, decl.ty)
                && matches!(
                    ctx.cx().store().term(decl.ty),
                    Some(Term::Pi(telescope, _, _)) if takes_a_value(telescope)
                )
        }
        Value::Pi(closure, _) => {
            // The binders stand for nothing here: only the former of the
            // result is read.
            let count = ctx.cx().store().telescope_len(closure.telescope);
            let base = ctx.cx().past_defs().0.max(ctx.depth().0);
            let fresh: Vec<Value> = (0..count)
                .map(|at| Value::var(lus_term::ids::Lvl(base.saturating_add(at))))
                .collect();
            let result = ctx.close(&closure, &fresh)?;
            states_a_fact(ctx, &result, rec.saturating_add(1))?
        }
        _ => false,
    })
}

/// Whether the variable of index `target`, counted outside `depth` binders
/// the walk opened, occurs in a term. `unsure` is what a term the walk does
/// not read through gives: one past its depth or that the store lacks, and,
/// where it is true, a `match`, a binding, a loop, a decided hole and a form,
/// which then count as a mention unopened. An unknown the elaborator put in
/// is never looked into, as where a binder is read as implicit.
///
/// With `unsure` false it says where unification can solve the variable
/// from the other side: anywhere. An application of a defined function
/// counts, which the step of unification on stuck calls takes apart; so
/// does a `match`, which the arguments of a call may make reduce, and a
/// projection, whose record unification finds from a record of the same
/// field (`lang.md` 2.3).
fn mentions<'r>(ctx: &Ctx<'_, 'r>, term: TermId, target: u32, depth: u32, unsure: bool) -> bool {
    if depth >= MAX_WALK {
        return unsure;
    }
    let store = ctx.cx().store();
    let Some(found) = store.term(term) else {
        return unsure;
    };
    match found {
        Term::Var(Ix(index)) => index == target.saturating_add(depth),
        Term::Meta(_) => false,
        Term::Let(_) | Term::Match(_) | Term::Fix(_) | Term::Decided(_) | Term::Form(_)
            if unsure =>
        {
            true
        }
        _ => match children(store, ctx.cx().signature(), found) {
            Ok(parts) => parts.iter().any(|child| {
                mentions(
                    ctx,
                    child.term,
                    target,
                    depth.saturating_add(child.binders),
                    unsure,
                )
            }),
            Err(_) => unsure,
        },
    }
}

/// Whether a global is a type former unification sees through: a
/// declaration with no body whose type ends in a sort, or a definition whose
/// body is a `type` (`lang.md` 2.3). A declared function that gives a value,
/// `natural(k)`, is no former, whether its body is to come or never comes.
pub(crate) fn is_former<'r>(ctx: &Ctx<'_, 'r>, global: lus_term::ids::GlobalId, rec: u32) -> bool {
    if rec >= MAX_WALK {
        return false;
    }
    let signature = ctx.cx().signature();
    let Some(decl) = signature.global(global) else {
        return false;
    };
    let store = ctx.cx().store();
    let Some(mut body) = decl.body() else {
        return ends_in_sort(ctx, decl.ty);
    };
    if let Some(Term::Lam(_, inner)) = store.term(body) {
        body = inner;
    }
    match store.term(body) {
        Some(Term::TypeCon(..)) => true,
        Some(Term::App(head, _)) => matches!(store.term(head), Some(Term::TypeCon(..))),
        Some(Term::Global(other, ..)) => is_former(ctx, other, rec.saturating_add(1)),
        _ => false,
    }
}

/// Whether a type, read through the results of its function types, ends in
/// a sort: the type of a type or of a type former.
pub(crate) fn ends_in_sort<'r>(ctx: &Ctx<'_, 'r>, ty: TermId) -> bool {
    let store = ctx.cx().store();
    let mut at = ty;
    for _ in 0..MAX_WALK {
        match store.term(at) {
            Some(Term::Sort(..)) => return true,
            Some(Term::Pi(_, result, _)) => at = result,
            _ => return false,
        }
    }
    false
}

/// The class of a type former at its own parameters: its declared class, or
/// the structural one with each parameter standing for itself, so a
/// parameter of `Type` is not known and counts as `linear` (`lang.md` 2.4).
pub fn former_class<'r>(ctx: &Ctx<'_, 'r>, type_con: TypeConId) -> Elab<'r, Class4> {
    let Some(decl) = ctx.cx().signature().type_con(type_con) else {
        return Err(ElabError::Core(lus_term::error::CoreError::BadId));
    };
    if let Some(class) = decl.class {
        return Ok(class.into());
    }
    structural_class(ctx, type_con)
}

/// The structural class of a type former at its own parameters, whatever
/// class it declares.
pub fn structural_class<'r>(ctx: &Ctx<'_, 'r>, type_con: TypeConId) -> Elab<'r, Class4> {
    let Some(decl) = ctx.cx().signature().type_con(type_con) else {
        return Err(ElabError::Core(lus_term::error::CoreError::BadId));
    };
    let params = decl.own_params;
    let formula = lus_core::class::structural(ctx.cx(), type_con)?;
    let (_, types) = open(ctx, &Env::empty(), params, &[])?;
    let args: Vec<Value> = (0..types.len())
        .map(|level| Value::var(lus_term::ids::Lvl(to_u32(level))))
        .collect();
    formula_at(ctx, &formula, &args, &types, 0)
}

/// A class formula at the given arguments, which stand under `types`.
fn formula_at<'r>(
    ctx: &Ctx<'_, 'r>,
    formula: &lus_term::signature::ClassFormula,
    args: &[Value<'r>],
    types: &[Value<'r>],
    rec: u32,
) -> Elab<'r, Class4> {
    use lus_term::signature::ClassFormula;
    if rec >= MAX_WALK {
        return Ok(Class4::Unknown);
    }
    let next = rec.saturating_add(1);
    Ok(match formula {
        ClassFormula::Constant(class) => (*class).into(),
        ClassFormula::Param(at) => match args.get(*at as usize) {
            Some(arg) => class_of(ctx.cx(), Locals::Types(types), arg)?,
            None => Class4::One,
        },
        ClassFormula::Max(parts) => {
            let mut found = Class4::Zero;
            for part in parts {
                found = found.join(formula_at(ctx, part, args, types, next)?);
            }
            found
        }
        ClassFormula::Runs(inner) => match formula_at(ctx, inner, args, types, next)? {
            Class4::Zero => Class4::Zero,
            _ => Class4::Many,
        },
        // A tag adds to a token only, and no binder is a token here.
        ClassFormula::Tag(inner) => formula_at(ctx, inner, args, types, next)?,
        ClassFormula::Takes(_) => Class4::Zero,
        // An array holds nothing at length `0`, and a length that is one of
        // the parameters is not known here (`lang.md` 2.10).
        ClassFormula::NonEmpty(at, inner) => {
            let empty = match args.get(*at as usize) {
                Some(length) => {
                    matches!(ctx.force(length)?, Value::Nat(zero) if *zero == BigUint::from(0u32))
                }
                None => false,
            };
            if empty {
                Class4::Many
            } else {
                formula_at(ctx, inner, args, types, next)?
            }
        }
        // A field whose type waits on a parameter is read at the arguments.
        ClassFormula::Field { ctor, place } => {
            lus_core::class::field_class(ctx.cx(), Locals::Types(types), *ctor, *place, args)?
        }
    })
}

/// Opens a telescope under `env`, each binder a fresh variable after the
/// ones `types` holds, and gives the environment and the types by level.
pub fn open<'r>(
    ctx: &Ctx<'_, 'r>,
    env: &Env<'r>,
    telescope: TelescopeId,
    types: &[Value<'r>],
) -> Elab<'r, (Env<'r>, Vec<Value<'r>>)> {
    let binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .ok_or(lus_term::error::CoreError::BadId)?
        .to_vec();
    let mut env = *env;
    let mut types = types.to_vec();
    for binder in &binders {
        let ty = ctx.eval_in(&env, binder.ty)?;
        env = env.push(
            ctx.cx().region(),
            Value::var(lus_term::ids::Lvl(to_u32(types.len()))),
        );
        types.push(ty);
    }
    Ok((env, types))
}

/// The roles of the fields of every constructor of a type former, by the
/// class of the type at its own parameters. The former and its constructors
/// are closed, so each field is read over fresh variables.
///
/// `defaults` gives, for each constructor in order, where each field's
/// default is written, so that a default on a field a constructor has to be
/// given is reported there.
pub fn constructor_roles<'r>(
    ctx: &mut Ctx<'_, 'r>,
    type_con: TypeConId,
    defaults: &[Vec<Option<Loc>>],
) -> Elab<'r, ()> {
    let callee = Callee::of_class(former_class(ctx, type_con)?);
    let Some(decl) = ctx.cx().signature().type_con(type_con) else {
        return Err(ElabError::Core(lus_term::error::CoreError::BadId));
    };
    let params = decl.own_params;
    let ctors = decl.ctors.clone();
    let (env, types) = open(ctx, &Env::empty(), params, &[])?;
    for (number, ctor) in ctors.into_iter().enumerate() {
        let written = defaults.get(number);
        let Some(ctor_decl) = ctx.cx().signature().ctor(ctor).copied() else {
            continue;
        };
        let mut fields = ctx
            .cx()
            .store()
            .telescope(ctor_decl.own_fields)
            .ok_or(lus_term::error::CoreError::BadId)?
            .to_vec();
        let mut entries = Vec::with_capacity(fields.len());
        let mut here_env = env;
        let mut here_types = types.clone();
        for (at, field) in fields.iter_mut().enumerate() {
            // A function type in a field was read while its `Self` had no
            // class yet: it is read again now that the type has one.
            field.ty = function_type_again(ctx, field.ty, &here_env, &here_types, 0)?;
            let ty = ctx.eval_in(&here_env, field.ty)?;
            let class = class_of(ctx.cx(), Locals::Types(&here_types), &ty)?;
            entries.push(Entry {
                class: effective(field.written, class),
                default_at: written.and_then(|list| list.get(at).copied().flatten()),
                ty,
            });
            here_env = here_env.push(
                ctx.cx().region(),
                Value::var(lus_term::ids::Lvl(to_u32(here_types.len()))),
            );
            here_types.push(ty);
        }
        assign(ctx, callee, &mut fields, &entries)?;
        let telescope = ctx.cx_mut().store_mut().add_telescope(&fields);
        ctx.cx_mut().signature_mut().set_ctor_telescopes(
            ctor,
            telescope,
            ctor_decl.own_result_indices,
        )?;
    }
    Ok(())
}

/// A function type written in a field, with the roles of its binders given
/// again by the classes the type being declared has now. While the fields
/// were read, the type's own former had no body, so a result `Self(..)` was
/// stuck and counted as `linear`; here the former has its declared class, or its
/// structural one with each recursive occurrence starting at `ghost`
/// (`lang.md` 2.3 and 2.4). Any other type is given back as it is.
fn function_type_again<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    env: &Env<'r>,
    types: &[Value<'r>],
    rec: u32,
) -> Elab<'r, TermId> {
    if rec >= MAX_WALK {
        return Ok(term);
    }
    let Some(Term::Pi(telescope, result, class)) = ctx.cx().store().term(term) else {
        return Ok(term);
    };
    let mut binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .ok_or(lus_term::error::CoreError::BadId)?
        .to_vec();
    let whole = ctx.eval_in(env, term)?;
    let around = types;
    let mut env = *env;
    let mut types = types.to_vec();
    let mut entries = Vec::with_capacity(binders.len());
    for binder in &mut binders {
        binder.ty = function_type_again(ctx, binder.ty, &env, &types, rec.saturating_add(1))?;
        let ty = ctx.eval_in(&env, binder.ty)?;
        let of_binder = class_of(ctx.cx(), Locals::Types(&types), &ty)?;
        // A default `_` has no term: the binder's type says where it is.
        let default_at = binder
            .default
            .given()
            .or(binder.default.is_found().then_some(binder.ty))
            .map(|default| {
                let origin = ctx.cx().store().origin(default).unwrap_or_default();
                ctx.loc(origin)
            });
        entries.push(Entry {
            class: effective(binder.written, of_binder),
            default_at,
            ty,
        });
        env = env.push(
            ctx.cx().region(),
            Value::var(lus_term::ids::Lvl(to_u32(types.len()))),
        );
        types.push(ty);
    }
    let callee = match class {
        PiClass::Zero => Callee::Erased,
        PiClass::Tracked => Callee::Runtime,
        PiClass::Computed => {
            let result_ty = ctx.eval_in(&env, result)?;
            match class_of(ctx.cx(), Locals::Types(&types), &result_ty)? {
                // A binder declared used once makes it run all the same,
                // which the class of the whole type says (`lang.md` 1.2).
                Class4::Zero => {
                    Callee::of_class(class_of(ctx.cx(), Locals::Types(around), &whole)?)
                }
                other => Callee::of_class(other),
            }
        }
    };
    assign(ctx, callee, &mut binders, &entries)?;
    check_found(ctx, &binders, &entries, &[result])?;
    let origin = ctx.cx().store().origin(term).unwrap_or_default();
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    Ok(ctx.add(Term::Pi(telescope, result, class), origin))
}

/// A class as a message writes it.
pub fn class_text(class: Class4) -> &'static str {
    match class {
        Class4::Zero => Class::Zero.as_str(),
        Class4::One => Class::One.as_str(),
        Class4::Many => Class::Many.as_str(),
        Class4::Tracked => Class::Tracked.as_str(),
        Class4::Unknown => "not known",
    }
}

fn to_u32(value: usize) -> u32 {
    u32::try_from(value).unwrap_or(u32::MAX)
}

/// The roles of every telescope a module declares, one line each: the type
/// of each definition that is a function type, and the fields of each
/// constructor, as `name(binder role, ...)`. It shows what a call of each
/// callee writes.
pub fn print_roles<'r>(
    run: &crate::top::Elaboration<'_, 'r>,
    module: crate::session::ModuleId,
) -> String {
    let ctx = run.ctx();
    let mut out = String::new();
    for defined in run.definitions().iter().filter(|one| one.module == module) {
        let Some(decl) = ctx.cx().signature().global(defined.global) else {
            continue;
        };
        out.push_str(&type_roles(ctx, &ctx.text_of(defined.name), decl.ty));
    }
    out.push_str(&ctor_roles(run, module));
    out
}

/// The roles of the binders of a type, as one line of [`print_roles`], when
/// the type is a function type; nothing otherwise.
pub fn type_roles<'r>(ctx: &Ctx<'_, 'r>, name: &str, ty: TermId) -> String {
    let mut out = String::new();
    if let Some(Term::Pi(telescope, _, _)) = ctx.cx().store().term(ty) {
        line(ctx, &mut out, name, telescope);
    }
    out
}

/// The roles of the fields of every constructor a module declares, one line
/// each, as `Type.Ctor(field role, ...)`.
pub fn ctor_roles<'r>(
    run: &crate::top::Elaboration<'_, 'r>,
    module: crate::session::ModuleId,
) -> String {
    let ctx = run.ctx();
    let mut out = String::new();
    for declared in run.declared().iter().filter(|one| one.module == module) {
        for index in declared.type_cons.0..declared.type_cons.1 {
            let Some(decl) = ctx.cx().signature().type_con(TypeConId::new(index)) else {
                continue;
            };
            let owner = ctx.text_of(decl.name);
            for ctor in &decl.ctors {
                let Some(ctor_decl) = ctx.cx().signature().ctor(*ctor) else {
                    continue;
                };
                let name = format!("{owner}.{}", ctx.text_of(ctor_decl.name));
                line(ctx, &mut out, &name, ctor_decl.own_fields);
            }
        }
    }
    out
}

/// One line of [`print_roles`].
fn line<'r>(ctx: &Ctx<'_, 'r>, out: &mut String, name: &str, telescope: TelescopeId) {
    let Some(binders) = ctx.cx().store().telescope(telescope) else {
        return;
    };
    let entries: Vec<String> = binders
        .iter()
        .map(|binder| {
            let role = match binder.role {
                Role::Named => "named",
                Role::Written { .. } => "written",
                Role::Implicit => "implicit",
                Role::Found => "found",
                Role::Positional => "positional",
                Role::Defaulted => "defaulted",
            };
            format!("{} {role}", ctx.text_of(binder.name))
        })
        .collect();
    out.push_str(name);
    out.push('(');
    out.push_str(&entries.join(", "));
    out.push_str(")\n");
}
