//! Roles: how a call gives the argument of each binder (`lang.md` 2.3).
//!
//! The role is decided once, where a telescope is written, from the class of
//! the callee's type read at the declaration. A runtime callee names its
//! binders of class `linear` or `free` and leaves out its binders of class `ghost`, its
//! ghosts and its keys; a binder declared `tracked` is found among the
//! tokens in scope, or written by name. An erased callee takes its binders by position,
//! except the ones that occur findably in a later binder's type or in the
//! result, which it leaves out. A binder with a default is left out or
//! written by name.

use lus_core::children::children;
use lus_core::class::{Class4, Locals, class_held_tracked, class_of};
use lus_core::ids::{Class, Ix, TelescopeId, TermId, TypeConId};
use lus_core::nat::BigUint;
use lus_core::signature::GlobalDecl;
use lus_core::term::{Binder, PiClass, Role, Term, Written};
use lus_core::value::{Env, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;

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

/// Gives every binder its role and its implicit flag, by the class of the
/// callee. A default on a binder that a call has to write is LUS2022.
pub fn assign<'r>(
    ctx: &mut Ctx<'_, 'r>,
    callee: Callee,
    binders: &mut [Binder],
    entries: &[Entry<'r>],
    findable: &[bool],
) -> Elab<'r, ()> {
    for (at, binder) in binders.iter_mut().enumerate() {
        let Some(entry) = entries.get(at) else {
            continue;
        };
        // A binder of a trait of operations is filled by the table where its
        // type is a number of the language, so a call leaves it out as it
        // leaves out what unification finds (`lang.md` 4.7).
        let table = crate::table::is_trait(ctx, &entry.ty)?;
        let found = findable.get(at).copied().unwrap_or(false) || table;
        let left_out = match callee {
            Callee::Runtime => binder.key || entry.class == Class4::Zero || table,
            Callee::Erased => found,
        };
        // A token of a counted callee is found by the search, and nothing
        // else answers it (`lang.md` 2.3).
        let token = callee == Callee::Runtime && !binder.key && entry.class == Class4::Tracked;
        let role = match (callee, entry.default_at) {
            (Callee::Runtime, Some(loc)) if !left_out => {
                return Err(default_that_runs(ctx, loc, binder, &entry.ty, token));
            }
            // A binder of an erased callee that unification can find is
            // implicit, with a default or without: the default is for what
            // nothing fixes (`lang.md` 2.3).
            (Callee::Erased, Some(_)) if found => Role::Implicit,
            (_, Some(_)) => Role::Defaulted,
            (_, None) if token => Role::Found,
            (_, None) if left_out => Role::Implicit,
            (Callee::Runtime, None) => Role::Named,
            (Callee::Erased, None) => Role::Positional,
        };
        binder.role = role;
        binder.implicit = role == Role::Implicit;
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
    telescope: lus_core::ids::TelescopeId,
) -> Elab<'r, lus_core::ids::TelescopeId> {
    let mut binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .ok_or(lus_core::error::CoreError::BadId)?
        .to_vec();
    let mut env = *env;
    let mut entries = Vec::with_capacity(binders.len());
    let depth = ctx.depth().0;
    for (at, binder) in binders.iter().enumerate() {
        let ty = ctx.eval_in(&env, binder.ty)?;
        let class = class_here(ctx, &ty)?;
        entries.push(Entry {
            class: effective(binder.written, class),
            default_at: None,
            ty,
        });
        env = env.push(
            ctx.cx().region(),
            Value::var(lus_core::ids::Lvl(depth.saturating_add(to_u32(at)))),
        );
    }
    let found = vec![true; binders.len()];
    assign(ctx, Callee::Runtime, &mut binders, &entries, &found)?;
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
    ElabError::of(
        Diagnostic::new(codes::DEFAULT_THE_CALL_CANNOT_LEAVE_OUT, loc, message)
            .with_data("binder", Data::str(name))
            .with_data("type", Data::str(text)),
    )
}

/// For each binder of a telescope, whether its variable occurs findably in
/// the type of a later binder or in one of the results, which stand under
/// every binder (`lang.md` 2.3). The walk reads the terms as they were
/// written: an unknown the elaborator put in is never looked into.
pub fn findable<'r>(ctx: &Ctx<'_, 'r>, binders: &[Binder], results: &[TermId]) -> Vec<bool> {
    let count = binders.len();
    let mut found = vec![false; count];
    for (at, flag) in found.iter_mut().enumerate() {
        let later = binders.iter().enumerate().skip(at.saturating_add(1));
        let in_binder = later.into_iter().any(|(other, binder)| {
            // The type of binder `other` stands under the binders before it.
            let target = other.saturating_sub(at).saturating_sub(1);
            occurs(ctx, binder.ty, to_u32(target), 0)
        });
        let target = count.saturating_sub(at).saturating_sub(1);
        *flag = in_binder
            || results
                .iter()
                .any(|result| occurs(ctx, *result, to_u32(target), 0));
    }
    found
}

/// Whether the variable of index `target`, counted outside `depth` binders
/// the walk opened, occurs where unification can find it: bare, or as an
/// argument of a constructor, a `type` or a declared former, or inside a
/// function type, a tuple type or an array, through any depth of those.
fn occurs<'r>(ctx: &Ctx<'_, 'r>, term: TermId, target: u32, depth: u32) -> bool {
    if depth >= MAX_WALK {
        return false;
    }
    let store = ctx.cx().store();
    let Some(found) = store.term(term) else {
        return false;
    };
    match found {
        Term::Var(Ix(index)) => index == target.saturating_add(depth),
        Term::App(head, args) => {
            let findable_head = match store.term(head) {
                Some(Term::TypeCon(_) | Term::Ctor(_)) => true,
                Some(Term::Global(global)) => is_former(ctx, global, 0),
                _ => false,
            };
            findable_head
                && store
                    .terms(args)
                    .iter()
                    .any(|arg| occurs(ctx, *arg, target, depth))
        }
        Term::Pi(telescope, result, _) => {
            telescope_occurs(ctx, telescope, target, depth)
                || occurs(
                    ctx,
                    result,
                    target,
                    depth.saturating_add(store.telescope_len(telescope)),
                )
        }
        Term::TupleTy(telescope, _) => telescope_occurs(ctx, telescope, target, depth),
        // An array is a type unification takes apart: `Array(T, n)` at
        // `Array(U, m)` gives `T` and `n` (`lang.md` 2.10).
        Term::Array(elem, len) => {
            occurs(ctx, elem, target, depth) || occurs(ctx, len, target, depth)
        }
        _ => false,
    }
}

/// The same walk over the binder types of a telescope, each under the ones
/// before it.
fn telescope_occurs<'r>(
    ctx: &Ctx<'_, 'r>,
    telescope: TelescopeId,
    target: u32,
    depth: u32,
) -> bool {
    let Some(binders) = ctx.cx().store().telescope(telescope) else {
        return false;
    };
    binders
        .iter()
        .enumerate()
        .any(|(at, binder)| occurs(ctx, binder.ty, target, depth.saturating_add(to_u32(at))))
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
        if mentions(ctx, binder.ty, target, 0)
            || binder
                .default
                .is_some_and(|default| mentions(ctx, default, target, 0))
        {
            return true;
        }
    }
    let target = to_u32(binders.len().saturating_sub(at).saturating_sub(1));
    results
        .iter()
        .any(|result| mentions(ctx, *result, target, 0))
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
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, _) => ctx.cx().signature().type_con(id).is_some_and(|decl| {
            decl.ctors.is_empty() || takes_a_value(decl.params) || takes_a_value(decl.indices)
        }),
        Value::Rigid(lus_core::value::Head::Global(id), _) => {
            let Some(decl) = ctx.cx().signature().global(id) else {
                return Ok(false);
            };
            decl.body.is_none()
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
                .map(|at| Value::var(lus_core::ids::Lvl(base.saturating_add(at))))
                .collect();
            let result = ctx.close(&closure, &fresh)?;
            states_a_fact(ctx, &result, rec.saturating_add(1))?
        }
        _ => false,
    })
}

/// Whether the variable of index `target`, counted outside `depth` binders
/// the walk opened, occurs anywhere in a term. A form the walk does not
/// open, a `match`, a binding or a loop, counts as a mention.
fn mentions<'r>(ctx: &Ctx<'_, 'r>, term: TermId, target: u32, depth: u32) -> bool {
    if depth >= MAX_WALK {
        return true;
    }
    let store = ctx.cx().store();
    let Some(found) = store.term(term) else {
        return true;
    };
    match found {
        Term::Var(Ix(index)) => index == target.saturating_add(depth),
        // An unknown the elaborator put in is never looked into, as where
        // a binder is read as implicit.
        Term::Meta(_) => false,
        Term::Let(_) | Term::Match(_) | Term::Fix(_) | Term::Decided(_) | Term::Form(_) => true,
        _ => match children(store, ctx.cx().signature(), found) {
            Ok(parts) => parts.iter().any(|child| {
                mentions(ctx, child.term, target, depth.saturating_add(child.binders))
            }),
            Err(_) => true,
        },
    }
}

/// Whether a global is a type former unification sees through: a
/// declaration with no body whose type ends in a sort, or a definition whose
/// body is a `type` (`lang.md` 2.3). A declared function that gives a value,
/// `natural(k)`, is no former, whether its body is to come or never comes.
pub(crate) fn is_former<'r>(ctx: &Ctx<'_, 'r>, global: lus_core::ids::GlobalId, rec: u32) -> bool {
    if rec >= MAX_WALK {
        return false;
    }
    let signature = ctx.cx().signature();
    let Some(GlobalDecl { body, ty, .. }) = signature.global(global) else {
        return false;
    };
    let store = ctx.cx().store();
    let Some(mut body) = *body else {
        return ends_in_sort(ctx, *ty);
    };
    if let Some(Term::Lam(_, inner)) = store.term(body) {
        body = inner;
    }
    match store.term(body) {
        Some(Term::TypeCon(_)) => true,
        Some(Term::App(head, _)) => matches!(store.term(head), Some(Term::TypeCon(_))),
        Some(Term::Global(other)) => is_former(ctx, other, rec.saturating_add(1)),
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
        return Err(ElabError::Core(lus_core::error::CoreError::BadId));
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
        return Err(ElabError::Core(lus_core::error::CoreError::BadId));
    };
    let params = decl.params;
    let formula = lus_core::class::structural(ctx.cx(), type_con)?;
    let (_, types) = open(ctx, &Env::empty(), params, &[])?;
    let args: Vec<Value> = (0..types.len())
        .map(|level| Value::var(lus_core::ids::Lvl(to_u32(level))))
        .collect();
    formula_at(ctx, &formula, &args, &types, 0)
}

/// A class formula at the given arguments, which stand under `types`.
fn formula_at<'r>(
    ctx: &Ctx<'_, 'r>,
    formula: &lus_core::class::ClassFormula,
    args: &[Value<'r>],
    types: &[Value<'r>],
    rec: u32,
) -> Elab<'r, Class4> {
    use lus_core::class::ClassFormula;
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
        .ok_or(lus_core::error::CoreError::BadId)?
        .to_vec();
    let mut env = *env;
    let mut types = types.to_vec();
    for binder in &binders {
        let ty = ctx.eval_in(&env, binder.ty)?;
        env = env.push(
            ctx.cx().region(),
            Value::var(lus_core::ids::Lvl(to_u32(types.len()))),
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
        return Err(ElabError::Core(lus_core::error::CoreError::BadId));
    };
    let params = decl.params;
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
            .telescope(ctor_decl.fields)
            .ok_or(lus_core::error::CoreError::BadId)?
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
                Value::var(lus_core::ids::Lvl(to_u32(here_types.len()))),
            );
            here_types.push(ty);
        }
        let results = ctx.cx().store().terms(ctor_decl.result_indices).to_vec();
        let found = findable(ctx, &fields, &results);
        assign(ctx, callee, &mut fields, &entries, &found)?;
        let telescope = ctx.cx_mut().store_mut().add_telescope(&fields);
        ctx.cx_mut().signature_mut().set_ctor_telescopes(
            ctor,
            telescope,
            ctor_decl.result_indices,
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
        .ok_or(lus_core::error::CoreError::BadId)?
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
        let default_at = binder.default.map(|default| {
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
            Value::var(lus_core::ids::Lvl(to_u32(types.len()))),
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
    let found = findable(ctx, &binders, &[result]);
    assign(ctx, callee, &mut binders, &entries, &found)?;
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
                line(ctx, &mut out, &name, ctor_decl.fields);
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
