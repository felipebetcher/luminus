//! The fuel of a measure the checker found (`lang.md` 2.8 and 2.14).
//!
//! A measure is a `Natural` and its fuel is `Accessible(Natural, NaturalLess, m)`, started at
//! `every_natural_is_accessible(m)`. This file makes the type of the fuel and the first fuel. Only
//! `loops.rs` and the search for a measure call it.
//!
//! The type of the measure, the order it goes down in and the function that
//! gives an `Accessible` of every value are closed terms: they speak of `Natural`, `NaturalLess`
//! and `every_natural_is_accessible` and of nothing the source binds. Only the measure itself
//! mentions the state, so only it is read again at the first values.

use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::term::Term;

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// The fuel a measure asks for: the type the measure lives in, the order it
/// goes down in, the measure itself, the function that gives an `Accessible` of every
/// value, and the type of the fuel binder.
pub struct Built {
    /// The type of the measure: `Natural`.
    pub ty: TermId,
    /// The order the measure goes down in: `NaturalLess`.
    pub less: TermId,
    /// The measure, under the binders it is written with.
    pub value: TermId,
    /// Every value of the type is accessible: `every_natural_is_accessible`.
    pub all: TermId,
    /// The type of the fuel: `Accessible(ty, less, value)`.
    pub fuel: TermId,
}

/// The fuel of one `Natural` measure that is already a term where the caller
/// stands: `Accessible(Natural, NaturalLess, value)` under `every_natural_is_accessible`. It is what a measure the
/// checker is asked for gets, whose value is an unknown until one of the
/// candidates of `lang.md` 2.14 is taken.
pub fn one<'r>(ctx: &mut Ctx<'_, 'r>, value: TermId, loc: Loc, origin: Origin) -> Elab<'r, Built> {
    let nat = nat_type(ctx, loc)?;
    let ty = ctx.add_mention(lus_core::make::Head::Former(nat), origin);
    let less = ctx.add_mention(lus_core::make::Head::Global(lt(ctx, loc)?), origin);
    let all = ctx.add_mention(lus_core::make::Head::Global(wf_nat(ctx, loc)?), origin);
    let fuel = accessible(ctx, ty, less, value, loc, origin)?;
    Ok(Built {
        ty,
        less,
        value,
        all,
        fuel,
    })
}

/// `Natural` of the prelude as a value, the type every measure the checker tries
/// has (`lang.md` 2.14).
pub fn nat_value<'r>(ctx: &Ctx<'_, 'r>, loc: Loc) -> Elab<'r, Value<'r>> {
    Ok(lus_core::make::type_con_value(
        ctx.cx(),
        nat_type(ctx, loc)?,
        ctx.cx().region().run([]),
    ))
}

/// The fuel the recursion starts from, and its type: `every_natural_is_accessible(m)`, with the
/// measure read at the first values.
pub fn first_fuel<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at_firsts: TermId,
    loc: Loc,
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    // The core writes every argument, the implicit ones too (`lang.md` 2.3).
    // The type is read at the instance the mention writes (`lang.md` 1.4).
    let global = wf_nat(ctx, loc)?;
    let args = [at_firsts];
    let (head, declared) = crate::generalize::mention(ctx, global, origin)?;
    let term = applied(ctx, head, &args, origin);
    let ty = result_of(ctx, &declared, &args)?;
    Ok((term, ty))
}

/// The type of a call at its arguments, where the caller stands, from the
/// type of its head.
fn result_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    declared: &Value<'r>,
    args: &[TermId],
) -> Elab<'r, Value<'r>> {
    let Value::Pi(closure, _) = ctx.force(declared)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let mut values = Vec::with_capacity(args.len());
    for arg in args {
        values.push(ctx.eval(*arg)?);
    }
    ctx.close(&closure, &values)
}

/// `Accessible(T, less, x)`: the type of the fuel of a measure (`lang.md` 2.8).
fn accessible<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: TermId,
    less: TermId,
    value: TermId,
    loc: Loc,
    origin: Origin,
) -> Elab<'r, TermId> {
    let acc = acc_type(ctx, loc)?;
    let head = ctx.add_mention(lus_core::make::Head::Former(acc), origin);
    Ok(applied(ctx, head, &[ty, less, value], origin))
}

/// A head applied to its arguments. A call of the core carries every
/// argument, the implicit ones too (`lang.md` 2.3).
fn applied<'r>(ctx: &mut Ctx<'_, 'r>, head: TermId, args: &[TermId], origin: Origin) -> TermId {
    if args.is_empty() {
        return head;
    }
    let range = ctx.cx_mut().store_mut().add_terms(args);
    ctx.add(Term::App(head, range), origin)
}

// ---- the names a fuel needs --------------------------------------------------

/// `Natural` of the prelude, the type of one measure.
fn nat_type<'r>(ctx: &Ctx<'_, 'r>, loc: Loc) -> Elab<'r, TypeConId> {
    ctx.cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeNatural)
        .ok_or_else(|| missing(loc, "Natural"))
}

/// `Accessible` of the prelude, the type of the fuel.
pub fn acc_type<'r>(ctx: &Ctx<'_, 'r>, loc: Loc) -> Elab<'r, TypeConId> {
    ctx.cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeAccessible)
        .ok_or_else(|| missing(loc, "Accessible"))
}

/// The `accessible` constructor, which the body of a loop takes apart to reach
/// `below`.
pub fn acc_ctor<'r>(ctx: &Ctx<'_, 'r>, loc: Loc) -> Elab<'r, CtorId> {
    ctx.cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeAccessibleAccessible)
        .ok_or_else(|| missing(loc, "accessible"))
}

/// `NaturalLess` of the prelude, the order one measure goes down in.
fn lt<'r>(ctx: &Ctx<'_, 'r>, loc: Loc) -> Elab<'r, GlobalId> {
    ctx.cx()
        .signature()
        .builtins()
        .global(Known::PreludeNaturalLess)
        .ok_or_else(|| missing(loc, "NaturalLess"))
}

/// `every_natural_is_accessible` of the prelude: every `Natural` is accessible.
fn wf_nat<'r>(ctx: &Ctx<'_, 'r>, loc: Loc) -> Elab<'r, GlobalId> {
    ctx.cx()
        .signature()
        .builtins()
        .global(Known::PreludeEveryNaturalIsAccessible)
        .ok_or_else(|| missing(loc, "every_natural_is_accessible"))
}

/// LUS1004: a name the fuel of a recursion is made of that the prelude of the
/// run does not define.
fn missing<'r>(loc: Loc, name: &str) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(
            codes::UNKNOWN_NAME,
            loc,
            format!("`{name}` is not a name in scope"),
        )
        .with_data("name", Data::str(name))
        .with_note(
            loc,
            format!("the fuel the checker makes for a recursion needs `{name}` of the prelude"),
        ),
    )
}
