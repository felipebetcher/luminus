//! The fuel of a measure the checker found (`lang.md` 2.8 and 2.14).
//!
//! A measure is a `Natural` and its fuel is `Accessible(Natural, NaturalLess, m)`, started at
//! `every_natural_is_accessible(m)`. An order of `k` measures, the first counting most, is
//! one measure over nested pairs, `(first = m1, second = (first = m2, second = m3))`,
//! under `Lexicographic`, and its first fuel is `lexicographic_accessible` of the
//! first fuel of the first and of the order of the rest. This file makes the type of the
//! fuel and the first fuel. Only `loops.rs` and the search for a measure call it.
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
use crate::expr::global_type;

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
    /// The type and the order of the last `i + 1` measures, at each `i`,
    /// closed: one entry, `Natural` and `NaturalLess`, for one measure.
    pub suffixes: Vec<(TermId, TermId)>,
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
        suffixes: vec![(ty, less)],
    })
}

/// The type and the order of an order of measures, and the measure over
/// them, nested to the right: `(first = m1, second = (first = m2, second = m3))`
/// under `Lexicographic`, so a measure that stays is a `Natural` (`lang.md` 2.14).
/// The values stand where the caller stands. The types and orders are
/// closed, one for the last `i + 1` measures at each `i`, so the last is the
/// whole.
///
/// # Cost
///
/// One instance of the type of `lexicographic_accessible` for each measure
/// before the last, and a quote of its type and its order.
///
/// # Called by
///
/// `crate::measure_search::begin`.
pub fn ordered<'r>(
    ctx: &mut Ctx<'_, 'r>,
    measures: &[Value<'r>],
    loc: Loc,
    origin: Origin,
) -> Elab<'r, (Vec<(TermId, TermId)>, Value<'r>)> {
    let Some((last, before)) = measures.split_last() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let nat = nat_type(ctx, loc)?;
    let ty_term = ctx.add_mention(lus_core::make::Head::Former(nat), origin);
    let less_term = ctx.add_mention(lus_core::make::Head::Global(lt(ctx, loc)?), origin);
    let nat_ty = ctx.eval(ty_term)?;
    let nat_less = ctx.eval(less_term)?;
    let lex = lex_accessible(ctx, loc)?;
    let declared = global_type(ctx, lex)?;
    let mut suffixes = vec![(ty_term, less_term)];
    let (mut ty, mut less, mut value) = (nat_ty.clone(), nat_less.clone(), last.clone());
    for next in before.iter().rev() {
        let Value::Pi(closure, _) = ctx.force(&declared)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        // The type, the order and the pair of the result read only the two
        // types, the two orders and the two measures: the fuels, the facts
        // `Objective` and `all_b` stand for nothing here (`lang.md` 2.8).
        let unread = nat_ty.clone();
        let args = [
            nat_ty.clone(),
            ty.clone(),
            nat_less.clone(),
            less.clone(),
            unread.clone(),
            next.clone(),
            unread.clone(),
            value.clone(),
            unread.clone(),
            unread.clone(),
            unread,
        ];
        if ctx.cx().store().telescope_len(closure.telescope) as usize != args.len() {
            return Err(ElabError::Core(CoreError::Malformed));
        }
        let result = ctx.close(&closure, &args)?;
        let Value::TypeCon(_, parts, ..) = ctx.force(&result)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let [pair_ty, pair_less, pair] = &parts[..] else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        (ty, less, value) = (pair_ty.clone(), pair_less.clone(), pair.clone());
        suffixes.push((ctx.quote(&ty)?, ctx.quote(&less)?));
    }
    Ok((suffixes, value))
}

/// The fuel of an order of measures whose types and orders are `suffixes`,
/// as [`ordered`] makes them, and the measure: `Accessible(ty, less, value)`.
pub fn of_order<'r>(
    ctx: &mut Ctx<'_, 'r>,
    suffixes: Vec<(TermId, TermId)>,
    value: TermId,
    loc: Loc,
    origin: Origin,
) -> Elab<'r, Built> {
    let Some(&(ty, less)) = suffixes.last() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let all = ctx.add_mention(lus_core::make::Head::Global(wf_nat(ctx, loc)?), origin);
    let fuel = accessible(ctx, ty, less, value, loc, origin)?;
    Ok(Built {
        ty,
        less,
        value,
        all,
        fuel,
        suffixes,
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
/// measure read at the first values. For an order of measures it is
/// `lexicographic_accessible` of the first fuel of the first measure and of
/// the order of the rest, whose two facts `Objective` are holes (`lang.md` 2.8).
///
/// # Cost
///
/// One call and one instance of a type for each measure, and three holes for
/// each before the last.
pub fn first_fuel<'r>(
    ctx: &mut Ctx<'_, 'r>,
    built: &Built,
    at_firsts: TermId,
    loc: Loc,
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    if built.suffixes.len() <= 1 {
        return natural_fuel(ctx, at_firsts, loc, origin);
    }
    let value = ctx.eval(at_firsts)?;
    fuel_of_order(ctx, &built.suffixes, &value, loc, origin)
}

/// `every_natural_is_accessible(m)`, the first fuel of one measure, and its type.
fn natural_fuel<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at_firsts: TermId,
    loc: Loc,
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    // The core writes every argument, the implicit ones too (`lang.md` 2.3).
    let global = wf_nat(ctx, loc)?;
    let args = [at_firsts];
    let head = ctx.add_mention(lus_core::make::Head::Global(global), origin);
    let term = applied(ctx, head, &args, origin);
    let ty = result_of(ctx, global, &args)?;
    Ok((term, ty))
}

/// The first fuel of the order whose types and orders are `suffixes`, at
/// `value`, a measure of the whole of it: the first measure and the order of
/// the rest, made accessible together.
fn fuel_of_order<'r>(
    ctx: &mut Ctx<'_, 'r>,
    suffixes: &[(TermId, TermId)],
    value: &Value<'r>,
    loc: Loc,
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let Some((_, rest)) = suffixes.split_last() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let (Some(&(ty_b, less_b)), Some(&(ty_a, less_a))) = (rest.last(), suffixes.first()) else {
        let at = ctx.quote(value)?;
        return natural_fuel(ctx, at, loc, origin);
    };
    let Value::Tuple(_, items) = ctx.force(value)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let [first, second] = &items[..] else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let (first, second) = (first.clone(), second.clone());
    let a = ctx.quote(&first)?;
    let (fuel_a, _) = natural_fuel(ctx, a, loc, origin)?;
    let (fuel_b, _) = fuel_of_order(ctx, rest, &second, loc, origin)?;
    let b = ctx.quote(&second)?;
    let all_b = all_of(ctx, rest, loc, origin)?;
    let objective_a = objective(ctx, ty_a, loc, origin)?;
    let objective_b = objective(ctx, ty_b, loc, origin)?;
    let args = [
        ty_a,
        ty_b,
        less_a,
        less_b,
        all_b,
        a,
        fuel_a,
        b,
        fuel_b,
        objective_a,
        objective_b,
    ];
    let global = lex_accessible(ctx, loc)?;
    let head = ctx.add_mention(lus_core::make::Head::Global(global), origin);
    let term = applied(ctx, head, &args, origin);
    let ty = result_of(ctx, global, &args)?;
    Ok((term, ty))
}

/// The function that makes every measure of the order `suffixes` accessible:
/// `every_natural_is_accessible` for one measure, and
/// `natural_first_pairs_are_accessible` over the function of the rest for more.
fn all_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    suffixes: &[(TermId, TermId)],
    loc: Loc,
    origin: Origin,
) -> Elab<'r, TermId> {
    let Some((_, rest)) = suffixes.split_last() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some(&(ty_b, less_b)) = rest.last() else {
        return Ok(ctx.add_mention(lus_core::make::Head::Global(wf_nat(ctx, loc)?), origin));
    };
    let all_b = all_of(ctx, rest, loc, origin)?;
    let objective_b = objective(ctx, ty_b, loc, origin)?;
    let global = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeNaturalFirstPairsAreAccessible)
        .ok_or_else(|| missing(loc, "natural_first_pairs_are_accessible"))?;
    let head = ctx.add_mention(lus_core::make::Head::Global(global), origin);
    Ok(applied(
        ctx,
        head,
        &[ty_b, less_b, all_b, objective_b],
        origin,
    ))
}

/// A hole of `Objective(ty)`, which `lexicographic_accessible` takes of each
/// measure and a hole decides at `Natural` and at pairs of them (`lang.md` 2.8).
fn objective<'r>(ctx: &mut Ctx<'_, 'r>, ty: TermId, loc: Loc, origin: Origin) -> Elab<'r, TermId> {
    let global = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeObjective)
        .ok_or_else(|| missing(loc, "Objective"))?;
    let head = ctx.add_mention(lus_core::make::Head::Global(global), origin);
    let goal = applied(ctx, head, &[ty], origin);
    let goal = ctx.eval(goal)?;
    let (term, _) = ctx.hole(&goal, origin)?;
    Ok(term)
}

/// The type of a call of a global at its arguments, where the caller stands.
fn result_of<'r>(ctx: &mut Ctx<'_, 'r>, global: GlobalId, args: &[TermId]) -> Elab<'r, Value<'r>> {
    let declared = global_type(ctx, global)?;
    let Value::Pi(closure, _) = ctx.force(&declared)? else {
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

/// `lexicographic_accessible` of the prelude: pairs are accessible when both parts
/// are, the first fuel of an order of measures.
fn lex_accessible<'r>(ctx: &Ctx<'_, 'r>, loc: Loc) -> Elab<'r, GlobalId> {
    ctx.cx()
        .signature()
        .builtins()
        .global(Known::PreludeLexicographicAccessible)
        .ok_or_else(|| missing(loc, "lexicographic_accessible"))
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
