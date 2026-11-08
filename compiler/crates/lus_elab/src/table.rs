//! The instances the checker fills at the numbers of the language
//! (`lang.md` 4.7).
//!
//! A binder whose type is a trait of operations of the prelude, applied to a
//! number of the language, is filled with that number's instance when the
//! call leaves it out, as an operator takes its extern from the type of an
//! operand (`lang.md` 2.12). At `Natural`, `Integer` and `Part` the instance
//! is a constant, `order_of_natural`; at an integer type it is a function of
//! the sign and the width applied to the type's keys,
//! `order_of_fixed_integer(sign, width)`, and at a float type a function
//! of the precision, so the table fills where the keys are open too.

use lus_core::value::{Elim, Head, Value};
use lus_term::ids::{Origin, TermId};
use lus_term::library::Known;
use lus_term::term::Term;

use crate::ctx::{Ctx, Scope};
use crate::error::Elab;
use crate::numbers::Number;

/// The traits the table fills.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Trait {
    Order,
    DecidableOrder,
    DecidableEquality,
    Addition,
    Subtraction,
    Multiplication,
    Division,
    Remainder,
}

/// Each trait of the table with the type of the prelude that declares it.
const TRAITS: [(Known, Trait); 8] = [
    (Known::PreludeOrder, Trait::Order),
    (Known::PreludeDecidableOrder, Trait::DecidableOrder),
    (Known::PreludeDecidableEquality, Trait::DecidableEquality),
    (Known::PreludeAddition, Trait::Addition),
    (Known::PreludeSubtraction, Trait::Subtraction),
    (Known::PreludeMultiplication, Trait::Multiplication),
    (Known::PreludeDivision, Trait::Division),
    (Known::PreludeRemainder, Trait::Remainder),
];

/// A number of the language that the table gives instances at, with what
/// its instances are applied to.
enum Numeric<'r> {
    Natural,
    Integer,
    Part,
    /// An integer type, with its sign and its width, closed or open.
    Machine(Value<'r>, Value<'r>),
    /// A float type, with its precision, closed or open.
    Float(Value<'r>),
}

/// What the table gives for the type of a binder.
pub(crate) enum Fill {
    /// The instance, a term in the scope of the call.
    Instance(TermId),
    /// The type is a trait of the table whose argument is still an unknown:
    /// the binder waits for it until the end of the definition.
    Waits,
    /// The type is no trait of the table, or the trait has no instance at
    /// its argument.
    Nothing,
}

/// A binder of a trait of the table whose argument was an unknown at its
/// call: it is filled at the end of the definition, once the rest of the
/// definition fixed the argument (`lang.md` 4.7).
#[derive(Clone)]
pub struct DeferredInstance<'r> {
    /// The scope the call stands in.
    pub scope: Scope<'r>,
    /// The type of the binder at the call.
    pub ty: Value<'r>,
    /// The metavariable of the binder.
    pub meta: Value<'r>,
    /// Where the call is written.
    pub origin: Origin,
}

/// The instance the table fills for a binder of type `ty`, when `ty` is a
/// trait of the table applied to a number that has one; `None` where the
/// table fills none, a number that is still an unknown among them.
///
/// # Cost
///
/// That of [`fill`].
///
/// # Called by
///
/// `crate::numbers`, which tells whether a binder a call wrote holds the
/// table's own instance.
pub(crate) fn instance<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<TermId>> {
    Ok(match fill(ctx, ty)? {
        Fill::Instance(term) => Some(term),
        Fill::Waits | Fill::Nothing => None,
    })
}

/// What the table gives for a binder of type `ty`: the instance where `ty`
/// is a trait of the table applied to a number that has one, and whether
/// the binder waits where the number is still an unknown.
///
/// # Cost
///
/// A force of the type and of its argument, a read of the keys of an integer
/// type or the precision of a float type, and at most three terms added.
///
/// # Called by
///
/// [`instance`], [`settle`], `crate::call`, where a call leaves a binder out.
pub(crate) fn fill<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Fill> {
    let Some((wanted, arg)) = trait_of(ctx, ty)? else {
        return Ok(Fill::Nothing);
    };
    let arg = ctx.force(&arg)?;
    if matches!(arg, Value::Flex(..)) {
        return Ok(Fill::Waits);
    }
    let Some(number) = numeric(ctx, &arg)? else {
        return Ok(Fill::Nothing);
    };
    let Some(known) = known_of(&number, wanted) else {
        return Ok(Fill::Nothing);
    };
    let builtins = *ctx.cx().signature().builtins();
    let Some(global) = builtins.global(known) else {
        return Ok(Fill::Nothing);
    };
    let head = ctx.add_mention(lus_core::make::Head::Global(global), Origin::CHECKER);
    let keys = match number {
        Numeric::Natural | Numeric::Integer | Numeric::Part => return Ok(Fill::Instance(head)),
        Numeric::Machine(sign, width) => vec![ctx.quote(&sign)?, ctx.quote(&width)?],
        Numeric::Float(precision) => vec![ctx.quote(&precision)?],
    };
    let keys = ctx.cx_mut().store_mut().add_terms(&keys);
    Ok(Fill::Instance(
        ctx.add(Term::App(head, keys), Origin::CHECKER),
    ))
}

/// Whether a type is a trait of the table, whatever it is applied to.
///
/// # Cost
///
/// A force of the type and a scan of the eight traits.
///
/// # Called by
///
/// `crate::numbers::spelled_instance`, which tells a binder the table fills.
pub(crate) fn is_trait<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    Ok(trait_of(ctx, ty)?.is_some())
}

/// The binders that waited for the number of their trait, each filled with
/// the instance at the number the rest of the definition fixed. One whose
/// number is still open, or no number of the table, stays open, and is
/// reported with the other unknowns of the definition (`lang.md` 4.7).
///
/// # Cost
///
/// One [`fill`] and one unification for each binder that waited.
///
/// # Called by
///
/// `Ctx::end_of_definition`, after the literals are decided.
pub(crate) fn settle<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    for waiting in ctx.take_deferred_instances() {
        if !matches!(ctx.force(&waiting.meta)?, Value::Flex(..)) {
            continue;
        }
        let was = ctx.enter_scope(waiting.scope.clone());
        let made = fill(ctx, &waiting.ty).and_then(|fill| match fill {
            Fill::Instance(term) => {
                let value = ctx.eval(term)?;
                ctx.unify(waiting.origin, &value, &waiting.meta)
            }
            Fill::Waits | Fill::Nothing => Ok(()),
        });
        ctx.enter_scope(was);
        made?;
    }
    Ok(())
}

/// The trait of the table a type is, with the argument it is applied to.
fn trait_of<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<(Trait, Value<'r>)>> {
    let builtins = *ctx.cx().signature().builtins();
    let Value::TypeCon(id, args, ..) = ctx.force(ty)? else {
        return Ok(None);
    };
    let Some(wanted) = TRAITS
        .iter()
        .find(|(known, _)| builtins.type_con(*known) == Some(id))
        .map(|(_, wanted)| *wanted)
    else {
        return Ok(None);
    };
    Ok(args.first().copied().map(|arg| (wanted, arg)))
}

/// The number of the language a forced type is, with its keys.
fn numeric<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Numeric<'r>>> {
    match crate::numbers::number_of(ctx, ty)? {
        Some(Number::Nat) => return Ok(Some(Numeric::Natural)),
        Some(Number::Int) => return Ok(Some(Numeric::Integer)),
        None => {}
    }
    if crate::numbers::is_part(ctx, ty) {
        return Ok(Some(Numeric::Part));
    }
    if let Some((sign, width)) = lus_core::integer::keys_at(ctx.cx(), ty, 0)? {
        return Ok(Some(Numeric::Machine(sign, width)));
    }
    let float = ctx.cx().signature().builtins().global(Known::FloatsFloat);
    if let Value::Rigid(Head::Global(id, ..), spine) = ty
        && Some(*id) == float
        && let [Elim::App(keys)] = &spine[..]
        && let [precision] = &keys[..]
    {
        return Ok(Some(Numeric::Float(*precision)));
    }
    Ok(None)
}

/// The instance of a trait at a number, where the number has one: an order
/// and the five operations of arithmetic at `Natural` and `Integer`, an
/// order, addition and multiplication at `Part`, every trait at an integer
/// type, and the four operations of a float at a float type (`lang.md` 4.7).
fn known_of(number: &Numeric<'_>, wanted: Trait) -> Option<Known> {
    Some(match (number, wanted) {
        (Numeric::Natural, Trait::Order) => Known::PreludeOrderOfNatural,
        (Numeric::Natural, Trait::Addition) => Known::PreludeAdditionOfNatural,
        (Numeric::Natural, Trait::Subtraction) => Known::PreludeSubtractionOfNatural,
        (Numeric::Natural, Trait::Multiplication) => Known::PreludeMultiplicationOfNatural,
        (Numeric::Natural, Trait::Division) => Known::PreludeDivisionOfNatural,
        (Numeric::Natural, Trait::Remainder) => Known::PreludeRemainderOfNatural,
        (Numeric::Integer, Trait::Order) => Known::PreludeOrderOfInteger,
        (Numeric::Integer, Trait::Addition) => Known::PreludeAdditionOfInteger,
        (Numeric::Integer, Trait::Subtraction) => Known::PreludeSubtractionOfInteger,
        (Numeric::Integer, Trait::Multiplication) => Known::PreludeMultiplicationOfInteger,
        (Numeric::Integer, Trait::Division) => Known::PreludeDivisionOfInteger,
        (Numeric::Integer, Trait::Remainder) => Known::PreludeRemainderOfInteger,
        (Numeric::Part, Trait::Order) => Known::MemoryOrderOfPart,
        (Numeric::Part, Trait::Addition) => Known::MemoryAdditionOfPart,
        (Numeric::Part, Trait::Multiplication) => Known::MemoryMultiplicationOfPart,
        (Numeric::Machine(..), Trait::Order) => Known::FixedIntegersOrderOfFixedInteger,
        (Numeric::Machine(..), Trait::DecidableOrder) => {
            Known::FixedIntegersDecidableOrderOfFixedInteger
        }
        (Numeric::Machine(..), Trait::DecidableEquality) => {
            Known::FixedIntegersDecidableEqualityOfFixedInteger
        }
        (Numeric::Machine(..), Trait::Addition) => Known::FixedIntegersAdditionOfFixedInteger,
        (Numeric::Machine(..), Trait::Subtraction) => Known::FixedIntegersSubtractionOfFixedInteger,
        (Numeric::Machine(..), Trait::Multiplication) => {
            Known::FixedIntegersMultiplicationOfFixedInteger
        }
        (Numeric::Machine(..), Trait::Division) => Known::FixedIntegersDivisionOfFixedInteger,
        (Numeric::Machine(..), Trait::Remainder) => Known::FixedIntegersRemainderOfFixedInteger,
        (Numeric::Float(_), Trait::Addition) => Known::FloatsAdditionOfFloat,
        (Numeric::Float(_), Trait::Subtraction) => Known::FloatsSubtractionOfFloat,
        (Numeric::Float(_), Trait::Multiplication) => Known::FloatsMultiplicationOfFloat,
        (Numeric::Float(_), Trait::Division) => Known::FloatsDivisionOfFloat,
        _ => return None,
    })
}
