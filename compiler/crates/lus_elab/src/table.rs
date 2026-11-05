//! The instances the checker fills at the numbers of the language
//! (`lang.md` 4.7).
//!
//! A binder whose type is a trait of operations of the prelude, applied to a
//! number of the language, is filled with that number's instance when the
//! call leaves it out, as an operator takes its extern from the type of an
//! operand (`lang.md` 2.12). The instance of a trait `Trait` at a number `n`
//! is `trait_of_n` of the number's module: `order_of_natural` of the prelude,
//! `decidable_order_of_u64` of `machine.lus`.

use lus_core::float::{Float, Precision};
use lus_core::ids::{Origin, TermId};
use lus_core::integer::{Sign, Width};
use lus_core::library::Known;
use lus_core::term::Term;
use lus_core::value::Value;

use crate::ctx::Ctx;
use crate::error::Elab;
use crate::numbers::Number;

/// The traits the table fills, with the stem of their instances' names.
const TRAITS: [(Known, &str); 8] = [
    (Known::PreludeOrder, "order"),
    (Known::PreludeDecidableOrder, "decidable_order"),
    (Known::PreludeDecidableEquality, "decidable_equality"),
    (Known::PreludeAddition, "addition"),
    (Known::PreludeSubtraction, "subtraction"),
    (Known::PreludeMultiplication, "multiplication"),
    (Known::PreludeDivision, "division"),
    (Known::PreludeRemainder, "remainder"),
];

/// The instance the table gives for a binder of type `ty`, when `ty` is a
/// trait of the table applied to a number whose keys are known.
///
/// # Cost
///
/// A force of the type and of its argument, a read of the sign and the
/// width or of the precision, and one lookup in the name table.
///
/// # Called by
///
/// `crate::call`, where a call leaves a binder out.
pub(crate) fn instance<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<TermId>> {
    let builtins = *ctx.cx().signature().builtins();
    let Value::TypeCon(id, args) = ctx.force(ty)? else {
        return Ok(None);
    };
    let Some(stem) = TRAITS
        .iter()
        .find(|(known, _)| builtins.type_con(*known) == Some(id))
        .map(|(_, stem)| *stem)
    else {
        return Ok(None);
    };
    let Some(arg) = args.first().copied() else {
        return Ok(None);
    };
    let Some((module, number)) = number_name(ctx, &arg)? else {
        return Ok(None);
    };
    let Some(known) = Known::of(module, &format!("{stem}_of_{number}")) else {
        return Ok(None);
    };
    let Some(global) = builtins.global(known) else {
        return Ok(None);
    };
    Ok(Some(ctx.add(Term::Global(global), Origin::CHECKER)))
}

/// Whether a type is a trait of the table, whatever it is applied to.
///
/// # Cost
///
/// A force of the type and a scan of the eight traits.
///
/// # Called by
///
/// `crate::roles::assign`, which leaves such a binder out of a call.
pub(crate) fn is_trait<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let builtins = *ctx.cx().signature().builtins();
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, _) => TRAITS
            .iter()
            .any(|(known, _)| builtins.type_con(*known) == Some(id)),
        _ => false,
    })
}

/// The module and the name of a number of the language, when `ty` is one with
/// its keys known.
fn number_name<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
) -> Elab<'r, Option<(&'static str, &'static str)>> {
    let ty = ctx.force(ty)?;
    if let Some(number) = crate::numbers::number_of(ctx, &ty)? {
        return Ok(Some((
            "prelude",
            match number {
                Number::Nat => "natural",
                Number::Int => "integer",
            },
        )));
    }
    if crate::numbers::is_part(ctx, &ty) {
        return Ok(Some(("memory", "part")));
    }
    if let Some((sign, width)) = lus_core::integer::keys_at(ctx.cx(), &ty, 0)? {
        let sign = lus_core::integer::sign_at(ctx.cx(), &sign, 0)?;
        let width = lus_core::integer::width_at(ctx.cx(), &width, 0)?;
        let name = match (sign, width) {
            (Some(Sign::Unsigned), Some(Width::W8)) => "u8",
            (Some(Sign::Unsigned), Some(Width::W16)) => "u16",
            (Some(Sign::Unsigned), Some(Width::W32)) => "u32",
            (Some(Sign::Unsigned), Some(Width::W64)) => "u64",
            (Some(Sign::Signed), Some(Width::W8)) => "i8",
            (Some(Sign::Signed), Some(Width::W16)) => "i16",
            (Some(Sign::Signed), Some(Width::W32)) => "i32",
            (Some(Sign::Signed), Some(Width::W64)) => "i64",
            _ => return Ok(None),
        };
        return Ok(Some(("machine", name)));
    }
    Ok(match lus_core::float::float_at(ctx.cx(), &ty, 0)? {
        Float::Closed(Precision::Single) => Some(("floats", "f32")),
        Float::Closed(Precision::Double) => Some(("floats", "f64")),
        Float::Open | Float::Other => None,
    })
}
