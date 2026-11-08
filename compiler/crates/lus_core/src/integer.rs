//! The integer types read from values (`lang.md` 2.11). A type is read here
//! from its forced value: `FixedInteger(sign, width)` whose two arguments are
//! constructors of `Sign` and of `Width`. Their names are
//! `lus_term::integer`.

use crate::eval::{Cx, apply_at, force_at};
use crate::value::{Elim, Head, Value};
use lus_term::error::CoreError;
use lus_term::ids::CtorId;
use lus_term::integer::{IntegerType, Sign, Width};
use lus_term::library::Known;
use lus_term::signature::Builtins;

/// The type of a literal of an integer type, as a value: `FixedInteger(sign,
/// width)` at the constructors of its keys. A library that declares no
/// `FixedInteger` has no such type, which is `BadId`.
///
/// # Cost
///
/// Copies the whole [`lus_term::signature::Builtins`] table, scans the four
/// widths, and makes one [`apply_at`] of `FixedInteger` to the two keys.
///
/// # Called by
///
/// `crate::check::typing::Locals::type_of_at`.
pub fn integer_type_value<'r>(
    cx: &Cx<'r>,
    ty: IntegerType,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    let builtins = *cx.signature().builtins();
    let former = builtins
        .global(Known::FixedIntegersFixedInteger)
        .ok_or(CoreError::BadId)?;
    let sign = match ty.sign {
        Sign::Unsigned => builtins.ctor(Known::FixedIntegersSignUnsigned),
        Sign::Signed => builtins.ctor(Known::FixedIntegersSignSigned),
    }
    .ok_or(CoreError::BadId)?;
    let width = Width::ALL
        .into_iter()
        .zip(builtins.ctors(Known::WIDTHS))
        .find(|(width, _)| *width == ty.width)
        .and_then(|(_, ctor)| ctor)
        .ok_or(CoreError::BadId)?;
    let keys = vec![
        crate::make::ctor_value(cx, sign, cx.region().run(Vec::new())),
        crate::make::ctor_value(cx, width, cx.region().run(Vec::new())),
    ];
    apply_at(
        cx,
        crate::make::global_value(cx, former)?,
        cx.region().run(keys),
        rec,
    )
}

/// What a type is to the integer types.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Integer {
    /// `FixedInteger(sign, width)` with both keys closed.
    Closed(IntegerType),
    /// `FixedInteger(sign, width)` where a key is not a constructor: a variable,
    /// an unknown, a stuck call.
    Open,
    /// Any other type.
    Other,
}

/// Reads a type as an integer type. The type is forced, and so is each key.
///
/// # Cost
///
/// Copies the whole [`lus_term::signature::Builtins`] table, then one [`force_at`]
/// of the type and one of each key: three forced values.
///
/// # Called by
///
/// `crate::layout::Walk::lay`, `crate::valid::Walk::layout`,
/// `crate::filled::Types::holds`.
pub fn integer_at<'r>(cx: &Cx<'r>, ty: &Value<'r>, rec: u32) -> Result<Integer, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::Rigid(Head::Global(id, ..), spine) = force_at(cx, *ty, rec)? else {
        return Ok(Integer::Other);
    };
    if builtins.global(Known::FixedIntegersFixedInteger) != Some(id) {
        return Ok(Integer::Other);
    }
    let [Elim::App(keys)] = &spine[..] else {
        return Ok(Integer::Other);
    };
    let [sign, width] = &keys[..] else {
        return Ok(Integer::Other);
    };
    let sign = sign_of(&builtins, &force_at(cx, *sign, rec)?);
    let width = width_of(&builtins, &force_at(cx, *width, rec)?);
    Ok(match (sign, width) {
        (Some(sign), Some(width)) => Integer::Closed(IntegerType { sign, width }),
        _ => Integer::Open,
    })
}

/// The two keys of `FixedInteger(sign, width)`, closed or not: what an operation
/// on a value of the type takes as its sign and its width (`lang.md` 2.12).
/// `None` for any other type.
///
/// # Cost
///
/// Copies the whole [`lus_term::signature::Builtins`] table and makes one
/// [`force_at`] of the type. The keys are not forced.
pub fn keys_at<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<Option<(Value<'r>, Value<'r>)>, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::Rigid(Head::Global(id, ..), spine) = force_at(cx, *ty, rec)? else {
        return Ok(None);
    };
    if builtins.global(Known::FixedIntegersFixedInteger) != Some(id) {
        return Ok(None);
    }
    let [Elim::App(keys)] = &spine[..] else {
        return Ok(None);
    };
    let [sign, width] = &keys[..] else {
        return Ok(None);
    };
    Ok(Some((*sign, *width)))
}

/// A literal of an integer type as its type and its bits, when a forced
/// value is one.
///
/// # Cost
///
/// Constant time.
///
/// # Mirrors
///
/// `lus_kernel::integers::literal` checks this again: an integer literal read
/// as its type and its bits (`lang.md` 2.11).
///
/// # Called by
///
/// `crate::eval::two_literals`, `crate::eval::named_literals`,
/// `crate::eval::converted`, `crate::eval::conversion_call`.
pub fn literal_of<'r>(value: &Value<'r>) -> Option<(IntegerType, u64)> {
    value.as_integer()
}

/// What `natural` of `fixed_integers.lus` takes before a value of this type: its width
/// (`lang.md` 2.11). `None` for a signed type, whose value is no `Natural`, and
/// where the library has no `natural`.
///
/// # Cost
///
/// Scans the four widths: constant time.
pub fn nat_keys<'r>(cx: &Cx<'r>, ty: IntegerType) -> Option<Vec<CtorId>> {
    if ty.sign != Sign::Unsigned {
        return None;
    }
    let builtins = cx.signature().builtins();
    builtins.global(Known::FixedIntegersNatural)?;
    let width = Width::ALL
        .into_iter()
        .zip(builtins.ctors(Known::WIDTHS))
        .find(|(width, _)| *width == ty.width)
        .and_then(|(_, ctor)| ctor)?;
    Some(vec![width])
}

/// `natural(x)` of a value of a type: the number of an integer of a closed
/// unsigned type. `None` for a value of any other type.
///
/// # Cost
///
/// One [`integer_at`] and one [`nat_at`].
pub fn nat_of<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    value: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Integer::Closed(ty) = integer_at(cx, ty, rec)? else {
        return Ok(None);
    };
    nat_at(cx, ty, value, rec)
}

/// `natural(x)` of a value of this integer type, when the type is unsigned.
///
/// # Cost
///
/// One [`nat_keys`] and one [`apply_at`] of `natural` to the width and the value.
///
/// # Called by
///
/// [`nat_of`], `crate::arith::translate::nat_of_unsigned`.
pub fn nat_at<'r>(
    cx: &Cx<'r>,
    ty: IntegerType,
    value: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let (Some(keys), Some(nat)) = (
        nat_keys(cx, ty),
        cx.signature()
            .builtins()
            .global(Known::FixedIntegersNatural),
    ) else {
        return Ok(None);
    };
    let mut args: Vec<Value> = keys
        .into_iter()
        .map(|ctor| crate::make::ctor_value(cx, ctor, cx.region().run(Vec::new())))
        .collect();
    args.push(*value);
    Ok(Some(apply_at(
        cx,
        crate::make::global_value(cx, nat)?,
        cx.region().run(args),
        rec,
    )?))
}

/// The width of `FixedInteger(sign, width)` when it is closed, whatever the sign
/// is: what the size of the type rests on (`lang.md` 3.3 and section 5).
/// `None` for an open width and for any other type.
///
/// # Cost
///
/// Copies the whole [`lus_term::signature::Builtins`] table, then one [`force_at`]
/// of the type and one of its width.
///
/// # Called by
///
/// `crate::check::nosize::integer`.
pub fn closed_width_at<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<Option<Width>, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::Rigid(Head::Global(id, ..), spine) = force_at(cx, *ty, rec)? else {
        return Ok(None);
    };
    if builtins.global(Known::FixedIntegersFixedInteger) != Some(id) {
        return Ok(None);
    }
    let [Elim::App(keys)] = &spine[..] else {
        return Ok(None);
    };
    let [_, width] = &keys[..] else {
        return Ok(None);
    };
    Ok(width_of(&builtins, &force_at(cx, *width, rec)?))
}

/// A key of `FixedInteger` read as a sign: the value is forced, and `None` when
/// it is not one of the two constructors of `Sign`.
///
/// # Cost
///
/// Copies the whole [`lus_term::signature::Builtins`] table and makes one
/// [`force_at`].
///
/// # Mirrors
///
/// `lus_kernel::integers::sign_of` checks this again: a key read as a sign
/// (`lang.md` 2.11).
///
/// # Called by
///
/// `crate::eval::converted`, `crate::eval::float_call`.
pub fn sign_at<'r>(cx: &Cx<'r>, value: &Value<'r>, rec: u32) -> Result<Option<Sign>, CoreError> {
    let builtins = *cx.signature().builtins();
    Ok(sign_of(&builtins, &force_at(cx, *value, rec)?))
}

/// A key of `FixedInteger` read as a width: the value is forced, and `None` when
/// it is not one of the four constructors of `Width`.
///
/// # Cost
///
/// Copies the whole [`lus_term::signature::Builtins`] table and makes one
/// [`force_at`].
///
/// # Mirrors
///
/// `lus_kernel::integers::width_of` checks this again: a key read as a width
/// (`lang.md` 2.11).
///
/// # Called by
///
/// `crate::eval::converted`, `crate::eval::float_call`,
/// `crate::arith::translate::Translation::nat_width`.
pub fn width_at<'r>(cx: &Cx<'r>, value: &Value<'r>, rec: u32) -> Result<Option<Width>, CoreError> {
    let builtins = *cx.signature().builtins();
    Ok(width_of(&builtins, &force_at(cx, *value, rec)?))
}

/// A forced value of `Sign` that is one of its two constructors.
fn sign_of<'r>(builtins: &Builtins, value: &Value<'r>) -> Option<Sign> {
    let Value::Ctor(ctor, args, ..) = value else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    if builtins.ctor(Known::FixedIntegersSignUnsigned) == Some(*ctor) {
        return Some(Sign::Unsigned);
    }
    if builtins.ctor(Known::FixedIntegersSignSigned) == Some(*ctor) {
        return Some(Sign::Signed);
    }
    None
}

/// A forced value of `Width` that is one of its four constructors.
fn width_of<'r>(builtins: &Builtins, value: &Value<'r>) -> Option<Width> {
    let Value::Ctor(ctor, args, ..) = value else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    Width::ALL
        .into_iter()
        .zip(builtins.ctors(Known::WIDTHS))
        .find(|(_, known)| *known == Some(*ctor))
        .map(|(width, _)| width)
}
