//! The float types read from values, and the arithmetic of their literals
//! (`lang.md` 2.11). A float is its bits. A float literal is
//! `from_bits(p, n).x` with `n` an integer literal: the call has no rule, so
//! it stays as it is, and the field `x` of it is the literal. `bits_of` of
//! one is `natural(n)`, and an operation of `floats.lus` that gives a float
//! or an integer computes on literals (`lang.md` 2.15). What each gives is
//! computed here with the floats of Rust, which are those of IEEE-754 that
//! LLVM states. Their names are `lus_term::float`.

use crate::eval::{Cx, force_at};
use crate::value::{Elim, Head, Value};
use lus_term::error::CoreError;
use lus_term::float::{FloatOp, Precision};
use lus_term::integer::{IntegerType, Sign};
use lus_term::library::Known;
use lus_term::signature::Builtins;

/// What a type is to the float types.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Float {
    /// `Float(precision)` with its key closed.
    Closed(Precision),
    /// `Float(precision)` where the key is not a constructor.
    Open,
    /// Any other type.
    Other,
}

/// Reads a type as a float type. The type is forced, and so is its key.
///
/// # Cost
///
/// Copies the whole [`lus_term::signature::Builtins`] table, then one [`force_at`]
/// of the type and one [`precision_at`], which forces its key.
///
/// # Called by
///
/// `crate::layout::Walk::lay`.
pub fn float_at<'r>(cx: &Cx<'r>, ty: &Value<'r>, rec: u32) -> Result<Float, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::Rigid(Head::Global(id, ..), spine) = force_at(cx, *ty, rec)? else {
        return Ok(Float::Other);
    };
    if builtins.global(Known::FloatsFloat) != Some(id) {
        return Ok(Float::Other);
    }
    let [Elim::App(keys)] = &spine[..] else {
        return Ok(Float::Other);
    };
    let [precision] = &keys[..] else {
        return Ok(Float::Other);
    };
    Ok(match precision_at(cx, precision, rec)? {
        Some(precision) => Float::Closed(precision),
        None => Float::Open,
    })
}

/// A key of `Float` read as a precision: the value is forced, and `None`
/// when it is not one of the two constructors of `Precision`.
///
/// # Cost
///
/// Copies the whole [`lus_term::signature::Builtins`] table and makes one
/// [`force_at`].
///
/// # Mirrors
///
/// `lus_kernel::floats::precision_of` checks this again: a key of Float read as
/// a closed precision (`lang.md` 2.15).
///
/// # Called by
///
/// [`float_at`], [`literal_at`], [`literal_call`], `crate::eval::float_call`.
pub fn precision_at<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    rec: u32,
) -> Result<Option<Precision>, CoreError> {
    let builtins = *cx.signature().builtins();
    Ok(precision_of(&builtins, &force_at(cx, *value, rec)?))
}

fn precision_of<'r>(builtins: &Builtins, value: &Value<'r>) -> Option<Precision> {
    let Value::Ctor(ctor, args, ..) = value else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    Precision::ALL
        .into_iter()
        .zip(builtins.ctors(Known::PRECISIONS))
        .find(|(_, known)| *known == Some(*ctor))
        .map(|(precision, _)| precision)
}

/// A float literal as its precision and its bits, when a forced value is
/// one: the field `x` of `from_bits` of a closed precision and an integer
/// literal.
///
/// # Cost
///
/// Copies the whole [`lus_term::signature::Builtins`] table, then one [`force_at`]
/// of the value, one [`precision_at`] and one [`force_at`] of the bits: three
/// forced values.
///
/// # Mirrors
///
/// `lus_kernel::floats::float_literal` checks this again: a float literal read
/// as its precision and its bits (`lang.md` 2.15).
///
/// # Called by
///
/// `crate::eval::builtin_call`, `crate::eval::float_call`.
pub fn literal_at<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    rec: u32,
) -> Result<Option<(Precision, u64)>, CoreError> {
    let builtins = *cx.signature().builtins();
    let forced = force_at(cx, *value, rec)?;
    let Value::Rigid(Head::Global(id, ..), spine) = &forced else {
        return Ok(None);
    };
    if builtins.global(Known::FloatsFromBits) != Some(*id) {
        return Ok(None);
    }
    let [Elim::App(args), Elim::Proj(0, _)] = &spine[..] else {
        return Ok(None);
    };
    let [precision, bits] = &args[..] else {
        return Ok(None);
    };
    let Some(precision) = precision_at(cx, precision, rec)? else {
        return Ok(None);
    };
    Ok(match force_at(cx, *bits, rec)?.as_integer() {
        Some((ty, bits)) if ty == precision.bits_type() => Some((precision, bits)),
        _ => None,
    })
}

/// True when a value is `from_bits` of a closed precision and an integer
/// literal, or the field `x` of one: what a float literal is.
///
/// # Cost
///
/// As [`literal_at`]: three forced values, one of the value, one of the key and
/// one of the bits.
///
/// # Mirrors
///
/// `lus_kernel::floats::is_literal_call` checks this again: a value is
/// from_bits of a precision and an integer literal of its width (`lang.md`
/// 2.15).
/// `lus_kernel::floats::is_literal` checks this again: a value is a float
/// literal: the call or its field x (`lang.md` 2.15).
///
/// # Called by
///
/// `crate::strict::Run::call_global`, `crate::strict::Run::project`.
pub fn literal_call<'r>(cx: &Cx<'r>, value: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
    let builtins = *cx.signature().builtins();
    let forced = force_at(cx, *value, rec)?;
    let Value::Rigid(Head::Global(id, ..), spine) = &forced else {
        return Ok(false);
    };
    if builtins.global(Known::FloatsFromBits) != Some(*id) {
        return Ok(false);
    }
    let args = match &spine[..] {
        [Elim::App(args)] | [Elim::App(args), Elim::Proj(0, _)] => args,
        _ => return Ok(false),
    };
    let [precision, bits] = &args[..] else {
        return Ok(false);
    };
    let Some(precision) = precision_at(cx, precision, rec)? else {
        return Ok(false);
    };
    Ok(matches!(
        force_at(cx, *bits, rec)?,
        Value::Integer(ty, _) if ty == precision.bits_type()
    ))
}

/// True when a term is a float literal as it is written: `from_bits` of a
/// constructor of `Precision` and an integer literal, or the field `x` of
/// that call. It is a value form (`lang.md` 2.15).
///
/// # Cost
///
/// Constant time: it reads the projection, the call, its head and its two
/// arguments in the store. It builds no value and reduces nothing.
///
/// # Mirrors
///
/// `lus_kernel::floats::is_literal_term` checks this again: a term as written
/// is a float literal (`lang.md` 2.15).
///
/// # Called by
///
/// `crate::check::closed::Walk::app`, `crate::check::usage::Walk::counted`.
pub fn is_literal_term<'r>(cx: &Cx<'r>, term: lus_term::ids::TermId) -> bool {
    use lus_term::term::Term;
    let store = cx.store();
    let builtins = cx.signature().builtins();
    let call = match store.term(term) {
        Some(Term::Proj(target, 0, _)) => target,
        _ => term,
    };
    let Some(Term::App(head, args)) = store.term(call) else {
        return false;
    };
    let Some(from_bits) = builtins.global(Known::FloatsFromBits) else {
        return false;
    };
    if !matches!(store.term(head), Some(Term::Global(id, _)) if id == from_bits) {
        return false;
    }
    let precisions = builtins.ctors(Known::PRECISIONS);
    match store.terms(args) {
        [precision, bits] => {
            matches!(
                store.term(*precision),
                Some(Term::Ctor(ctor, ..)) if precisions.contains(&Some(ctor))
            ) && matches!(store.term(*bits), Some(Term::Integer(..)))
        }
        _ => false,
    }
}

/// The bit of the sign of a float of the precision.
pub fn sign_mask(precision: Precision) -> u64 {
    1u64 << (precision.width().bits() - 1)
}

/// What `negation`, `absolute` and `copy_sign` give, on bits: each changes the sign
/// bit alone.
///
/// # Cost
///
/// Constant time.
///
/// # Called by
///
/// `crate::eval::float_call`.
pub fn sign_op(op: FloatOp, precision: Precision, a: u64, b: u64) -> Option<u64> {
    let sign = sign_mask(precision);
    match op {
        FloatOp::Negate => Some(a ^ sign),
        FloatOp::Abs => Some(a & !sign),
        FloatOp::Copysign => Some((a & !sign) | (b & sign)),
        _ => None,
    }
}

/// The value of the float of these bits, exactly: an `f32` widens to an
/// `f64` with no rounding.
fn widened(precision: Precision, bits: u64) -> f64 {
    match precision {
        Precision::Single => f64::from(f32::from_bits(u32::try_from(bits).unwrap_or(0))),
        Precision::Double => f64::from_bits(bits),
    }
}

/// What `to_precision` gives of the float of these bits at the precision
/// `to`, as bits: the float of Rust widened or rounded to the nearest, a
/// tie to the even one, as IEEE-754 converts in its default environment.
/// `None` of a NaN: which NaN is the target's (`lang.md` 2.11).
///
/// # Cost
///
/// Constant time: one conversion of a machine float.
///
/// # Called by
///
/// `crate::eval::float_call`.
pub fn converted(from: Precision, to: Precision, bits: u64) -> Option<u64> {
    let value = widened(from, bits);
    if value.is_nan() {
        return None;
    }
    Some(match to {
        // A cast of Rust from `f64` to `f32` rounds to the nearest, ties to
        // even, and is an infinity past the largest `f32`.
        Precision::Single => u64::from((value as f32).to_bits()),
        Precision::Double => value.to_bits(),
    })
}

/// What `to_integer` gives of the float of these bits, as the bits of an
/// integer of `ty`: rounded towards zero, saturated at the ends of the
/// range of the type, and zero of a NaN (`lang.md` 2.11).
///
/// # Cost
///
/// Constant time: one conversion of a machine float and one reduction by the
/// modulus.
///
/// # Called by
///
/// `crate::eval::float_call`.
pub fn to_integer(precision: Precision, bits: u64, ty: IntegerType) -> u64 {
    let width = ty.width.bits();
    let (low, high) = match ty.sign {
        Sign::Unsigned => (0i128, (1i128 << width) - 1),
        Sign::Signed => (-(1i128 << (width - 1)), (1i128 << (width - 1)) - 1),
    };
    let value = widened(precision, bits);
    // A cast of Rust from a float to an integer rounds towards zero and
    // saturates, and gives zero of a NaN; every float that is no NaN is
    // past one end of `i128`, or a whole number in it once rounded.
    let number = (value as i128).clamp(low, high);
    let modulus = 1i128 << width;
    u64::try_from(number.rem_euclid(modulus)).unwrap_or(0)
}

/// What `from_integer` gives of the integer `number`, as bits: the float of
/// the precision nearest it, a tie to the one whose last digit is even.
///
/// # Cost
///
/// Constant time: one conversion of an `i128` to a machine float.
///
/// # Called by
///
/// `crate::eval::float_call`.
pub fn from_integer(number: i128, precision: Precision) -> u64 {
    // A cast of Rust from an integer to a float rounds to the nearest, ties
    // to even, once.
    match precision {
        Precision::Single => u64::from((number as f32).to_bits()),
        Precision::Double => (number as f64).to_bits(),
    }
}

/// What an operation of arithmetic gives of floats of these bits, as bits:
/// computed with the floats of Rust, which round as IEEE-754 says in its
/// default environment. `None` for any other operation and where the result
/// is a NaN: which NaN is the target's, so no literal stands for it
/// (`lang.md` 2.11).
///
/// # Cost
///
/// Constant: one operation on the floats of Rust.
pub fn arithmetic(op: FloatOp, precision: Precision, operands: &[u64]) -> Option<u64> {
    match precision {
        Precision::Single => {
            let at = |i: usize| -> Option<f32> {
                operands
                    .get(i)
                    .map(|bits| f32::from_bits(u32::try_from(*bits).unwrap_or(0)))
            };
            let result = match op {
                FloatOp::Sum => at(0)? + at(1)?,
                FloatOp::Difference => at(0)? - at(1)?,
                FloatOp::Product => at(0)? * at(1)?,
                FloatOp::Quotient => at(0)? / at(1)?,
                FloatOp::SquareRoot => at(0)?.sqrt(),
                FloatOp::FusedMultiplyAdd => at(0)?.mul_add(at(1)?, at(2)?),
                _ => return None,
            };
            (!result.is_nan()).then(|| u64::from(result.to_bits()))
        }
        Precision::Double => {
            let at = |i: usize| operands.get(i).map(|bits| f64::from_bits(*bits));
            let result = match op {
                FloatOp::Sum => at(0)? + at(1)?,
                FloatOp::Difference => at(0)? - at(1)?,
                FloatOp::Product => at(0)? * at(1)?,
                FloatOp::Quotient => at(0)? / at(1)?,
                FloatOp::SquareRoot => at(0)?.sqrt(),
                FloatOp::FusedMultiplyAdd => at(0)?.mul_add(at(1)?, at(2)?),
                _ => return None,
            };
            (!result.is_nan()).then(|| result.to_bits())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_term::integer::Width;

    const DOUBLE: Precision = Precision::Double;
    const SINGLE: Precision = Precision::Single;

    fn ty(sign: Sign, width: Width) -> IntegerType {
        IntegerType { sign, width }
    }

    #[test]
    fn the_arithmetic_on_literals_is_ieee_754_and_no_nan() {
        let bits = |x: f64| x.to_bits();
        assert_eq!(
            arithmetic(FloatOp::Sum, DOUBLE, &[bits(0.1), bits(0.2)]),
            Some(bits(0.30000000000000004))
        );
        assert_eq!(arithmetic(FloatOp::SquareRoot, DOUBLE, &[bits(-1.0)]), None);
        assert_eq!(
            arithmetic(
                FloatOp::Difference,
                DOUBLE,
                &[bits(f64::INFINITY), bits(f64::INFINITY)]
            ),
            None
        );
        assert_eq!(
            arithmetic(
                FloatOp::FusedMultiplyAdd,
                DOUBLE,
                &[bits(0.1), bits(10.0), bits(-1.0)]
            ),
            Some(bits(0.1f64.mul_add(10.0, -1.0)))
        );
        let single = |x: f32| u64::from(x.to_bits());
        assert_eq!(
            arithmetic(FloatOp::Quotient, SINGLE, &[single(1.0), single(3.0)]),
            Some(single(1.0 / 3.0))
        );
    }

    #[test]
    fn a_conversion_widens_exactly_and_rounds_to_the_nearest() {
        let single = |x: f32| u64::from(x.to_bits());
        assert_eq!(
            converted(SINGLE, DOUBLE, single(0.1)),
            Some(f64::from(0.1f32).to_bits())
        );
        assert_eq!(
            converted(SINGLE, DOUBLE, single(-0.0)),
            Some((-0.0f64).to_bits())
        );
        // The least subnormal f32 is a normal f64.
        assert_eq!(
            converted(SINGLE, DOUBLE, 1),
            Some(2f64.powi(-149).to_bits())
        );
        assert_eq!(
            converted(DOUBLE, SINGLE, 0.1f64.to_bits()),
            Some(single(0.1))
        );
        assert_eq!(
            converted(DOUBLE, SINGLE, 1e300f64.to_bits()),
            Some(single(f32::INFINITY))
        );
        assert_eq!(
            converted(DOUBLE, SINGLE, (-1e-300f64).to_bits()),
            Some(single(-0.0))
        );
        assert_eq!(
            converted(DOUBLE, DOUBLE, 2.5f64.to_bits()),
            Some(2.5f64.to_bits())
        );
        assert_eq!(converted(DOUBLE, SINGLE, f64::NAN.to_bits()), None);
    }

    #[test]
    fn a_sign_operation_changes_the_sign_bit_alone() {
        let one = 1.0f64.to_bits();
        let minus_one = (-1.0f64).to_bits();
        let nan = 0x7ff8_0000_0000_0001u64;
        assert_eq!(sign_op(FloatOp::Negate, DOUBLE, one, 0), Some(minus_one));
        assert_eq!(sign_op(FloatOp::Abs, DOUBLE, minus_one, 0), Some(one));
        assert_eq!(
            sign_op(FloatOp::Copysign, DOUBLE, one, minus_one),
            Some(minus_one)
        );
        assert_eq!(
            sign_op(FloatOp::Negate, DOUBLE, nan, 0),
            Some(nan | 1 << 63)
        );
        let single = u64::from(2.5f32.to_bits());
        assert_eq!(
            sign_op(FloatOp::Negate, SINGLE, single, 0),
            Some(u64::from((-2.5f32).to_bits()))
        );
    }

    #[test]
    fn a_float_to_an_integer_is_rounded_towards_zero_and_saturated() {
        let i8 = ty(Sign::Signed, Width::W8);
        let u8 = ty(Sign::Unsigned, Width::W8);
        let at = |value: f64, ty| to_integer(DOUBLE, value.to_bits(), ty);
        assert_eq!(at(-130.75, i8), 0x80);
        assert_eq!(at(-2.5, i8), 0xfe);
        assert_eq!(at(2.5, i8), 2);
        assert_eq!(at(-2.5, u8), 0);
        assert_eq!(at(300.0, u8), 255);
        assert_eq!(at(f64::NAN, i8), 0);
        assert_eq!(at(f64::INFINITY, u8), 255);
        assert_eq!(at(f64::NEG_INFINITY, i8), 0x80);
        let u64 = ty(Sign::Unsigned, Width::W64);
        assert_eq!(at(1e30, u64), u64::MAX);
        let single = u64::from(3.75f32.to_bits());
        assert_eq!(to_integer(SINGLE, single, ty(Sign::Signed, Width::W32)), 3);
    }

    #[test]
    fn an_integer_to_a_float_is_the_nearest_a_tie_to_even() {
        assert_eq!(from_integer(1, DOUBLE), 1.0f64.to_bits());
        assert_eq!(from_integer(-3, DOUBLE), (-3.0f64).to_bits());
        assert_eq!(from_integer(0, DOUBLE), 0);
        // 2^53 + 1 is a tie between 2^53 and 2^53 + 2: the even one.
        let tie = (1i128 << 53) + 1;
        assert_eq!(
            from_integer(tie, DOUBLE),
            (9_007_199_254_740_992f64).to_bits()
        );
        // 2^24 + 3 is a tie between 2^24 + 2 and 2^24 + 4: the even one.
        let tie = (1i128 << 24) + 3;
        assert_eq!(
            from_integer(tie, SINGLE),
            u64::from(16_777_220f32.to_bits())
        );
        assert_eq!(
            from_integer(i128::from(u64::MAX), SINGLE),
            u64::from(18_446_744_073_709_551_616f32.to_bits())
        );
    }
}
