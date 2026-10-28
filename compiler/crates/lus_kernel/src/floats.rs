//! Machine floats on literals (`lang.md` 2.11, 2.15).
//!
//! A float literal is the field `x` of `from_bits(p, n)`, a call of no
//! equation, with `p` a constructor of `Precision` and `n` a literal of the
//! unsigned integer type of its width. `bits_of` of it is `nat(n)`.
//!
//! An operation of `floats.lus` that gives a float or an integer, on
//! literals, reduces to that value with `.Refl`. What it gives is read off
//! its statement in `floats.lus`, over the bits as a number: the sign bit
//! is the bit of weight `sign_place`, a float to an integer is `saturated`,
//! and an integer to a float is `rounded`. `.Refl` is built only when the
//! two sides of the equation convert, so the arithmetic here is held against
//! the functions the library states each operation with.

use lus_core::float::{FloatOp, Precision};
use lus_core::ids::{GlobalId, TermId};
use lus_core::integer::{IntegerType, Sign, Width};
use lus_core::library::Known;
use lus_core::store::Terms;
use lus_core::term::Term;

use crate::eval::{self, whnf};
use crate::integers::{literal, literal_value, number};
use crate::value::few;
use crate::value::{Elim, Value, ValueKind};
use crate::{Kernel, Refusal};

/// The precision `value` computes to, when it is a constructor of
/// `Precision`.
///
/// # Cost
///
/// One [`whnf`] of `value`, then a scan of the two precisions. The value is not
/// walked further.
///
/// # Mirrors
///
/// [`lus_core::float::precision_at`], the reading of a key of the type of
/// floats as a closed precision (`lang.md` 2.15).
///
/// # Called by
///
/// [`is_literal_call`], [`float_literal`], [`float`].
pub fn precision_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<Precision>, Refusal> {
    let builtins = lus_core::signature::Signature::builtins(kernel.signature);
    let value = whnf(kernel, value)?;
    let ValueKind::Ctor(id, args) = value.kind() else {
        return Ok(None);
    };
    if !args.is_empty() {
        return Ok(None);
    }
    Ok(Precision::ALL
        .into_iter()
        .zip(builtins.ctors(Known::PRECISIONS))
        .find(|(_, ctor)| *ctor == Some(*id))
        .map(|(precision, _)| precision))
}

/// True when `value` is a call of `from_bits` on a constructor of
/// `Precision` and an integer literal of the width of its bits.
///
/// # Cost
///
/// Reads the head of `value` as it stands, with no [`whnf`] of the value
/// itself: a value that only computes to such a call is not one here. Then one
/// [`precision_of`] and one [`literal`] on the two arguments, so two [`whnf`]
/// at most.
///
/// # Mirrors
///
/// [`lus_core::float::literal_call`], the float literal of `lang.md` 2.15. The
/// core forces the value first and takes the field of the call as well.
///
/// # Called by
///
/// [`is_literal`], `crate::strict::Machine::resume`,
/// `crate::strict::Machine::call_global`.
pub fn is_literal_call<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<bool, Refusal> {
    let from_bits = kernel.signature.builtins().global(Known::FloatsFromBits);
    let ValueKind::Global(id, spine) = value.kind() else {
        return Ok(false);
    };
    if from_bits != Some(*id) {
        return Ok(false);
    }
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(false);
    };
    let [precision, bits] = args.as_slice() else {
        return Ok(false);
    };
    let Some(precision) = precision_of(kernel, precision)? else {
        return Ok(false);
    };
    Ok(matches!(
        literal(kernel, bits)?,
        Some((ty, _)) if ty.sign == Sign::Unsigned && ty.width == width(precision)
    ))
}

/// True when `value` is a float literal: the call of `from_bits` on a
/// literal, or the field `x` of it.
///
/// # Cost
///
/// One [`is_literal_call`] and, when that says no, one [`float_literal`]: five
/// [`whnf`] at most, most of them already kept on their values.
///
/// # Mirrors
///
/// [`lus_core::float::literal_call`], the float literal of `lang.md` 2.15.
///
/// # Called by
///
/// `crate::strict::same_form`, `crate::strict::Machine::read_back`.
pub fn is_literal<S: Terms>(kernel: &mut Kernel<'_, S>, value: &Value) -> Result<bool, Refusal> {
    Ok(is_literal_call(kernel, value)? || float_literal(kernel, value)?.is_some())
}

/// The float literal `value` computes to: its precision and its bits.
///
/// # Cost
///
/// One [`whnf`] of `value`, then one [`precision_of`] and one [`literal`]:
/// three [`whnf`] at most. Nothing is built.
///
/// # Mirrors
///
/// [`lus_core::float::literal_at`], a float literal read as its precision and
/// its bits (`lang.md` 2.15).
///
/// # Called by
///
/// [`float`], [`is_literal`], `crate::eval::compute`.
pub fn float_literal<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<(Precision, u64)>, Refusal> {
    let from_bits = kernel.signature.builtins().global(Known::FloatsFromBits);
    let value = whnf(kernel, value)?;
    let ValueKind::Global(id, spine) = value.kind() else {
        return Ok(None);
    };
    if from_bits != Some(*id) {
        return Ok(None);
    }
    let [Elim::App(args), Elim::Proj(0)] = spine.as_slice() else {
        return Ok(None);
    };
    let [precision, bits] = args.as_slice() else {
        return Ok(None);
    };
    let Some(precision) = precision_of(kernel, precision)? else {
        return Ok(None);
    };
    Ok(match literal(kernel, bits)? {
        Some((ty, bits)) if ty.sign == Sign::Unsigned && ty.width == width(precision) => {
            Some((precision, bits))
        }
        _ => None,
    })
}

/// True when the term `at` is a float literal as it is written: `from_bits`
/// of a constructor of `Precision` and an integer literal, or the field `x`
/// of that call.
///
/// # Cost
///
/// Constant time: it reads the projection, the call, its head and its two
/// arguments in the store. It builds no value and reduces nothing.
///
/// # Mirrors
///
/// [`lus_core::float::is_literal_term`], a float literal as it is written
/// (`lang.md` 2.15).
///
/// # Called by
///
/// `crate::marks::Walk::count_term`, [`crate::typing::is_value_form`].
pub fn is_literal_term<S: Terms>(kernel: &Kernel<'_, S>, at: TermId) -> bool {
    let store = kernel.store;
    let builtins = kernel.signature.builtins();
    let call = match store.term(at) {
        Some(Term::Proj(target, 0, _)) => target,
        _ => at,
    };
    let Some(Term::App(head, args)) = store.term(call) else {
        return false;
    };
    let Some(from_bits) = builtins.global(Known::FloatsFromBits) else {
        return false;
    };
    if store.term(head) != Some(Term::Global(from_bits)) {
        return false;
    }
    let precisions = builtins.ctors(Known::PRECISIONS);
    match store.terms(args) {
        [precision, bits] => {
            let precision = matches!(
                store.term(*precision),
                Some(Term::Ctor(ctor)) if precisions.contains(&Some(ctor))
            );
            precision && matches!(store.term(*bits), Some(Term::Integer(..)))
        }
        _ => false,
    }
}

/// `width_of(precision)` of `floats.lus`.
fn width(precision: Precision) -> Width {
    match precision {
        Precision::Single => Width::W32,
        Precision::Double => Width::W64,
    }
}

/// `bits(width_of(precision))`.
fn bits(precision: Precision) -> u32 {
    match precision {
        Precision::Single => 32,
        Precision::Double => 64,
    }
}

/// `fraction_bits(precision)`.
fn fraction_bits(precision: Precision) -> u32 {
    match precision {
        Precision::Single => 23,
        Precision::Double => 52,
    }
}

/// `exponent_bits(precision)`.
fn exponent_bits(precision: Precision) -> u32 {
    match precision {
        Precision::Single => 8,
        Precision::Double => 11,
    }
}

/// `sign_place(precision)`: pow2 of the width less one.
fn sign_place(precision: Precision) -> u128 {
    1u128 << (bits(precision) - 1)
}

/// `bias(precision)`: pow2 of the exponent bits less one, less one.
fn bias(precision: Precision) -> u128 {
    (1u128 << (exponent_bits(precision) - 1)) - 1
}

/// What a sign operation gives, as its statement in `floats.lus` writes it
/// over the bits `a` and `b` of its operands.
fn sign_result(op: FloatOp, precision: Precision, a: u128, b: u128) -> Option<u128> {
    let place = sign_place(precision);
    let unsigned = |n: u128| n % place;
    let sign = |n: u128| n / place;
    match op {
        FloatOp::Negate => Some((a + place) % (place << 1)),
        FloatOp::Abs => Some(unsigned(a)),
        FloatOp::Copysign => Some(unsigned(a) + sign(b) * place),
        _ => None,
    }
}

/// `saturated(sign, width, precision, b)` of `floats.lus`: zero of a NaN,
/// the nearest end of the range of the type of an infinity and of a value
/// past it, and the value rounded towards zero of any other.
fn saturated(ty: IntegerType, precision: Precision, b: u128) -> i128 {
    let width_bits = match ty.width {
        Width::W8 => 8,
        Width::W16 => 16,
        Width::W32 => 32,
        Width::W64 => 64,
    };
    let (low, high) = match ty.sign {
        Sign::Unsigned => (0i128, 1i128 << width_bits),
        Sign::Signed => (-(1i128 << (width_bits - 1)), 1i128 << (width_bits - 1)),
    };
    let place = sign_place(precision);
    let fraction = fraction_bits(precision);
    let negative = b / place != 0;
    let exponent = (b % place) >> fraction;
    let field = b % (1u128 << fraction);
    let top = (1u128 << exponent_bits(precision)) - 1;
    if exponent == top {
        return match (field, negative) {
            (0, false) => high - 1,
            (0, true) => low,
            _ => 0,
        };
    }
    let significand = match exponent {
        0 => field,
        _ => field + (1u128 << fraction),
    };
    let scale = exponent.max(1);
    let point = bias(precision) + u128::from(fraction);
    // One of the two shifts is by zero. The value is below pow2(1024), so
    // a shift that would leave `u128` saturates: past the range of every
    // integer type all the same.
    let truncated = match scale.cmp(&point) {
        std::cmp::Ordering::Less => {
            let by = u32::try_from(point - scale).unwrap_or(u32::MAX);
            significand.checked_shr(by).unwrap_or(0)
        }
        _ => {
            let by = u32::try_from(scale - point).unwrap_or(u32::MAX);
            match significand.checked_shl(by) {
                Some(shifted) if shifted >> by == significand => shifted,
                _ => u128::MAX,
            }
        }
    };
    let magnitude = i128::try_from(truncated).unwrap_or(i128::MAX);
    let value = match negative {
        true => -magnitude,
        false => magnitude,
    };
    value.clamp(low, high - 1)
}

/// `rounded(precision, n)` of `floats.lus`: the bits of the float nearest
/// `n`, a tie to the one whose last digit is even.
fn rounded(precision: Precision, n: i128) -> u128 {
    let m = n.unsigned_abs();
    if m == 0 {
        return 0;
    }
    let fraction = fraction_bits(precision);
    let length = u128::BITS - m.leading_zeros();
    let digits = fraction + 1;
    let drop = length.saturating_sub(digits);
    let q = m >> drop;
    let r = m - (q << drop);
    let up = match drop {
        0 => 0,
        _ => {
            let half = 1u128 << (drop - 1);
            match r.cmp(&half) {
                std::cmp::Ordering::Greater => 1,
                std::cmp::Ordering::Equal => q % 2,
                std::cmp::Ordering::Less => 0,
            }
        }
    };
    let kept = (q + up) << digits.saturating_sub(length);
    let sign = match n < 0 {
        true => sign_place(precision),
        false => 0,
    };
    sign + (bias(precision) + u128::from(length)) * (1u128 << fraction) + kept
        - 2 * (1u128 << fraction)
}

/// The operation `op`, the extern `id`, on `args`: on float literals, and
/// on an integer literal for `from_integer`, the float or the integer it
/// gives with `.Refl`. A float it gives is `from_bits(p, n).x` of its bits.
/// The tests, the comparisons and `from_bits` have no equation.
///
/// # Cost
///
/// Reads each operand, one or two, with [`float_literal`], once each.
/// `to_integer` reads its two keys with [`crate::integers::keys_type`], two
/// [`whnf`], and one operand. `from_integer` reads one key with
/// [`precision_of`] and one literal with [`literal`]. The arithmetic is on
/// `u128` and has no loop, so it takes constant time.
///
/// Then it asks [`crate::eval::result_type`] once, which evaluates the type of
/// the extern, opens it at `args` and puts the result in weak head normal form,
/// and builds `.Refl` with [`crate::eval::refl_pair`], which converts the two
/// sides of the equation. A call costs a fixed number of [`whnf`], one opened
/// type and one conversion.
///
/// # Mirrors
///
/// `lus_core::eval::float_call`, the equation of an operation of the floats
/// library on literals (`lang.md` 2.15). The core takes the bits of a sign
/// operation with bit operations, this one by the arithmetic the library
/// states.
///
/// # Called by
///
/// [`crate::eval::equation`].
pub fn float<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    op: FloatOp,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let operands = args
        .get(op.keys()..op.keys() + op.operands())
        .map(<[Value]>::to_vec);
    let Some(operands) = operands else {
        return Ok(None);
    };
    let first = match op {
        FloatOp::ToBits | FloatOp::Negate | FloatOp::Abs | FloatOp::Copysign => {
            let mut found: Option<Precision> = None;
            let mut values = Vec::with_capacity(operands.len());
            for operand in &operands {
                let Some((precision, bits)) = float_literal(kernel, operand)? else {
                    return Ok(None);
                };
                if found.is_some_and(|other| other != precision) {
                    return Ok(None);
                }
                found = Some(precision);
                values.push(u128::from(bits));
            }
            let Some(precision) = found else {
                return Ok(None);
            };
            let a = values.first().copied().unwrap_or(0);
            let b = values.get(1).copied().unwrap_or(0);
            let bits_type = IntegerType {
                sign: Sign::Unsigned,
                width: width(precision),
            };
            if op == FloatOp::ToBits {
                literal_value(bits_type, u64::try_from(a).unwrap_or(0))
            } else {
                let Some(bits) = sign_result(op, precision, a, b) else {
                    return Ok(None);
                };
                let Some(key) = args.first() else {
                    return Ok(None);
                };
                let Some(made) = made(kernel, key, bits_type, bits)? else {
                    return Ok(None);
                };
                made
            }
        }
        FloatOp::ToInteger => {
            let (Some(sign), Some(width)) = (args.get(1), args.get(2)) else {
                return Ok(None);
            };
            let Some(ty) = crate::integers::keys_type(kernel, sign, width)? else {
                return Ok(None);
            };
            let [x] = operands.as_slice() else {
                return Ok(None);
            };
            let Some((precision, bits)) = float_literal(kernel, x)? else {
                return Ok(None);
            };
            let value = saturated(ty, precision, u128::from(bits));
            let Some(bits) = crate::integers::bits_of_number(ty, value) else {
                return Ok(None);
            };
            literal_value(ty, bits)
        }
        FloatOp::FromInteger => {
            let (Some(key), [n]) = (args.get(2), operands.as_slice()) else {
                return Ok(None);
            };
            let Some(precision) = precision_of(kernel, key)? else {
                return Ok(None);
            };
            let Some((ty, bits)) = literal(kernel, n)? else {
                return Ok(None);
            };
            let Ok(value) = i128::try_from(number(ty, bits)) else {
                return Ok(None);
            };
            let bits_type = IntegerType {
                sign: Sign::Unsigned,
                width: width(precision),
            };
            let Some(made) = made(kernel, key, bits_type, rounded(precision, value))? else {
                return Ok(None);
            };
            made
        }
        _ => return Ok(None),
    };
    let Some(result) = eval::result_type(kernel, id, args)? else {
        return Ok(None);
    };
    eval::refl_pair(kernel, &result, first)
}

/// The float literal of the precision `key` with the bits `bits`: the field
/// `x` of `from_bits(key, bits)`.
fn made<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    key: &Value,
    bits_type: IntegerType,
    bits: u128,
) -> Result<Option<Value>, Refusal> {
    let Some(from_bits) = kernel.signature.builtins().global(Known::FloatsFromBits) else {
        return Ok(None);
    };
    let Ok(bits) = u64::try_from(bits) else {
        return Ok(None);
    };
    let args = few![key.clone(), literal_value(bits_type, bits)];
    Ok(Some(Value::new(ValueKind::Global(
        from_bits,
        few![Elim::App(args), Elim::Proj(0)],
    ))))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ty(sign: Sign, width: Width) -> IntegerType {
        IntegerType { sign, width }
    }

    #[test]
    fn the_sign_operations_are_their_statements() {
        let one = u128::from(1.0f64.to_bits());
        let minus = u128::from((-1.0f64).to_bits());
        let double = Precision::Double;
        assert_eq!(sign_result(FloatOp::Negate, double, one, 0), Some(minus));
        assert_eq!(sign_result(FloatOp::Negate, double, minus, 0), Some(one));
        assert_eq!(sign_result(FloatOp::Abs, double, minus, 0), Some(one));
        assert_eq!(
            sign_result(FloatOp::Copysign, double, one, minus),
            Some(minus)
        );
    }

    #[test]
    fn saturated_is_the_value_rounded_towards_zero_in_the_range() {
        let double = Precision::Double;
        let at = |value: f64, ty| saturated(ty, double, u128::from(value.to_bits()));
        let i8 = ty(Sign::Signed, Width::W8);
        let u64 = ty(Sign::Unsigned, Width::W64);
        assert_eq!(at(-130.75, i8), -128);
        assert_eq!(at(-2.5, i8), -2);
        assert_eq!(at(f64::NAN, i8), 0);
        assert_eq!(at(f64::INFINITY, i8), 127);
        assert_eq!(at(1e300, u64), i128::from(u64::MAX));
        assert_eq!(at(5e-324, u64), 0);
        assert_eq!(at(4_503_599_627_370_497.0, u64), 4_503_599_627_370_497);
        let single = Precision::Single;
        let bits = u128::from(3.75f32.to_bits());
        assert_eq!(saturated(ty(Sign::Signed, Width::W32), single, bits), 3);
    }

    #[test]
    fn rounded_is_the_nearest_float_a_tie_to_even() {
        let double = Precision::Double;
        let single = Precision::Single;
        for n in [
            0i128,
            1,
            -1,
            3,
            1 << 53,
            (1 << 53) + 1,
            (1 << 53) + 3,
            -(1 << 63),
        ] {
            assert_eq!(rounded(double, n), u128::from((n as f64).to_bits()), "{n}");
            assert_eq!(rounded(single, n), u128::from((n as f32).to_bits()), "{n}");
        }
        let top = i128::from(u64::MAX);
        assert_eq!(rounded(single, top), u128::from((top as f32).to_bits()));
        assert_eq!(rounded(double, top), u128::from((top as f64).to_bits()));
    }
}
