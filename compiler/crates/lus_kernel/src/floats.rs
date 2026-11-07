//! Machine floats on literals (`lang.md` 2.11, 2.15).
//!
//! A float literal is the field `x` of `from_bits(p, n)`, a call of no
//! equation, with `p` a constructor of `Precision` and `n` a literal of the
//! unsigned integer type of its width. `bits_of` of it is `natural(n)`.
//!
//! An operation of `floats.lus` that gives a float or an integer, on
//! literals, reduces to that value with `.Reflexivity`. What it gives is read off
//! its statement in `floats.lus`, over the bits as a number: the sign bit
//! is the bit of weight `sign_place`, a float to an integer is `saturated`,
//! and an integer to a float is `rounded`. `.Reflexivity` is built only when the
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
    let ValueKind::Global(id, spine, ..) = value.kind() else {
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
    let ValueKind::Global(id, spine, ..) = value.kind() else {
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
    if !matches!(store.term(head), Some(Term::Global(id, _)) if id == from_bits) {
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

/// The class of the bits `b`, as `class_of` of `floats.lus` reads the
/// exponent field and the fraction field.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ClassOf {
    Nan,
    Infinite,
    Zero,
    Subnormal,
    Normal,
}

/// `class_of(precision, b)`: an exponent of zero is a zero with a fraction
/// of zero and a subnormal number with any other; one of all ones an
/// infinity with a fraction of zero and a NaN with any other.
fn class_of(precision: Precision, b: u128) -> ClassOf {
    let unsigned = b % sign_place(precision);
    let exponent = unsigned / (1u128 << fraction_bits(precision));
    let fraction = b % (1u128 << fraction_bits(precision));
    let top = (1u128 << exponent_bits(precision)) - 1;
    match (exponent, fraction) {
        (0, 0) => ClassOf::Zero,
        (0, _) => ClassOf::Subnormal,
        (e, 0) if e == top => ClassOf::Infinite,
        (e, _) if e == top => ClassOf::Nan,
        _ => ClassOf::Normal,
    }
}

/// `order_key(precision, b)`: `sign_place` and the bits below the sign
/// where the sign is clear, and `sign_place` less them where it is set.
fn order_key(precision: Precision, b: u128) -> u128 {
    let place = sign_place(precision);
    match b / place {
        0 => place + b,
        _ => place - b % place,
    }
}

/// Whether the claim of a test or a comparison holds of the bits, as
/// `floats.lus` states it: a test is an equation of `class_of` or of
/// `sign_bit`, and `Before`, `BeforeOrSame` and `Same` are `Ordered`, neither a
/// NaN, and `NaturalLess`, `NaturalLessOrEqual` or `Equal` of the two keys.
fn claim(op: FloatOp, precision: Precision, operands: &[u128]) -> Option<bool> {
    let ordered = |a: u128, b: u128| {
        class_of(precision, a) != ClassOf::Nan && class_of(precision, b) != ClassOf::Nan
    };
    let key = |b: u128| order_key(precision, b);
    Some(match (op, operands) {
        (FloatOp::IsNegative, [x]) => *x / sign_place(precision) == 1,
        (FloatOp::IsNan, [x]) => class_of(precision, *x) == ClassOf::Nan,
        (FloatOp::IsInfinite, [x]) => class_of(precision, *x) == ClassOf::Infinite,
        (FloatOp::IsZero, [x]) => class_of(precision, *x) == ClassOf::Zero,
        (FloatOp::IsSubnormal, [x]) => class_of(precision, *x) == ClassOf::Subnormal,
        (FloatOp::Less, [a, b]) => ordered(*a, *b) && key(*a) < key(*b),
        (FloatOp::LessEqual, [a, b]) => ordered(*a, *b) && key(*a) <= key(*b),
        (FloatOp::Equal, [a, b]) => ordered(*a, *b) && key(*a) == key(*b),
        (FloatOp::NotEqual, [a, b]) => !(ordered(*a, *b) && key(*a) == key(*b)),
        _ => return None,
    })
}

/// Whether the claim of the test or the comparison `operation` holds of
/// `operands`, its operands after its keys, when each is a float literal of
/// one precision (`lang.md` 2.11).
///
/// # Cost
///
/// One [`float_literal`] of each operand, one or two, then constant time.
///
/// # Mirrors
///
/// [`lus_core::float::decide`], which asks the floats of Rust.
///
/// # Called by
///
/// [`float`], [`crate::eval::hole_type`].
pub fn decided<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    op: FloatOp,
    operands: &[Value],
) -> Result<Option<bool>, Refusal> {
    if operands.len() != op.operands() {
        return Ok(None);
    }
    let mut found: Option<Precision> = None;
    let mut values = Vec::with_capacity(operands.len());
    for operand in operands {
        let Some((precision, bits)) = float_literal(kernel, operand)? else {
            return Ok(None);
        };
        if found.is_some_and(|other| other != precision) {
            return Ok(None);
        }
        found = Some(precision);
        values.push(u128::from(bits));
    }
    Ok(found.and_then(|precision| claim(op, precision, &values)))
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

/// The arithmetic of `floats.lus` over the bits of its operands, written
/// again from its definitions: the value of a finite float as a fraction,
/// `round_fraction` to the nearest, and the outcome of each operation by the
/// rules of IEEE-754. `None` where the outcome is a NaN, which no literal
/// stands for, and for any other operation.
mod arithmetic {
    use lus_core::float::{FloatOp, Precision};
    use num_bigint::{BigInt, BigUint, Sign};

    /// The constants of a precision: the bits of the fraction, of the
    /// exponent, and the bias.
    struct Format {
        fraction: u64,
        exponent: u64,
        bias: u64,
    }

    impl Format {
        fn of(precision: Precision) -> Format {
            match precision {
                Precision::Single => Format {
                    fraction: 23,
                    exponent: 8,
                    bias: 127,
                },
                Precision::Double => Format {
                    fraction: 52,
                    exponent: 11,
                    bias: 1023,
                },
            }
        }

        fn sign_place(&self) -> BigUint {
            pow2(self.exponent + self.fraction)
        }

        fn top(&self) -> u64 {
            (1u64 << self.exponent) - 1
        }

        fn point(&self) -> u64 {
            self.bias + self.fraction
        }
    }

    fn pow2(n: u64) -> BigUint {
        BigUint::from(1u32) << n
    }

    #[derive(PartialEq, Eq, Clone, Copy)]
    enum Class {
        Nan,
        Infinite,
        Zero,
        Subnormal,
        Normal,
    }

    /// The sign bit, the exponent field and the fraction field.
    fn fields(format: &Format, b: u128) -> (u64, u64, u128) {
        let sign = u64::try_from(b >> (format.exponent + format.fraction)).unwrap_or(0);
        let exponent =
            u64::try_from((b >> format.fraction) & ((1u128 << format.exponent) - 1)).unwrap_or(0);
        let fraction = b & ((1u128 << format.fraction) - 1);
        (sign, exponent, fraction)
    }

    fn class(format: &Format, b: u128) -> Class {
        let (_, exponent, fraction) = fields(format, b);
        match (exponent, fraction) {
            (0, 0) => Class::Zero,
            (0, _) => Class::Subnormal,
            (e, 0) if e == format.top() => Class::Infinite,
            (e, _) if e == format.top() => Class::Nan,
            _ => Class::Normal,
        }
    }

    fn finite(class: Class) -> bool {
        matches!(class, Class::Zero | Class::Subnormal | Class::Normal)
    }

    /// `value_top(b) / value_bottom(b)`.
    fn value(format: &Format, b: u128) -> (BigInt, BigUint) {
        let (sign, exponent, fraction) = fields(format, b);
        let significand = match exponent {
            0 => BigUint::from(fraction),
            _ => BigUint::from(fraction) + pow2(format.fraction),
        };
        let scale = exponent.max(1);
        let point = format.point();
        let digits = significand * pow2(scale.saturating_sub(point));
        let top = match sign {
            0 => BigInt::from_biguint(Sign::Plus, digits),
            _ => -BigInt::from_biguint(Sign::Plus, digits),
        };
        (top, pow2(point.saturating_sub(scale)))
    }

    fn length(n: &BigUint) -> u64 {
        n.bits()
    }

    /// The exponent field of n / d above zero, before a carry.
    fn field_of(format: &Format, n: &BigUint, d: &BigUint) -> u64 {
        let (long, short) = (length(n), length(d));
        let left = n * pow2(short.saturating_sub(long));
        let right = d * pow2(long.saturating_sub(short));
        let under = i64::from(left < right);
        let log = i64::try_from(long).unwrap_or(i64::MAX)
            - i64::try_from(short).unwrap_or(i64::MAX)
            - under;
        let field = log + i64::try_from(format.bias).unwrap_or(0);
        u64::try_from(field.max(1)).unwrap_or(1)
    }

    /// The bits below the sign of n / d above zero, to the nearest.
    fn round_magnitude(format: &Format, n: &BigUint, d: &BigUint) -> BigUint {
        let field = field_of(format, n, d);
        let point = format.point();
        let top = n * pow2(point.saturating_sub(field));
        let bottom = d * pow2(field.saturating_sub(point));
        let q = &top / &bottom;
        let r = &top % &bottom;
        let twice = &r * 2u32;
        let up = if twice > bottom {
            BigUint::from(1u32)
        } else if twice == bottom {
            &q % 2u32
        } else {
            BigUint::ZERO
        };
        let bits = BigUint::from(field - 1) * pow2(format.fraction) + q + up;
        let infinity = BigUint::from(format.top()) * pow2(format.fraction);
        if bits >= infinity { infinity } else { bits }
    }

    /// `nearest(sign, n, d)`: the zero of `sign` where n is zero.
    fn nearest(format: &Format, sign: u64, n: &BigInt, d: &BigUint) -> BigUint {
        match n.sign() {
            Sign::NoSign => BigUint::from(sign) * format.sign_place(),
            Sign::Plus => round_magnitude(format, n.magnitude(), d),
            Sign::Minus => format.sign_place() + round_magnitude(format, n.magnitude(), d),
        }
    }

    fn infinity_of(format: &Format, sign: u64) -> BigUint {
        BigUint::from(sign) * format.sign_place()
            + BigUint::from(format.top()) * pow2(format.fraction)
    }

    fn sum(format: &Format, a: u128, b: u128) -> Option<BigUint> {
        let (ca, cb) = (class(format, a), class(format, b));
        let (sa, sb) = (fields(format, a).0, fields(format, b).0);
        match (ca, cb) {
            (Class::Nan, _) | (_, Class::Nan) => None,
            (Class::Infinite, Class::Infinite) => (sa == sb).then(|| BigUint::from(a)),
            (Class::Infinite, _) => Some(BigUint::from(a)),
            (_, Class::Infinite) => Some(BigUint::from(b)),
            _ => {
                let ((ta, da), (tb, db)) = (value(format, a), value(format, b));
                let n = ta * BigInt::from(db.clone()) + tb * BigInt::from(da.clone());
                Some(nearest(format, sa * sb, &n, &(da * db)))
            }
        }
    }

    fn product(format: &Format, a: u128, b: u128) -> Option<BigUint> {
        let (ca, cb) = (class(format, a), class(format, b));
        let sign = (fields(format, a).0 + fields(format, b).0) % 2;
        match (ca, cb) {
            (Class::Nan, _) | (_, Class::Nan) => None,
            (Class::Infinite, Class::Zero) | (Class::Zero, Class::Infinite) => None,
            (Class::Infinite, _) | (_, Class::Infinite) => Some(infinity_of(format, sign)),
            _ => {
                let ((ta, da), (tb, db)) = (value(format, a), value(format, b));
                Some(nearest(format, sign, &(ta * tb), &(da * db)))
            }
        }
    }

    fn quotient(format: &Format, a: u128, b: u128) -> Option<BigUint> {
        let (ca, cb) = (class(format, a), class(format, b));
        let sign = (fields(format, a).0 + fields(format, b).0) % 2;
        match (ca, cb) {
            (Class::Nan, _) | (_, Class::Nan) => None,
            (Class::Infinite, Class::Infinite) | (Class::Zero, Class::Zero) => None,
            (Class::Infinite, _) | (_, Class::Zero) => Some(infinity_of(format, sign)),
            (_, Class::Infinite) | (Class::Zero, _) => {
                Some(BigUint::from(sign) * format.sign_place())
            }
            _ => {
                let ((ta, da), (tb, db)) = (value(format, a), value(format, b));
                let top = ta * BigInt::from(db);
                let top = match tb.sign() {
                    Sign::Minus => -top,
                    _ => top,
                };
                Some(nearest(format, sign, &top, &(da * tb.magnitude())))
            }
        }
    }

    /// The root of `x` below pow2(2k), rounded down, as `integer_square_root` computes it.
    fn isqrt(k: u64, x: &BigUint) -> BigUint {
        let mut root = BigUint::ZERO;
        for at in (0..k).rev() {
            let twice = &root * 2u32;
            let next = &twice + 1u32;
            root = if &next * &next <= (x >> (2 * at)) {
                next
            } else {
                twice
            };
        }
        root
    }

    fn root(format: &Format, a: u128) -> Option<BigUint> {
        let (sign, exponent, _) = fields(format, a);
        match class(format, a) {
            Class::Nan => None,
            Class::Zero => Some(BigUint::from(a)),
            _ if sign == 1 => None,
            Class::Infinite => Some(BigUint::from(a)),
            _ => {
                let (top, _) = value(format, a);
                let _ = top;
                let (_, _, fraction) = fields(format, a);
                let significand = match exponent {
                    0 => BigUint::from(fraction),
                    _ => BigUint::from(fraction) + pow2(format.fraction),
                };
                let p = format.fraction + 1;
                let point = i64::try_from(format.point()).unwrap_or(0);
                let e = i64::try_from(exponent.max(1)).unwrap_or(0) - point;
                let most = 2 * p - length(&significand);
                let t = most
                    - u64::try_from((e - i64::try_from(most).unwrap_or(0)).rem_euclid(2))
                        .unwrap_or(0);
                let x = &significand << t;
                let q = isqrt(p, &x);
                let rest = &x - &q * &q;
                let kept = if rest > q { &q + 1u32 } else { q };
                let f = (e - i64::try_from(t).unwrap_or(0)).div_euclid(2);
                let field = u64::try_from(f + point - 1).unwrap_or(0);
                Some(BigUint::from(field) * pow2(format.fraction) + kept)
            }
        }
    }

    fn fused(format: &Format, a: u128, b: u128, c: u128) -> Option<BigUint> {
        let (ca, cb, cc) = (class(format, a), class(format, b), class(format, c));
        let sign = (fields(format, a).0 + fields(format, b).0) % 2;
        let product = match (ca, cb) {
            (Class::Nan, _) | (_, Class::Nan) => return None,
            (Class::Infinite, Class::Zero) | (Class::Zero, Class::Infinite) => return None,
            (Class::Infinite, _) | (_, Class::Infinite) => Some(infinity_of(format, sign)),
            _ => None,
        };
        if cc == Class::Nan {
            return None;
        }
        if let Some(infinite) = product {
            let infinite = u128::try_from(infinite).ok()?;
            return sum(format, infinite, c);
        }
        if cc == Class::Infinite {
            return Some(BigUint::from(c));
        }
        debug_assert!(finite(ca) && finite(cb) && finite(cc));
        let ((ta, da), (tb, db), (tc, dc)) = (value(format, a), value(format, b), value(format, c));
        let n = &ta * &tb * BigInt::from(dc.clone()) + tc * BigInt::from(&da * &db);
        let sc = fields(format, c).0;
        Some(nearest(format, sign * sc, &n, &(da * db * dc)))
    }

    /// The bits an operation of arithmetic gives of these operands.
    ///
    /// # Cost
    ///
    /// One rounding of the exact result, on integers of a few hundred bits at
    /// most: constant for each precision.
    pub fn outcome(op: FloatOp, precision: Precision, operands: &[u128]) -> Option<u128> {
        let format = Format::of(precision);
        let flip = |b: u128| b ^ (1u128 << (format.exponent + format.fraction));
        let bits = match (op, operands) {
            (FloatOp::Sum, [a, b]) => sum(&format, *a, *b),
            (FloatOp::Difference, [a, b]) => sum(&format, *a, flip(*b)),
            (FloatOp::Product, [a, b]) => product(&format, *a, *b),
            (FloatOp::Quotient, [a, b]) => quotient(&format, *a, *b),
            (FloatOp::SquareRoot, [a]) => root(&format, *a),
            (FloatOp::FusedMultiplyAdd, [a, b, c]) => fused(&format, *a, *b, *c),
            _ => None,
        }?;
        u128::try_from(bits).ok()
    }

    /// `converted_outcome(from, to, b)` of `floats.lus`, as bits: a NaN has
    /// none, an infinity is the infinity of its sign at `to`, and any other
    /// float the nearest of its value at `to`.
    ///
    /// # Cost
    ///
    /// One rounding of the value, on integers of a few hundred bits at most:
    /// constant for each pair of precisions.
    pub fn converted(from: Precision, to: Precision, b: u128) -> Option<u128> {
        let (source, target) = (Format::of(from), Format::of(to));
        let sign = fields(&source, b).0;
        let bits = match class(&source, b) {
            Class::Nan => return None,
            Class::Infinite => infinity_of(&target, sign),
            _ => {
                let (top, bottom) = value(&source, b);
                nearest(&target, sign, &top, &bottom)
            }
        };
        u128::try_from(bits).ok()
    }
}

/// The operation `operation`, the extern `id`, on `arguments`: on float literals, and
/// on an integer literal for `from_integer`, the float or the integer it
/// gives with `.Reflexivity`. A float it gives is `from_bits(p, n).x` of its bits.
/// A test or a comparison is `.Yes` or `.No` of its `Decision`: a test that holds
/// with `.Reflexivity`, built only when the two sides of its equation convert, and
/// any other answer with the decided hole of `Builtins.equations` for it,
/// applied to the keys and the operands, which typing accepts on literals
/// that satisfy it only. `from_bits` has no equation.
///
/// # Cost
///
/// Reads each operand, one or two, with [`float_literal`], once each.
/// `to_integer` reads its two keys with [`crate::integers::keys_type`], two
/// [`whnf`], and one operand. `from_integer` reads one key with
/// [`precision_of`] and one literal with [`literal`], and `to_precision` one
/// key with [`precision_of`] and one operand. The arithmetic is on
/// `u128` and has no loop, so it takes constant time.
///
/// Then it asks [`crate::eval::result_type`] once, which evaluates the type of
/// the extern, opens it at `arguments` and puts the result in weak head normal form,
/// and builds `.Reflexivity` with [`crate::eval::refl_pair`], which converts the two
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
    if let Some(at) = op.decided() {
        let Some(holds) = decided(kernel, op, &operands)? else {
            return Ok(None);
        };
        let Some(result) = eval::result_type(kernel, id, args)? else {
            return Ok(None);
        };
        let equations = kernel.signature.builtins().equations();
        let hole = match (holds, op.comparison()) {
            (true, None) => return eval::decide_same(kernel, &result),
            (true, Some(at)) => equations.float_yes.get(at).copied().flatten(),
            (false, _) => equations.float_no.get(at).copied().flatten(),
        };
        let applied = args.get(..op.keys() + op.operands()).map(<[Value]>::to_vec);
        let proof = match (hole, applied) {
            (Some(hole), Some(applied)) => Some(Value::new(ValueKind::Decided(
                hole,
                few![Elim::App(applied.into())],
            ))),
            _ => None,
        };
        return eval::decide(kernel, &result, holds, proof);
    }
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
        FloatOp::ToPrecision => {
            let (Some(key), [x]) = (args.get(1), operands.as_slice()) else {
                return Ok(None);
            };
            let Some(to) = precision_of(kernel, key)? else {
                return Ok(None);
            };
            let Some((from, bits)) = float_literal(kernel, x)? else {
                return Ok(None);
            };
            let Some(bits) = arithmetic::converted(from, to, u128::from(bits)) else {
                return Ok(None);
            };
            let bits_type = IntegerType {
                sign: Sign::Unsigned,
                width: width(to),
            };
            let Some(made) = made(kernel, key, bits_type, bits)? else {
                return Ok(None);
            };
            made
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
        FloatOp::Sum
        | FloatOp::Difference
        | FloatOp::Product
        | FloatOp::Quotient
        | FloatOp::SquareRoot
        | FloatOp::FusedMultiplyAdd => {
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
            let (Some(precision), Some(key)) = (found, args.first()) else {
                return Ok(None);
            };
            let Some(bits) = arithmetic::outcome(op, precision, &values) else {
                return Ok(None);
            };
            let bits_type = IntegerType {
                sign: Sign::Unsigned,
                width: width(precision),
            };
            let Some(made) = made(kernel, key, bits_type, bits)? else {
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
        None,
    ))))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The bits Rust's floats give, or `None` for a NaN.
    fn host(op: FloatOp, values: &[f64]) -> Option<u128> {
        let at = |i: usize| values.get(i).copied().unwrap_or(0.0);
        let found = match op {
            FloatOp::Sum => at(0) + at(1),
            FloatOp::Difference => at(0) - at(1),
            FloatOp::Product => at(0) * at(1),
            FloatOp::Quotient => at(0) / at(1),
            FloatOp::SquareRoot => at(0).sqrt(),
            _ => at(0).mul_add(at(1), at(2)),
        };
        (!found.is_nan()).then(|| u128::from(found.to_bits()))
    }

    #[test]
    fn the_arithmetic_rounds_as_the_floats_of_the_host() {
        let samples = [
            0.0f64,
            -0.0,
            1.0,
            -1.5,
            0.1,
            0.2,
            3.0,
            1e308,
            -1e308,
            f64::MAX,
            f64::MIN_POSITIVE,
            5e-324,
            -5e-324,
            2.5e-310,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            9_007_199_254_740_993.0,
        ];
        let bits = |x: f64| u128::from(x.to_bits());
        for &a in &samples {
            let unary = arithmetic::outcome(FloatOp::SquareRoot, Precision::Double, &[bits(a)]);
            assert_eq!(unary, host(FloatOp::SquareRoot, &[a]), "sqrt {a}");
            for &b in &samples {
                for op in [
                    FloatOp::Sum,
                    FloatOp::Difference,
                    FloatOp::Product,
                    FloatOp::Quotient,
                ] {
                    let found = arithmetic::outcome(op, Precision::Double, &[bits(a), bits(b)]);
                    assert_eq!(found, host(op, &[a, b]), "{op:?} {a} {b}");
                }
                for &c in &samples[..8] {
                    let found = arithmetic::outcome(
                        FloatOp::FusedMultiplyAdd,
                        Precision::Double,
                        &[bits(a), bits(b), bits(c)],
                    );
                    assert_eq!(
                        found,
                        host(FloatOp::FusedMultiplyAdd, &[a, b, c]),
                        "fma {a} {b} {c}"
                    );
                }
            }
        }
        // The single precision, on a tie and on an overflow.
        let single = |x: f32| u128::from(x.to_bits());
        let found = arithmetic::outcome(
            FloatOp::Sum,
            Precision::Single,
            &[single(16_777_216.0), single(1.0)],
        );
        assert_eq!(found, Some(single(16_777_216.0)));
        let found = arithmetic::outcome(
            FloatOp::Product,
            Precision::Single,
            &[single(f32::MAX), single(2.0)],
        );
        assert_eq!(found, Some(single(f32::INFINITY)));
    }

    fn ty(sign: Sign, width: Width) -> IntegerType {
        IntegerType { sign, width }
    }

    #[test]
    fn a_conversion_is_the_nearest_float_of_the_host() {
        let doubles = [
            0.0,
            -0.0,
            0.1,
            -1.5,
            1e300,
            -1e-300,
            f64::from(f32::MAX) * (1.0 + f64::EPSILON),
            f64::from(f32::from_bits(1)) * 0.5,
            f64::MIN_POSITIVE,
            f64::INFINITY,
            f64::NEG_INFINITY,
        ];
        for x in doubles {
            let narrowed = arithmetic::converted(
                Precision::Double,
                Precision::Single,
                u128::from(x.to_bits()),
            );
            assert_eq!(narrowed, Some(u128::from((x as f32).to_bits())), "{x}");
            let kept = arithmetic::converted(
                Precision::Double,
                Precision::Double,
                u128::from(x.to_bits()),
            );
            assert_eq!(kept, Some(u128::from(x.to_bits())), "{x}");
        }
        let singles = [
            0.0f32,
            -0.0,
            0.1,
            f32::from_bits(1),
            f32::MAX,
            f32::NEG_INFINITY,
        ];
        for x in singles {
            let widened = arithmetic::converted(
                Precision::Single,
                Precision::Double,
                u128::from(x.to_bits()),
            );
            assert_eq!(widened, Some(u128::from(f64::from(x).to_bits())), "{x}");
        }
        let nan = u128::from(f64::NAN.to_bits());
        assert_eq!(
            arithmetic::converted(Precision::Double, Precision::Single, nan),
            None
        );
    }

    #[test]
    fn a_claim_over_the_bits_is_the_answer_of_the_host() {
        let values = [
            0.0,
            -0.0,
            1.0,
            -1.0,
            0.5,
            f64::MIN_POSITIVE,
            f64::from_bits(1),
            -f64::from_bits(1),
            f64::MAX,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            -f64::NAN,
        ];
        for a in values {
            let bits = u128::from(a.to_bits());
            let test = |op| claim(op, Precision::Double, &[bits]);
            assert_eq!(test(FloatOp::IsNegative), Some(a.is_sign_negative()), "{a}");
            assert_eq!(test(FloatOp::IsNan), Some(a.is_nan()), "{a}");
            assert_eq!(test(FloatOp::IsInfinite), Some(a.is_infinite()), "{a}");
            assert_eq!(test(FloatOp::IsZero), Some(a == 0.0), "{a}");
            assert_eq!(test(FloatOp::IsSubnormal), Some(a.is_subnormal()), "{a}");
            for b in values {
                let pair = [bits, u128::from(b.to_bits())];
                let compare = |op| claim(op, Precision::Double, &pair);
                assert_eq!(compare(FloatOp::Less), Some(a < b), "{a} < {b}");
                assert_eq!(compare(FloatOp::LessEqual), Some(a <= b), "{a} <= {b}");
                assert_eq!(compare(FloatOp::Equal), Some(a == b), "{a} == {b}");
                assert_eq!(compare(FloatOp::NotEqual), Some(a != b), "{a} != {b}");
            }
        }
        let single = u128::from(f32::from_bits(1).to_bits());
        assert_eq!(
            claim(FloatOp::IsSubnormal, Precision::Single, &[single]),
            Some(true)
        );
        assert_eq!(claim(FloatOp::Sum, Precision::Double, &[0, 0]), None);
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
