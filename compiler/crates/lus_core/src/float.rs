//! The float types of the machine (`lang.md` 2.11): `f32` and `f64`, the
//! two instances of the declared former `Float` of `floats.lus` at a closed
//! precision.
//!
//! A float is its bits. A float literal is `from_bits(p, n).x` with `n` an
//! integer literal: the call has no rule, so it stays as it is, and the
//! field `x` of it is the literal. `bits_of` of one is `natural(n)`, and an
//! operation of `floats.lus` that gives a float or an integer computes on
//! literals (`lang.md` 2.15). What each gives is computed here with the
//! floats of Rust, which are those of IEEE-754 that LLVM states.

use crate::error::CoreError;
use crate::eval::{Cx, force_at};
use crate::integer::{IntegerType, Sign, Width};
use crate::library::Known;
use crate::signature::Builtins;
use crate::value::{Elim, Head, Value};

/// The precision of a float type.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Precision {
    /// `.Single`: binary32, `f32`.
    Single,
    /// `.Double`: binary64, `f64`.
    Double,
}

impl Precision {
    /// The two precisions, in the order `Builtins` holds their constructors.
    pub const ALL: [Precision; 2] = [Precision::Single, Precision::Double];

    /// The width of the bits: `width_of(precision)` of `floats.lus`.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn width(self) -> Width {
        match self {
            Precision::Single => Width::W32,
            Precision::Double => Width::W64,
        }
    }

    /// The unsigned integer type of the same bits.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn bits_type(self) -> IntegerType {
        IntegerType {
            sign: Sign::Unsigned,
            width: self.width(),
        }
    }

    /// The name of its constructor in `floats.lus`.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn name(self) -> &'static str {
        match self {
            Precision::Single => "Single",
            Precision::Double => "Double",
        }
    }
}

/// An operation of `floats.lus` that runs (`lang.md` 2.11). Each is one
/// instruction or intrinsic of LLVM (section 5).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FloatOp {
    /// `to_bits(x)`: the unsigned integer of the same bits.
    ToBits,
    /// `from_bits(bits)`: the float of the same bits.
    FromBits,
    /// `negation(x)`: the sign bit flipped.
    Negate,
    /// `absolute(x)`: the sign bit cleared.
    Abs,
    /// `copy_sign(x, y)`: `x` with the sign bit of `y`.
    Copysign,
    /// `is_negative(x)`: whether the sign bit is set.
    IsNegative,
    /// `is_nan(x)`.
    IsNan,
    /// `is_infinite(x)`.
    IsInfinite,
    /// `is_zero(x)`.
    IsZero,
    /// `is_subnormal(x)`.
    IsSubnormal,
    /// `less(a, b)`: `a < b`, false where either is a NaN.
    Less,
    /// `less_equal(a, b)`: `a <= b`, false where either is a NaN.
    LessEqual,
    /// `equal(a, b)`: `a == b`, false where either is a NaN.
    Equal,
    /// `not_equal(a, b)`: `a != b`, true where either is a NaN.
    NotEqual,
    /// `to_integer(x)`: rounded towards zero, saturated, a NaN zero.
    ToInteger,
    /// `from_integer(n)`: the nearest float, a tie to the even one.
    FromInteger,
    /// `sum(a, b)`: `fadd`.
    Sum,
    /// `difference(a, b)`: `fsub`.
    Difference,
    /// `product(a, b)`: `fmul`.
    Product,
    /// `quotient(a, b)`: `fdiv`.
    Quotient,
    /// `square_root(x)`: `llvm.sqrt`.
    SquareRoot,
    /// `fused_multiply_add(a, b, c)`: `llvm.fma`, `a * b + c` rounded once.
    FusedMultiplyAdd,
    /// `to_precision(x)`: `fpext` or `fptrunc`, or nothing to the precision
    /// of `x`.
    ToPrecision,
}

impl FloatOp {
    /// Every operation, in the order of [`Known::FLOATS`].
    pub const ALL: [FloatOp; 23] = [
        FloatOp::ToBits,
        FloatOp::FromBits,
        FloatOp::Negate,
        FloatOp::Abs,
        FloatOp::Copysign,
        FloatOp::IsNegative,
        FloatOp::IsNan,
        FloatOp::IsInfinite,
        FloatOp::IsZero,
        FloatOp::IsSubnormal,
        FloatOp::Less,
        FloatOp::LessEqual,
        FloatOp::Equal,
        FloatOp::NotEqual,
        FloatOp::ToInteger,
        FloatOp::FromInteger,
        FloatOp::Sum,
        FloatOp::Difference,
        FloatOp::Product,
        FloatOp::Quotient,
        FloatOp::SquareRoot,
        FloatOp::FusedMultiplyAdd,
        FloatOp::ToPrecision,
    ];

    /// The tests and the comparisons: each gives a `Decision`, which on literals
    /// is `.Yes` or `.No` with its proof (`lang.md` 2.15). The order is that
    /// of `Equations::float_no`.
    pub const DECIDED: [FloatOp; 9] = [
        FloatOp::IsNegative,
        FloatOp::IsNan,
        FloatOp::IsInfinite,
        FloatOp::IsZero,
        FloatOp::IsSubnormal,
        FloatOp::Less,
        FloatOp::LessEqual,
        FloatOp::Equal,
        FloatOp::NotEqual,
    ];

    /// The comparisons, in the order of `Equations::float_yes`. A test
    /// claims an equation, so its `.Yes` holds `.Reflexivity` and no proof of its
    /// own.
    pub const COMPARISONS: [FloatOp; 4] = [
        FloatOp::Less,
        FloatOp::LessEqual,
        FloatOp::Equal,
        FloatOp::NotEqual,
    ];

    /// Its place in [`FloatOp::DECIDED`], when it is a test or a comparison.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn decided(self) -> Option<usize> {
        FloatOp::DECIDED.iter().position(|op| *op == self)
    }

    /// Its place in [`FloatOp::COMPARISONS`], when it is a comparison.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn comparison(self) -> Option<usize> {
        FloatOp::COMPARISONS.iter().position(|op| *op == self)
    }

    /// Its extern in `floats.lus`, in the table of the library.
    pub fn known(self) -> Known {
        let at = FloatOp::ALL.iter().position(|op| *op == self);
        Known::FLOATS[at.unwrap_or(0)]
    }

    /// How many keys it takes before its operands: the precision, and the
    /// sign and the width of the integer of a conversion.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn keys(self) -> usize {
        match self {
            FloatOp::ToInteger | FloatOp::FromInteger => 3,
            FloatOp::ToPrecision => 2,
            _ => 1,
        }
    }

    /// How many operands it takes after its keys.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn operands(self) -> usize {
        match self {
            FloatOp::Copysign
            | FloatOp::Less
            | FloatOp::LessEqual
            | FloatOp::Equal
            | FloatOp::NotEqual
            | FloatOp::Sum
            | FloatOp::Difference
            | FloatOp::Product
            | FloatOp::Quotient => 2,
            FloatOp::FusedMultiplyAdd => 3,
            _ => 1,
        }
    }
}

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
/// Copies the whole [`crate::signature::Builtins`] table, then one [`force_at`]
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
/// Copies the whole [`crate::signature::Builtins`] table and makes one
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
    let Value::Ctor(ctor, args) = value else {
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
/// Copies the whole [`crate::signature::Builtins`] table, then one [`force_at`]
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
/// `crate::check::closed::Walk::app`, `crate::check::usage::Walk::length_field_counts_items`.
pub fn is_literal_term<'r>(cx: &Cx<'r>, term: crate::ids::TermId) -> bool {
    use crate::term::Term;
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
                Some(Term::Ctor(ctor)) if precisions.contains(&Some(ctor))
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

/// Whether the claim of a test or a comparison holds of floats of these
/// bits, as the instruction answers: the sign bit, the class, and the order
/// of IEEE-754, where each comparison with a NaN is false and -0.0 equals
/// +0.0 (`lang.md` 2.11). `None` for any other operation, or for operands
/// of another count.
///
/// # Cost
///
/// Constant time: one test or one comparison of the floats of Rust.
///
/// # Mirrors
///
/// `lus_kernel::floats::decided` checks this again: which claim of a test or
/// a comparison holds of two float literals (`lang.md` 2.11).
///
/// # Called by
///
/// `crate::eval::float_call`.
pub fn decide(op: FloatOp, precision: Precision, operands: &[u64]) -> Option<bool> {
    let at = |i: usize| operands.get(i).map(|bits| widened(precision, *bits));
    let sign = |i: usize| operands.get(i).map(|bits| bits & sign_mask(precision) != 0);
    // A float of `f32` widens to `f64` with no rounding, so its class, its
    // sign and its order are those of the widened one; a subnormal `f32` is
    // a normal `f64`, so its class is read at its own precision.
    let subnormal = |i: usize| -> Option<bool> {
        let bits = *operands.get(i)?;
        Some(match precision {
            Precision::Single => f32::from_bits(u32::try_from(bits).ok()?).is_subnormal(),
            Precision::Double => f64::from_bits(bits).is_subnormal(),
        })
    };
    if operands.len() != op.operands() {
        return None;
    }
    Some(match op {
        FloatOp::IsNegative => sign(0)?,
        FloatOp::IsNan => at(0)?.is_nan(),
        FloatOp::IsInfinite => at(0)?.is_infinite(),
        FloatOp::IsZero => at(0)? == 0.0,
        FloatOp::IsSubnormal => subnormal(0)?,
        FloatOp::Less => at(0)? < at(1)?,
        FloatOp::LessEqual => at(0)? <= at(1)?,
        FloatOp::Equal => at(0)? == at(1)?,
        FloatOp::NotEqual => at(0)? != at(1)?,
        _ => return None,
    })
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
    fn a_test_and_a_comparison_on_literals_are_those_of_ieee_754() {
        let bits = |x: f64| x.to_bits();
        let nan = 0x7ff8_0000_0000_0001u64;
        let decide = |op, operands: &[u64]| decide(op, DOUBLE, operands);
        assert_eq!(decide(FloatOp::Less, &[bits(1.0), bits(2.0)]), Some(true));
        assert_eq!(decide(FloatOp::Less, &[bits(2.0), bits(2.0)]), Some(false));
        assert_eq!(
            decide(FloatOp::LessEqual, &[bits(2.0), bits(2.0)]),
            Some(true)
        );
        // -0.0 and +0.0 are equal, and nothing is in order with a NaN.
        assert_eq!(decide(FloatOp::Equal, &[bits(-0.0), bits(0.0)]), Some(true));
        assert_eq!(decide(FloatOp::Equal, &[nan, nan]), Some(false));
        assert_eq!(decide(FloatOp::LessEqual, &[nan, bits(1.0)]), Some(false));
        assert_eq!(decide(FloatOp::IsNegative, &[bits(-0.0)]), Some(true));
        assert_eq!(decide(FloatOp::IsNegative, &[nan | 1 << 63]), Some(true));
        assert_eq!(decide(FloatOp::IsNan, &[nan]), Some(true));
        assert_eq!(
            decide(FloatOp::IsInfinite, &[bits(f64::INFINITY)]),
            Some(true)
        );
        assert_eq!(decide(FloatOp::IsZero, &[bits(-0.0)]), Some(true));
        assert_eq!(decide(FloatOp::IsSubnormal, &[1]), Some(true));
        assert_eq!(decide(FloatOp::IsSubnormal, &[bits(1.0)]), Some(false));
        // The least subnormal `f32` widens to a normal `f64`: its class is
        // read at its own precision.
        assert_eq!(decide_single(FloatOp::IsSubnormal, &[1]), Some(true));
        assert_eq!(decide(FloatOp::Sum, &[bits(1.0), bits(1.0)]), None);
        assert_eq!(decide(FloatOp::Less, &[bits(1.0)]), None);
        assert_eq!(decide(FloatOp::NotEqual, &[nan, nan]), Some(true));
        assert_eq!(
            decide(FloatOp::NotEqual, &[bits(-0.0), bits(0.0)]),
            Some(false)
        );
    }

    fn decide_single(op: FloatOp, operands: &[u64]) -> Option<bool> {
        decide(op, SINGLE, operands)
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
