//! What the instructions on integers compute, on the bits of their operands.
//!
//! An integer of the runtime IR is its bits, with nothing set above its
//! width, and the instruction says whether they are read as an unsigned or
//! as a signed number (`lang.md` 2.11 and 2.12). The interpreter computes
//! with these functions, each on the number its operands are, so that what
//! it gives is said once and apart from how the emitter writes it.

use super::{CheckedOp, Compare, IntOp, Ty, UnaryOp, WideOp, Wrap};

/// Why an instruction on integers has no result: the proof its operation
/// owes did not hold (`lang.md` 2.12).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NoResult {
    /// A division or a remainder by zero.
    DivisionByZero,
    /// The lowest signed number divided by -1: the quotient does not fit.
    QuotientDoesNotFit,
    /// A shift by the width or more.
    ShiftPastTheWidth,
    /// A carry or a borrow that is neither 0 nor 1.
    CarryPastOne,
}

impl std::fmt::Display for NoResult {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str(match self {
            NoResult::DivisionByZero => "a division by zero",
            NoResult::QuotientDoesNotFit => "a quotient that does not fit its type",
            NoResult::ShiftPastTheWidth => "a shift by the width of its type or more",
            NoResult::CarryPastOne => "a carry or a borrow that is neither 0 nor 1",
        })
    }
}

/// The width of an integer type. A type that is no integer reads as 64
/// bits: the verifier refuses an instruction on integers that names one.
pub fn width(ty: Ty) -> u32 {
    ty.bits().unwrap_or(64)
}

/// The bits a type has: ones up to its width.
pub fn mask(ty: Ty) -> u64 {
    match width(ty) {
        64 => u64::MAX,
        bits => (1u64 << bits) - 1,
    }
}

/// The number the bits of an integer are, read unsigned or signed.
pub fn number(ty: Ty, signed: bool, bits: u64) -> i128 {
    let bits = bits & mask(ty);
    if !signed {
        return i128::from(bits);
    }
    let unused = 64 - width(ty);
    // The sign of the type is brought up to the sign of the word and back.
    i128::from(((bits << unused) as i64) >> unused)
}

/// The lowest and the highest number of a type, read unsigned or signed.
pub fn range(ty: Ty, signed: bool) -> (i128, i128) {
    let bits = width(ty);
    if signed {
        let half = 1i128 << (bits - 1);
        (-half, half - 1)
    } else {
        (0, (1i128 << bits) - 1)
    }
}

/// The bits of a number at a type: the number modulo two to the width.
pub fn bits_of(ty: Ty, value: i128) -> u64 {
    (value as u64) & mask(ty)
}

/// The number, when the type has it.
fn fitting(ty: Ty, signed: bool, value: i128) -> Option<u64> {
    let (low, high) = range(ty, signed);
    (low <= value && value <= high).then(|| bits_of(ty, value))
}

/// The quotient or the remainder of two signed numbers, as the machine
/// gives them: rounded towards zero, the remainder with the sign of `a`.
fn signed_division(ty: Ty, a: u64, b: u64, remainder: bool) -> Result<u64, NoResult> {
    let (x, y) = (number(ty, true, a), number(ty, true, b));
    if y == 0 {
        return Err(NoResult::DivisionByZero);
    }
    if x == range(ty, true).0 && y == -1 {
        return Err(NoResult::QuotientDoesNotFit);
    }
    Ok(bits_of(ty, if remainder { x % y } else { x / y }))
}

/// The quotient or the remainder of two unsigned numbers.
fn unsigned_division(ty: Ty, a: u64, b: u64, remainder: bool) -> Result<u64, NoResult> {
    let (x, y) = (a & mask(ty), b & mask(ty));
    if y == 0 {
        return Err(NoResult::DivisionByZero);
    }
    Ok(if remainder { x % y } else { x / y })
}

/// How far a shift goes, when it is below the width.
fn shift(ty: Ty, b: u64) -> Result<u32, NoResult> {
    match u32::try_from(b & mask(ty)) {
        Ok(by) if by < width(ty) => Ok(by),
        _ => Err(NoResult::ShiftPastTheWidth),
    }
}

/// What an [`IntOp`] gives of two integers of a type, as bits. An `add`, a
/// `truncated_difference` and a `mul` give the value modulo two to the width whatever a
/// proof said; [`wraps`] says whether that proof held.
pub fn int_op(op: IntOp, ty: Ty, a: u64, b: u64) -> Result<u64, NoResult> {
    let (x, y) = (a & mask(ty), b & mask(ty));
    Ok(match op {
        IntOp::Add(_) => x.wrapping_add(y) & mask(ty),
        IntOp::Sub(_) => x.wrapping_sub(y) & mask(ty),
        IntOp::Mul(_) => x.wrapping_mul(y) & mask(ty),
        IntOp::DivUnsigned => unsigned_division(ty, a, b, false)?,
        IntOp::RemUnsigned => unsigned_division(ty, a, b, true)?,
        IntOp::DivSigned => signed_division(ty, a, b, false)?,
        IntOp::RemSigned => signed_division(ty, a, b, true)?,
        IntOp::And => x & y,
        IntOp::Or => x | y,
        IntOp::Xor => x ^ y,
        IntOp::ShiftLeft => (x << shift(ty, b)?) & mask(ty),
        IntOp::ShiftRightLogical => x >> shift(ty, b)?,
        IntOp::ShiftRightArithmetic => {
            let by = shift(ty, b)?;
            bits_of(ty, number(ty, true, a) >> by)
        }
        IntOp::MinUnsigned => x.min(y),
        IntOp::MaxUnsigned => x.max(y),
        IntOp::MinSigned | IntOp::MaxSigned => {
            let lesser = number(ty, true, a) <= number(ty, true, b);
            match lesser == (op == IntOp::MinSigned) {
                true => x,
                false => y,
            }
        }
        IntOp::RotateLeft | IntOp::RotateRight => {
            // The count is read unsigned, modulo the width.
            let bits = width(ty);
            let by = u32::try_from(y % u64::from(bits)).unwrap_or(0);
            let left = match op {
                IntOp::RotateLeft => by,
                _ => (bits - by) % bits,
            };
            let turned = (u128::from(x) << left) | (u128::from(x) >> (bits - left));
            u64::try_from(turned & u128::from(mask(ty))).unwrap_or(0)
        }
    })
}

/// What a [`UnaryOp`] gives of an integer of a type, as bits.
pub fn unary(op: UnaryOp, ty: Ty, a: u64) -> u64 {
    let x = a & mask(ty);
    // The bits stand at the bottom of the word, with zeros above the width.
    let unused = 64 - width(ty);
    match op {
        UnaryOp::Not => !x & mask(ty),
        UnaryOp::Popcount => u64::from(x.count_ones()),
        UnaryOp::LeadingZeros => u64::from(x.leading_zeros() - unused),
        UnaryOp::TrailingZeros => u64::from(x.trailing_zeros().min(width(ty))),
        UnaryOp::SwapBytes => x.swap_bytes() >> unused,
        UnaryOp::ReverseBits => x.reverse_bits() >> unused,
    }
}

/// What a [`WideOp`] gives of unsigned integers of a type: the low word and
/// the high word, the carry out or the borrow out.
pub fn wide(op: WideOp, ty: Ty, a: u64, b: u64, carry: u64) -> Result<(u64, u64), NoResult> {
    let (x, y, c) = (
        u128::from(a & mask(ty)),
        u128::from(b & mask(ty)),
        u128::from(carry & mask(ty)),
    );
    if op != WideOp::MulWide && c > 1 {
        return Err(NoResult::CarryPastOne);
    }
    let bits = width(ty);
    let low = |whole: u128| u64::try_from(whole & u128::from(mask(ty))).unwrap_or(0);
    let high = |whole: u128| u64::try_from(whole >> bits).unwrap_or(0);
    Ok(match op {
        WideOp::MulWide => (low(x * y), high(x * y)),
        WideOp::AddCarry => (low(x + y + c), high(x + y + c)),
        // Below zero the difference borrows one past the width.
        WideOp::SubBorrow => {
            let borrows = x < y + c;
            let whole = (x + (u128::from(borrows) << bits)) - (y + c);
            (low(whole), u64::from(borrows))
        }
    })
}

/// True when an `add`, a `truncated_difference` or a `mul` that a proof says does not wrap
/// wraps all the same.
pub fn wraps(op: IntOp, ty: Ty, a: u64, b: u64) -> bool {
    let wrap = match op {
        IntOp::Add(wrap) | IntOp::Sub(wrap) | IntOp::Mul(wrap) => wrap,
        _ => return false,
    };
    let signed = match wrap {
        Wrap::May => return false,
        Wrap::NotUnsigned => false,
        Wrap::NotSigned => true,
    };
    let (x, y) = (number(ty, signed, a), number(ty, signed, b));
    // The product of two words is past what 128 bits hold, and then it
    // fits no type.
    let exact = match op {
        IntOp::Add(_) => x.checked_add(y),
        IntOp::Sub(_) => x.checked_sub(y),
        _ => x.checked_mul(y),
    };
    exact.and_then(|exact| fitting(ty, signed, exact)).is_none()
}

/// What a [`CheckedOp`] gives of two integers of a type, or `None` where
/// the operation owes what its operands do not give (`lang.md` 2.11).
pub fn checked(op: CheckedOp, signed: bool, ty: Ty, a: u64, b: u64) -> Option<u64> {
    let (x, y) = (number(ty, signed, a), number(ty, signed, b));
    match op {
        CheckedOp::Add => fitting(ty, signed, x.checked_add(y)?),
        CheckedOp::Sub => fitting(ty, signed, x.checked_sub(y)?),
        CheckedOp::Mul => fitting(ty, signed, x.checked_mul(y)?),
        CheckedOp::Div if signed => signed_division(ty, a, b, false).ok(),
        CheckedOp::Div => unsigned_division(ty, a, b, false).ok(),
        CheckedOp::Rem if signed => signed_division(ty, a, b, true).ok(),
        CheckedOp::Rem => unsigned_division(ty, a, b, true).ok(),
        CheckedOp::ShiftLeft => int_op(IntOp::ShiftLeft, ty, a, b).ok(),
        CheckedOp::ShiftRight if signed => int_op(IntOp::ShiftRightArithmetic, ty, a, b).ok(),
        CheckedOp::ShiftRight => int_op(IntOp::ShiftRightLogical, ty, a, b).ok(),
    }
}

/// What a [`Compare`] says of two integers of a type.
pub fn compare(op: Compare, ty: Ty, a: u64, b: u64) -> bool {
    match op {
        Compare::LessUnsigned => number(ty, false, a) < number(ty, false, b),
        Compare::LessSigned => number(ty, true, a) < number(ty, true, b),
        Compare::LessEqualUnsigned => number(ty, false, a) <= number(ty, false, b),
        Compare::LessEqualSigned => number(ty, true, a) <= number(ty, true, b),
        Compare::Equal => a & mask(ty) == b & mask(ty),
        Compare::NotEqual => a & mask(ty) != b & mask(ty),
    }
}

/// The bits of an integer at another width: cut from above, or extended
/// with zeroes or with the sign of the source.
pub fn convert(from: Ty, signed: bool, to: Ty, a: u64) -> u64 {
    bits_of(to, number(from, signed, a))
}

/// The number an integer is, at another type, when that type has it.
pub fn convert_checked(
    from: Ty,
    from_signed: bool,
    to: Ty,
    to_signed: bool,
    a: u64,
) -> Option<u64> {
    fitting(to, to_signed, number(from, from_signed, a))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_number_is_read_by_the_sign_of_the_instruction() {
        assert_eq!(number(Ty::I8, false, 0xff), 255);
        assert_eq!(number(Ty::I8, true, 0xff), -1);
        assert_eq!(number(Ty::I16, true, 0x8000), -32768);
        assert_eq!(number(Ty::I32, true, 0x7fff_ffff), 2_147_483_647);
        assert_eq!(number(Ty::I64, true, u64::MAX), -1);
        assert_eq!(number(Ty::I64, false, u64::MAX), i128::from(u64::MAX));
        assert_eq!(bits_of(Ty::I8, -1), 0xff);
        assert_eq!(bits_of(Ty::I64, -1), u64::MAX);
    }

    #[test]
    fn each_comparison_reads_the_sign_of_the_instruction() {
        // 0xff is 255 unsigned and -1 signed.
        let (minus, one) = (0xff, 1);
        assert!(compare(Compare::LessSigned, Ty::I8, minus, one));
        assert!(!compare(Compare::LessUnsigned, Ty::I8, minus, one));
        assert!(compare(Compare::LessEqualSigned, Ty::I8, minus, minus));
        assert!(!compare(Compare::LessEqualUnsigned, Ty::I8, minus, one));
        assert!(compare(Compare::NotEqual, Ty::I8, minus, one));
        assert!(!compare(Compare::NotEqual, Ty::I8, one, one));
        for op in Compare::ALL {
            assert_eq!(Compare::of_text(op.text()), Some(op));
        }
    }

    #[test]
    fn the_wrapping_forms_give_the_value_modulo_the_width() {
        assert_eq!(int_op(IntOp::Add(Wrap::May), Ty::I8, 200, 100), Ok(44));
        assert_eq!(int_op(IntOp::Sub(Wrap::May), Ty::I16, 0, 1), Ok(0xffff));
        assert_eq!(
            int_op(IntOp::Mul(Wrap::May), Ty::I32, 0x1_0000, 0x1_0000),
            Ok(0)
        );
        assert!(wraps(IntOp::Add(Wrap::NotUnsigned), Ty::I8, 200, 100));
        assert!(!wraps(IntOp::Add(Wrap::NotUnsigned), Ty::I8, 200, 55));
        // 100 + 100 fits an unsigned byte and no signed one.
        assert!(wraps(IntOp::Add(Wrap::NotSigned), Ty::I8, 100, 100));
        assert!(!wraps(IntOp::Add(Wrap::NotUnsigned), Ty::I8, 100, 100));
        assert!(!wraps(IntOp::Add(Wrap::May), Ty::I8, 200, 100));
    }

    #[test]
    fn a_product_of_two_words_is_decided_past_what_128_bits_hold() {
        let most = u64::MAX;
        assert!(wraps(IntOp::Mul(Wrap::NotUnsigned), Ty::I64, most, most));
        // -1 times -1 is 1.
        assert!(!wraps(IntOp::Mul(Wrap::NotSigned), Ty::I64, most, most));
        assert_eq!(checked(CheckedOp::Mul, false, Ty::I64, most, most), None);
        assert_eq!(checked(CheckedOp::Mul, true, Ty::I64, most, most), Some(1));
        assert_eq!(int_op(IntOp::Mul(Wrap::May), Ty::I64, most, most), Ok(1));
    }

    #[test]
    fn a_signed_division_rounds_towards_zero() {
        let minus_seven = bits_of(Ty::I8, -7);
        assert_eq!(
            int_op(IntOp::DivSigned, Ty::I8, minus_seven, 2),
            Ok(bits_of(Ty::I8, -3))
        );
        assert_eq!(
            int_op(IntOp::RemSigned, Ty::I8, minus_seven, 2),
            Ok(bits_of(Ty::I8, -1))
        );
        assert_eq!(int_op(IntOp::DivUnsigned, Ty::I8, minus_seven, 2), Ok(124));
        assert_eq!(
            int_op(IntOp::DivSigned, Ty::I8, 0x80, 0xff),
            Err(NoResult::QuotientDoesNotFit)
        );
        assert_eq!(
            int_op(IntOp::RemUnsigned, Ty::I64, 5, 0),
            Err(NoResult::DivisionByZero)
        );
        assert_eq!(checked(CheckedOp::Div, true, Ty::I8, 0x80, 0xff), None);
        assert_eq!(checked(CheckedOp::Div, false, Ty::I8, 0x80, 0xff), Some(0));
    }

    #[test]
    fn a_shift_is_by_less_than_the_width() {
        assert_eq!(int_op(IntOp::ShiftLeft, Ty::I8, 0x81, 1), Ok(2));
        assert_eq!(int_op(IntOp::ShiftRightLogical, Ty::I8, 0x81, 1), Ok(0x40));
        assert_eq!(
            int_op(IntOp::ShiftRightArithmetic, Ty::I8, 0x81, 1),
            Ok(0xc0)
        );
        assert_eq!(
            int_op(IntOp::ShiftLeft, Ty::I8, 1, 8),
            Err(NoResult::ShiftPastTheWidth)
        );
        // A count below zero is past the width, read unsigned.
        assert_eq!(
            checked(CheckedOp::ShiftRight, true, Ty::I16, 4, 0xffff),
            None
        );
        assert_eq!(
            checked(CheckedOp::ShiftRight, true, Ty::I16, 0x8000, 15),
            Some(0xffff)
        );
        assert_eq!(
            checked(CheckedOp::ShiftRight, false, Ty::I16, 0x8000, 15),
            Some(1)
        );
    }

    #[test]
    fn a_conversion_keeps_the_number_where_the_type_has_it() {
        assert_eq!(convert(Ty::I8, true, Ty::I32, 0xff), 0xffff_ffff);
        assert_eq!(convert(Ty::I8, false, Ty::I32, 0xff), 0xff);
        assert_eq!(convert(Ty::I32, true, Ty::I8, 0x1234_56ff), 0xff);
        assert_eq!(convert(Ty::I16, false, Ty::I16, 0x8001), 0x8001);
        assert_eq!(convert_checked(Ty::I8, true, Ty::I32, false, 0xff), None);
        assert_eq!(
            convert_checked(Ty::I8, true, Ty::I32, true, 0xff),
            Some(0xffff_ffff)
        );
        assert_eq!(convert_checked(Ty::I8, false, Ty::I8, true, 0x80), None);
        assert_eq!(
            convert_checked(Ty::I8, false, Ty::I8, true, 0x7f),
            Some(0x7f)
        );
        assert_eq!(convert_checked(Ty::I64, false, Ty::I8, false, 256), None);
        assert_eq!(
            convert_checked(Ty::I64, true, Ty::I8, true, u64::MAX),
            Some(0xff)
        );
    }
}
