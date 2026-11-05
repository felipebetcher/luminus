//! What the instructions on floats compute, on the bits of their operands.
//!
//! A float of the runtime IR is its bits, those of the integer of its width
//! (`lang.md` 2.11). The interpreter computes with these functions, with the
//! floats of Rust, which are those of IEEE-754 as LLVM states each
//! instruction: the sign operations act on the sign bit alone, a comparison
//! with a NaN is false, a conversion to an integer saturates and gives zero
//! for a NaN, and one to a float rounds to the nearest, ties to even.

use super::int::{bits_of, number, range};
use super::{FloatArith, FloatCompare, FloatTest, SignOp, Ty};

/// The bit of the sign of a float type.
fn sign_bit(ty: Ty) -> u64 {
    match ty {
        Ty::F32 => 1 << 31,
        _ => 1 << 63,
    }
}

/// The value of a float of these bits, exactly: an `f32` widens to an `f64`
/// with no rounding.
fn value(ty: Ty, bits: u64) -> f64 {
    match ty {
        Ty::F32 => f64::from(f32::from_bits(bits as u32)),
        _ => f64::from_bits(bits),
    }
}

/// What a change of the sign gives: the bits of `a` with the sign bit
/// flipped, cleared, or that of `b`.
pub fn sign(op: SignOp, ty: Ty, a: u64, b: u64) -> u64 {
    let sign = sign_bit(ty);
    match op {
        SignOp::Negate => a ^ sign,
        SignOp::Abs => a & !sign,
        SignOp::CopySign => (a & !sign) | (b & sign),
    }
}

/// What an operation of arithmetic gives of the bits of its operands: the
/// operation of Rust on floats of the width, which rounds as IEEE-754 says.
/// A NaN it gives is the one of the host, as a NaN of the target is the
/// target's (`lang.md` 2.11).
pub fn arith(op: FloatArith, ty: Ty, operands: &[u64]) -> u64 {
    let at = |i: usize| operands.get(i).copied().unwrap_or(0);
    match ty {
        Ty::F32 => {
            let x = |i: usize| f32::from_bits(at(i) as u32);
            let result = match op {
                FloatArith::Add => x(0) + x(1),
                FloatArith::Sub => x(0) - x(1),
                FloatArith::Mul => x(0) * x(1),
                FloatArith::Div => x(0) / x(1),
                FloatArith::Sqrt => x(0).sqrt(),
                FloatArith::Fma => x(0).mul_add(x(1), x(2)),
            };
            u64::from(result.to_bits())
        }
        _ => {
            let x = |i: usize| f64::from_bits(at(i));
            let result = match op {
                FloatArith::Add => x(0) + x(1),
                FloatArith::Sub => x(0) - x(1),
                FloatArith::Mul => x(0) * x(1),
                FloatArith::Div => x(0) / x(1),
                FloatArith::Sqrt => x(0).sqrt(),
                FloatArith::Fma => x(0).mul_add(x(1), x(2)),
            };
            result.to_bits()
        }
    }
}

/// Whether a test holds of the bits of a float.
pub fn test(test: FloatTest, ty: Ty, a: u64) -> bool {
    let x = value(ty, a);
    match test {
        FloatTest::Negative => a & sign_bit(ty) != 0,
        FloatTest::Nan => x.is_nan(),
        FloatTest::Infinite => x.is_infinite(),
        FloatTest::Zero => x == 0.0,
        // An `f32` widened is normal in an `f64`: its class is read at its
        // own width.
        FloatTest::Subnormal => match ty {
            Ty::F32 => f32::from_bits(a as u32).is_subnormal(),
            _ => x.is_subnormal(),
        },
    }
}

/// Whether a comparison holds of two floats: false where either is a NaN.
pub fn compare(op: FloatCompare, ty: Ty, a: u64, b: u64) -> bool {
    let (x, y) = (value(ty, a), value(ty, b));
    match op {
        FloatCompare::Less => x < y,
        FloatCompare::LessEqual => x <= y,
        FloatCompare::Equal => x == y,
        FloatCompare::NotEqual => x != y,
    }
}

/// A float as an integer of the type `to`: rounded towards zero, the
/// nearest end of the range of the type where it is past it, and zero for
/// a NaN.
pub fn to_int(from: Ty, to: Ty, signed: bool, a: u64) -> u64 {
    let (low, high) = range(to, signed);
    // A cast of Rust from a float rounds towards zero, saturates at the
    // ends of `i128`, and gives zero for a NaN.
    bits_of(to, (value(from, a) as i128).clamp(low, high))
}

/// An integer as the float of the type `to` nearest it, a tie to the one
/// whose last digit is even.
pub fn to_float(from: Ty, signed: bool, to: Ty, a: u64) -> u64 {
    let n = number(from, signed, a);
    // A cast of Rust from an integer to a float rounds to the nearest, ties
    // to even, once.
    match to {
        Ty::F32 => u64::from((n as f32).to_bits()),
        _ => (n as f64).to_bits(),
    }
}

/// A float at the float type `to`: the same value where `to` is wider,
/// and the nearest, a tie to the even one, where it is narrower.
pub fn convert(from: Ty, to: Ty, a: u64) -> u64 {
    let x = value(from, a);
    // A cast of Rust from `f64` to `f32` rounds to the nearest, ties to
    // even; one from `f32` to `f64` is exact.
    match to {
        Ty::F32 => u64::from((x as f32).to_bits()),
        _ => x.to_bits(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_sign_operation_keeps_the_payload_of_a_nan() {
        let nan = 0x7ff4_0000_0000_0001;
        assert_eq!(sign(SignOp::Negate, Ty::F64, nan, 0), nan | 1 << 63);
        assert_eq!(sign(SignOp::Abs, Ty::F64, nan | 1 << 63, 0), nan);
        let minus = u64::from((-1.0f32).to_bits());
        let two = u64::from(2.0f32.to_bits());
        assert_eq!(
            sign(SignOp::CopySign, Ty::F32, two, minus),
            u64::from((-2.0f32).to_bits())
        );
    }

    #[test]
    fn a_test_reads_the_class_at_the_width_of_the_type() {
        let tiny = u64::from(f32::from_bits(1).to_bits());
        assert!(test(FloatTest::Subnormal, Ty::F32, tiny));
        assert!(test(FloatTest::Zero, Ty::F64, (-0.0f64).to_bits()));
        assert!(test(FloatTest::Negative, Ty::F64, (-0.0f64).to_bits()));
        assert!(test(FloatTest::Nan, Ty::F64, f64::NAN.to_bits()));
        assert!(!test(FloatTest::Infinite, Ty::F64, f64::NAN.to_bits()));
    }

    #[test]
    fn a_comparison_with_a_nan_is_false_but_not_equal() {
        let (nan, one) = (f64::NAN.to_bits(), 1.0f64.to_bits());
        for op in FloatCompare::ALL {
            let unordered = op == FloatCompare::NotEqual;
            assert_eq!(compare(op, Ty::F64, nan, one), unordered);
            assert_eq!(compare(op, Ty::F64, one, nan), unordered);
        }
        let (zero, minus_zero) = (0.0f64.to_bits(), (-0.0f64).to_bits());
        assert!(compare(FloatCompare::Equal, Ty::F64, zero, minus_zero));
        assert!(!compare(FloatCompare::Less, Ty::F64, minus_zero, zero));
    }

    #[test]
    fn a_conversion_saturates_and_rounds_to_even() {
        assert_eq!(to_int(Ty::F64, Ty::I8, true, (-130.75f64).to_bits()), 0x80);
        assert_eq!(to_int(Ty::F64, Ty::I8, false, (-1.5f64).to_bits()), 0);
        assert_eq!(to_int(Ty::F64, Ty::I64, true, f64::NAN.to_bits()), 0);
        assert_eq!(
            to_int(Ty::F32, Ty::I32, false, u64::from(1e20f32.to_bits())),
            0xffff_ffff
        );
        assert_eq!(
            to_float(Ty::I64, false, Ty::F64, u64::MAX),
            18_446_744_073_709_551_616f64.to_bits()
        );
        assert_eq!(
            to_float(Ty::I8, true, Ty::F32, 0xff),
            u64::from((-1.0f32).to_bits())
        );
        let tie = (1u64 << 24) + 1;
        assert_eq!(
            to_float(Ty::I32, false, Ty::F32, tie),
            u64::from(16_777_216f32.to_bits())
        );
    }
}
