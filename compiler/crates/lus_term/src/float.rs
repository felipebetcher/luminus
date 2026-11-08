//! The float types of the machine (`lang.md` 2.11): `f32` and `f64`, the
//! two instances of the declared former `Float` of `floats.lus` at a closed
//! precision, and the operations of `floats.lus` by name. The checker reads
//! them from values and computes on literals in `lus_core::float`.

use crate::integer::{IntegerType, Sign, Width};
use crate::library::Known;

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
