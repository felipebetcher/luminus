//! The integer types of the machine (`lang.md` 2.11): one for each sign and
//! width, the eight instances of the declared former `FixedInteger` of
//! `fixed_integers.lus` at closed keys.
//!
//! The checker reads a type from a value in `lus_core::integer`.

use crate::library::Known;
use num_bigint::BigUint;

/// The sign of an integer type.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Sign {
    /// `.Unsigned`: from zero to below `power_of_two` of the width.
    Unsigned,
    /// `.Signed`: two's complement.
    Signed,
}

/// The width of an integer type.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Width {
    /// `.Bits8`.
    W8,
    /// `.Bits16`.
    W16,
    /// `.Bits32`.
    W32,
    /// `.Bits64`.
    W64,
}

impl Width {
    /// The four widths, in the order `Builtins` holds their constructors.
    pub const ALL: [Width; 4] = [Width::W8, Width::W16, Width::W32, Width::W64];

    /// The number of bits, `bits(width)` of `fixed_integers.lus`.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn bits(self) -> u32 {
        match self {
            Width::W8 => 8,
            Width::W16 => 16,
            Width::W32 => 32,
            Width::W64 => 64,
        }
    }

    /// The number of bytes a value of this width takes.
    pub fn bytes(self) -> u32 {
        self.bits() / 8
    }

    /// The name of its constructor in `fixed_integers.lus`.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn name(self) -> &'static str {
        match self {
            Width::W8 => "Bits8",
            Width::W16 => "Bits16",
            Width::W32 => "Bits32",
            Width::W64 => "Bits64",
        }
    }
}

/// One integer type: `FixedInteger(sign, width)` at closed keys.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct IntegerType {
    /// Its sign.
    pub sign: Sign,
    /// Its width.
    pub width: Width,
}

impl IntegerType {
    /// The unsigned type of 64 bits, `u64`.
    pub const U64: IntegerType = IntegerType {
        sign: Sign::Unsigned,
        width: Width::W64,
    };

    /// The name `fixed_integers.lus` defines the type under: `u8` to `i64`.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn name(self) -> &'static str {
        match (self.sign, self.width) {
            (Sign::Unsigned, Width::W8) => "u8",
            (Sign::Unsigned, Width::W16) => "u16",
            (Sign::Unsigned, Width::W32) => "u32",
            (Sign::Unsigned, Width::W64) => "u64",
            (Sign::Signed, Width::W8) => "i8",
            (Sign::Signed, Width::W16) => "i16",
            (Sign::Signed, Width::W32) => "i32",
            (Sign::Signed, Width::W64) => "i64",
        }
    }

    /// How far below zero the lowest value is: zero for an unsigned type,
    /// and `power_of_two(bits - 1)` for a signed one.
    ///
    /// # Cost
    ///
    /// Constant time: a shift of at most 64 bits.
    pub fn below_zero(self) -> BigUint {
        match self.sign {
            Sign::Unsigned => BigUint::from(0u8),
            Sign::Signed => BigUint::from(1u8) << (self.width.bits() - 1),
        }
    }

    /// The highest value: `power_of_two(bits) - 1` for an unsigned type, and
    /// `power_of_two(bits - 1) - 1` for a signed one.
    ///
    /// # Cost
    ///
    /// Constant time: a shift and a subtraction of at most 64 bits.
    pub fn highest(self) -> BigUint {
        let bits = match self.sign {
            Sign::Unsigned => self.width.bits(),
            Sign::Signed => self.width.bits() - 1,
        };
        (BigUint::from(1u8) << bits) - BigUint::from(1u8)
    }

    /// The lowest value as a program writes it: `ghost`, or `-128`.
    ///
    /// # Cost
    ///
    /// Constant time; it allocates the text.
    pub fn lowest_text(self) -> String {
        match self.sign {
            Sign::Unsigned => "0".to_string(),
            Sign::Signed => format!("-{}", self.below_zero()),
        }
    }

    /// The number a literal of this type with these bits is, as a program
    /// writes it: the bits of a signed type are read in two's complement.
    ///
    /// # Cost
    ///
    /// Constant time; it allocates the text.
    pub fn number_text(self, bits: u64) -> String {
        let top = 1u64 << (self.width.bits() - 1);
        if self.sign == Sign::Unsigned || bits & top == 0 {
            return bits.to_string();
        }
        let mask = match self.width {
            Width::W64 => u64::MAX,
            width => (1u64 << width.bits()) - 1,
        };
        format!("-{}", bits.wrapping_neg() & mask)
    }

    /// The number a literal of this type with these bits is: whether it is
    /// below zero, and how far from zero it is.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::integers::number` checks this again: the number the bits of
    /// a literal spell (`lang.md` 2.11).
    pub fn number_of(self, bits: u64) -> (bool, u64) {
        let top = 1u64 << (self.width.bits() - 1);
        if self.sign == Sign::Unsigned || bits & top == 0 {
            return (false, bits);
        }
        let mask = match self.width {
            Width::W64 => u64::MAX,
            width => (1u64 << width.bits()) - 1,
        };
        (true, bits.wrapping_neg() & mask)
    }

    /// The bits of a number of this type, in the low bits of a `u64` with
    /// zeros above the width: the number itself, or its two's complement for
    /// one below zero. `None` when the type does not hold the number. Minus
    /// zero is zero.
    ///
    /// # Cost
    ///
    /// One comparison of the magnitude with [`IntegerType::highest`] or
    /// [`IntegerType::below_zero`], each of which builds a number: linear in
    /// the digits of the magnitude. The rest is constant.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::integers::bits_of_number` checks this again: the bits of a
    /// number in a type that holds it (`lang.md` 2.11).
    pub fn bits_of(self, negative: bool, magnitude: &BigUint) -> Option<u64> {
        let negative = negative && *magnitude != BigUint::from(0u8);
        let fits = match negative {
            true => *magnitude <= self.below_zero(),
            false => *magnitude <= self.highest(),
        };
        if !fits {
            return None;
        }
        let low = magnitude.to_u64_digits().first().copied().unwrap_or(0);
        let mask = match self.width {
            Width::W64 => u64::MAX,
            width => (1u64 << width.bits()) - 1,
        };
        Some(match negative {
            true => low.wrapping_neg() & mask,
            false => low,
        })
    }
}

/// One operation an operator stands for (`lang.md` 2.12): an extern of
/// `fixed_integers.lus` declared once for the eight types, with the sign and the
/// width of its operands as its first two binders.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Operation {
    /// `a + b`.
    Add,
    /// `a - b`.
    Sub,
    /// `a * b`.
    Mul,
    /// `a / b`.
    Div,
    /// `a % b`.
    Rem,
    /// `a & b`.
    And,
    /// `a | b`.
    Or,
    /// `a ^ b`.
    Xor,
    /// `a << b`.
    Shl,
    /// `a >> b`.
    Shr,
    /// `a < b`, and `b > a`.
    Lt,
    /// `a <= b`, and `b >= a`.
    Le,
    /// `a == b`.
    Eq,
    /// `a != b`.
    Ne,
}

impl Operation {
    /// The fourteen operations, in the order `Builtins` holds their externs.
    pub const ALL: [Operation; 14] = [
        Operation::Add,
        Operation::Sub,
        Operation::Mul,
        Operation::Div,
        Operation::Rem,
        Operation::And,
        Operation::Or,
        Operation::Xor,
        Operation::Shl,
        Operation::Shr,
        Operation::Lt,
        Operation::Le,
        Operation::Eq,
        Operation::Ne,
    ];

    /// Whether it is a comparison, which gives a `Decision` and no equation.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn compares(self) -> bool {
        matches!(
            self,
            Operation::Lt | Operation::Le | Operation::Eq | Operation::Ne
        )
    }

    /// Its extern in `fixed_integers.lus`, in the table of the library.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn known(self) -> Known {
        match self {
            Operation::Add => Known::FixedIntegersFixedIntegerSum,
            Operation::Sub => Known::FixedIntegersFixedIntegerDifference,
            Operation::Mul => Known::FixedIntegersFixedIntegerProduct,
            Operation::Div => Known::FixedIntegersFixedIntegerQuotient,
            Operation::Rem => Known::FixedIntegersFixedIntegerRemainder,
            Operation::And => Known::FixedIntegersAnd,
            Operation::Or => Known::FixedIntegersOr,
            Operation::Xor => Known::FixedIntegersXor,
            Operation::Shl => Known::FixedIntegersShiftLeft,
            Operation::Shr => Known::FixedIntegersShiftRight,
            Operation::Lt => Known::FixedIntegersDecideFixedIntegerLess,
            Operation::Le => Known::FixedIntegersDecideFixedIntegerLessOrEqual,
            Operation::Eq => Known::FixedIntegersDecideFixedIntegerEqual,
            Operation::Ne => Known::FixedIntegersDecideFixedIntegerNotEqual,
        }
    }

    /// The operator a program writes for it, or the name of its function
    /// for an operation of bits, which has no operator (`lang.md` 2.12).
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn written(self) -> &'static str {
        match self {
            Operation::Add => "+",
            Operation::Sub => "-",
            Operation::Mul => "*",
            Operation::Div => "/",
            Operation::Rem => "%",
            Operation::And => "and",
            Operation::Or => "or",
            Operation::Xor => "xor",
            Operation::Shl => "shift_left",
            Operation::Shr => "shift_right",
            Operation::Lt => "<",
            Operation::Le => "<=",
            Operation::Eq => "==",
            Operation::Ne => "!=",
        }
    }
}

/// An operation of `fixed_integers.lus` that a program calls by name and that is
/// none of the wrapping and checked forms (`lang.md` 2.11). Each owes
/// nothing but the carry of `sum_with_carry` and the borrow of `difference_with_borrow`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Named {
    /// `not(a)`: every bit flipped.
    Not,
    /// `count_ones(a)`: how many bits are ones.
    Popcount,
    /// `count_leading_zeros(a)`: the zeros above the highest one, the width at zero.
    Clz,
    /// `count_trailing_zeros(a)`: the zeros below the lowest one, the width at zero.
    Ctz,
    /// `swap_bytes(a)`: the bytes in the other order.
    Bswap,
    /// `reverse_bits(a)`: the bits in the other order.
    Bitreverse,
    /// `fixed_integer_minimum(a, b)`.
    Min,
    /// `fixed_integer_maximum(a, b)`.
    Max,
    /// `rotate_left(a, b)`: the bits turned left by `b` modulo the width.
    RotateLeft,
    /// `rotate_right(a, b)`.
    RotateRight,
    /// `wide_product(a, b)`: the whole product of two unsigned values, in two
    /// words.
    MulWide,
    /// `sum_with_carry(a, b, carry)`: the sum and the carry out.
    AddCarry,
    /// `difference_with_borrow(a, b, borrow)`: the difference and the borrow out.
    SubBorrow,
}

impl Named {
    /// The thirteen, in the order `Builtins` holds their externs.
    pub const ALL: [Named; 13] = [
        Named::Not,
        Named::Popcount,
        Named::Clz,
        Named::Ctz,
        Named::Bswap,
        Named::Bitreverse,
        Named::Min,
        Named::Max,
        Named::RotateLeft,
        Named::RotateRight,
        Named::MulWide,
        Named::AddCarry,
        Named::SubBorrow,
    ];

    /// How many keys it takes before its operands: the sign and the width,
    /// or the width alone of the three that are unsigned only.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn keys(self) -> usize {
        match self {
            Named::MulWide | Named::AddCarry | Named::SubBorrow => 1,
            _ => 2,
        }
    }

    /// How many integers it takes after its keys.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn operands(self) -> usize {
        match self {
            Named::Not
            | Named::Popcount
            | Named::Clz
            | Named::Ctz
            | Named::Bswap
            | Named::Bitreverse => 1,
            Named::AddCarry | Named::SubBorrow => 3,
            _ => 2,
        }
    }
}

lus_image::image_struct!(IntegerType { sign, width });
lus_image::image_enum!(Sign { 0 = Unsigned, 1 = Signed });
lus_image::image_enum!(Width { 0 = W8, 1 = W16, 2 = W32, 3 = W64 });

#[cfg(test)]
mod tests {
    use super::*;

    fn number(text: &str) -> BigUint {
        text.parse().unwrap_or_default()
    }

    fn ty(sign: Sign, width: Width) -> IntegerType {
        IntegerType { sign, width }
    }

    #[test]
    fn an_unsigned_type_goes_from_zero_to_below_pow2_of_its_width() {
        let u8_type = ty(Sign::Unsigned, Width::W8);
        assert_eq!(u8_type.bits_of(false, &number("0")), Some(0));
        assert_eq!(u8_type.bits_of(false, &number("255")), Some(255));
        assert_eq!(u8_type.bits_of(false, &number("256")), None);
        assert_eq!(u8_type.bits_of(true, &number("1")), None);
        assert_eq!(u8_type.lowest_text(), "0");
        assert_eq!(u8_type.highest(), number("255"));
        let word = IntegerType::U64;
        assert_eq!(
            word.bits_of(false, &number("18446744073709551615")),
            Some(u64::MAX)
        );
        assert_eq!(word.bits_of(false, &number("18446744073709551616")), None);
    }

    #[test]
    fn a_signed_type_holds_one_more_below_zero_than_above() {
        let i8_type = ty(Sign::Signed, Width::W8);
        assert_eq!(i8_type.bits_of(false, &number("127")), Some(127));
        assert_eq!(i8_type.bits_of(false, &number("128")), None);
        assert_eq!(i8_type.bits_of(true, &number("128")), Some(0x80));
        assert_eq!(i8_type.bits_of(true, &number("129")), None);
        assert_eq!(i8_type.bits_of(true, &number("1")), Some(0xff));
        assert_eq!(i8_type.lowest_text(), "-128");
        let i64_type = ty(Sign::Signed, Width::W64);
        assert_eq!(
            i64_type.bits_of(true, &number("9223372036854775808")),
            Some(1u64 << 63)
        );
        assert_eq!(
            i64_type.bits_of(false, &number("9223372036854775808")),
            None
        );
        assert_eq!(i64_type.bits_of(true, &number("1")), Some(u64::MAX));
    }

    #[test]
    fn minus_zero_is_zero_at_either_sign() {
        assert_eq!(
            ty(Sign::Unsigned, Width::W16).bits_of(true, &number("0")),
            Some(0)
        );
        assert_eq!(
            ty(Sign::Signed, Width::W32).bits_of(true, &number("0")),
            Some(0)
        );
    }

    #[test]
    fn the_bits_of_a_literal_are_written_as_the_number_they_are() {
        let i8_type = ty(Sign::Signed, Width::W8);
        assert_eq!(i8_type.number_text(0xff), "-1");
        assert_eq!(i8_type.number_text(0x80), "-128");
        assert_eq!(i8_type.number_text(0x7f), "127");
        assert_eq!(ty(Sign::Unsigned, Width::W8).number_text(0xff), "255");
        assert_eq!(ty(Sign::Signed, Width::W64).number_text(u64::MAX), "-1");
    }

    #[test]
    fn each_type_has_its_name_and_its_bytes() {
        assert_eq!(ty(Sign::Signed, Width::W32).name(), "i32");
        assert_eq!(ty(Sign::Unsigned, Width::W16).name(), "u16");
        assert_eq!(Width::W16.bytes(), 2);
        assert_eq!(Width::W64.bytes(), 8);
    }
}
