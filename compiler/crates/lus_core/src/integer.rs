//! The integer types of the machine (`lang.md` 2.11): one for each sign and
//! width, the eight instances of the declared former `Integer` of
//! `machine.lus` at closed keys.
//!
//! A type is read here from its forced value: `Integer(sign, width)` whose
//! two arguments are constructors of `Sign` and of `Width`. A library that
//! declares `u64` as a type of its own has that one type, read as the
//! unsigned type of 64 bits.

use crate::error::CoreError;
use crate::eval::{Cx, apply_at, force_at, global_value};
use crate::nat::BigUint;
use crate::signature::Builtins;
use crate::value::{Args, Elim, Head, Value};

/// The sign of an integer type.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Sign {
    /// `.Unsigned`: from zero to below `pow2` of the width.
    Unsigned,
    /// `.Signed`: two's complement.
    Signed,
}

/// The width of an integer type.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Width {
    /// `.W8`.
    W8,
    /// `.W16`.
    W16,
    /// `.W32`.
    W32,
    /// `.W64`.
    W64,
}

impl Width {
    /// The four widths, in the order `Builtins` holds their constructors.
    pub const ALL: [Width; 4] = [Width::W8, Width::W16, Width::W32, Width::W64];

    /// The number of bits, `bits(width)` of `machine.lus`.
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

    /// The name of its constructor in `machine.lus`.
    pub fn name(self) -> &'static str {
        match self {
            Width::W8 => "W8",
            Width::W16 => "W16",
            Width::W32 => "W32",
            Width::W64 => "W64",
        }
    }
}

/// One integer type: `Integer(sign, width)` at closed keys.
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

    /// The name `machine.lus` defines the type under: `u8` to `i64`.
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
    /// and `pow2(bits - 1)` for a signed one.
    pub fn below_zero(self) -> BigUint {
        match self.sign {
            Sign::Unsigned => BigUint::from(0u8),
            Sign::Signed => BigUint::from(1u8) << (self.width.bits() - 1),
        }
    }

    /// The highest value: `pow2(bits) - 1` for an unsigned type, and
    /// `pow2(bits - 1) - 1` for a signed one.
    pub fn highest(self) -> BigUint {
        let bits = match self.sign {
            Sign::Unsigned => self.width.bits(),
            Sign::Signed => self.width.bits() - 1,
        };
        (BigUint::from(1u8) << bits) - BigUint::from(1u8)
    }

    /// The lowest value as a program writes it: `0`, or `-128`.
    pub fn lowest_text(self) -> String {
        match self.sign {
            Sign::Unsigned => "0".to_string(),
            Sign::Signed => format!("-{}", self.below_zero()),
        }
    }

    /// The number a literal of this type with these bits is, as a program
    /// writes it: the bits of a signed type are read in two's complement.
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

    /// The bits of a number of this type, in the low bits of a `u64` with
    /// zeros above the width: the number itself, or its two's complement for
    /// one below zero. `None` when the type does not hold the number. Minus
    /// zero is zero.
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

/// The type of a literal of an integer type, as a value: `Integer(sign,
/// width)` at the constructors of its keys. A library that declares no
/// `Integer` has no such type, which is `BadId`.
pub fn integer_type_value(cx: &Cx, ty: IntegerType, rec: u32) -> Result<Value, CoreError> {
    let builtins = *cx.signature().builtins();
    let former = builtins.integer.ok_or(CoreError::BadId)?;
    let sign = match ty.sign {
        Sign::Unsigned => builtins.unsigned,
        Sign::Signed => builtins.signed,
    }
    .ok_or(CoreError::BadId)?;
    let width = Width::ALL
        .into_iter()
        .zip(builtins.widths)
        .find(|(width, _)| *width == ty.width)
        .and_then(|(_, ctor)| ctor)
        .ok_or(CoreError::BadId)?;
    let keys = vec![
        Value::Ctor(sign, Args::from(Vec::new())),
        Value::Ctor(width, Args::from(Vec::new())),
    ];
    apply_at(cx, global_value(cx, former)?, Args::from(keys), rec)
}

/// What a type is to the integer types.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Integer {
    /// `Integer(sign, width)` with both keys closed.
    Closed(IntegerType),
    /// `Integer(sign, width)` where a key is not a constructor: a variable,
    /// an unknown, a stuck call.
    Open,
    /// Any other type.
    Other,
}

/// Reads a type as an integer type. The type is forced, and so is each key.
pub fn integer_at(cx: &Cx, ty: &Value, rec: u32) -> Result<Integer, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::Rigid(Head::Global(id), spine) = force_at(cx, ty.clone(), rec)? else {
        return Ok(Integer::Other);
    };
    if spine.is_empty() && builtins.u64_type == Some(id) {
        return Ok(Integer::Closed(IntegerType::U64));
    }
    if builtins.integer != Some(id) {
        return Ok(Integer::Other);
    }
    let [Elim::App(keys)] = &spine[..] else {
        return Ok(Integer::Other);
    };
    let [sign, width] = &keys[..] else {
        return Ok(Integer::Other);
    };
    let sign = sign_of(&builtins, &force_at(cx, sign.clone(), rec)?);
    let width = width_of(&builtins, &force_at(cx, width.clone(), rec)?);
    Ok(match (sign, width) {
        (Some(sign), Some(width)) => Integer::Closed(IntegerType { sign, width }),
        _ => Integer::Open,
    })
}

/// The width of `Integer(sign, width)` when it is closed, whatever the sign
/// is: what the size of the type rests on (`lang.md` 3.3 and section 5).
/// `None` for an open width and for any other type.
pub fn closed_width_at(cx: &Cx, ty: &Value, rec: u32) -> Result<Option<Width>, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::Rigid(Head::Global(id), spine) = force_at(cx, ty.clone(), rec)? else {
        return Ok(None);
    };
    if builtins.integer != Some(id) {
        return Ok(None);
    }
    let [Elim::App(keys)] = &spine[..] else {
        return Ok(None);
    };
    let [_, width] = &keys[..] else {
        return Ok(None);
    };
    Ok(width_of(&builtins, &force_at(cx, width.clone(), rec)?))
}

/// A forced value of `Sign` that is one of its two constructors.
fn sign_of(builtins: &Builtins, value: &Value) -> Option<Sign> {
    let Value::Ctor(ctor, args) = value else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    if builtins.unsigned == Some(*ctor) {
        return Some(Sign::Unsigned);
    }
    if builtins.signed == Some(*ctor) {
        return Some(Sign::Signed);
    }
    None
}

/// A forced value of `Width` that is one of its four constructors.
fn width_of(builtins: &Builtins, value: &Value) -> Option<Width> {
    let Value::Ctor(ctor, args) = value else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    Width::ALL
        .into_iter()
        .zip(builtins.widths)
        .find(|(_, known)| *known == Some(*ctor))
        .map(|(width, _)| width)
}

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
        let u64_type = IntegerType::U64;
        assert_eq!(
            u64_type.bits_of(false, &number("18446744073709551615")),
            Some(u64::MAX)
        );
        assert_eq!(
            u64_type.bits_of(false, &number("18446744073709551616")),
            None
        );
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
