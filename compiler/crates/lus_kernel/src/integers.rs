//! Machine integers on literals (`lang.md` 2.11, 2.12, 2.15).
//!
//! A literal of an integer type is its type and its bits. Its value is the
//! number the bits spell: as they stand on an unsigned type, and in two's
//! complement on a signed one. `nat` and `int` of a literal are that value.
//!
//! An extern of `machine.lus` that computes, on literals, reduces to the
//! value its equation names. An operation an operator stands for gives its
//! result with `.Refl`, or one side of a `Dec`. A wrapping form gives the
//! result modulo `pow2` of the width. A checked form gives `.Ok` of what
//! its operator gives, and `.Error` where the literals break what the
//! operator owes. A conversion gives the value in the target, and
//! `convert_checked` `.Some` of it or `.None`. A call of any other whose
//! literals break what it owes has no equation there, and stays stuck.
//!
//! The value a call gives is built from the extern's own result type at
//! the arguments, so it is of that type by construction: `.Refl` is built
//! only when the two sides of its equation convert. So the arithmetic here
//! is held against the functions of `Nat` and of `Int` that the library
//! states each operation with.

use lus_core::ids::{CtorId, GlobalId};
use lus_core::integer::{IntegerType, Operation, Sign, Width};
use num_bigint::{BigInt, BigUint};

use crate::eval::{self, whnf};
use crate::value::few;
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal};

/// The literal `value` computes to: its type and its bits.
pub fn literal(kernel: &mut Kernel, value: &Value) -> Result<Option<(IntegerType, u64)>, Refusal> {
    let value = whnf(kernel, value)?;
    Ok(match value.kind() {
        ValueKind::Integer(ty, bits) => Some((*ty, *bits)),
        _ => None,
    })
}

/// The literal of `ty` with those bits, as a value.
pub fn literal_value(ty: IntegerType, bits: u64) -> Value {
    Value::new(ValueKind::Integer(ty, bits))
}

/// How many bits a width has: `bits(width)` of `machine.lus`.
fn bits_of(width: Width) -> u32 {
    match width {
        Width::W8 => 8,
        Width::W16 => 16,
        Width::W32 => 32,
        Width::W64 => 64,
    }
}

/// The bits of a width, all set.
fn mask(width: Width) -> u64 {
    u64::MAX >> (u64::BITS - bits_of(width))
}

/// The number the bits of a literal of `ty` spell. The top bit of the
/// width of a signed type weighs minus `pow2` of the bits below it.
fn value_of(ty: IntegerType, bits: u64) -> i128 {
    let bits = bits & mask(ty.width);
    let top = 1u64 << (bits_of(ty.width) - 1);
    match ty.sign {
        Sign::Signed if bits & top != 0 => i128::from(bits) - (i128::from(top) << 1),
        _ => i128::from(bits),
    }
}

/// The bits of `number` in `ty`, or `None` when the type does not hold it:
/// an unsigned type goes from zero to below `pow2` of its width, and a
/// signed one from `int_low` to below `int_high`.
fn bits_in(ty: IntegerType, number: i128) -> Option<u64> {
    let width = bits_of(ty.width);
    let (low, high) = match ty.sign {
        Sign::Unsigned => (0, 1i128 << width),
        Sign::Signed => (-(1i128 << (width - 1)), 1i128 << (width - 1)),
    };
    if number < low || number >= high {
        return None;
    }
    // Two's complement: the number modulo `pow2` of the width.
    let wrapped = number.rem_euclid(1i128 << width);
    u64::try_from(wrapped).ok()
}

/// The value of a literal as a number of specification.
pub fn number(ty: IntegerType, bits: u64) -> BigInt {
    BigInt::from(value_of(ty, bits))
}

/// A closed `Int`: `.NonNeg` of the number, or `.Neg` of the `Nat` before
/// how far below zero it is, so every integer has one spelling (`lang.md`
/// 2.11). `None` when the library declares no `Int`.
pub fn int_value(kernel: &Kernel, number: &BigInt) -> Option<Value> {
    let builtins = kernel.signature.builtins();
    let (ctor, field) = match number.to_biguint() {
        Some(value) => (builtins.non_neg?, value),
        None => (builtins.neg?, number.magnitude() - 1u32),
    };
    let field = Value::new(ValueKind::Nat(field));
    Some(Value::new(ValueKind::Ctor(ctor, few![field])))
}

/// One operation of `Bitwise`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bits {
    /// `.And`.
    And,
    /// `.Or`.
    Or,
    /// `.Xor`.
    Xor,
}

/// The operation `value` computes to, when it is a constructor of a type
/// of three with no field: `.And`, `.Or` and `.Xor`, in that order
/// (`lang.md` 2.11).
pub fn bitwise_op(kernel: &mut Kernel, value: &Value) -> Result<Option<Bits>, Refusal> {
    Ok(match plain_ctor(kernel, value, 3)? {
        Some(0) => Some(Bits::And),
        Some(1) => Some(Bits::Or),
        Some(2) => Some(Bits::Xor),
        _ => None,
    })
}

/// The number of the constructor `value` computes to, when it has no
/// field and its type has `count` constructors.
fn plain_ctor(kernel: &mut Kernel, value: &Value, count: usize) -> Result<Option<u32>, Refusal> {
    let value = whnf(kernel, value)?;
    let ValueKind::Ctor(id, args) = value.kind() else {
        return Ok(None);
    };
    let Some(decl) = kernel.signature.ctor(*id) else {
        return Ok(None);
    };
    let fits = kernel
        .signature
        .type_con(decl.type_con)
        .is_some_and(|former| former.ctors.len() == count);
    Ok((fits && args.is_empty()).then_some(decl.number))
}

/// The width `value` computes to, when it is a constructor of `Width`.
pub fn width_of(kernel: &mut Kernel, value: &Value) -> Result<Option<Width>, Refusal> {
    let widths = kernel.signature.builtins().widths;
    let value = whnf(kernel, value)?;
    let ValueKind::Ctor(id, args) = value.kind() else {
        return Ok(None);
    };
    if !args.is_empty() {
        return Ok(None);
    }
    let all = [Width::W8, Width::W16, Width::W32, Width::W64];
    Ok(all
        .into_iter()
        .zip(widths)
        .find(|(_, ctor)| *ctor == Some(*id))
        .map(|(width, _)| width))
}

/// True when `sign` and `width` compute to the constructors of the keys of
/// `ty`.
fn keys_of(
    kernel: &mut Kernel,
    ty: IntegerType,
    sign: &Value,
    width: &Value,
) -> Result<bool, Refusal> {
    let builtins = *kernel.signature.builtins();
    let wanted_sign = match ty.sign {
        Sign::Unsigned => builtins.unsigned,
        Sign::Signed => builtins.signed,
    };
    let sign = whnf(kernel, sign)?;
    let signed = matches!(
        sign.kind(),
        ValueKind::Ctor(id, args) if Some(*id) == wanted_sign && args.is_empty()
    );
    Ok(signed && width_of(kernel, width)? == Some(ty.width))
}

/// The two operands of an operation called with `args`: the sign, the
/// width, and two literals of the type of those keys. It gives the type
/// and the two values, or `None` when an operand is no literal or is of
/// another type.
pub fn operands(
    kernel: &mut Kernel,
    args: &[Value],
) -> Result<Option<(IntegerType, i128, i128)>, Refusal> {
    let [sign, width, a, b, ..] = args else {
        return Ok(None);
    };
    let (Some((ty, a)), Some((also, b))) = (literal(kernel, a)?, literal(kernel, b)?) else {
        return Ok(None);
    };
    if ty != also || !keys_of(kernel, ty, sign, width)? {
        return Ok(None);
    }
    Ok(Some((ty, value_of(ty, a), value_of(ty, b))))
}

/// What an operation of arithmetic, on bits or of a shift computes of two
/// values of `ty`, as the bits of the result, or `None` where the literals
/// break what the operation owes (`lang.md` 2.12): a result that does not
/// fit, a divisor that is zero, the lowest value divided by `-1`, a count
/// below zero or not below the width.
fn computed(operation: Operation, ty: IntegerType, a: i128, b: i128) -> Option<u64> {
    let width = i128::from(bits_of(ty.width));
    let lowest = match ty.sign {
        Sign::Unsigned => 0,
        Sign::Signed => -(1i128 << (width - 1)),
    };
    // The lowest value of a signed type by `-1` is the one quotient that
    // does not fit, and the remainder that goes with it is not computed.
    let divides = b != 0 && !(ty.sign == Sign::Signed && a == lowest && b == -1);
    let counts = (0..width).contains(&b);
    let count = u32::try_from(b).ok();
    // The bits of the two operands, for the operations on bits.
    let pattern = |value: i128| value.rem_euclid(1i128 << width);
    let number = match operation {
        Operation::Add => a.checked_add(b)?,
        Operation::Sub => a.checked_sub(b)?,
        Operation::Mul => a.checked_mul(b)?,
        // Towards zero, with a remainder of the sign of the dividend.
        Operation::Div if divides => a.checked_div(b)?,
        Operation::Rem if divides => a.checked_rem(b)?,
        Operation::And | Operation::Or | Operation::Xor => {
            let (a, b) = (pattern(a), pattern(b));
            let all = match operation {
                Operation::And => a & b,
                Operation::Or => a | b,
                _ => a ^ b,
            };
            return u64::try_from(all).ok();
        }
        // The bits pushed past the width are lost.
        Operation::Shl if counts => {
            let all = pattern(a).checked_shl(count?)?;
            return u64::try_from(all.rem_euclid(1i128 << width)).ok();
        }
        // The quotient by `pow2` of the count, rounded down: it keeps the
        // sign.
        Operation::Shr if counts => a.checked_shr(count?)?,
        _ => return None,
    };
    bits_in(ty, number)
}

/// True when two values of `ty` break what `operation` owes, so that its
/// checked form is `.Error` at them (`lang.md` 2.11, 2.15).
pub(crate) fn misses(operation: Operation, ty: IntegerType, a: i128, b: i128) -> bool {
    computed(operation, ty, a, b).is_none()
}

/// The value the equation of the operation `id`, which is `operation`,
/// names on `args` (`lang.md` 2.11, 2.15), or `None` when the call has no
/// equation that applies: an operand that is no literal, two literals of
/// two types, or literals that break what the operation owes.
///
/// `lt` and `eq` are one side of their `Dec`. The proof `.Yes` or `.No`
/// holds is the decided hole of `Builtins.equations` for that answer,
/// applied to the keys and the operands, which typing accepts on literals
/// that satisfy it only. Two equal literals are `.Yes(.Refl)`.
pub fn operation(
    kernel: &mut Kernel,
    operation: Operation,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let Some((ty, a, b)) = operands(kernel, args)? else {
        return Ok(None);
    };
    let Some(result) = eval::result_type(kernel, id, args)? else {
        return Ok(None);
    };
    let equations = kernel.signature.builtins().equations;
    let held = |hole: Option<_>| {
        let applied = args.get(..4)?.to_vec();
        Some(Value::new(ValueKind::Decided(
            hole?,
            few![Elim::App(applied.into())],
        )))
    };
    match operation {
        Operation::Lt if a < b => eval::decide(kernel, &result, true, held(equations.lt_yes)),
        Operation::Lt => eval::decide(kernel, &result, false, held(equations.lt_no)),
        Operation::Eq if a == b => eval::decide_same(kernel, &result),
        Operation::Eq => eval::decide(kernel, &result, false, held(equations.eq_no)),
        _ => match computed(operation, ty, a, b) {
            Some(bits) => eval::refl_pair(kernel, &result, literal_value(ty, bits)),
            None => Ok(None),
        },
    }
}

/// The wrapping form of `operation`, `id`, on `args`: the bits of the sum,
/// the difference or the product, cut to the width, with `.Refl`
/// (`lang.md` 2.11). It owes nothing, so two literals of one type always
/// reduce.
pub fn wrapping(
    kernel: &mut Kernel,
    operation: Operation,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let Some((ty, a, b)) = operands(kernel, args)? else {
        return Ok(None);
    };
    let Some(result) = eval::result_type(kernel, id, args)? else {
        return Ok(None);
    };
    let Some(bits) = wrapped(operation, ty, a, b) else {
        return Ok(None);
    };
    eval::refl_pair(kernel, &result, literal_value(ty, bits))
}

/// The bits of the wrapping form of `operation` on `a` and `b`, of `ty`:
/// the sum, the difference or the product of their two's complement
/// patterns, cut to the width. `None` for any other operation.
fn wrapped(operation: Operation, ty: IntegerType, a: i128, b: i128) -> Option<u64> {
    // Two's complement: the operation on the two patterns, modulo `pow2`
    // of the width, which divides `pow2` of the bits of the arithmetic
    // here.
    let modulus = 1i128 << bits_of(ty.width);
    let pattern = |value: i128| u128::try_from(value.rem_euclid(modulus)).ok();
    let (a, b) = (pattern(a)?, pattern(b)?);
    let all = match operation {
        Operation::Add => a.wrapping_add(b),
        Operation::Sub => a.wrapping_sub(b),
        Operation::Mul => a.wrapping_mul(b),
        _ => return None,
    };
    u64::try_from(all & u128::from(mask(ty.width))).ok()
}

/// The checked form of `operation`, `id`, on `args`: `.Ok` of the result
/// with `.Refl` where the literals satisfy what the operator owes, and
/// `.Error` where they do not (`lang.md` 2.11, 2.15). The proof the
/// `.Error` holds is the decided hole of `Builtins.equations` for that form,
/// applied to the keys and the operands, which typing accepts on literals
/// that break what the operator owes only.
pub fn checked(
    kernel: &mut Kernel,
    operation: Operation,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let Some((ty, a, b)) = operands(kernel, args)? else {
        return Ok(None);
    };
    let Some(result) = eval::result_type(kernel, id, args)? else {
        return Ok(None);
    };
    let Some((params, ok, error)) = eval::sum_or_not(kernel, &result)? else {
        return Ok(None);
    };
    let (ctor, field) = match computed(operation, ty, a, b) {
        Some(bits) => match eval::refl_pair(kernel, &ok.1, literal_value(ty, bits))? {
            Some(pair) => (ok.0, pair),
            None => return Ok(None),
        },
        None => {
            let (Some(hole), Some(applied)) = (eval::misses_hole(kernel, operation), args.get(..4))
            else {
                return Ok(None);
            };
            let proof = ValueKind::Decided(hole, few![Elim::App(applied.to_vec().into())]);
            (error.0, Value::new(proof))
        }
    };
    let mut all = params;
    all.push(field);
    Ok(Some(Value::new(ValueKind::Ctor(ctor, all.into()))))
}

/// The conversion `id` on `args`: the keys of the source, the keys of the
/// target, and a literal of the source (`lang.md` 2.11). `convert` is the
/// value in the target with `.Refl`, where the target holds it, and is
/// stuck where it does not. `convert_wrap` is the value modulo `pow2` of
/// the width of the target. `convert_checked` is `.Some` of what `convert`
/// gives, and `.None` where the target does not hold the value.
pub fn conversion(
    kernel: &mut Kernel,
    conversion: eval::Conversion,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let Some((value, to)) = conversion_operands(kernel, args)? else {
        return Ok(None);
    };
    let Some(result) = eval::result_type(kernel, id, args)? else {
        return Ok(None);
    };
    match conversion {
        eval::Conversion::Exact | eval::Conversion::Wrap => {
            match converted(conversion, to, value) {
                Some(bits) => eval::refl_pair(kernel, &result, literal_value(to, bits)),
                None => Ok(None),
            }
        }
        eval::Conversion::Checked => {
            let Some((params, some, none)) = some_or_none(kernel, &result)? else {
                return Ok(None);
            };
            let Some(bits) = bits_in(to, value) else {
                return Ok(Some(Value::new(ValueKind::Ctor(none, params.into()))));
            };
            let Some(pair) = eval::refl_pair(kernel, &some.1, literal_value(to, bits))? else {
                return Ok(None);
            };
            let mut all = params;
            all.push(pair);
            Ok(Some(Value::new(ValueKind::Ctor(some.0, all.into()))))
        }
    }
}

/// The value of the literal a conversion converts, and the type it converts
/// to, read off its arguments: the keys of the source, the keys of the
/// target, and a literal of the source.
fn conversion_operands(
    kernel: &mut Kernel,
    args: &[Value],
) -> Result<Option<(i128, IntegerType)>, Refusal> {
    let [from_sign, from_width, sign, width, x, ..] = args else {
        return Ok(None);
    };
    let Some((from, bits)) = literal(kernel, x)? else {
        return Ok(None);
    };
    if !keys_of(kernel, from, from_sign, from_width)? {
        return Ok(None);
    };
    let (Some(sign), Some(width)) = (sign_of(kernel, sign)?, width_of(kernel, width)?) else {
        return Ok(None);
    };
    Ok(Some((value_of(from, bits), IntegerType { sign, width })))
}

/// The bits `convert` or `convert_wrap` gives of `value` in `to`: the value
/// where `to` holds it, and the value modulo `pow2` of the width of `to`.
/// `None` for `convert_checked`, and for `convert` where `to` does not hold
/// the value.
fn converted(conversion: eval::Conversion, to: IntegerType, value: i128) -> Option<u64> {
    match conversion {
        eval::Conversion::Exact => bits_in(to, value),
        eval::Conversion::Wrap => u64::try_from(value.rem_euclid(1i128 << bits_of(to.width))).ok(),
        eval::Conversion::Checked => None,
    }
}

/// The literal the equation of `which` pairs with `.Refl` on `args`: what
/// an operation of arithmetic, on bits or of a shift, a wrapping form,
/// `convert` and `convert_wrap` give (`lang.md` 2.11). It is computed on
/// the literals alone: nothing is evaluated of the result type. `None` for
/// `lt`, `eq`, a checked form and `convert_checked`, whose values are no
/// such pair, when an argument is no literal, and where the literals break
/// what the operation owes.
pub fn paired_literal(
    kernel: &mut Kernel,
    which: eval::Machine,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    Ok(match which {
        eval::Machine::Operation(Operation::Lt | Operation::Eq) | eval::Machine::Checked(_) => None,
        eval::Machine::Operation(operation) => operands(kernel, args)?
            .and_then(|(ty, a, b)| Some(literal_value(ty, computed(operation, ty, a, b)?))),
        eval::Machine::Wrapping(operation) => operands(kernel, args)?
            .and_then(|(ty, a, b)| Some(literal_value(ty, wrapped(operation, ty, a, b)?))),
        eval::Machine::Conversion(conversion) => conversion_operands(kernel, args)?
            .and_then(|(value, to)| Some(literal_value(to, converted(conversion, to, value)?))),
    })
}

/// The sign `value` computes to, when it is a constructor of `Sign`.
pub fn sign_of(kernel: &mut Kernel, value: &Value) -> Result<Option<Sign>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let value = whnf(kernel, value)?;
    let ValueKind::Ctor(id, args) = value.kind() else {
        return Ok(None);
    };
    Ok(match Some(*id) {
        _ if !args.is_empty() => None,
        id if id == builtins.unsigned => Some(Sign::Unsigned),
        id if id == builtins.signed => Some(Sign::Signed),
        _ => None,
    })
}

/// The option `ty`: its parameters, then `.Some`, the constructor of one
/// field, with the type of that field in weak head normal form, and
/// `.None`, the constructor of none. `None` when `ty` is no type former of
/// those two constructors and no index.
fn some_or_none(
    kernel: &mut Kernel,
    ty: &Value,
) -> Result<Option<(Vec<Value>, eval::Answer, CtorId)>, Refusal> {
    let ValueKind::TypeCon(former, args) = ty.kind() else {
        return Ok(None);
    };
    let Some(decl) = kernel.signature.type_con(*former) else {
        return Ok(None);
    };
    let params = kernel.store.telescope_len(decl.params) as usize;
    let indices = kernel.store.telescope_len(decl.indices);
    let (&[one, other], 0) = (decl.ctors.as_slice(), indices) else {
        return Ok(None);
    };
    let Some(taken) = args.get(..params) else {
        return Ok(None);
    };
    let fields = |ctor: CtorId| {
        kernel
            .signature
            .ctor(ctor)
            .and_then(|decl| kernel.store.telescope(decl.fields))
    };
    let (some, field, none) = match (fields(one), fields(other)) {
        (Some([field]), Some([])) => (one, *field, other),
        (Some([]), Some([field])) => (other, *field, one),
        _ => return Ok(None),
    };
    let env = Env::new().extend(taken);
    let field = eval::eval(kernel, &env, field.ty)?;
    let field = whnf(kernel, &field)?;
    Ok(Some((taken.to_vec(), (some, field), none)))
}

/// `pow2` of the bits of a width, less one: the highest value of an
/// unsigned type of that width.
pub fn highest(width: Width) -> BigUint {
    BigUint::from(mask(width))
}

#[cfg(test)]
mod tests {
    use super::*;

    const fn of(sign: Sign, width: Width) -> IntegerType {
        IntegerType { sign, width }
    }

    const I8: IntegerType = of(Sign::Signed, Width::W8);
    const U8: IntegerType = of(Sign::Unsigned, Width::W8);
    const I64: IntegerType = of(Sign::Signed, Width::W64);

    #[test]
    fn the_bits_of_a_signed_type_are_read_in_two_s_complement() {
        assert_eq!(value_of(I8, 0xff), -1);
        assert_eq!(value_of(I8, 0x80), -128);
        assert_eq!(value_of(I8, 0x7f), 127);
        assert_eq!(value_of(U8, 0xff), 255);
        assert_eq!(value_of(I64, u64::MAX), -1);
        assert_eq!(value_of(IntegerType::U64, u64::MAX), i128::from(u64::MAX));
    }

    #[test]
    fn a_number_has_bits_only_in_a_type_that_holds_it() {
        assert_eq!(bits_in(I8, -1), Some(0xff));
        assert_eq!(bits_in(I8, -128), Some(0x80));
        assert_eq!(bits_in(I8, -129), None);
        assert_eq!(bits_in(I8, 128), None);
        assert_eq!(bits_in(U8, 255), Some(255));
        assert_eq!(bits_in(U8, 256), None);
        assert_eq!(bits_in(U8, -1), None);
        assert_eq!(bits_in(I64, -1), Some(u64::MAX));
        assert_eq!(bits_in(IntegerType::U64, 1i128 << 64), None);
    }

    #[test]
    fn a_division_rounds_towards_zero_and_its_remainder_has_the_sign_of_the_dividend() {
        assert_eq!(computed(Operation::Div, I8, -7, 2), bits_in(I8, -3));
        assert_eq!(computed(Operation::Rem, I8, -7, 2), bits_in(I8, -1));
        assert_eq!(computed(Operation::Rem, I8, 7, -2), bits_in(I8, 1));
        assert_eq!(computed(Operation::Div, I8, 7, 0), None);
        assert_eq!(computed(Operation::Div, I8, -128, -1), None);
        assert_eq!(computed(Operation::Rem, I8, -128, -1), None);
    }

    #[test]
    fn a_shift_takes_a_count_below_the_width_and_a_shift_right_keeps_the_sign() {
        assert_eq!(computed(Operation::Shl, U8, 0x81, 1), Some(0x02));
        assert_eq!(computed(Operation::Shl, U8, 1, 8), None);
        assert_eq!(computed(Operation::Shr, I8, -8, 1), bits_in(I8, -4));
        assert_eq!(computed(Operation::Shr, I8, -1, 7), bits_in(I8, -1));
        assert_eq!(computed(Operation::Shr, I8, 1, -1), None);
        assert_eq!(computed(Operation::Shl, I8, -1, 1), bits_in(I8, -2));
    }

    #[test]
    fn an_operation_on_bits_reads_the_two_patterns() {
        assert_eq!(computed(Operation::And, I8, -1, 0x0f), Some(0x0f));
        assert_eq!(computed(Operation::Xor, I8, -1, 0x0f), Some(0xf0));
        assert_eq!(computed(Operation::Or, U8, 0xf0, 0x0f), Some(0xff));
    }
}
