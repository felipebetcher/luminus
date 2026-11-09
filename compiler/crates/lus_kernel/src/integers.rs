//! Fixed integers on literals (`lang.md` 2.11, 2.12, 2.15).
//!
//! A literal of an integer type is its type and its bits. Its value is the
//! number the bits spell: as they stand on an unsigned type, and in two's
//! complement on a signed one. `natural` and `integer` of a literal are that value.
//!
//! An extern of `fixed_integers.lus` that computes, on literals, reduces to the
//! value its equation names. An operation an operator stands for gives its
//! result with `.Reflexivity`, or one side of a `Decision`. A wrapping form gives the
//! result modulo `power_of_two` of the width. A checked form gives `.Ok` of what
//! its operator gives, and `.Error` where the literals break what the
//! operator owes. A conversion gives the value in the target, and
//! `checked_convert` `.Some` of it or `.None`. A call of any other whose
//! literals break what it owes has no equation there, and stays stuck.
//!
//! The value a call gives is built from the extern's own result type at
//! the arguments, so it is of that type by construction: `.Reflexivity` is built
//! only when the two sides of its equation convert. So the arithmetic here
//! is held against the functions of `Natural` and of `Integer` that the library
//! states each operation with.

use lus_term::ids::{CtorId, GlobalId};
use lus_term::integer::{IntegerType, Named, Operation, Sign, Width};
use lus_term::library::Known;
use lus_term::store::Terms;
use num_bigint::{BigInt, BigUint};

use crate::eval::{self, whnf};
use crate::value::few;
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal};

/// The literal `value` computes to: its type and its bits.
///
/// # Cost
///
/// One [`whnf`] of `value`.
///
/// # Mirrors
///
/// `lus_core::integer::literal_of`, an integer literal read as its type and
/// its bits (`lang.md` 2.11). The core reads a value already forced.
///
/// # Called by
///
/// [`operands`], [`named_operands`], [`conversion_operands`],
/// [`crate::floats::float_literal`], `crate::eval::compute`.
pub fn literal<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<(IntegerType, u64)>, Refusal> {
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

/// How many bits a width has: `bits(width)` of `fixed_integers.lus`.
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
/// width of a signed type weighs minus `power_of_two` of the bits below it.
fn value_of(ty: IntegerType, bits: u64) -> i128 {
    let bits = bits & mask(ty.width);
    let top = 1u64 << (bits_of(ty.width) - 1);
    match ty.sign {
        Sign::Signed if bits & top != 0 => i128::from(bits) - (i128::from(top) << 1),
        _ => i128::from(bits),
    }
}

/// The bits of `number` in `ty`, or `None` when the type does not hold it:
/// an unsigned type goes from zero to below `power_of_two` of its width, and a
/// signed one from `integer_low` to below `integer_high`.
fn bits_in(ty: IntegerType, number: i128) -> Option<u64> {
    let width = bits_of(ty.width);
    let (low, high) = match ty.sign {
        Sign::Unsigned => (0, 1i128 << width),
        Sign::Signed => (-(1i128 << (width - 1)), 1i128 << (width - 1)),
    };
    if number < low || number >= high {
        return None;
    }
    // Two's complement: the number modulo `power_of_two` of the width.
    let wrapped = number.rem_euclid(1i128 << width);
    u64::try_from(wrapped).ok()
}

/// The value of a literal as a number of specification.
///
/// # Mirrors
///
/// [`lus_term::integer::IntegerType::number_of`], the number the bits of a
/// literal spell (`lang.md` 2.11).
pub fn number(ty: IntegerType, bits: u64) -> BigInt {
    BigInt::from(value_of(ty, bits))
}

/// A closed `Integer`: `.NonNegative` of the number, or `.Negative` of the `Natural` before
/// how far below zero it is, so every integer has one spelling (`lang.md`
/// 2.11). `None` when the library declares no `Integer`.
///
/// # Cost
///
/// Builds one constructor over one `Natural`. The number is copied once, linear in
/// its bits.
///
/// # Mirrors
///
/// `lus_core::eval::builtin_call`, where the integer of a literal has one
/// spelling: one constructor for a number not below zero, and one for a
/// negative number, over its magnitude less one (`lang.md` 2.11).
///
/// # Called by
///
/// `crate::eval::compute`.
pub fn int_value<S: Terms>(kernel: &Kernel<'_, S>, number: &BigInt) -> Option<Value> {
    let builtins = kernel.signature.builtins();
    let (ctor, field) = match number.to_biguint() {
        Some(value) => (builtins.ctor(Known::PreludeIntegerNonNegative)?, value),
        None => (
            builtins.ctor(Known::PreludeIntegerNegative)?,
            number.magnitude() - 1u32,
        ),
    };
    let field = Value::new(ValueKind::Nat(field));
    Some(Value::new(ValueKind::ctor(ctor, few![field])))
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
///
/// # Cost
///
/// One [`plain_ctor`]: one [`whnf`] and a lookup of the constructor in the
/// signature.
///
/// # Called by
///
/// `crate::eval::compute`.
pub fn bitwise_op<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<Bits>, Refusal> {
    Ok(match plain_ctor(kernel, value, 3)? {
        Some(0) => Some(Bits::And),
        Some(1) => Some(Bits::Or),
        Some(2) => Some(Bits::Xor),
        _ => None,
    })
}

/// The number of the constructor `value` computes to, when it has no
/// field and its type has `count` constructors.
fn plain_ctor<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    count: usize,
) -> Result<Option<u32>, Refusal> {
    let value = whnf(kernel, value)?;
    let ValueKind::Ctor(id, args, ..) = value.kind() else {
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
///
/// # Cost
///
/// One [`whnf`] of `value`, then a scan of the four widths.
///
/// # Mirrors
///
/// `lus_core::integer::width_at`, a key read as a width (`lang.md` 2.11).
///
/// # Called by
///
/// [`keys_type`], [`keys_of`], [`conversion_operands`], [`named_operands`],
/// `crate::arith::Translation::machine_int`.
pub fn width_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<Width>, Refusal> {
    let widths = kernel.signature.builtins().ctors(Known::WIDTHS);
    let value = whnf(kernel, value)?;
    let ValueKind::Ctor(id, args, ..) = value.kind() else {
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

/// The integer type whose keys `sign` and `width` compute to, when both are
/// constructors.
///
/// # Cost
///
/// One [`sign_of`] and one [`width_of`]: two [`whnf`].
///
/// # Called by
///
/// [`crate::floats::float`].
pub(crate) fn keys_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    sign: &Value,
    width: &Value,
) -> Result<Option<IntegerType>, Refusal> {
    let Some(sign) = sign_of(kernel, sign)? else {
        return Ok(None);
    };
    Ok(width_of(kernel, width)?.map(|width| IntegerType { sign, width }))
}

/// The bits of `number` in `ty`, or `None` when the type does not hold it.
///
/// # Mirrors
///
/// [`lus_term::integer::IntegerType::bits_of`], the bits of a number in a type
/// that holds it (`lang.md` 2.11).
///
/// # Called by
///
/// [`crate::floats::float`].
pub(crate) fn bits_of_number(ty: IntegerType, number: i128) -> Option<u64> {
    bits_in(ty, number)
}

/// True when `sign` and `width` compute to the constructors of the keys of
/// `ty`.
fn keys_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: IntegerType,
    sign: &Value,
    width: &Value,
) -> Result<bool, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let wanted_sign = match ty.sign {
        Sign::Unsigned => builtins.ctor(Known::FixedIntegersSignUnsigned),
        Sign::Signed => builtins.ctor(Known::FixedIntegersSignSigned),
    };
    let sign = whnf(kernel, sign)?;
    let signed = matches!(
        sign.kind(),
        ValueKind::Ctor(id, args, ..) if Some(*id) == wanted_sign && args.is_empty()
    );
    Ok(signed && width_of(kernel, width)? == Some(ty.width))
}

/// The two operands of an operation called with `arguments`: the sign, the
/// width, and two literals of the type of those keys. It gives the type
/// and the two values, or `None` when an operand is no literal or is of
/// another type.
///
/// # Cost
///
/// Two [`literal`], two [`whnf`], and when both are literals of one type one
/// [`keys_of`], which is one [`whnf`] of the sign and one [`width_of`]. The
/// values are read as `i128`, with no loop.
///
/// # Mirrors
///
/// `lus_core::eval::two_literals`, the two literals of one type an operation
/// takes (`lang.md` 2.12). The core does not compare the keys of the sign and
/// the width with the type of the literals; this one does.
///
/// # Called by
///
/// [`operation`], [`wrapping`], [`checked`], [`paired_literal`],
/// [`crate::eval::hole_type`].
pub fn operands<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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
        // The quotient by `power_of_two` of the count, rounded down: it keeps the
        // sign.
        Operation::Shr if counts => a.checked_shr(count?)?,
        _ => return None,
    };
    bits_in(ty, number)
}

/// True when two values of `ty` break what `operation` owes, so that its
/// checked form is `.Error` at them (`lang.md` 2.11, 2.15).
///
/// # Mirrors
///
/// `lus_core::eval::owes_what_fails`, whether the literals break what an
/// operation owes (`lang.md` 2.12).
///
/// # Called by
///
/// [`crate::eval::equation_hole`], [`crate::eval::hole_type`].
pub(crate) fn misses(operation: Operation, ty: IntegerType, a: i128, b: i128) -> bool {
    computed(operation, ty, a, b).is_none()
}

/// The value the equation of the operation `id`, which is `operation`,
/// names on `arguments` (`lang.md` 2.11, 2.15), or `None` when the call has no
/// equation that applies: an operand that is no literal, two literals of
/// two types, or literals that break what the operation owes.
///
/// `less` and `equal` are one side of their `Decision`. The proof `.Yes` or `.No`
/// holds is the decided hole of `Builtins.equations` for that answer,
/// applied to the keys and the operands, which typing accepts on literals
/// that satisfy it only. Two equal literals are `.Yes(.Reflexivity)`.
///
/// # Cost
///
/// One [`operands`] and one [`crate::eval::result_type`]. Then a comparison
/// builds its `Decision` with [`crate::eval::decide`], or with
/// [`crate::eval::decide_same`] for equal literals, which is one [`whnf`] and
/// one conversion. Any other operation builds `.Reflexivity` with
/// [`crate::eval::refl_pair`], one conversion of the equation. The arithmetic
/// is on `i128` and takes constant time.
///
/// # Mirrors
///
/// `lus_core::eval::operation_call`, the equation of an operation an operator
/// stands for (`lang.md` 2.12).
///
/// # Called by
///
/// [`crate::eval::equation`].
pub fn operation<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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
    let equations = kernel.signature.builtins().equations();
    let held = |hole: Option<_>| {
        let applied = args.get(..4)?.to_vec();
        Some(Value::new(ValueKind::Decided(
            hole?,
            few![Elim::App(applied.into())],
            crate::value::Env::new(),
        )))
    };
    match operation {
        Operation::Lt if a < b => eval::decide(kernel, &result, true, held(equations.lt_yes)),
        Operation::Lt => eval::decide(kernel, &result, false, held(equations.lt_no)),
        Operation::Le if a <= b => eval::decide(kernel, &result, true, held(equations.le_yes)),
        Operation::Le => eval::decide(kernel, &result, false, held(equations.le_no)),
        Operation::Eq if a == b => eval::decide_same(kernel, &result),
        Operation::Eq => eval::decide(kernel, &result, false, held(equations.eq_no)),
        Operation::Ne if a != b => eval::decide(kernel, &result, true, held(equations.ne_yes)),
        Operation::Ne => eval::decide(kernel, &result, false, held(equations.ne_no)),
        _ => match computed(operation, ty, a, b) {
            Some(bits) => eval::refl_pair(kernel, &result, literal_value(ty, bits)),
            None => Ok(None),
        },
    }
}

/// The wrapping form of `operation`, `id`, on `arguments`: the bits of the sum,
/// the difference or the product, cut to the width, with `.Reflexivity`
/// (`lang.md` 2.11). It owes nothing, so two literals of one type always
/// reduce.
///
/// # Cost
///
/// One [`operands`], one [`crate::eval::result_type`] and one
/// [`crate::eval::refl_pair`], which converts the two sides of the equation.
/// The arithmetic is on `i128` and takes constant time.
///
/// # Mirrors
///
/// `lus_core::eval::wrapping_call`, the equation of a wrapping form (`lang.md`
/// 2.11).
///
/// # Called by
///
/// [`crate::eval::equation`].
pub fn wrapping<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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
    // Two's complement: the operation on the two patterns, modulo `power_of_two`
    // of the width, which divides `power_of_two` of the bits of the arithmetic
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

/// The checked form of `operation`, `id`, on `arguments`: `.Ok` of the result
/// with `.Reflexivity` where the literals satisfy what the operator owes, and
/// `.Error` where they do not (`lang.md` 2.11, 2.15). The proof the
/// `.Error` holds is the decided hole of `Builtins.equations` for that form,
/// applied to the keys and the operands, which typing accepts on literals
/// that break what the operator owes only.
///
/// # Cost
///
/// One [`operands`], one [`crate::eval::result_type`] and one
/// [`crate::eval::sum_or_not`], which reads the field types of the two
/// constructors of the result. Then one [`crate::eval::refl_pair`], a
/// conversion of the equation, for `.Ok`, or the hole for `.Error` from
/// [`crate::eval::misses_hole`]. The arithmetic takes constant time.
///
/// # Mirrors
///
/// `lus_core::eval::checked_call`, the equation of a checked form (`lang.md`
/// 2.11).
///
/// # Called by
///
/// [`crate::eval::equation`].
pub fn checked<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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
            let proof = ValueKind::Decided(
                hole,
                few![Elim::App(applied.to_vec().into())],
                crate::value::Env::new(),
            );
            (error.0, Value::new(proof))
        }
    };
    let mut all = params;
    all.push(field);
    Ok(Some(Value::new(ValueKind::ctor(ctor, all.into()))))
}

/// The conversion `id` on `arguments`: the keys of the source, the keys of the
/// target, and a literal of the source (`lang.md` 2.11). `convert` is the
/// value in the target with `.Reflexivity`, where the target holds it, and is
/// stuck where it does not. `wrapping_convert` is the value modulo `power_of_two` of
/// the width of the target. `checked_convert` is `.Some` of what `convert`
/// gives, and `.None` where the target does not hold the value.
///
/// # Cost
///
/// One [`conversion_operands`], which is one [`literal`], one [`keys_of`] and
/// one [`sign_of`] and one [`width_of`], and one [`crate::eval::result_type`].
/// Then one [`crate::eval::refl_pair`], a conversion of the equation.
/// `checked_convert` also evaluates the field type of `.Some` with
/// [`some_or_none`].
///
/// # Mirrors
///
/// `lus_core::eval::conversion_call`, the equation of a conversion (`lang.md`
/// 2.11). The core does not compare the keys of the source with the type of the
/// literal; this one does.
///
/// # Called by
///
/// [`crate::eval::equation`].
pub fn conversion<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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
                return Ok(Some(Value::new(ValueKind::ctor(none, params.into()))));
            };
            let Some(pair) = eval::refl_pair(kernel, &some.1, literal_value(to, bits))? else {
                return Ok(None);
            };
            let mut all = params;
            all.push(pair);
            Ok(Some(Value::new(ValueKind::ctor(some.0, all.into()))))
        }
    }
}

/// The value of the literal a conversion converts, and the type it converts
/// to, read off its arguments: the keys of the source, the keys of the
/// target, and a literal of the source.
fn conversion_operands<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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

/// The bits `convert` or `wrapping_convert` gives of `value` in `to`: the value
/// where `to` holds it, and the value modulo `power_of_two` of the width of `to`.
/// `None` for `checked_convert`, and for `convert` where `to` does not hold
/// the value.
fn converted(conversion: eval::Conversion, to: IntegerType, value: i128) -> Option<u64> {
    match conversion {
        eval::Conversion::Exact => bits_in(to, value),
        eval::Conversion::Wrap => u64::try_from(value.rem_euclid(1i128 << bits_of(to.width))).ok(),
        eval::Conversion::Checked => None,
    }
}

/// The literal the equation of `which` pairs with `.Reflexivity` on `arguments`: what
/// an operation of arithmetic, on bits or of a shift, a wrapping form,
/// `convert` and `wrapping_convert` give (`lang.md` 2.11). It is computed on
/// the literals alone: nothing is evaluated of the result type. `None` for
/// `less`, `equal`, a checked form and `checked_convert`, whose values are no
/// such pair, when an argument is no literal, and where the literals break
/// what the operation owes.
///
/// # Cost
///
/// One [`operands`], [`conversion_operands`] or [`named_operands`], by the
/// form, and the arithmetic of the literal. It reads no result type and
/// converts nothing.
///
/// # Called by
///
/// `crate::strict::paired`.
pub fn paired_literal<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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
        // A float is no integer literal.
        eval::Machine::Float(_) => None,
        // The two that give two integers are no pair.
        eval::Machine::Named(named) => {
            named_operands(kernel, named, args)?.and_then(|(ty, values)| {
                match named_results(named, ty, &values)?.as_slice() {
                    &[one] => Some(literal_value(ty, one)),
                    _ => None,
                }
            })
        }
    })
}

/// The named operation `named`, `id`, on `arguments`: the integers it gives,
/// with `.Reflexivity` (`lang.md` 2.11). Where a carry or a borrow is not 0 or 1
/// the call has no equation.
///
/// # Cost
///
/// One [`named_operands`], one literal for each operand, at most four, and the
/// keys. [`named_results`] loops over the bits of the width, at most 64, for
/// `count_ones`, `count_leading_zeros`, `count_trailing_zeros` and `reverse_bits`. Then one
/// [`crate::eval::result_type`] and one [`crate::eval::refl_tuple`], a
/// conversion of the equation.
///
/// # Mirrors
///
/// `lus_core::eval::named_call`, the equation of a named operation (`lang.md`
/// 2.11). The core does not compare the keys with the type of the literals;
/// this one does.
///
/// # Called by
///
/// [`crate::eval::equation`].
pub fn named<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    named: Named,
    id: GlobalId,
    args: &[Value],
) -> Result<Option<Value>, Refusal> {
    let Some((ty, values)) = named_operands(kernel, named, args)? else {
        return Ok(None);
    };
    let Some(bits) = named_results(named, ty, &values) else {
        return Ok(None);
    };
    let Some(result) = eval::result_type(kernel, id, args)? else {
        return Ok(None);
    };
    let firsts = bits
        .into_iter()
        .map(|bits| literal_value(ty, bits))
        .collect();
    eval::refl_tuple(kernel, &result, firsts)
}

/// The operands of a named operation called with `arguments`: its keys, the sign
/// and the width or the width alone of the three on unsigned values, then
/// literals of the type of those keys. It gives the type and the values, or
/// `None` when an operand is no literal or is of another type.
fn named_operands<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    named: Named,
    args: &[Value],
) -> Result<Option<(IntegerType, Vec<i128>)>, Refusal> {
    let (keys, count) = (named.keys(), named.operands());
    let Some(written) = args.get(keys..keys + count) else {
        return Ok(None);
    };
    let mut found: Option<IntegerType> = None;
    let mut values = Vec::with_capacity(count);
    for operand in written {
        let Some((ty, bits)) = literal(kernel, operand)? else {
            return Ok(None);
        };
        if found.is_some_and(|other| other != ty) {
            return Ok(None);
        }
        found = Some(ty);
        values.push(value_of(ty, bits));
    }
    let Some(ty) = found else {
        return Ok(None);
    };
    let keyed = match (keys, args) {
        (2, [sign, width, ..]) => keys_of(kernel, ty, sign, width)?,
        (1, [width, ..]) => ty.sign == Sign::Unsigned && width_of(kernel, width)? == Some(ty.width),
        _ => false,
    };
    Ok(keyed.then_some((ty, values)))
}

/// What a named operation gives of values of `ty`, as the bits of each
/// integer of its result, read off its statement in `fixed_integers.lus` over the
/// pattern of each value: the value modulo `power_of_two` of the width. `None`
/// where a carry or a borrow is not 0 or 1.
fn named_results(named: Named, ty: IntegerType, values: &[i128]) -> Option<Vec<u64>> {
    let width = bits_of(ty.width);
    let modulus = 1i128 << width;
    let pattern = |value: i128| value.rem_euclid(modulus);
    let bit = |value: i128, at: u32| (pattern(value) >> at) & 1;
    let bits = |value: i128| u64::try_from(pattern(value)).ok();
    let count = |zeros: usize| i128::try_from(zeros).ok();
    let a = *values.first()?;
    let b = values.get(1).copied();
    let one = |value: i128| Some(vec![bits(value)?]);
    match named {
        // -1 less the value, which is the highest value less it on an
        // unsigned type.
        Named::Not => one(-1 - a),
        Named::Popcount => one((0..width).map(|at| bit(a, at)).sum()),
        Named::Clz => one(count(
            (0..width).rev().take_while(|at| bit(a, *at) == 0).count(),
        )?),
        Named::Ctz => one(count((0..width).take_while(|at| bit(a, *at) == 0).count())?),
        Named::Bswap => {
            let bytes = width / 8;
            let digit = |at: u32| (pattern(a) >> (8 * at)) & 0xff;
            one((0..bytes)
                .map(|at| digit(at) << (8 * (bytes - 1 - at)))
                .sum())
        }
        Named::Bitreverse => one((0..width).map(|at| bit(a, at) << (width - 1 - at)).sum()),
        Named::Min => one(a.min(b?)),
        Named::Max => one(a.max(b?)),
        Named::RotateLeft | Named::RotateRight => {
            // `rotation(w, s, n)` of the prelude, with `s` the count modulo
            // the width, or the width less it.
            let turn = u32::try_from(pattern(b?) % i128::from(width)).ok()?;
            let by = match named {
                Named::RotateLeft => turn,
                _ => width - turn,
            };
            let n = pattern(a);
            let stays = 1i128 << (width - by);
            one((n % stays) * (1i128 << by) + n / stays)
        }
        Named::MulWide => {
            let product = u128::try_from(a).ok()? * u128::try_from(b?).ok()?;
            let low = u64::try_from(product % (1u128 << width)).ok()?;
            let high = u64::try_from(product >> width).ok()?;
            Some(vec![low, high])
        }
        Named::AddCarry => {
            let carry = *values.get(2)?;
            if !(0..=1).contains(&carry) {
                return None;
            }
            let sum = a + b? + carry;
            Some(vec![bits(sum)?, u64::try_from(sum / modulus).ok()?])
        }
        Named::SubBorrow => {
            let borrow = *values.get(2)?;
            if !(0..=1).contains(&borrow) {
                return None;
            }
            let diff = a - b? - borrow;
            Some(vec![bits(diff)?, u64::from(diff < 0)])
        }
    }
}

/// The sign `value` computes to, when it is a constructor of `Sign`.
///
/// # Cost
///
/// One [`whnf`] of `value`.
///
/// # Mirrors
///
/// `lus_core::integer::sign_at`, a key read as a sign (`lang.md` 2.11).
///
/// # Called by
///
/// [`keys_type`], [`keys_of`], [`conversion_operands`],
/// `crate::arith::Translation::machine_int`.
pub fn sign_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<Sign>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let value = whnf(kernel, value)?;
    let ValueKind::Ctor(id, args, ..) = value.kind() else {
        return Ok(None);
    };
    Ok(match Some(*id) {
        _ if !args.is_empty() => None,
        id if id == builtins.ctor(Known::FixedIntegersSignUnsigned) => Some(Sign::Unsigned),
        id if id == builtins.ctor(Known::FixedIntegersSignSigned) => Some(Sign::Signed),
        _ => None,
    })
}

/// The option `ty`: its parameters, then `.Some`, the constructor of one
/// field, with the type of that field in weak head normal form, and
/// `.None`, the constructor of none. `None` when `ty` is no type former of
/// those two constructors and no index.
fn some_or_none<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<(Vec<Value>, eval::Answer, CtorId)>, Refusal> {
    let ValueKind::TypeCon(former, args, ..) = ty.kind() else {
        return Ok(None);
    };
    let Some(decl) = kernel.signature.type_con(*former) else {
        return Ok(None);
    };
    let params = kernel.store.telescope_len(decl.own_params) as usize;
    let indices = kernel.store.telescope_len(decl.own_indices);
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
            .and_then(|decl| kernel.store.telescope(decl.own_fields))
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

/// `power_of_two` of the bits of a width, less one: the highest value of an
/// unsigned type of that width.
pub fn highest(width: Width) -> BigUint {
    BigUint::from(mask(width))
}

/// The integer type `ty` is, where it is `FixedInteger` of a closed sign and
/// width (`lang.md` 2.11).
///
/// # Cost
///
/// One [`whnf`] of `ty`, and one [`keys_type`].
///
/// # Called by
///
/// `crate::strict::cells::Machine::read_bytes`.
pub(crate) fn closed_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
) -> Result<Option<IntegerType>, Refusal> {
    let fixed = kernel
        .signature
        .builtins()
        .global(Known::FixedIntegersFixedInteger);
    let ty = whnf(kernel, ty)?;
    let ValueKind::Global(id, spine, ..) = ty.kind() else {
        return Ok(None);
    };
    if Some(*id) != fixed {
        return Ok(None);
    }
    match spine.as_slice() {
        [crate::value::Elim::App(args)] => match args.as_slice() {
            [sign, width] => keys_type(kernel, sign, width),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// The type `FixedInteger(sign, width)` of an integer type, as a value.
/// `None` where the library does not name its former and keys.
///
/// # Cost
///
/// Constant.
///
/// # Called by
///
/// `crate::strict::cells::Machine::freeze_bytes`.
pub(crate) fn type_value<S: Terms>(kernel: &Kernel<'_, S>, ty: IntegerType) -> Option<Value> {
    let builtins = kernel.signature.builtins();
    let fixed = builtins.global(Known::FixedIntegersFixedInteger)?;
    let sign = match ty.sign {
        Sign::Unsigned => builtins.ctor(Known::FixedIntegersSignUnsigned)?,
        Sign::Signed => builtins.ctor(Known::FixedIntegersSignSigned)?,
    };
    let at = Width::ALL.iter().position(|width| *width == ty.width)?;
    let width = builtins.ctors(Known::WIDTHS).get(at).copied().flatten()?;
    let sign = Value::new(ValueKind::ctor(sign, crate::value::Few::new()));
    let width = Value::new(ValueKind::ctor(width, crate::value::Few::new()));
    Some(Value::new(ValueKind::Global(
        fixed,
        crate::value::few![crate::value::Elim::App(crate::value::few![sign, width])],
        None,
    )))
}
