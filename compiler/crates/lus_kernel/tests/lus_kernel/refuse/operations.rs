//! Fixed integers on literals (`lang.md` 2.11, 2.15): `natural` and `integer` of
//! a literal are that literal as a `Natural` and as an `Integer`, the functions of
//! `Natural` compute in binary on closed numbers, and an operation on two
//! literals of one type reduces to the value its equation names where the
//! literals satisfy what it owes.
//!
//! Each test states that two terms are one: `given: Is(a)` is taken where
//! an `Is(b)` is expected, with `Is` a declared family. The kernel accepts
//! when `a` computes to `b`, and refuses the mismatch when a call stays
//! stuck.

use lus_core::ids::{CtorId, DecidedId, GlobalId, TermId, TypeConId};
use lus_core::integer::{IntegerType, Operation, Sign, Width};
use lus_core::library::{Found, Known};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, DecidedData, Range, Term};
use lus_kernel::eval::{eval, whnf};
use lus_kernel::value::Env;
use lus_kernel::{Kernel, Why};
use num_bigint::BigUint;

use super::integers::Machine;
use crate::fixture::Case;

const fn of(sign: Sign, width: Width) -> IntegerType {
    IntegerType { sign, width }
}

const U8: IntegerType = of(Sign::Unsigned, Width::W8);
const U16: IntegerType = of(Sign::Unsigned, Width::W16);
const U32: IntegerType = of(Sign::Unsigned, Width::W32);
const U64: IntegerType = of(Sign::Unsigned, Width::W64);
const I8: IntegerType = of(Sign::Signed, Width::W8);
const I16: IntegerType = of(Sign::Signed, Width::W16);
const I32: IntegerType = of(Sign::Signed, Width::W32);
const I64: IntegerType = of(Sign::Signed, Width::W64);

/// The bits of a number in a type, in two's complement.
fn bits(ty: IntegerType, number: i128) -> u64 {
    let mask = u64::MAX >> (64 - ty.width.bits());
    // The low 64 bits of the number are its two's complement there.
    (number as u64) & mask
}

/// The integers of `fixed_integers.lus` and the numbers of the prelude they speak
/// of, declared as the library declares them. The functions of `Natural` have
/// no body: the rules on closed numbers compute them, and nothing else
/// does.
struct World {
    m: Machine,
    int: TypeConId,
    non_neg: CtorId,
    neg: CtorId,
    add: GlobalId,
    sub: GlobalId,
    mul: GlobalId,
    div: GlobalId,
    rem: GlobalId,
    pow2: GlobalId,
    bitwise: GlobalId,
    bit_ops: [CtorId; 3],
    int_diff: GlobalId,
    nat_of: GlobalId,
    int_of: GlobalId,
}

impl World {
    fn new() -> World {
        let mut m = Machine::new();
        let fx = &mut m.fx;
        let nat = fx.nat_ty();

        // Integer = type { NonNeg(value: Natural), Neg(pred: Natural) };
        let int = fx.b.declare_type("Integer", &[], &[]);
        let value = fx.many("value", nat);
        let non_neg = fx.b.declare_ctor(int, "NonNeg", &[value], &[]);
        let pred = fx.many("predecessor", nat);
        let neg = fx.b.declare_ctor(int, "Neg", &[pred], &[]);
        let int_ty = fx.b.type_con(int);

        // extern add, sub, mul, div, rem: function (a: Natural, b: Natural) -> Natural;
        let a = fx.many("a", nat);
        let b = fx.many("b", nat);
        let two = fx.b.pi(&[a, b], nat);
        let [add, sub, mul, div, rem] = ["natural_sum", "sub", "natural_product", "div", "rem"]
            .map(|name| fx.declare(name, two, None, GlobalKind::Extern, true));
        // extern pow2: function (w: Natural) -> Natural;
        let w = fx.many("w", nat);
        let one = fx.b.pi(&[w], nat);
        let pow2 = fx.declare("pow2", one, None, GlobalKind::Extern, true);
        // extern int_diff: function (a: Natural, b: Natural) -> Integer;
        let to_int = fx.b.pi(&[a, b], int_ty);
        let int_diff = fx.declare("int_diff", to_int, None, GlobalKind::Extern, true);

        // Bitwise = type { And, Or, Xor };
        // extern bitwise: function (op: Bitwise, w: Natural, a: Natural, b: Natural) -> Natural;
        let ops = fx.b.declare_type("Bitwise", &[], &[]);
        let bit_ops = ["And", "Or", "Xor"].map(|name| fx.b.declare_ctor(ops, name, &[], &[]));
        let ops_ty = fx.b.type_con(ops);
        let op = fx.many("operation", ops_ty);
        let four = fx.b.pi(&[op, w, a, b], nat);
        let bitwise = fx.declare("bitwise", four, None, GlobalKind::Extern, true);

        // extern nat: function (width: Width, x: FixedInteger(.Unsigned, width)) -> Natural;
        let width_ty = fx.b.type_con(m.width);
        let width = fx.erased("width", width_ty);
        let unsigned = fx.ctor(m.signs[0]);
        let width_var = fx.var(0);
        let word = fx.call(m.integer, &[unsigned, width_var]);
        let x = fx.many("x", word);
        let nat_ty = fx.b.pi(&[width, x], nat);
        let nat_of = fx.declare("natural", nat_ty, None, GlobalKind::Extern, true);

        // extern int: function (sign: Sign, width: Width, x: FixedInteger(sign, width)) -> Integer;
        let sign_ty = fx.b.type_con(m.sign);
        let sign = fx.erased("sign", sign_ty);
        let sign_var = fx.var(1);
        let width_var = fx.var(0);
        let any = fx.call(m.integer, &[sign_var, width_var]);
        let x = fx.many("x", any);
        let of_int = fx.b.pi(&[sign, width, x], int_ty);
        let int_of = fx.declare("integer", of_int, None, GlobalKind::Extern, true);

        let builtins = fx.b.signature.builtins_mut();
        builtins.set(Known::PreludeInteger, Found::Type(int));
        builtins.set(Known::PreludeIntegerNonNegative, Found::Ctor(non_neg));
        builtins.set(Known::PreludeIntegerNegative, Found::Ctor(neg));
        builtins.set(Known::PreludeNaturalSum, Found::Global(add));
        builtins.set(Known::PreludeTruncatedDifference, Found::Global(sub));
        builtins.set(Known::PreludeNaturalProduct, Found::Global(mul));
        builtins.set(Known::PreludeNaturalTotalQuotient, Found::Global(div));
        builtins.set(Known::PreludeNaturalTotalRemainder, Found::Global(rem));
        builtins.set(Known::PreludePowerOfTwo, Found::Global(pow2));
        builtins.set(Known::PreludeBitwise, Found::Global(bitwise));
        builtins.set(Known::PreludeSignedDifference, Found::Global(int_diff));
        builtins.set(Known::FixedIntegersNatural, Found::Global(nat_of));
        builtins.set(Known::FixedIntegersInteger, Found::Global(int_of));
        World {
            m,
            int,
            non_neg,
            neg,
            add,
            sub,
            mul,
            div,
            rem,
            pow2,
            bitwise,
            bit_ops,
            int_diff,
            nat_of,
            int_of,
        }
    }

    /// The constructors of the keys of a type.
    fn keys(&mut self, ty: IntegerType) -> [TermId; 2] {
        let sign = match ty.sign {
            Sign::Unsigned => self.m.signs[0],
            Sign::Signed => self.m.signs[1],
        };
        let width = match ty.width {
            Width::W8 => self.m.widths[0],
            Width::W16 => self.m.widths[1],
            Width::W32 => self.m.widths[2],
            Width::W64 => self.m.widths[3],
        };
        [self.m.fx.ctor(sign), self.m.fx.ctor(width)]
    }

    /// The literal of `ty` of that number.
    fn lit(&mut self, ty: IntegerType, number: i128) -> TermId {
        self.m.fx.b.add(Term::Integer(ty, bits(ty, number)))
    }

    fn nat_ty(&mut self) -> TermId {
        self.m.fx.nat_ty()
    }

    fn int_ty(&mut self) -> TermId {
        self.m.fx.b.type_con(self.int)
    }

    /// A closed `Natural`.
    fn number(&mut self, value: u128) -> TermId {
        self.m.fx.b.big_nat_lit(BigUint::from(value))
    }

    /// A closed `Integer`, as its one spelling: `.NonNegative(value)`, or
    /// `.Negative(predecessor)` for `-(predecessor + 1)`.
    fn int(&mut self, value: i128) -> TermId {
        if value >= 0 {
            let field = self.number(value.unsigned_abs());
            self.m.fx.ctor_app(self.non_neg, &[field])
        } else {
            let field = self.number(value.unsigned_abs() - 1);
            self.m.fx.ctor_app(self.neg, &[field])
        }
    }

    /// `natural(x)` of the literal of an unsigned `ty` of that number.
    fn nat_of(&mut self, ty: IntegerType, number: i128) -> TermId {
        let [_, width] = self.keys(ty);
        let x = self.lit(ty, number);
        self.m.fx.call(self.nat_of, &[width, x])
    }

    /// `integer(x)` of the literal of `ty` of that number.
    fn int_of(&mut self, ty: IntegerType, number: i128) -> TermId {
        let [sign, width] = self.keys(ty);
        let x = self.lit(ty, number);
        self.m.fx.call(self.int_of, &[sign, width, x])
    }

    /// A call of a function of two `Natural`.
    fn two(&mut self, function: GlobalId, a: u128, b: u128) -> TermId {
        let a = self.number(a);
        let b = self.number(b);
        self.m.fx.call(function, &[a, b])
    }

    /// `power_of_two(w)`.
    fn pow2(&mut self, w: u128) -> TermId {
        let w = self.number(w);
        self.m.fx.call(self.pow2, &[w])
    }

    /// `Is: function (ghost n: ty) -> Type` an extern, `given: Is(a)` an extern,
    /// and `x: Is(b) = given;`: the kernel accepts when `a` and `b` are one
    /// value.
    fn same(mut self, ty: TermId, a: TermId, b: TermId) -> Case {
        let fx = &mut self.m.fx;
        let n = fx.erased("n", ty);
        let sort = fx.sort();
        let family = fx.b.pi(&[n], sort);
        let is = fx.declare("Is", family, None, GlobalKind::Extern, true);
        let of_a = fx.call(is, &[a]);
        let given = fx.declare("given", of_a, None, GlobalKind::Extern, true);
        let of_b = fx.call(is, &[b]);
        let value = fx.b.global(given);
        let value = fx.here(value);
        let x = fx.define("x", of_b, value, true);
        let info = fx.info();
        self.m.fx.case(info, x)
    }

    /// The binders of an operation: `0 sign: Sign, 0 width: Width,
    /// a: FixedInteger(sign, width), b: FixedInteger(sign, width)`.
    fn operands(&mut self) -> [Binder; 4] {
        let fx = &mut self.m.fx;
        let sign_ty = fx.b.type_con(self.m.sign);
        let sign = fx.erased("sign", sign_ty);
        let width_ty = fx.b.type_con(self.m.width);
        let width = fx.erased("width", width_ty);
        let (sign_var, width_var) = (fx.var(1), fx.var(0));
        let a_ty = fx.call(self.m.integer, &[sign_var, width_var]);
        let a = fx.many("a", a_ty);
        let (sign_var, width_var) = (fx.var(2), fx.var(1));
        let b_ty = fx.call(self.m.integer, &[sign_var, width_var]);
        let b = fx.many("b", b_ty);
        [sign, width, a, b]
    }

    /// `(result: FixedInteger(sign, width), same: Equal(result, other))` under
    /// `depth` binders of which the first two are `sign` and `width`.
    /// `other` is the variable that many binders back from `same`: zero is
    /// `result` itself, an equation that always holds.
    fn pair(&mut self, depth: u32, other: u32) -> TermId {
        let fx = &mut self.m.fx;
        let (sign, width) = (fx.var(depth - 1), fx.var(depth - 2));
        let result_ty = fx.call(self.m.integer, &[sign, width]);
        let result = fx.many("result", result_ty);
        let (sign, width) = (fx.var(depth), fx.var(depth - 1));
        let of = fx.call(self.m.integer, &[sign, width]);
        let (left, right) = (fx.var(0), fx.var(other));
        let equation = fx.eq_of(of, left, right);
        let same = fx.erased("same", equation);
        fx.b.tuple_ty(&[result, same])
    }

    /// Declares the extern of an operation of arithmetic, on bits or of a
    /// shift, with an equation that always holds, and names it in the
    /// signature.
    fn declare_operation(&mut self, operation: Operation) -> GlobalId {
        let operands = self.operands();
        let result = self.pair(4, 0);
        let ty = self.m.fx.b.pi(&operands, result);
        let id = self.m.fx.declare(
            operation.known().name(),
            ty,
            None,
            GlobalKind::Extern,
            false,
        );
        self.m
            .fx
            .b
            .signature
            .builtins_mut()
            .set(operation.known(), Found::Global(id));
        id
    }

    /// The result of `operation` on two literals of `ty`, the first field
    /// of what the call gives.
    fn result(&mut self, operation: Operation, ty: IntegerType, a: i128, b: i128) -> TermId {
        let id = self.declare_operation(operation);
        self.result_of(id, ty, a, b)
    }

    /// The first field of what the extern `id` gives on two literals of
    /// `ty`.
    fn result_of(&mut self, id: GlobalId, ty: IntegerType, a: i128, b: i128) -> TermId {
        let [sign, width] = self.keys(ty);
        let a = self.lit(ty, a);
        let b = self.lit(ty, b);
        let call = self.m.fx.call(id, &[sign, width, a, b]);
        self.m.fx.b.proj(call, 0, "result")
    }
}

/// `operation` on `a` and `b` at `ty` is the literal of `wanted`.
fn gives(operation: Operation, ty: IntegerType, a: i128, b: i128, wanted: i128) {
    let mut world = World::new();
    let found = world.result(operation, ty, a, b);
    let wanted = world.lit(ty, wanted);
    let of = world.m.ty(ty);
    world.same(of, found, wanted).accepted();
}

/// `operation` on `a` and `b` at `ty` has no equation: the call is no
/// literal.
fn stuck(operation: Operation, ty: IntegerType, a: i128, b: i128) {
    for wanted in [0, 1] {
        let mut world = World::new();
        let found = world.result(operation, ty, a, b);
        let wanted = world.lit(ty, wanted);
        let of = world.m.ty(ty);
        world.same(of, found, wanted).refused(Why::Mismatch);
    }
}

// ---- nat and int -----------------------------------------------------------------

#[test]
fn nat_of_a_literal_is_that_literal_at_every_width() {
    for (ty, highest) in [
        (U8, u128::from(u8::MAX)),
        (U16, u128::from(u16::MAX)),
        (U32, u128::from(u32::MAX)),
        (U64, u128::from(u64::MAX)),
    ] {
        for value in [0, 7, highest] {
            let mut world = World::new();
            let found = world.nat_of(ty, value as i128);
            let wanted = world.number(value);
            let nat = world.nat_ty();
            world.same(nat, found, wanted).accepted();
        }
    }
}

#[test]
fn nat_of_a_literal_is_no_other_number() {
    let mut world = World::new();
    let found = world.nat_of(U8, 7);
    let wanted = world.number(8);
    let nat = world.nat_ty();
    world.same(nat, found, wanted).refused(Why::Mismatch);
}

#[test]
fn int_of_a_literal_is_that_literal_at_every_sign_and_width() {
    let cases = [
        (U8, 255),
        (U16, 65535),
        (U32, 7),
        (U64, i128::from(u64::MAX)),
        (I8, 127),
        (I8, -1),
        (I8, -128),
        (I16, -300),
        (I32, i128::from(i32::MIN)),
        (I64, -1),
        (I64, i128::from(i64::MIN)),
        (I64, i128::from(i64::MAX)),
    ];
    for (ty, value) in cases {
        let mut world = World::new();
        let found = world.int_of(ty, value);
        let wanted = world.int(value);
        let int = world.int_ty();
        world.same(int, found, wanted).accepted();
    }
}

#[test]
fn the_top_bit_of_a_signed_literal_is_its_sign() {
    // The bits `0xff` are 255 of a `u8` and -1 of an `i8`.
    let mut world = World::new();
    let found = world.int_of(I8, -1);
    let wanted = world.int(255);
    let int = world.int_ty();
    world.same(int, found, wanted).refused(Why::Mismatch);
}

// ---- closed numbers --------------------------------------------------------------

#[test]
fn pow2_of_a_closed_width_is_a_closed_number() {
    let mut world = World::new();
    let found = world.pow2(64);
    let wanted = world.number(1u128 << 64);
    let nat = world.nat_ty();
    world.same(nat, found, wanted).accepted();
}

#[test]
fn pow2_reads_a_width_that_computes() {
    // pow2(add(60, 4)) less one is the highest `u64`.
    let mut world = World::new();
    let width = world.two(world.add, 60, 4);
    let power = world.m.fx.call(world.pow2, &[width]);
    let one = world.number(1);
    let found = world.m.fx.call(world.sub, &[power, one]);
    let wanted = world.number(u128::from(u64::MAX));
    let nat = world.nat_ty();
    world.same(nat, found, wanted).accepted();
}

#[test]
fn a_large_pow2_is_one_step() {
    let mut world = World::new();
    let found = world.pow2(4096);
    let wanted = world.m.fx.b.big_nat_lit(BigUint::from(1u32) << 4096u32);
    let nat = world.nat_ty();
    world.same(nat, found, wanted).accepted();
}

#[test]
fn pow2_of_a_width_no_memory_holds_is_a_limit() {
    let mut world = World::new();
    let found = world.pow2(1 << 40);
    let info = world.m.fx.info();
    let fx = &world.m.fx;
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    let refused = eval(&mut kernel, &Env::new(), found)
        .and_then(|value| whnf(&mut kernel, &value))
        .err();
    assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Limit));
}

/// One function of the fixture, by its name there.
type Named = fn(&World) -> GlobalId;

#[test]
fn the_functions_of_nat_compute_in_binary() {
    let big = 1u128 << 64;
    let cases: [(Named, u128, u128, u128); 9] = [
        (|w| w.mul, 1 << 32, 1 << 32, big),
        (|w| w.mul, 0, big, 0),
        (|w| w.div, big, 3, big / 3),
        (|w| w.rem, big, 10, 6),
        // Both are total: by zero, the quotient is zero and the remainder
        // is the dividend.
        (|w| w.div, 7, 0, 0),
        (|w| w.rem, 7, 0, 7),
        (|w| w.sub, big, 1, big - 1),
        (|w| w.sub, 1, big, 0),
        (|w| w.add, big, big, big * 2),
    ];
    for (function, a, b, wanted) in cases {
        let mut world = World::new();
        let found = world.two(function(&world), a, b);
        let wanted = world.number(wanted);
        let nat = world.nat_ty();
        world.same(nat, found, wanted).accepted();
    }
}

#[test]
fn a_function_of_nat_gives_no_other_number() {
    let mut world = World::new();
    let found = world.two(world.mul, 3, 4);
    let wanted = world.number(13);
    let nat = world.nat_ty();
    world.same(nat, found, wanted).refused(Why::Mismatch);
}

#[test]
fn bitwise_computes_on_the_low_bits() {
    // 202 is 0b1100_1010 and 15 is 0b0000_1111.
    let cases = [
        (0, 8, 202, 15, 10),
        (1, 8, 202, 15, 207),
        (2, 8, 202, 15, 197),
        // The bits past the width are cut.
        (1, 4, 0xf0, 0x0f, 0x0f),
        (2, 0, 202, 15, 0),
        (2, 64, 202, 15, 197),
    ];
    for (op, width, a, b, wanted) in cases {
        let mut world = World::new();
        let op = world.m.fx.ctor(world.bit_ops[op]);
        let width = world.number(width);
        let a = world.number(a);
        let b = world.number(b);
        let found = world.m.fx.call(world.bitwise, &[op, width, a, b]);
        let wanted = world.number(wanted);
        let nat = world.nat_ty();
        world.same(nat, found, wanted).accepted();
    }
}

#[test]
fn int_diff_is_the_difference_of_two_numbers() {
    let big = 1i128 << 64;
    for (a, b) in [(5, 3), (3, 5), (0, 0), (0, 1), (1 << 64, 1), (5, 1 << 64)] {
        let mut world = World::new();
        let found = world.two(world.int_diff, a, b);
        let wanted = world.int(a as i128 - b as i128);
        let int = world.int_ty();
        world.same(int, found, wanted).accepted();
    }
    // -(2^64) is `.Negative(2^64 - 1)`, and no `.NonNegative`.
    let mut world = World::new();
    let found = world.two(world.int_diff, 0, big as u128);
    let wanted = world.int(big);
    let int = world.int_ty();
    world.same(int, found, wanted).refused(Why::Mismatch);
}

// ---- the operations --------------------------------------------------------------

#[test]
fn a_sum_a_difference_and_a_product_that_fit_reduce() {
    gives(Operation::Add, U8, 200, 55, 255);
    gives(Operation::Add, I8, -100, -28, -128);
    gives(
        Operation::Add,
        U64,
        i128::from(u64::MAX) - 1,
        1,
        i128::from(u64::MAX),
    );
    gives(Operation::Sub, U8, 5, 5, 0);
    gives(Operation::Sub, I8, 0, 5, -5);
    gives(
        Operation::Sub,
        I64,
        i128::from(i64::MIN) + 1,
        1,
        i128::from(i64::MIN),
    );
    gives(Operation::Mul, U32, 65535, 65537, 4_294_967_295);
    gives(Operation::Mul, I16, -3, 4, -12);
    gives(
        Operation::Mul,
        I64,
        -1,
        i128::from(i64::MAX),
        -i128::from(i64::MAX),
    );
}

#[test]
fn a_result_that_does_not_fit_stays_stuck() {
    stuck(Operation::Add, U8, 200, 56);
    stuck(Operation::Add, I8, 127, 1);
    stuck(Operation::Add, I8, -128, -1);
    stuck(Operation::Add, U64, i128::from(u64::MAX), 1);
    stuck(Operation::Sub, U8, 5, 6);
    stuck(Operation::Sub, I64, i128::from(i64::MIN), 1);
    stuck(Operation::Mul, U16, 256, 256);
    stuck(Operation::Mul, I64, i128::from(i64::MIN), -1);
    stuck(
        Operation::Mul,
        U64,
        i128::from(u64::MAX),
        i128::from(u64::MAX),
    );
}

#[test]
fn a_division_rounds_towards_zero() {
    gives(Operation::Div, U8, 255, 2, 127);
    gives(Operation::Div, I32, -7, 2, -3);
    gives(Operation::Div, I32, 7, -2, -3);
    gives(Operation::Rem, U8, 255, 2, 1);
    gives(Operation::Rem, I32, -7, 2, -1);
    gives(Operation::Rem, I32, 7, -2, 1);
}

#[test]
fn a_division_that_owes_what_does_not_hold_stays_stuck() {
    stuck(Operation::Div, U8, 7, 0);
    stuck(Operation::Rem, I16, 7, 0);
    // The lowest value by -1 is the one quotient that does not fit.
    stuck(Operation::Div, I8, -128, -1);
    stuck(Operation::Rem, I8, -128, -1);
}

#[test]
fn the_operations_on_bits_reduce_on_either_sign() {
    gives(Operation::And, U8, 202, 15, 10);
    gives(Operation::Or, U8, 202, 15, 207);
    gives(Operation::Xor, U8, 202, 15, 197);
    gives(Operation::And, I8, -1, 15, 15);
    gives(Operation::Xor, I8, -1, 15, -16);
    gives(
        Operation::Or,
        I64,
        i128::from(i64::MIN),
        1,
        i128::from(i64::MIN) + 1,
    );
}

#[test]
fn a_shift_by_a_count_below_the_width_reduces() {
    // 0x1234 gives 0x3400: the bits pushed past the width are lost.
    gives(Operation::Shl, U16, 0x1234, 8, 0x3400);
    gives(Operation::Shl, I8, 1, 7, -128);
    gives(Operation::Shr, U16, 0x1234, 8, 0x12);
    // A shift right of a signed integer keeps its sign.
    gives(Operation::Shr, I16, -300, 2, -75);
    gives(Operation::Shr, I8, -1, 7, -1);
    gives(Operation::Shl, U64, 1, 63, 1 << 63);
}

#[test]
fn a_shift_by_a_count_that_is_not_below_the_width_stays_stuck() {
    stuck(Operation::Shl, U8, 1, 8);
    stuck(Operation::Shr, U64, 1, 64);
    stuck(Operation::Shr, I8, 1, -1);
}

#[test]
fn the_result_is_built_only_when_its_equation_holds() {
    // `same: Equal(result, a)` holds of `a + 0`, and of no other sum.
    let declared = |world: &mut World| {
        let operands = world.operands();
        let result = world.pair(4, 2);
        let ty = world.m.fx.b.pi(&operands, result);
        let id = world
            .m
            .fx
            .declare("fixed_integer_sum", ty, None, GlobalKind::Extern, false);
        world
            .m
            .fx
            .b
            .signature
            .builtins_mut()
            .set(Operation::Add.known(), Found::Global(id));
        id
    };
    let mut world = World::new();
    let id = declared(&mut world);
    let found = world.result_of(id, U8, 200, 0);
    let wanted = world.lit(U8, 200);
    let of = world.m.ty(U8);
    world.same(of, found, wanted).accepted();

    let mut world = World::new();
    let id = declared(&mut world);
    let found = world.result_of(id, U8, 200, 55);
    let wanted = world.lit(U8, 255);
    let of = world.m.ty(U8);
    world.same(of, found, wanted).refused(Why::Mismatch);
}

#[test]
fn an_extern_the_signature_does_not_name_stays_stuck() {
    let mut world = World::new();
    let id = world.declare_operation(Operation::Add);
    world
        .m
        .fx
        .b
        .signature
        .builtins_mut()
        .clear(Operation::Add.known());
    let found = world.result_of(id, U8, 1, 2);
    let wanted = world.lit(U8, 3);
    let of = world.m.ty(U8);
    world.same(of, found, wanted).refused(Why::Mismatch);
}

// ---- lt and eq -------------------------------------------------------------------

/// `Decision`, `less` and `equal` of the library, with the proofs their equations
/// give on literals.
struct Decisions {
    world: World,
    dec: TypeConId,
    yes: CtorId,
    no: CtorId,
    less: GlobalId,
    lt: GlobalId,
    eq: GlobalId,
    lt_yes: DecidedId,
    lt_no: DecidedId,
    eq_no: DecidedId,
}

impl Decisions {
    fn new() -> Decisions {
        let mut world = World::new();
        // Dec = type (P: Type) { Yes(proof: P), No(refuted: function (p: P) -> Empty) };
        let fx = &mut world.m.fx;
        let sort = fx.sort();
        let p = fx.erased("P", sort);
        let dec = fx.b.declare_type("Decision", &[p], &[]);
        let p_var = fx.var(0);
        let proof = fx.erased("proof", p_var);
        let yes = fx.b.declare_ctor(dec, "Yes", &[proof], &[]);
        let p_var = fx.var(0);
        let premise = fx.erased("p", p_var);
        let empty = fx.b.type_con(fx.empty);
        let not = fx.b.pi(&[premise], empty);
        let refuted = fx.erased("refuted", not);
        let no = fx.b.declare_ctor(dec, "No", &[refuted], &[]);

        // extern Less: function (sign: Sign, width: Width,
        //     a: FixedInteger(sign, width), b: FixedInteger(sign, width)) -> Type;
        let operands = world.operands();
        let fx = &mut world.m.fx;
        let sort = fx.sort();
        let family = fx.b.pi(&operands, sort);
        let less = fx.declare("FixedIntegerLess", family, None, GlobalKind::Extern, true);

        // extern lt: function (...) -> Dec(Less(sign, width, a, b));
        let vars = [3, 2, 1, 0].map(|ix| fx.var(ix));
        let order = fx.call(less, &vars);
        let decided = fx.type_app(dec, &[order]);
        let lt_ty = fx.b.pi(&operands, decided);
        let lt = fx.declare("less", lt_ty, None, GlobalKind::Extern, false);

        // extern eq: function (...) -> Dec(Eq(FixedInteger(sign, width), a, b));
        let (sign, width) = (fx.var(3), fx.var(2));
        let of = fx.call(world.m.integer, &[sign, width]);
        let (a, b) = (fx.var(1), fx.var(0));
        let equal = fx.eq_of(of, a, b);
        let decided = fx.type_app(dec, &[equal]);
        let eq_ty = fx.b.pi(&operands, decided);
        let eq = fx.declare("equal", eq_ty, None, GlobalKind::Extern, false);

        // The proofs: the proposition of each `Decision` and its negation, under
        // the binders of the extern.
        let hole = |fx: &mut crate::fixture::Fx, body: TermId| {
            let goal = fx.b.pi(&operands, body);
            fx.b.store.add_decided(DecidedData {
                goal,
                hypotheses: Range::empty(),
                certificate: None,
            })
        };
        let negated = |fx: &mut crate::fixture::Fx, body: TermId| {
            let premise = fx.erased("p", body);
            let empty = fx.b.type_con(fx.empty);
            fx.b.pi(&[premise], empty)
        };
        let lt_yes = hole(fx, order);
        let not_less = negated(fx, order);
        let lt_no = hole(fx, not_less);
        let not_equal = negated(fx, equal);
        let eq_no = hole(fx, not_equal);

        let builtins = fx.b.signature.builtins_mut();
        builtins.set(Operation::Lt.known(), Found::Global(lt));
        builtins.set(Operation::Eq.known(), Found::Global(eq));
        builtins.equations_mut().lt_yes = Some(lt_yes);
        builtins.equations_mut().lt_no = Some(lt_no);
        builtins.equations_mut().eq_no = Some(eq_no);
        Decisions {
            world,
            dec,
            yes,
            no,
            less,
            lt,
            eq,
            lt_yes,
            lt_no,
            eq_no,
        }
    }

    /// The keys of `ty` and its two literals: what a comparison is called
    /// with.
    fn args(&mut self, ty: IntegerType, a: i128, b: i128) -> [TermId; 4] {
        let [sign, width] = self.world.keys(ty);
        let a = self.world.lit(ty, a);
        let b = self.world.lit(ty, b);
        [sign, width, a, b]
    }

    /// The proof `hole` applied to `arguments`, at `HERE`.
    fn proof(&mut self, hole: DecidedId, args: &[TermId]) -> TermId {
        let fx = &mut self.world.m.fx;
        let head = fx.b.add(Term::Decided(hole));
        let applied = fx.b.app(head, args);
        fx.here(applied)
    }

    /// `less(a, b)` at `ty` is `.Yes` when `holds`, and `.No` otherwise, of
    /// the proof its equation gives, taken at the literals `at`.
    fn lt_is(
        mut self,
        ty: IntegerType,
        (a, b): (i128, i128),
        holds: bool,
        at: (i128, i128),
    ) -> Case {
        let args = self.args(ty, a, b);
        let found = self.world.m.fx.call(self.lt, &args);
        let order = self.world.m.fx.call(self.less, &args);
        let (ctor, hole) = match holds {
            true => (self.yes, self.lt_yes),
            false => (self.no, self.lt_no),
        };
        let at = self.args(ty, at.0, at.1);
        let proof = self.proof(hole, &at);
        let wanted = self.world.m.fx.ctor_app(ctor, &[order, proof]);
        let of = self.world.m.fx.type_app(self.dec, &[order]);
        self.world.same(of, found, wanted)
    }

    /// `Equal(FixedInteger(sign, width), a, b)` at `ty`, with the type of the two.
    fn equal(&mut self, ty: IntegerType, a: i128, b: i128) -> (TermId, TermId) {
        let of = self.world.m.ty(ty);
        let a = self.world.lit(ty, a);
        let b = self.world.lit(ty, b);
        (self.world.m.fx.eq_of(of, a, b), of)
    }
}

#[test]
fn lt_on_two_literals_is_one_side_of_its_dec() {
    Decisions::new().lt_is(U8, (3, 4), true, (3, 4)).accepted();
    Decisions::new().lt_is(U8, (4, 3), false, (4, 3)).accepted();
    Decisions::new().lt_is(U8, (4, 4), false, (4, 4)).accepted();
    // The order is that of the values: the bits `0xff` are below zero on a
    // signed type, and above it on an unsigned one.
    Decisions::new()
        .lt_is(I8, (-1, 0), true, (-1, 0))
        .accepted();
    Decisions::new()
        .lt_is(U8, (255, 0), false, (255, 0))
        .accepted();
    Decisions::new()
        .lt_is(
            I64,
            (i128::from(i64::MIN), i128::from(i64::MAX)),
            true,
            (i128::from(i64::MIN), i128::from(i64::MAX)),
        )
        .accepted();
}

#[test]
fn the_proof_of_an_order_stands_only_at_literals_that_satisfy_it() {
    // `3 < 4` is no `.No`: the refutation states what is false.
    Decisions::new()
        .lt_is(U8, (3, 4), false, (3, 4))
        .refused(Why::Evidence);
    Decisions::new()
        .lt_is(I8, (0, -1), true, (0, -1))
        .refused(Why::Evidence);
}

#[test]
fn the_proof_of_an_order_at_other_literals_is_another_value() {
    Decisions::new()
        .lt_is(U8, (3, 4), true, (2, 4))
        .refused(Why::Mismatch);
}

#[test]
fn eq_on_two_equal_literals_is_yes_of_refl() {
    for (ty, value) in [(U8, 7), (I8, -1), (U64, i128::from(u64::MAX))] {
        let mut d = Decisions::new();
        let args = d.args(ty, value, value);
        let found = d.world.m.fx.call(d.eq, &args);
        let (equal, of) = d.equal(ty, value, value);
        let fx = &mut d.world.m.fx;
        let Some(eq) = fx.b.signature.builtins().type_con(Known::PreludeEqual) else {
            panic!("the fixture has Equal");
        };
        let refl = fx.b.signature.type_con(eq).map(|decl| decl.ctors.clone());
        let Some(&[refl]) = refl.as_deref() else {
            panic!("Equal has one constructor");
        };
        let literal = d.world.lit(ty, value);
        let proof = d.world.m.fx.ctor_app(refl, &[of, literal]);
        let wanted = d.world.m.fx.ctor_app(d.yes, &[equal, proof]);
        let dec = d.world.m.fx.type_app(d.dec, &[equal]);
        d.world.same(dec, found, wanted).accepted();
    }
}

/// `equal(a, b)` at `ty` is `.No` of the proof its equation gives, taken at
/// the literals `at`.
fn eq_is_no(ty: IntegerType, (a, b): (i128, i128), at: (i128, i128)) -> Case {
    let mut d = Decisions::new();
    let args = d.args(ty, a, b);
    let found = d.world.m.fx.call(d.eq, &args);
    let (equal, _) = d.equal(ty, a, b);
    let at = d.args(ty, at.0, at.1);
    let proof = d.proof(d.eq_no, &at);
    let wanted = d.world.m.fx.ctor_app(d.no, &[equal, proof]);
    let dec = d.world.m.fx.type_app(d.dec, &[equal]);
    d.world.same(dec, found, wanted)
}

#[test]
fn eq_on_two_other_literals_is_no() {
    eq_is_no(U8, (7, 8), (7, 8)).accepted();
    eq_is_no(I16, (-1, 1), (-1, 1)).accepted();
}

#[test]
fn the_refutation_of_an_equality_stands_only_at_two_other_literals() {
    eq_is_no(U8, (7, 7), (7, 7)).refused(Why::Evidence);
}

// ---- the wrapping forms, the checked forms and the conversions -------------------

/// Declares a form over two operands with an equation that always holds,
/// and gives its result on two literals of `ty`.
fn wrapped(world: &mut World, slot: usize, ty: IntegerType, a: i128, b: i128) -> TermId {
    let operands = world.operands();
    let result = world.pair(4, 0);
    let pi = world.m.fx.b.pi(&operands, result);
    let id = world
        .m
        .fx
        .declare("wrap", pi, None, GlobalKind::Extern, false);
    world
        .m
        .fx
        .b
        .signature
        .builtins_mut()
        .set(Known::WRAPPING[slot], Found::Global(id));
    world.result_of(id, ty, a, b)
}

#[test]
fn a_wrapping_form_gives_the_value_modulo_pow2_of_the_width() {
    let cases = [
        // 250 + 15 is 265, which is 9 modulo 256.
        (0, U8, 250, 15, 9),
        (0, I8, 127, 1, -128),
        (1, U8, 0, 1, 255),
        (1, I64, i128::from(i64::MIN), 1, i128::from(i64::MAX)),
        (2, I8, 100, 2, -56),
        (2, U64, i128::from(u64::MAX), i128::from(u64::MAX), 1),
    ];
    for (slot, ty, a, b, wanted) in cases {
        let mut world = World::new();
        let found = wrapped(&mut world, slot, ty, a, b);
        let wanted = world.lit(ty, wanted);
        let of = world.m.ty(ty);
        world.same(of, found, wanted).accepted();
    }
}

/// `Result`, and a checked sum whose `.Error` carries a `Miss`, with the
/// proof its equation puts in the `.Error`.
struct Checked {
    world: World,
    result: TypeConId,
    ok: CtorId,
    error: CtorId,
    miss: GlobalId,
    add_checked: GlobalId,
    misses: DecidedId,
}

impl Checked {
    fn new() -> Checked {
        let mut world = World::new();
        // Result = type (T: Type, E: Type) { Ok(value: T), Error(error: E) };
        let fx = &mut world.m.fx;
        let sort = fx.sort();
        let t = fx.erased("T", sort);
        let sort = fx.sort();
        let e = fx.erased("E", sort);
        let result = fx.b.declare_type("Result", &[t, e], &[]);
        let t_var = fx.var(1);
        let value = fx.many("value", t_var);
        let ok = fx.b.declare_ctor(result, "Ok", &[value], &[]);
        let e_var = fx.var(0);
        let error = fx.erased("error", e_var);
        let error = fx.b.declare_ctor(result, "Error", &[error], &[]);
        // extern Miss: Type;
        let sort = fx.sort();
        let miss = fx.declare("Miss", sort, None, GlobalKind::Extern, true);
        // extern add_checked: function (...) -> Result((result, same), Miss);
        let operands = world.operands();
        let pair = world.pair(4, 0);
        let fx = &mut world.m.fx;
        let reason = fx.b.global(miss);
        let either = fx.type_app(result, &[pair, reason]);
        let ty = fx.b.pi(&operands, either);
        let add_checked = fx.declare("add_checked", ty, None, GlobalKind::Extern, false);
        // The proof of the `.Error`: a `Miss`, under the binders of the
        // extern.
        let reason = fx.b.global(miss);
        let goal = fx.b.pi(&operands, reason);
        let misses = fx.b.store.add_decided(DecidedData {
            goal,
            hypotheses: Range::empty(),
            certificate: None,
        });
        let builtins = fx.b.signature.builtins_mut();
        builtins.set(Known::FixedIntegersCheckedSum, Found::Global(add_checked));
        builtins.equations_mut().misses[0] = Some(misses);
        Checked {
            world,
            result,
            ok,
            error,
            miss,
            add_checked,
            misses,
        }
    }

    /// `checked_sum(a, b)` at `ty` is `.Error` of the proof its equation
    /// gives, taken at the literals `at`.
    fn gives_error(mut self, ty: IntegerType, (a, b): (i128, i128), at: (i128, i128)) -> Case {
        let [sign, width] = self.world.keys(ty);
        let (a, b) = (self.world.lit(ty, a), self.world.lit(ty, b));
        let found = self.world.m.fx.call(self.add_checked, &[sign, width, a, b]);
        let at = [
            sign,
            width,
            self.world.lit(ty, at.0),
            self.world.lit(ty, at.1),
        ];
        let pair = self.pair(ty);
        let fx = &mut self.world.m.fx;
        let head = fx.b.add(Term::Decided(self.misses));
        let proof = fx.b.app(head, &at);
        let proof = fx.here(proof);
        let reason = fx.b.global(self.miss);
        let wanted = fx.ctor_app(self.error, &[pair, reason, proof]);
        let either = fx.type_app(self.result, &[pair, reason]);
        self.world.same(either, found, wanted)
    }

    /// The pair type of the `.Ok` at the keys of `ty`: no binder stands
    /// before it.
    fn pair(&mut self, ty: IntegerType) -> TermId {
        let of = self.world.m.ty(ty);
        let fx = &mut self.world.m.fx;
        let first = fx.many("result", of);
        let (left, right) = (fx.var(0), fx.var(0));
        let equation = fx.eq_of(of, left, right);
        let same = fx.erased("same", equation);
        fx.b.tuple_ty(&[first, same])
    }

    /// `checked_sum(a, b)` at `ty` is `.Ok` of the literal of `wanted`
    /// with `.Reflexivity`.
    fn gives_ok(mut self, ty: IntegerType, a: i128, b: i128, wanted: i128) -> Case {
        let [sign, width] = self.world.keys(ty);
        let (a, b) = (self.world.lit(ty, a), self.world.lit(ty, b));
        let found = self.world.m.fx.call(self.add_checked, &[sign, width, a, b]);
        // The pair type at the keys of `ty`: no binder stands before it.
        let of = self.world.m.ty(ty);
        let fx = &mut self.world.m.fx;
        let first = fx.many("result", of);
        let (left, right) = (fx.var(0), fx.var(0));
        let equation = fx.eq_of(of, left, right);
        let same = fx.erased("same", equation);
        let pair = fx.b.tuple_ty(&[first, same]);
        let Some(eq) = fx.b.signature.builtins().type_con(Known::PreludeEqual) else {
            panic!("the fixture has Equal");
        };
        let refl = fx.b.signature.type_con(eq).map(|decl| decl.ctors.clone());
        let Some(&[refl]) = refl.as_deref() else {
            panic!("Equal has one constructor");
        };
        let literal = self.world.lit(ty, wanted);
        let fx = &mut self.world.m.fx;
        let proof = fx.ctor_app(refl, &[of, literal]);
        let value = fx.b.tuple(pair, &[literal, proof]);
        let reason = fx.b.global(self.miss);
        let wanted = fx.ctor_app(self.ok, &[pair, reason, value]);
        let either = fx.type_app(self.result, &[pair, reason]);
        self.world.same(either, found, wanted)
    }
}

#[test]
fn a_checked_form_is_ok_of_the_result_where_it_fits() {
    Checked::new().gives_ok(U8, 200, 55, 255).accepted();
    Checked::new().gives_ok(I8, -100, -28, -128).accepted();
    Checked::new()
        .gives_ok(U8, 200, 55, 254)
        .refused(Why::Mismatch);
}

#[test]
fn a_checked_form_is_error_where_the_result_does_not_fit() {
    // 250 + 15 does not fit a `u8`, and 127 + 1 is above the highest `i8`.
    Checked::new()
        .gives_error(U8, (250, 15), (250, 15))
        .accepted();
    Checked::new()
        .gives_error(I8, (127, 1), (127, 1))
        .accepted();
    Checked::new()
        .gives_error(I8, (-128, -1), (-128, -1))
        .accepted();
}

#[test]
fn the_proof_of_an_error_stands_only_at_literals_that_miss() {
    // 200 + 55 fits a `u8`: the proof would state what is false.
    Checked::new()
        .gives_error(U8, (200, 55), (200, 55))
        .refused(Why::Evidence);
    Checked::new()
        .gives_error(U8, (250, 15), (200, 55))
        .refused(Why::Evidence);
}

#[test]
fn a_checked_form_is_no_ok_where_the_result_does_not_fit() {
    // 250 + 15 does not fit a `u8`: the call is no `.Ok`, whatever sum is
    // put in it.
    Checked::new()
        .gives_ok(U8, 250, 15, 9)
        .refused(Why::Mismatch);
    Checked::new()
        .gives_ok(U8, 250, 15, 255)
        .refused(Why::Mismatch);
}

/// The conversions: `convert`, `checked_convert` and `wrapping_convert`, with
/// `Option` for the second.
struct Conversions {
    world: World,
    option: TypeConId,
    none: CtorId,
    some: CtorId,
    externs: [GlobalId; 3],
}

impl Conversions {
    fn new() -> Conversions {
        let mut world = World::new();
        // Option = type (T: Type) { None, Some(value: T) };
        let fx = &mut world.m.fx;
        let sort = fx.sort();
        let t = fx.erased("T", sort);
        let option = fx.b.declare_type("Option", &[t], &[]);
        let none = fx.b.declare_ctor(option, "None", &[], &[]);
        let t_var = fx.var(0);
        let value = fx.many("value", t_var);
        let some = fx.b.declare_ctor(option, "Some", &[value], &[]);

        // function (ghost from_sign: Sign, ghost from_width: Width, ghost sign: Sign,
        //     0 width: Width, x: Integer(from_sign, from_width)) -> ...
        let sign_ty = fx.b.type_con(world.m.sign);
        let width_ty = fx.b.type_con(world.m.width);
        let from_sign = fx.erased("from_sign", sign_ty);
        let from_width = fx.erased("from_width", width_ty);
        let sign = fx.erased("sign", sign_ty);
        let width = fx.erased("width", width_ty);
        let (source_sign, source_width) = (fx.var(3), fx.var(2));
        let source = fx.call(world.m.integer, &[source_sign, source_width]);
        let x = fx.many("x", source);
        let binders = [from_sign, from_width, sign, width, x];
        // The target keys are the binders three and two back under the
        // five, which is where `pair` looks for them at depth four.
        let pair = {
            let fx = &mut world.m.fx;
            let (sign, width) = (fx.var(2), fx.var(1));
            let to_ty = fx.call(world.m.integer, &[sign, width]);
            let to = fx.many("to", to_ty);
            let (sign, width) = (fx.var(3), fx.var(2));
            let of = fx.call(world.m.integer, &[sign, width]);
            let (left, right) = (fx.var(0), fx.var(0));
            let equation = fx.eq_of(of, left, right);
            let same = fx.erased("same", equation);
            fx.b.tuple_ty(&[to, same])
        };
        let fx = &mut world.m.fx;
        let exact_ty = fx.b.pi(&binders, pair);
        let maybe = fx.type_app(option, &[pair]);
        let checked_ty = fx.b.pi(&binders, maybe);
        let exact = fx.declare("convert", exact_ty, None, GlobalKind::Extern, false);
        let checked = fx.declare(
            "convert_checked",
            checked_ty,
            None,
            GlobalKind::Extern,
            false,
        );
        let wrap = fx.declare("convert_wrap", exact_ty, None, GlobalKind::Extern, false);
        fx.b.signature.builtins_mut().set_all(
            Known::CONVERSIONS,
            [exact, checked, wrap].map(Found::Global),
        );
        Conversions {
            world,
            option,
            none,
            some,
            externs: [exact, checked, wrap],
        }
    }

    /// The conversion of that number of the literal of `from` to `to`.
    fn call(&mut self, which: usize, from: IntegerType, value: i128, to: IntegerType) -> TermId {
        let [from_sign, from_width] = self.world.keys(from);
        let [sign, width] = self.world.keys(to);
        let x = self.world.lit(from, value);
        let id = self.externs[which];
        self.world
            .m
            .fx
            .call(id, &[from_sign, from_width, sign, width, x])
    }

    /// `(to: T, same: Equal(to, to))` at the target `to`, closed.
    fn pair(&mut self, to: IntegerType) -> TermId {
        let of = self.world.m.ty(to);
        let fx = &mut self.world.m.fx;
        let first = fx.many("to", of);
        let (left, right) = (fx.var(0), fx.var(0));
        let equation = fx.eq_of(of, left, right);
        let same = fx.erased("same", equation);
        fx.b.tuple_ty(&[first, same])
    }
}

#[test]
fn a_conversion_keeps_the_value_where_the_target_holds_it() {
    let cases = [
        (I32, -7, I64, -7),
        (U8, 202, U64, 202),
        (U64, 300, U16, 300),
        (I32, 7, U64, 7),
        (U8, 255, I16, 255),
    ];
    for (from, value, to, wanted) in cases {
        let mut c = Conversions::new();
        let call = c.call(0, from, value, to);
        let found = c.world.m.fx.b.proj(call, 0, "to");
        let wanted = c.world.lit(to, wanted);
        let of = c.world.m.ty(to);
        c.world.same(of, found, wanted).accepted();
    }
}

#[test]
fn a_conversion_to_a_type_that_does_not_hold_the_value_stays_stuck() {
    for (from, value, to) in [(U64, 300, U8), (I32, -7, U8), (U8, 200, I8)] {
        let mut c = Conversions::new();
        let call = c.call(0, from, value, to);
        let found = c.world.m.fx.b.proj(call, 0, "to");
        let wanted = c.world.lit(to, 44);
        let of = c.world.m.ty(to);
        c.world.same(of, found, wanted).refused(Why::Mismatch);
    }
}

#[test]
fn a_wrapping_conversion_keeps_the_bits_of_the_width() {
    // -7 is none of a `u8`, and its bits there are those of 249.
    let cases = [
        (I32, -7, U8, 249),
        (U64, 300, U8, 44),
        (U8, 200, I8, -56),
        (I8, -1, I64, -1),
        (I8, -1, U64, i128::from(u64::MAX)),
    ];
    for (from, value, to, wanted) in cases {
        let mut c = Conversions::new();
        let call = c.call(2, from, value, to);
        let found = c.world.m.fx.b.proj(call, 0, "to");
        let wanted = c.world.lit(to, wanted);
        let of = c.world.m.ty(to);
        c.world.same(of, found, wanted).accepted();
    }
}

#[test]
fn a_checked_conversion_is_some_of_the_value_or_none() {
    // 300 does not fit 8 bits, and -7 is none of an unsigned type.
    for (from, value, to) in [(U64, 300, U8), (I32, -7, U8)] {
        let mut c = Conversions::new();
        let found = c.call(1, from, value, to);
        let pair = c.pair(to);
        let wanted = c.world.m.fx.ctor_app(c.none, &[pair]);
        let maybe = c.world.m.fx.type_app(c.option, &[pair]);
        c.world.same(maybe, found, wanted).accepted();
    }
    let mut c = Conversions::new();
    let found = c.call(1, U8, 200, I16);
    let pair = c.pair(I16);
    let of = c.world.m.ty(I16);
    let fx = &mut c.world.m.fx;
    let Some(eq) = fx.b.signature.builtins().type_con(Known::PreludeEqual) else {
        panic!("the fixture has Equal");
    };
    let refl = fx.b.signature.type_con(eq).map(|decl| decl.ctors.clone());
    let Some(&[refl]) = refl.as_deref() else {
        panic!("Equal has one constructor");
    };
    let literal = c.world.lit(I16, 200);
    let fx = &mut c.world.m.fx;
    let proof = fx.ctor_app(refl, &[of, literal]);
    let value = fx.b.tuple(pair, &[literal, proof]);
    let wanted = fx.ctor_app(c.some, &[pair, value]);
    let maybe = fx.type_app(c.option, &[pair]);
    c.world.same(maybe, found, wanted).accepted();
}
