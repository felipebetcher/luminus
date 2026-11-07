//! Decided arithmetic over `Integer`, and the products and quotients by a
//! literal (`lang.md` 3.1). Each goal is built by hand, and its certificate
//! is written against the problem the text gives it:
//!
//! - an atom of type `Integer` is two unknowns `u` and `v` numbered together,
//!   and its term is `u - v`;
//! - `integer(x)` of a signed type of `w` bits is one unknown less `2^(w - 1)`,
//!   with the bound `2^w - 1 - u >= 0` stated after the negated goal, and
//!   of an unsigned type it is the unknown of `natural(x)`;
//! - a quotient by a literal is an unknown numbered after those of what is
//!   divided, with its facts stated when it is made, before the facts of
//!   the proposition that is being read;
//! - `.NonNegative(n)` and `.Negative(p)` are read over the terms of their fields;
//! - a call all of whose arguments compute to closed numbers is the number
//!   it computes to, before any other rule;
//! - a term no rule reads is computed, and the result is read if it is a
//!   literal, a constructor or a call a rule reads;
//! - the `P` of a goal `Not(P)` is a hypothesis read after the others, and
//!   nothing is read after it.
//!
//! The functions are declared with no body: the translation reads each by
//! its name. A test that needs a body gives one.

use crate::fixture;
use fixture::{Fx, HERE};
use lus_core::arith::certificate::{Certificate, EndAt, FactRef};
use lus_core::arith::linear::Unknown;
use lus_core::ids::{Class, CtorId, GlobalId, Mark, Origin, TermId, TypeConId};
use lus_core::library::{Found, Known};
use lus_core::signature::GlobalKind;
use lus_core::term::SortClass;
use lus_kernel::typing::check_global;
use lus_kernel::{Kernel, Why};
use num_bigint::BigUint;

/// The fixture with the functions of `Natural` and of `Integer` of the prelude, its
/// two orders of `Integer`, `Not`, and `Sign`, `Width`, `FixedInteger`, `natural`, `integer`,
/// `Arithmetic`, `natural_operation` and `integer_operation` of `fixed_integers.lus`, known by name. `integer_difference`,
/// `natural_operation` and `integer_operation` have the bodies the library gives them, and are read
/// through them.
struct Ints {
    fx: Fx,
    add: GlobalId,
    half: GlobalId,
    mul: GlobalId,
    div: GlobalId,
    rem: GlobalId,
    non_neg: CtorId,
    neg: CtorId,
    int_diff: GlobalId,
    int_neg: GlobalId,
    int_add: GlobalId,
    int_sub: GlobalId,
    int_mul: GlobalId,
    int_div: GlobalId,
    int_rem: GlobalId,
    int_floor: GlobalId,
    int_mod: GlobalId,
    int_le: GlobalId,
    int_lt: GlobalId,
    not: GlobalId,
    integer: GlobalId,
    signs: [CtorId; 2],
    widths: [CtorId; 4],
    nat_of: GlobalId,
    int_of: GlobalId,
    ops: [CtorId; 5],
    nat_op: GlobalId,
    int_op: GlobalId,
}

/// A function type from values of those types to `result`, none of which
/// mentions another.
fn function(fx: &mut Fx, params: &[TermId], result: TermId) -> TermId {
    let binders: Vec<_> = params.iter().map(|&ty| fx.erased("x", ty)).collect();
    fx.b.pi(&binders, result)
}

/// `function (operation: Arithmetic, a: T, b: T) -> T { match operation { .Sum { natural_sum(a, b) } ...
/// } }`, the body `natural_operation` and `integer_operation` have in `fixed_integers.lus`, with the five
/// functions `named` in the order of the operations.
fn by_op(
    fx: &mut Fx,
    arith: TypeConId,
    ops: [CtorId; 5],
    ty: TermId,
    named: [GlobalId; 5],
) -> TermId {
    let arith_ty = fx.b.type_con(arith);
    let binders = [
        fx.erased("operation", arith_ty),
        fx.erased("a", ty),
        fx.erased("b", ty),
    ];
    let branches: Vec<(CtorId, TermId)> = ops
        .into_iter()
        .zip(named)
        .map(|(op, function)| {
            let (a, b) = (fx.var(1), fx.var(0));
            (op, fx.call(function, &[a, b]))
        })
        .collect();
    let op = fx.var(2);
    let by = fx.b.match_on(op, arith, ty, &branches);
    fx.b.lam(&binders, by)
}

fn ints() -> Ints {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let nat_nat = function(&mut fx, &[nat, nat], nat);
    let add = fx.b.declare("natural_sum", nat_nat);
    let sub = fx.b.declare("sub", nat_nat);
    let mul = fx.b.declare("natural_product", nat_nat);
    let div = fx.b.declare("div", nat_nat);
    let rem = fx.b.declare("rem", nat_nat);
    let of_nat = function(&mut fx, &[nat], nat);
    let half = fx.b.declare("half", of_nat);

    // Integer = type { NonNeg(value: Natural), Neg(pred: Natural) };
    let int_former = fx.b.declare_type("Integer", &[], &[]);
    let value = fx.b.binder(Mark::Many, "value", nat);
    let non_neg = fx.b.declare_ctor(int_former, "NonNeg", &[value], &[]);
    let pred = fx.b.binder(Mark::Many, "predecessor", nat);
    let neg = fx.b.declare_ctor(int_former, "Neg", &[pred], &[]);
    let int = fx.b.type_con(int_former);
    let to_int = function(&mut fx, &[nat, nat], int);
    let int_diff = fx.b.declare("int_diff", to_int);
    let of_int = function(&mut fx, &[int], int);
    let int_neg = fx.b.declare("int_neg", of_int);
    let int_int = function(&mut fx, &[int, int], int);
    let int_add = fx.b.declare("integer_sum", int_int);
    // integer_difference = function (x: Integer, y: Integer) -> Integer { integer_sum(x, int_neg(y)) };
    let int_sub = {
        let binders = [fx.erased("x", int), fx.erased("y", int)];
        let (x, y) = (fx.var(1), fx.var(0));
        let negated = fx.call(int_neg, &[y]);
        let sum = fx.call(int_add, &[x, negated]);
        let body = fx.b.lam(&binders, sum);
        fx.b.define("integer_difference", int_int, body)
    };
    let int_mul = fx.b.declare("integer_product", int_int);
    let int_div = fx.b.declare("int_div", int_int);
    let int_rem = fx.b.declare("int_rem", int_int);
    let floor_ty = function(&mut fx, &[int, nat], int);
    let int_floor = fx.b.declare("int_floor", floor_ty);
    let mod_ty = function(&mut fx, &[int, nat], nat);
    let int_mod = fx.b.declare("int_mod", mod_ty);
    let sort = fx.b.sort_of(SortClass::Zero);
    let order = function(&mut fx, &[int, int], sort);
    let int_le = fx.declare("IntegerLessOrEqual", order, None, GlobalKind::Extern, true);
    let int_lt = fx.declare("IntegerLess", order, None, GlobalKind::Extern, true);

    // Not = function (P: Type) -> Type { function (proof: P) -> Empty };
    let sort = fx.sort();
    let p = fx.erased("P", sort);
    let sort = fx.sort();
    let not_ty = fx.b.pi(&[p], sort);
    let p_in_proof = fx.var(0);
    let proof = fx.erased("proof", p_in_proof);
    let empty = fx.b.type_con(fx.empty);
    let refutation = fx.b.pi(&[proof], empty);
    let not_value = fx.b.lam(&[p], refutation);
    let not = fx.define("Not", not_ty, not_value, true);

    // Integer: function (sign: Sign, width: Width) -> free Type, with
    // nat: function (width: Width, x: FixedInteger(.Unsigned, width)) -> Natural and
    // int: function (sign: Sign, width: Width, x: FixedInteger(sign, width)) -> Integer.
    let sign = fx.b.declare_type_of("Sign", &[], &[], Some(Class::Zero));
    let signs = ["Unsigned", "Signed"].map(|name| fx.b.declare_ctor(sign, name, &[], &[]));
    let width = fx.b.declare_type_of("Width", &[], &[], Some(Class::Zero));
    let widths = ["Bits8", "Bits16", "Bits32", "Bits64"]
        .map(|name| fx.b.declare_ctor(width, name, &[], &[]));
    let sign_ty = fx.b.type_con(sign);
    let sign_key = fx.erased("sign", sign_ty);
    let width_ty = fx.b.type_con(width);
    let width_key = fx.erased("width", width_ty);
    let many = fx.b.sort_of(SortClass::Many);
    let former = fx.b.pi(&[sign_key, width_key], many);
    let integer = fx.declare("FixedInteger", former, None, GlobalKind::Extern, true);
    let unsigned = fx.ctor(signs[0]);
    let width_var = fx.var(0);
    let word = fx.call(integer, &[unsigned, width_var]);
    let x = fx.many("x", word);
    let nat_ty = fx.b.pi(&[width_key, x], nat);
    let nat_of = fx.b.declare("natural", nat_ty);
    let (sign_var, width_var) = (fx.var(1), fx.var(0));
    let word = fx.call(integer, &[sign_var, width_var]);
    let x = fx.many("x", word);
    let int_ty = fx.b.pi(&[sign_key, width_key, x], int);
    let int_of = fx.b.declare("integer", int_ty);

    // Arith = type { Add, Sub, Mul, Div, Rem }, with natural_operation and integer_operation.
    let arith = fx.b.declare_type("Arith", &[], &[]);
    let ops =
        ["Add", "Sub", "Mul", "Div", "Rem"].map(|name| fx.b.declare_ctor(arith, name, &[], &[]));
    let arith_ty = fx.b.type_con(arith);
    let nat_op_ty = function(&mut fx, &[arith_ty, nat, nat], nat);
    let nat_body = by_op(&mut fx, arith, ops, nat, [add, sub, mul, div, rem]);
    let nat_op = fx.b.define("natural_operation", nat_op_ty, nat_body);
    let int_op_ty = function(&mut fx, &[arith_ty, int, int], int);
    let int_named = [int_add, int_sub, int_mul, int_div, int_rem];
    let int_body = by_op(&mut fx, arith, ops, int, int_named);
    let int_op = fx.b.define("integer_operation", int_op_ty, int_body);

    let fx_empty = fx.empty;
    let builtins = fx.b.signature.builtins_mut();
    builtins.set(Known::PreludeNaturalSum, Found::Global(add));
    builtins.set(Known::PreludeTruncatedDifference, Found::Global(sub));
    builtins.set(Known::PreludeHalf, Found::Global(half));
    builtins.set(Known::PreludeNaturalProduct, Found::Global(mul));
    builtins.set(Known::PreludeNaturalTotalQuotient, Found::Global(div));
    builtins.set(Known::PreludeNaturalTotalRemainder, Found::Global(rem));
    builtins.set(Known::PreludeInteger, Found::Type(int_former));
    builtins.set(Known::PreludeIntegerNonNegative, Found::Ctor(non_neg));
    builtins.set(Known::PreludeIntegerNegative, Found::Ctor(neg));
    builtins.set(Known::PreludeSignedDifference, Found::Global(int_diff));
    builtins.set(Known::PreludeIntegerNegation, Found::Global(int_neg));
    builtins.set(Known::PreludeIntegerSum, Found::Global(int_add));
    builtins.set(Known::PreludeIntegerDifference, Found::Global(int_sub));
    builtins.set(Known::PreludeIntegerProduct, Found::Global(int_mul));
    builtins.set(Known::PreludeIntegerTotalQuotient, Found::Global(int_div));
    builtins.set(Known::PreludeIntegerTotalRemainder, Found::Global(int_rem));
    builtins.set(Known::PreludeFlooredQuotient, Found::Global(int_floor));
    builtins.set(Known::PreludeModulo, Found::Global(int_mod));
    builtins.set(Known::PreludeIntegerLessOrEqual, Found::Global(int_le));
    builtins.set(Known::PreludeIntegerLess, Found::Global(int_lt));
    builtins.set(Known::PreludeNot, Found::Global(not));
    builtins.set(Known::PreludeEmpty, Found::Type(fx_empty));
    builtins.set(Known::FixedIntegersFixedInteger, Found::Global(integer));
    builtins.set(Known::FixedIntegersSign, Found::Type(sign));
    builtins.set(Known::FixedIntegersSignUnsigned, Found::Ctor(signs[0]));
    builtins.set(Known::FixedIntegersSignSigned, Found::Ctor(signs[1]));
    builtins.set(Known::FixedIntegersWidth, Found::Type(width));
    builtins.set_all(Known::WIDTHS, widths.map(Found::Ctor));
    builtins.set(Known::FixedIntegersNatural, Found::Global(nat_of));
    builtins.set(Known::FixedIntegersInteger, Found::Global(int_of));
    builtins.set(Known::FixedIntegersNaturalOperation, Found::Global(nat_op));
    builtins.set(Known::FixedIntegersIntegerOperation, Found::Global(int_op));
    Ints {
        fx,
        add,
        half,
        mul,
        div,
        rem,
        non_neg,
        neg,
        int_diff,
        int_neg,
        int_add,
        int_sub,
        int_mul,
        int_div,
        int_rem,
        int_floor,
        int_mod,
        int_le,
        int_lt,
        not,
        integer,
        signs,
        widths,
        nat_of,
        int_of,
        ops,
        nat_op,
        int_op,
    }
}

/// The number of the unsigned sign and of the signed one, in `signs`.
const UNSIGNED: usize = 0;
const SIGNED: usize = 1;

/// The number of each width, in `widths`.
const W8: usize = 0;
const W64: usize = 3;

impl Ints {
    fn var(&mut self, ix: u32) -> TermId {
        self.fx.var(ix)
    }

    fn nat(&mut self) -> TermId {
        self.fx.nat_ty()
    }

    fn int(&mut self) -> TermId {
        let Some(int) = self
            .fx
            .b
            .signature
            .builtins()
            .type_con(Known::PreludeInteger)
        else {
            panic!("the fixture has Integer");
        };
        self.fx.b.type_con(int)
    }

    fn lit(&mut self, value: u64) -> TermId {
        self.fx.lit(value)
    }

    /// A literal of `Integer`: `.NonNegative(n)`, or `.Negative(n - 1)` for `-n`.
    fn int_lit(&mut self, value: i64) -> TermId {
        let (ctor, field) = if value >= 0 {
            (self.non_neg, value.unsigned_abs())
        } else {
            (self.neg, value.unsigned_abs() - 1)
        };
        let field = self.fx.lit(field);
        self.fx.ctor_app(ctor, &[field])
    }

    fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        self.fx.call(global, args)
    }

    fn non_neg(&mut self, of: TermId) -> TermId {
        self.fx.ctor_app(self.non_neg, &[of])
    }

    fn le(&mut self, a: TermId, b: TermId) -> TermId {
        self.fx.le_of(a, b)
    }

    fn lt(&mut self, a: TermId, b: TermId) -> TermId {
        self.fx.lt_of(a, b)
    }

    fn int_le(&mut self, x: TermId, y: TermId) -> TermId {
        self.fx.call(self.int_le, &[x, y])
    }

    fn int_lt(&mut self, x: TermId, y: TermId) -> TermId {
        self.fx.call(self.int_lt, &[x, y])
    }

    fn eq_nat(&mut self, a: TermId, b: TermId) -> TermId {
        let nat = self.nat();
        self.fx.eq_of(nat, a, b)
    }

    fn eq_int(&mut self, x: TermId, y: TermId) -> TermId {
        let int = self.int();
        self.fx.eq_of(int, x, y)
    }

    fn not(&mut self, of: TermId) -> TermId {
        self.fx.call(self.not, &[of])
    }

    /// The type `FixedInteger(sign, width)` at the sign and the width of those
    /// numbers.
    fn machine(&mut self, sign: usize, width: usize) -> TermId {
        let sign = self.fx.ctor(self.signs[sign]);
        let width = self.fx.ctor(self.widths[width]);
        self.fx.call(self.integer, &[sign, width])
    }

    /// `integer(x)` at the sign and the width of those numbers.
    fn int_of(&mut self, sign: usize, width: usize, x: TermId) -> TermId {
        let sign = self.fx.ctor(self.signs[sign]);
        let width = self.fx.ctor(self.widths[width]);
        self.fx.call(self.int_of, &[sign, width, x])
    }

    /// `natural(x)` at the width of that number.
    fn nat_of(&mut self, width: usize, x: TermId) -> TermId {
        let width = self.fx.ctor(self.widths[width]);
        self.fx.call(self.nat_of, &[width, x])
    }

    /// `function (locals) -> conclusion`, each local erased and of the type
    /// given, which stands under the locals before it.
    fn under(&mut self, locals: &[TermId], conclusion: TermId) -> TermId {
        let binders: Vec<_> = locals
            .iter()
            .map(|&ty| self.fx.erased("local", ty))
            .collect();
        self.fx.b.pi(&binders, conclusion)
    }
}

/// A goal and the hypotheses of its hole, which are terms under the locals
/// of the goal.
type Stated = (TermId, Vec<TermId>);

/// What makes a conclusion from what makes the variable it is about, where
/// the conclusion stands.
type Over = dyn Fn(&mut Ints, &dyn Fn(&mut Ints) -> TermId) -> TermId;

/// What makes the hypotheses and the conclusion of a goal from a term.
type Open = dyn Fn(&mut Ints, TermId) -> (Vec<TermId>, TermId);

/// What the kernel says of a hole of the goal `build` makes, filled with
/// `certificate`.
fn verdict(build: &dyn Fn(&mut Ints) -> Stated, certificate: Certificate) -> Result<(), Why> {
    let mut ints = ints();
    let (goal, hypotheses) = build(&mut ints);
    let evidence = Some(ints.fx.refuted(goal, &hypotheses, certificate));
    let hole = ints.fx.decided(goal, &hypotheses, evidence);
    let hole = ints.fx.here(hole);
    let lemma = ints.fx.define("lemma", goal, hole, true);
    let info = ints.fx.info();
    let mut kernel = Kernel::new(&ints.fx.b.store, &ints.fx.b.signature, &info);
    check_global(&mut kernel, lemma).map_err(|refusal| {
        assert_eq!(refusal.origin, Origin(HERE));
        refusal.why
    })
}

fn holds(build: &dyn Fn(&mut Ints) -> Stated, certificate: Certificate) {
    assert_eq!(verdict(build, certificate), Ok(()));
}

fn refused(build: &dyn Fn(&mut Ints) -> Stated, certificate: Certificate) {
    assert_eq!(verdict(build, certificate), Err(Why::Evidence));
}

/// A fact of the problem, by its number.
fn p(fact: u32) -> FactRef {
    FactRef::Problem(fact)
}

/// The `x >= 0` of an unknown, by its number.
fn u(unknown: u32) -> FactRef {
    FactRef::NonNegative(Unknown(unknown))
}

/// A derived fact, by its number.
fn d(fact: u32) -> FactRef {
    FactRef::Derived(fact)
}

/// The branch ends at that fact, a constant below zero.
fn end(at: FactRef) -> Certificate {
    Certificate::End(EndAt::Negative(at))
}

/// The sum of those facts, each times its number, and then `then`.
fn sum(parts: &[(FactRef, u32)], then: Certificate) -> Certificate {
    Certificate::Add {
        parts: parts
            .iter()
            .map(|&(part, by)| (part, BigUint::from(by)))
            .collect(),
        then: Box::new(then),
    }
}

/// The sum of those facts is a constant below zero. It is the first fact
/// derived.
fn below_zero(parts: &[FactRef]) -> Certificate {
    let parts: Vec<(FactRef, u32)> = parts.iter().map(|&part| (part, 1)).collect();
    sum(&parts, end(d(0)))
}

/// The first difference of the problem is the term `0`: the sum of no fact
/// is `0 >= 0`, which is both of the facts the end asks.
fn same_term() -> Certificate {
    sum(
        &[],
        Certificate::End(EndAt::Differ {
            differ: 0,
            up: d(0),
            down: d(0),
        }),
    )
}

/// The guarded fact of that number, with the fact `guard` as its guard, and
/// then `then`.
fn using(guarded: u32, guard: FactRef, then: Certificate) -> Certificate {
    Certificate::Use {
        guarded,
        guard,
        then: Box::new(then),
    }
}

// ---- an integer of either sign --------------------------------------------------------

#[test]
fn an_atom_of_type_int_is_the_difference_of_two_unknowns() {
    // `function (x: Integer, y: Integer, h: FixedIntegerLessOrEqual(x, y)) -> FixedIntegerLessOrEqual(x, integer_sum(y, 1))`.
    // `x` is `u0 - u1` and `y` is `u2 - u3`. Fact 0 is `y - x >= 0` and
    // fact 1 the negated goal, `x - y - 2 >= 0`.
    let chain = |ints: &mut Ints| {
        let int = ints.int();
        let (x, y) = (ints.var(1), ints.var(0));
        let h = ints.int_le(x, y);
        let (x, y) = (ints.var(2), ints.var(1));
        let one = ints.int_lit(1);
        let next = ints.call(ints.int_add, &[y, one]);
        let conclusion = ints.int_le(x, next);
        let goal = ints.under(&[int, int, h], conclusion);
        (goal, vec![ints.var(0)])
    };
    holds(&chain, below_zero(&[p(0), p(1)]));
    // `function (x: Integer) -> FixedIntegerLessOrEqual(0, x)`: the negated goal is
    // `-u0 + u1 - 1 >= 0`. Nothing says `x` is at least zero: with the
    // `u0 >= 0` of its first unknown the sum still names the second.
    let at_least_zero = |ints: &mut Ints| {
        let int = ints.int();
        let zero = ints.int_lit(0);
        let x = ints.var(0);
        let conclusion = ints.int_le(zero, x);
        (ints.under(&[int], conclusion), Vec::new())
    };
    refused(&at_least_zero, below_zero(&[p(0), u(0)]));
    // The second unknown is one of the problem: `x >= 1` or `x <= 0`, and
    // the first side is not refuted.
    refused(&at_least_zero, below_zero(&[p(0), u(0), u(1)]));
}

#[test]
fn an_int_of_a_signed_type_is_one_unknown_less_half_its_range() {
    // `function (x: FixedInteger(.Signed, width)) -> FixedIntegerLessOrEqual(low, integer(x))`: `integer(x)`
    // is `u - 2^(w - 1)`, so at the lowest value the negated goal is
    // `-u - 1 >= 0`, which `u >= 0` ends: the low bound is the one the
    // unknown carries.
    let low = |width: usize, bits: u32, off: u32| {
        move |ints: &mut Ints| {
            let word = ints.machine(SIGNED, width);
            let x = ints.var(0);
            let value = ints.int_of(SIGNED, width, x);
            let pred = (BigUint::from(1u32) << (bits - 1)) - 1u32 - off;
            let pred = ints.fx.b.big_nat_lit(pred);
            let lowest = ints.fx.ctor_app(ints.neg, &[pred]);
            let conclusion = ints.int_le(lowest, value);
            (ints.under(&[word], conclusion), Vec::new())
        }
    };
    // `function (x: FixedInteger(.Signed, width)) -> FixedIntegerLess(integer(x), high)`: the
    // negated goal is `u - 2^(w - 1) - high >= 0`, and fact 1 is the bound
    // `2^w - 1 - u >= 0`, stated after it.
    let high = |width: usize, bits: u32, off: u32| {
        move |ints: &mut Ints| {
            let word = ints.machine(SIGNED, width);
            let x = ints.var(0);
            let value = ints.int_of(SIGNED, width, x);
            let top = (BigUint::from(1u32) << (bits - 1)) - off;
            let top = ints.fx.b.big_nat_lit(top);
            let top = ints.non_neg(top);
            let conclusion = ints.int_lt(value, top);
            (ints.under(&[word], conclusion), Vec::new())
        }
    };
    for (width, bits) in [(W8, 8), (1, 16), (2, 32), (W64, 64)] {
        holds(&low(width, bits, 0), below_zero(&[p(0), u(0)]));
        holds(&high(width, bits, 0), below_zero(&[p(0), p(1)]));
        // One above the lowest value and one below the bound are not proved.
        refused(&low(width, bits, 1), below_zero(&[p(0), u(0)]));
        refused(&high(width, bits, 1), below_zero(&[p(0), p(1)]));
    }
}

#[test]
fn an_int_of_an_unsigned_type_is_the_unknown_of_its_nat() {
    // `function (x: FixedInteger(.Unsigned, .Bits8)) -> FixedIntegerLessOrEqual(integer(x), .NonNegative(natural(x)))`:
    // the two sides are one unknown, so the negated goal is `-1 >= 0`.
    let same = |ints: &mut Ints| {
        let word = ints.machine(UNSIGNED, W8);
        let x = ints.var(0);
        let value = ints.int_of(UNSIGNED, W8, x);
        let x = ints.var(0);
        let number = ints.nat_of(W8, x);
        let number = ints.non_neg(number);
        let conclusion = ints.int_le(value, number);
        (ints.under(&[word], conclusion), Vec::new())
    };
    holds(&same, end(p(0)));
    // `FixedIntegerLess(integer(x), top)`: the negated goal is `u - top >= 0` and fact 1 the
    // bound of `natural(x)`, `255 - u >= 0`. The low bound is `u >= 0`.
    let below = |top: i64| {
        move |ints: &mut Ints| {
            let word = ints.machine(UNSIGNED, W8);
            let x = ints.var(0);
            let value = ints.int_of(UNSIGNED, W8, x);
            let top = ints.int_lit(top);
            let conclusion = ints.int_lt(value, top);
            (ints.under(&[word], conclusion), Vec::new())
        }
    };
    holds(&below(256), below_zero(&[p(0), p(1)]));
    refused(&below(255), below_zero(&[p(0), p(1)]));
    let at_least_zero = |ints: &mut Ints| {
        let word = ints.machine(UNSIGNED, W8);
        let x = ints.var(0);
        let value = ints.int_of(UNSIGNED, W8, x);
        let zero = ints.int_lit(0);
        let conclusion = ints.int_le(zero, value);
        (ints.under(&[word], conclusion), Vec::new())
    };
    holds(&at_least_zero, below_zero(&[p(0), u(0)]));
}

/// `function (width: Width, x: FixedInteger(.Signed, width), hypotheses) ->
/// goal`, where `stated` gives the hypotheses and the goal from `integer(x)`.
fn at_any_width(stated: &'static Open) -> impl Fn(&mut Ints) -> Stated {
    move |ints: &mut Ints| {
        let Some(width) = ints
            .fx
            .b
            .signature
            .builtins()
            .type_con(Known::FixedIntegersWidth)
        else {
            panic!("the fixture has Width");
        };
        let width = ints.fx.b.type_con(width);
        let sign = ints.fx.ctor(ints.signs[SIGNED]);
        let key = ints.var(0);
        let word = ints.fx.call(ints.integer, &[sign, key]);
        // `integer(x)` under `width`, `x` and `depth` more locals.
        let value = |ints: &mut Ints, depth: u32| {
            let sign = ints.fx.ctor(ints.signs[SIGNED]);
            let (key, x) = (ints.var(depth + 1), ints.var(depth));
            ints.fx.call(ints.int_of, &[sign, key, x])
        };
        let in_hypothesis = value(ints, 0);
        let (hypotheses, _) = stated(ints, in_hypothesis);
        let depth = u32::try_from(hypotheses.len()).unwrap_or(u32::MAX);
        let in_goal = value(ints, depth);
        let (_, conclusion) = stated(ints, in_goal);
        let mut locals = vec![width, word];
        locals.extend(hypotheses.iter().copied());
        let named: Vec<TermId> = (0..depth).rev().map(|ix| ints.var(ix)).collect();
        (ints.under(&locals, conclusion), named)
    }
}

#[test]
fn an_int_at_a_width_that_is_not_closed_is_an_atom_with_no_bound() {
    // `FixedIntegerLessOrEqual(-128, integer(x))` has no proof: the atom is any integer.
    let lowest = at_any_width(&|ints, value| {
        let low = ints.int_lit(-128);
        (Vec::new(), ints.int_le(low, value))
    });
    refused(&lowest, below_zero(&[p(0), u(0)]));
    // With `h: FixedIntegerLessOrEqual(0, integer(x))`, `FixedIntegerLessOrEqual(-1, integer(x))`: `integer(x)` is `u0 - u1`,
    // fact 0 is `u0 - u1 >= 0` and fact 1 `-u0 + u1 - 2 >= 0`. There is no
    // fact 2: the atom has no bound.
    let above = at_any_width(&|ints, value| {
        let zero = ints.int_lit(0);
        let h = ints.int_le(zero, value);
        let low = ints.int_lit(-1);
        (vec![h], ints.int_le(low, value))
    });
    holds(&above, below_zero(&[p(0), p(1)]));
    refused(&above, sum(&[(p(0), 1), (p(1), 1), (p(2), 0)], end(d(0))));
}

#[test]
fn the_functions_of_int_are_read_and_none_is_truncated() {
    // `function (x: Integer) -> Equal(Integer, integer_difference(integer_sum(x, 3), integer_negation(-3)), x)`:
    // the negated goal is the difference `x + 3 - 3 - x`, the term `ghost`.
    let back = |ints: &mut Ints| {
        let int = ints.int();
        let x = ints.var(0);
        let three = ints.int_lit(3);
        let more = ints.call(ints.int_add, &[x, three]);
        let minus_three = ints.int_lit(-3);
        let three = ints.call(ints.int_neg, &[minus_three]);
        let left = ints.call(ints.int_sub, &[more, three]);
        let x = ints.var(0);
        let conclusion = ints.eq_int(left, x);
        (ints.under(&[int], conclusion), Vec::new())
    };
    holds(&back, same_term());
    // `function (a: Natural, b: Natural) -> FixedIntegerLessOrEqual(signed_difference(a, b), .NonNegative(a))`: the
    // difference is `a - b`, below zero where `b` is above `a`, and the
    // negated goal `-b - 1 >= 0` names no unknown for it.
    let difference = |ints: &mut Ints| {
        let nat = ints.nat();
        let (a, b) = (ints.var(1), ints.var(0));
        let less = ints.call(ints.int_diff, &[a, b]);
        let a = ints.var(1);
        let a = ints.non_neg(a);
        let conclusion = ints.int_le(less, a);
        (ints.under(&[nat, nat], conclusion), Vec::new())
    };
    holds(&difference, below_zero(&[p(0), u(1)]));
    // `FixedIntegerLessOrEqual(0, signed_difference(a, b))` is not proved: the negated goal is
    // `b - a - 1 >= 0`.
    let truncated = |ints: &mut Ints| {
        let nat = ints.nat();
        let (a, b) = (ints.var(1), ints.var(0));
        let less = ints.call(ints.int_diff, &[a, b]);
        let zero = ints.int_lit(0);
        let conclusion = ints.int_le(zero, less);
        (ints.under(&[nat, nat], conclusion), Vec::new())
    };
    refused(&truncated, below_zero(&[p(0), u(0)]));
}

#[test]
fn an_int_op_is_read_as_the_function_its_operation_names() {
    // `function (x: Integer) -> FixedIntegerLessOrEqual(integer_operation(operation, x, 2), other)`: at `.Sum` the
    // other side is `integer_sum(x, 2)`, at `.Product` it is `integer_sum(x, x)`. Each
    // negated goal is `-1 >= 0`.
    let against = |op: usize, twice: bool| {
        move |ints: &mut Ints| {
            let int = ints.int();
            let op = ints.fx.ctor(ints.ops[op]);
            let x = ints.var(0);
            let two = ints.int_lit(2);
            let computed = ints.call(ints.int_op, &[op, x, two]);
            let (x, other) = (ints.var(0), ints.var(0));
            let two = ints.int_lit(2);
            let by = if twice { other } else { two };
            let expected = ints.call(ints.int_add, &[x, by]);
            let conclusion = ints.int_le(computed, expected);
            (ints.under(&[int], conclusion), Vec::new())
        }
    };
    holds(&against(0, false), end(p(0)));
    holds(&against(2, true), end(p(0)));
    refused(&against(2, false), end(p(0)));
    // With an `operation` that is not closed the call is an atom.
    let open = |ints: &mut Ints| {
        let Some(arith) = ints.fx.b.signature.ctor(ints.ops[0]) else {
            panic!("the fixture has Arith");
        };
        let arith = ints.fx.b.type_con(arith.type_con);
        let int = ints.int();
        let (op, x) = (ints.var(1), ints.var(0));
        let two = ints.int_lit(2);
        let computed = ints.call(ints.int_op, &[op, x, two]);
        let x = ints.var(0);
        let two = ints.int_lit(2);
        let expected = ints.call(ints.int_add, &[x, two]);
        let conclusion = ints.int_le(computed, expected);
        (ints.under(&[arith, int], conclusion), Vec::new())
    };
    refused(&open, end(p(0)));
}

// ---- the goal forms -------------------------------------------------------------------

/// `function (x: Integer, y: Integer, h: hypothesis(x, y)) -> conclusion(x, y)`.
fn of_two(
    hypothesis: &dyn Fn(&mut Ints, TermId, TermId) -> TermId,
    conclusion: &dyn Fn(&mut Ints, TermId, TermId) -> TermId,
) -> impl Fn(&mut Ints) -> Stated {
    move |ints: &mut Ints| {
        let int = ints.int();
        let (x, y) = (ints.var(1), ints.var(0));
        let h = hypothesis(ints, x, y);
        let (x, y) = (ints.var(2), ints.var(1));
        let conclusion = conclusion(ints, x, y);
        let goal = ints.under(&[int, int, h], conclusion);
        (goal, vec![ints.var(0)])
    }
}

#[test]
fn the_orders_of_int_and_their_negations_are_goals() {
    // `h: FixedIntegerLess(x, y)` is `y - x - 1 >= 0`, and the negation of `FixedIntegerLessOrEqual(x, y)`
    // is `x - y - 1 >= 0`: the two sum to `-2 >= 0`.
    let strict = of_two(&|ints, x, y| ints.int_lt(x, y), &|ints, x, y| {
        ints.int_le(x, y)
    });
    holds(&strict, below_zero(&[p(0), p(1)]));
    // `h: FixedIntegerLessOrEqual(x, y)` does not give `FixedIntegerLess(x, y)`, whose negation is
    // `x - y >= 0`: the two sum to `0 >= 0`.
    let weak = of_two(&|ints, x, y| ints.int_le(x, y), &|ints, x, y| {
        ints.int_lt(x, y)
    });
    refused(&weak, below_zero(&[p(0), p(1)]));
    // `h: Not(FixedIntegerLessOrEqual(x, y))` is `x - y - 1 >= 0`, and the negation of
    // `FixedIntegerLess(y, x)` is `y - x >= 0`.
    let not_le = of_two(
        &|ints, x, y| {
            let le = ints.int_le(x, y);
            ints.not(le)
        },
        &|ints, x, y| ints.int_lt(y, x),
    );
    holds(&not_le, below_zero(&[p(0), p(1)]));
    // `h: Not(FixedIntegerLess(x, y))` is `x - y >= 0`, and the negation of
    // `FixedIntegerLessOrEqual(y, x)` is `y - x - 1 >= 0`.
    let not_lt = of_two(
        &|ints, x, y| {
            let lt = ints.int_lt(x, y);
            ints.not(lt)
        },
        &|ints, x, y| ints.int_le(y, x),
    );
    holds(&not_lt, below_zero(&[p(0), p(1)]));
    // A goal that is a negation is negated to what it denies:
    // `h: FixedIntegerLess(x, y)` and `FixedIntegerLessOrEqual(y, x)`, which is `x - y >= 0`.
    let denied = of_two(&|ints, x, y| ints.int_lt(x, y), &|ints, x, y| {
        let le = ints.int_le(y, x);
        ints.not(le)
    });
    holds(&denied, below_zero(&[p(0), p(1)]));
}

#[test]
fn an_equation_of_two_int_is_two_facts_and_its_negation_a_difference() {
    // `h: Equal(Integer, x, y)` is `x - y >= 0`, then `y - x >= 0`. Fact 2 is the
    // negation of `FixedIntegerLessOrEqual(x, y)`, `x - y - 1 >= 0`.
    let equal = of_two(&|ints, x, y| ints.eq_int(x, y), &|ints, x, y| {
        ints.int_le(x, y)
    });
    holds(&equal, below_zero(&[p(1), p(2)]));
    refused(&equal, below_zero(&[p(0), p(2)]));
    // `function (x: Integer, y: Integer, h: FixedIntegerLessOrEqual(x, y), k: FixedIntegerLessOrEqual(y, x)) ->
    // Eq(Integer, x, y)`: the negated goal is the difference `x - y`, which fact
    // 1, `x - y >= 0`, and fact 0, `y - x >= 0`, pin to zero, in that order.
    let pinned = |ints: &mut Ints| {
        let int = ints.int();
        let (x, y) = (ints.var(1), ints.var(0));
        let h = ints.int_le(x, y);
        let (x, y) = (ints.var(2), ints.var(1));
        let k = ints.int_le(y, x);
        let (x, y) = (ints.var(3), ints.var(2));
        let conclusion = ints.eq_int(x, y);
        let goal = ints.under(&[int, int, h, k], conclusion);
        (goal, vec![ints.var(1), ints.var(0)])
    };
    let ends = |up: FactRef, down: FactRef| {
        Certificate::End(EndAt::Differ {
            differ: 0,
            up,
            down,
        })
    };
    holds(&pinned, ends(p(1), p(0)));
    refused(&pinned, ends(p(0), p(1)));
    // `h: Not(Equal(Integer, x, y))` is the difference `x - y`, and states no fact:
    // the negation of `Not(Equal(Integer, y, x))` is facts 0 and 1, `y - x >= 0`
    // and then `x - y >= 0`.
    let differ = of_two(
        &|ints, x, y| {
            let eq = ints.eq_int(x, y);
            ints.not(eq)
        },
        &|ints, x, y| {
            let eq = ints.eq_int(y, x);
            ints.not(eq)
        },
    );
    holds(&differ, ends(p(1), p(0)));
    refused(&differ, ends(p(0), p(1)));
}

// ---- a product by a literal -----------------------------------------------------------

#[test]
fn a_product_by_a_literal_is_the_other_side_times_it() {
    // `function (a: Natural) -> NaturalLessOrEqual(a, product)`: with `3 * a` on the right the
    // negated goal is `-2a - 1 >= 0`, which twice `a >= 0` ends.
    let below = |product: &'static dyn Fn(&mut Ints, TermId) -> TermId| {
        move |ints: &mut Ints| {
            let nat = ints.nat();
            let a = ints.var(0);
            let product = product(ints, a);
            let a = ints.var(0);
            let conclusion = ints.le(a, product);
            (ints.under(&[nat], conclusion), Vec::new())
        }
    };
    let twice = sum(&[(p(0), 1), (u(0), 2)], end(d(0)));
    holds(
        &below(&|ints, a| {
            let three = ints.lit(3);
            ints.call(ints.mul, &[three, a])
        }),
        twice.clone(),
    );
    holds(
        &below(&|ints, a| {
            let three = ints.lit(3);
            ints.call(ints.mul, &[a, three])
        }),
        twice.clone(),
    );
    // A literal is what computes to a closed number: `natural_sum(1, 2)` is one.
    holds(
        &below(&|ints, a| {
            let (one, two) = (ints.lit(1), ints.lit(2));
            let three = ints.call(ints.add, &[one, two]);
            ints.call(ints.mul, &[three, a])
        }),
        twice.clone(),
    );
    holds(
        &below(&|ints, a| {
            let (op, three) = (ints.fx.ctor(ints.ops[2]), ints.lit(3));
            ints.call(ints.nat_op, &[op, three, a])
        }),
        twice.clone(),
    );
    // A product of two terms that are not literals is an atom.
    refused(
        &below(&|ints, a| {
            let other = ints.var(0);
            ints.call(ints.mul, &[a, other])
        }),
        twice,
    );
}

#[test]
fn a_product_of_int_by_a_literal_of_either_sign_is_read() {
    // `function (x: Integer) -> Equal(Integer, integer_product(x, -2), integer_negation(integer_sum(x, x)))`:
    // the negated goal is the difference `-2x + 2x`, the term `ghost`.
    let doubled = |by: Option<i64>, left: bool| {
        move |ints: &mut Ints| {
            let int = ints.int();
            let (x, other) = (ints.var(0), ints.var(0));
            let by = by.map_or(other, |by| ints.int_lit(by));
            let args = if left { [by, x] } else { [x, by] };
            let product = ints.call(ints.int_mul, &args);
            let (x, again) = (ints.var(0), ints.var(0));
            let twice = ints.call(ints.int_add, &[x, again]);
            let minus = ints.call(ints.int_neg, &[twice]);
            let conclusion = ints.eq_int(product, minus);
            (ints.under(&[int], conclusion), Vec::new())
        }
    };
    holds(&doubled(Some(-2), false), same_term());
    holds(&doubled(Some(-2), true), same_term());
    refused(&doubled(Some(2), false), same_term());
    // `integer_product(x, x)` is an atom.
    refused(&doubled(None, false), same_term());
}

// ---- quotients ------------------------------------------------------------------------

/// `function (a: Natural) -> conclusion(a)`.
fn of_nat(conclusion: &'static Over) -> impl Fn(&mut Ints) -> Stated {
    move |ints: &mut Ints| {
        let nat = ints.nat();
        let conclusion = conclusion(ints, &|ints| ints.var(0));
        (ints.under(&[nat], conclusion), Vec::new())
    }
}

/// `function (x: Integer) -> conclusion(x)`.
fn of_int(conclusion: &'static Over) -> impl Fn(&mut Ints) -> Stated {
    move |ints: &mut Ints| {
        let int = ints.int();
        let conclusion = conclusion(ints, &|ints| ints.var(0));
        (ints.under(&[int], conclusion), Vec::new())
    }
}

/// `natural_product(by, of)`.
fn times(ints: &mut Ints, by: u64, of: TermId) -> TermId {
    let by = ints.lit(by);
    ints.call(ints.mul, &[by, of])
}

/// `integer_product(by, of)`.
fn int_times(ints: &mut Ints, by: i64, of: TermId) -> TermId {
    let by = ints.int_lit(by);
    ints.call(ints.int_mul, &[by, of])
}

/// `function(of, by)` with the literal `by` of `Natural`.
fn by_nat(ints: &mut Ints, function: GlobalId, of: TermId, by: u64) -> TermId {
    let by = ints.lit(by);
    ints.call(function, &[of, by])
}

/// `function(of, by)` with the literal `by` of `Integer`.
fn by_int(ints: &mut Ints, function: GlobalId, of: TermId, by: i64) -> TermId {
    let by = ints.int_lit(by);
    ints.call(function, &[of, by])
}

#[test]
fn a_div_by_a_literal_is_one_unknown_between_two_multiples() {
    // `NaturalLessOrEqual(natural_product(2, natural_total_quotient(a, 2)), a)`: `a` is unknown 0 and `q` unknown 1. Facts
    // 0 and 1 are those of the quotient, `a - 2q >= 0` and
    // `2q - a + 1 >= 0`, stated before fact 2, the negated goal
    // `2q - a - 1 >= 0`.
    let down = of_nat(&|ints, a| {
        let of = a(ints);
        let q = by_nat(ints, ints.div, of, 2);
        let twice = times(ints, 2, q);
        let a = a(ints);
        ints.le(twice, a)
    });
    holds(&down, below_zero(&[p(0), p(2)]));
    refused(&down, below_zero(&[p(1), p(2)]));
    // `NaturalLessOrEqual(a, natural_product(2, natural_total_quotient(a, 2)))` is not proved: the quotient is rounded
    // down, and the negated goal `a - 2q - 1 >= 0` and fact 1 sum to
    // `0 >= 0`.
    let up = of_nat(&|ints, a| {
        let of = a(ints);
        let q = by_nat(ints, ints.div, of, 2);
        let twice = times(ints, 2, q);
        let a = a(ints);
        ints.le(a, twice)
    });
    refused(&up, below_zero(&[p(1), p(2)]));
    // `NaturalLess(a, natural_sum(natural_product(2, natural_total_quotient(a, 2)), 2))`: the quotient is not below the
    // multiple under it by more than one. The negated goal is
    // `a - 2q - 2 >= 0`.
    let near = of_nat(&|ints, a| {
        let of = a(ints);
        let q = by_nat(ints, ints.div, of, 2);
        let twice = times(ints, 2, q);
        let two = ints.lit(2);
        let above = ints.call(ints.add, &[twice, two]);
        let a = a(ints);
        ints.lt(a, above)
    });
    holds(&near, below_zero(&[p(1), p(2)]));
    refused(&near, below_zero(&[p(0), p(2)]));
    // A `natural_operation` at `.Quotient` is the same quotient: `NaturalLessOrEqual(natural_operation(.Quotient, a, 2),
    // div(a, 2))` negates to `-1 >= 0`, fact 2.
    let named = of_nat(&|ints, a| {
        let (op, of, two) = (ints.fx.ctor(ints.ops[3]), a(ints), ints.lit(2));
        let computed = ints.call(ints.nat_op, &[op, of, two]);
        let of = a(ints);
        let q = by_nat(ints, ints.div, of, 2);
        ints.le(computed, q)
    });
    holds(&named, end(p(2)));
    refused(&named, end(p(0)));
}

#[test]
fn a_rem_shares_the_quotient_of_the_div_by_the_same_literal() {
    // `Equal(Natural, natural_sum(natural_product(3, natural_total_quotient(a, 3)), natural_total_remainder(a, 3)), a)`: `natural_total_remainder(a, 3)` is
    // `a - 3q` of the same `q`, so the negated goal is the term `ghost`.
    let whole = |by: u64| {
        move |ints: &mut Ints| {
            let nat = ints.nat();
            let a = ints.var(0);
            let q = by_nat(ints, ints.div, a, 3);
            let multiple = times(ints, 3, q);
            let a = ints.var(0);
            let r = by_nat(ints, ints.rem, a, by);
            let total = ints.call(ints.add, &[multiple, r]);
            let a = ints.var(0);
            let conclusion = ints.eq_nat(total, a);
            (ints.under(&[nat], conclusion), Vec::new())
        }
    };
    holds(&whole(3), same_term());
    // By another literal it is another quotient.
    refused(&whole(4), same_term());
    // `NaturalLess(natural_total_remainder(a, 3), 3)`: the negated goal, fact 2, is `a - 3q - 3 >= 0`,
    // and fact 1 is `3q - a + 2 >= 0`.
    let small = of_nat(&|ints, a| {
        let of = a(ints);
        let r = by_nat(ints, ints.rem, of, 3);
        let three = ints.lit(3);
        ints.lt(r, three)
    });
    holds(&small, below_zero(&[p(1), p(2)]));
    refused(&small, below_zero(&[p(0), p(2)]));
}

#[test]
fn a_div_by_zero_is_zero_and_reads_nothing() {
    // `NaturalLessOrEqual(natural_total_quotient(a, 0), 0)`: the negated goal is `-1 >= 0`. `a` is not read, so
    // the problem has no unknown, and a step that names one is refused even
    // where it multiplies it by zero.
    let nothing = of_nat(&|ints, a| {
        let of = a(ints);
        let q = by_nat(ints, ints.div, of, 0);
        let zero = ints.lit(0);
        ints.le(q, zero)
    });
    holds(&nothing, end(p(0)));
    refused(&nothing, sum(&[(p(0), 1), (u(0), 0)], end(d(0))));
    // `NaturalLessOrEqual(natural_total_remainder(a, 0), a)`: the remainder is the term of `a`, which is read.
    let all = of_nat(&|ints, a| {
        let of = a(ints);
        let r = by_nat(ints, ints.rem, of, 0);
        let a = a(ints);
        ints.le(r, a)
    });
    holds(&all, end(p(0)));
    holds(&all, sum(&[(p(0), 1), (u(0), 0)], end(d(0))));
    refused(&all, sum(&[(p(0), 1), (u(1), 0)], end(d(0))));
}

#[test]
fn a_div_of_two_literals_is_a_literal_and_one_by_no_literal_an_atom() {
    // `NaturalLessOrEqual(natural_total_quotient(7, 2), 3)`: the quotient is the number `3`, and the problem
    // has no unknown and one fact.
    let closed = of_nat(&|ints, _| {
        let seven = ints.lit(7);
        let q = by_nat(ints, ints.div, seven, 2);
        let three = ints.lit(3);
        ints.le(q, three)
    });
    holds(&closed, end(p(0)));
    refused(&closed, sum(&[(p(0), 1), (u(0), 0)], end(d(0))));
    // `NaturalLessOrEqual(natural_product(2, natural_total_quotient(a, a)), a)`: no fact holds the atom between two
    // multiples, and fact 0 is the negated goal.
    let open = of_nat(&|ints, a| {
        let (of, by) = (a(ints), a(ints));
        let q = ints.call(ints.div, &[of, by]);
        let twice = times(ints, 2, q);
        let a = a(ints);
        ints.le(twice, a)
    });
    refused(&open, below_zero(&[p(0), p(2)]));
    refused(&open, below_zero(&[p(0), u(0), u(1)]));
}

#[test]
fn a_div_by_two_and_a_half_are_two_unknowns() {
    // `NaturalLessOrEqual(natural_total_quotient(a, 2), half(a))`: `a`, then `q` with facts 0 and 1, then `h`
    // with facts 2 and 3, `a - 2h >= 0` and `2h + 1 - a >= 0`. Fact 4 is the
    // negated goal `q - h - 1 >= 0`: twice it, with `a - 2q >= 0` and
    // `2h + 1 - a >= 0`, is `-1 >= 0`.
    let both = of_nat(&|ints, a| {
        let of = a(ints);
        let q = by_nat(ints, ints.div, of, 2);
        let of = a(ints);
        let h = ints.call(ints.half, &[of]);
        ints.le(q, h)
    });
    holds(&both, sum(&[(p(0), 1), (p(3), 1), (p(4), 2)], end(d(0))));
    refused(&both, sum(&[(p(0), 1), (p(2), 1), (p(4), 2)], end(d(0))));
    // Were the two one unknown, the negated goal would be `-1 >= 0`.
    refused(&both, end(p(4)));
}

#[test]
fn an_int_floor_by_a_literal_rounds_down_at_either_sign() {
    // `FixedIntegerLessOrEqual(integer_product(2, floored_quotient(x, 2)), x)`: `x` is `u0 - u1` and `q` is
    // `u2 - u3`. Facts 0 and 1 are `x - 2q >= 0` and `2q - x + 1 >= 0`, and
    // fact 2 the negated goal `2q - x - 1 >= 0`.
    let down = of_int(&|ints, x| {
        let of = x(ints);
        let q = by_nat(ints, ints.int_floor, of, 2);
        let twice = int_times(ints, 2, q);
        let x = x(ints);
        ints.int_le(twice, x)
    });
    holds(&down, below_zero(&[p(0), p(2)]));
    refused(&down, below_zero(&[p(1), p(2)]));
    // The quotient is of either sign: nothing says it is at least zero.
    let above = of_int(&|ints, x| {
        let of = x(ints);
        let q = by_nat(ints, ints.int_floor, of, 2);
        let zero = ints.int_lit(0);
        ints.int_le(zero, q)
    });
    refused(&above, below_zero(&[p(2), u(2)]));
    // `NaturalLess(modulo(x, 2), 2)`: the remainder is the `Natural` `x - 2q` of the
    // same `q`. The negated goal is `x - 2q - 2 >= 0`.
    let small = of_int(&|ints, x| {
        let of = x(ints);
        let r = by_nat(ints, ints.int_mod, of, 2);
        let two = ints.lit(2);
        ints.lt(r, two)
    });
    holds(&small, below_zero(&[p(1), p(2)]));
    refused(&small, below_zero(&[p(0), p(2)]));
    // `FixedIntegerLessOrEqual(x, integer_sum(integer_product(2, floored_quotient(x, 2)), .NonNegative(modulo(x, 2))))`:
    // the two share one `q`, so the negated goal is `-1 >= 0`.
    let whole = of_int(&|ints, x| {
        let of = x(ints);
        let q = by_nat(ints, ints.int_floor, of, 2);
        let twice = int_times(ints, 2, q);
        let of = x(ints);
        let r = by_nat(ints, ints.int_mod, of, 2);
        let r = ints.non_neg(r);
        let total = ints.call(ints.int_add, &[twice, r]);
        let x = x(ints);
        ints.int_le(x, total)
    });
    holds(&whole, end(p(2)));
}

#[test]
fn an_int_floor_by_zero_is_an_atom() {
    // `FixedIntegerLessOrEqual(integer_product(2, floored_quotient(x, 0)), x)`: no fact is stated of the
    // atom, and fact 0 is the negated goal.
    let by_zero = of_int(&|ints, x| {
        let of = x(ints);
        let q = by_nat(ints, ints.int_floor, of, 0);
        let twice = int_times(ints, 2, q);
        let x = x(ints);
        ints.int_le(twice, x)
    });
    refused(&by_zero, below_zero(&[p(0), p(2)]));
    refused(&by_zero, below_zero(&[p(0)]));
    // `NaturalLessOrEqual(modulo(x, 0), modulo(x, 0))`: an atom of type `Natural`, one
    // unknown, the same when it is met again.
    let same = of_int(&|ints, x| {
        let of = x(ints);
        let r = by_nat(ints, ints.int_mod, of, 0);
        let of = x(ints);
        let again = by_nat(ints, ints.int_mod, of, 0);
        ints.le(r, again)
    });
    holds(&same, end(p(0)));
    holds(&same, sum(&[(p(0), 1), (u(0), 0)], end(d(0))));
    refused(&same, sum(&[(p(0), 1), (u(1), 0)], end(d(0))));
}

/// `function (x: Integer, h: hypothesis(x)) -> conclusion(x)`.
fn of_int_under(
    hypothesis: &'static dyn Fn(&mut Ints, TermId) -> TermId,
    conclusion: &'static Over,
) -> impl Fn(&mut Ints) -> Stated {
    move |ints: &mut Ints| {
        let int = ints.int();
        let x = ints.var(0);
        let h = hypothesis(ints, x);
        let conclusion = conclusion(ints, &|ints| ints.var(1));
        let goal = ints.under(&[int, h], conclusion);
        (goal, vec![ints.var(0)])
    }
}

/// `FixedIntegerLessOrEqual(0, x)`: the fact `x >= 0`, the guard of the first guarded fact of
/// an `integer_total_quotient` of `x`.
fn at_least_zero(ints: &mut Ints, x: TermId) -> TermId {
    let zero = ints.int_lit(0);
    ints.int_le(zero, x)
}

/// `FixedIntegerLess(x, 0)`: the fact `-x - 1 >= 0`, the guard of the second.
fn below_zero_of(ints: &mut Ints, x: TermId) -> TermId {
    let zero = ints.int_lit(0);
    ints.int_lt(x, zero)
}

#[test]
fn an_int_div_by_a_literal_rounds_towards_zero() {
    // With `h: FixedIntegerLessOrEqual(0, x)`, `FixedIntegerLessOrEqual(integer_product(2, integer_total_quotient(x, 2)), x)`. `x` is
    // `u0 - u1`, fact 0 is `x >= 0`, and `q` is `u2 - u3` with two guarded
    // facts: under `x >= 0`, `x - 2q >= 0` and `2q - x + 1 >= 0`; under
    // `-x - 1 >= 0`, `2q - x >= 0` and `x - 2q + 1 >= 0`. Fact 1 is the
    // negated goal `2q - x - 1 >= 0`.
    let down = of_int_under(&at_least_zero, &|ints, x| {
        let of = x(ints);
        let q = by_int(ints, ints.int_div, of, 2);
        let twice = int_times(ints, 2, q);
        let x = x(ints);
        ints.int_le(twice, x)
    });
    // The first guarded fact gives derived facts 0 and 1, and the sum is
    // derived fact 2.
    let first = |with: FactRef| using(0, p(0), sum(&[(with, 1), (p(1), 1)], end(d(2))));
    holds(&down, first(d(0)));
    refused(&down, first(d(1)));
    // The guard of the second guarded fact is not in hand.
    refused(
        &down,
        using(1, p(0), sum(&[(d(0), 1), (p(1), 1)], end(d(2)))),
    );
    // With `h: FixedIntegerLess(x, 0)`, `FixedIntegerLessOrEqual(x, integer_product(2, integer_total_quotient(x, 2)))`: below
    // zero the quotient is rounded up. Fact 0 is the guard `-x - 1 >= 0` of
    // the second guarded fact, and fact 1 the negated goal
    // `x - 2q - 1 >= 0`.
    let up = of_int_under(&below_zero_of, &|ints, x| {
        let of = x(ints);
        let q = by_int(ints, ints.int_div, of, 2);
        let twice = int_times(ints, 2, q);
        let x = x(ints);
        ints.int_le(x, twice)
    });
    let second = |with: FactRef| using(1, p(0), sum(&[(with, 1), (p(1), 1)], end(d(2))));
    holds(&up, second(d(0)));
    refused(&up, second(d(1)));
    refused(&up, using(0, p(0), sum(&[(d(0), 1), (p(1), 1)], end(d(2)))));
}

#[test]
fn an_int_rem_has_the_sign_of_what_is_divided() {
    // With `h: FixedIntegerLessOrEqual(0, x)`, `FixedIntegerLess(integer_total_remainder(x, 2), 2)`: the remainder is
    // `x - 2q`, and the negated goal `x - 2q - 2 >= 0` with the second fact
    // of the first guarded fact, `2q - x + 1 >= 0`, is `-1 >= 0`.
    let small = of_int_under(&at_least_zero, &|ints, x| {
        let of = x(ints);
        let r = by_int(ints, ints.int_rem, of, 2);
        let two = ints.int_lit(2);
        ints.int_lt(r, two)
    });
    holds(
        &small,
        using(0, p(0), sum(&[(d(1), 1), (p(1), 1)], end(d(2)))),
    );
    // With `h: FixedIntegerLess(x, 0)`, `FixedIntegerLessOrEqual(integer_total_remainder(x, 2), 0)`: the negated goal is
    // `x - 2q - 1 >= 0`, and the first fact of the second guarded fact is
    // `2q - x >= 0`.
    let not_above = of_int_under(&below_zero_of, &|ints, x| {
        let of = x(ints);
        let r = by_int(ints, ints.int_rem, of, 2);
        let zero = ints.int_lit(0);
        ints.int_le(r, zero)
    });
    holds(
        &not_above,
        using(1, p(0), sum(&[(d(0), 1), (p(1), 1)], end(d(2)))),
    );
    // Below zero it is not at least zero.
    let at_least = of_int_under(&below_zero_of, &|ints, x| {
        let of = x(ints);
        let r = by_int(ints, ints.int_rem, of, 2);
        let zero = ints.int_lit(0);
        ints.int_le(zero, r)
    });
    refused(
        &at_least,
        using(1, p(0), sum(&[(d(1), 1), (p(1), 1)], end(d(2)))),
    );
}

#[test]
fn an_int_div_by_a_literal_below_zero_is_minus_the_shared_quotient() {
    // `Equal(Integer, integer_total_quotient(x, -2), integer_negation(integer_total_quotient(x, 2)))`: the two literals
    // are at the same distance from zero, so the two share one `q`, and the
    // negated goal is the term `ghost`.
    let minus = |by: i64| {
        move |ints: &mut Ints| {
            let int = ints.int();
            let x = ints.var(0);
            let below = by_int(ints, ints.int_div, x, by);
            let x = ints.var(0);
            let above = by_int(ints, ints.int_div, x, 2);
            let minus = ints.call(ints.int_neg, &[above]);
            let conclusion = ints.eq_int(below, minus);
            (ints.under(&[int], conclusion), Vec::new())
        }
    };
    holds(&minus(-2), same_term());
    refused(&minus(-3), same_term());
    refused(&minus(2), same_term());
    // `Equal(Integer, integer_total_remainder(x, -2), integer_total_remainder(x, 2))`: the remainder is `x - 2q`
    // for both.
    let rest = of_int(&|ints, x| {
        let of = x(ints);
        let below = by_int(ints, ints.int_rem, of, -2);
        let of = x(ints);
        let above = by_int(ints, ints.int_rem, of, 2);
        ints.eq_int(below, above)
    });
    holds(&rest, same_term());
    // An `integer_operation` at `.Quotient` is the same quotient.
    let named = of_int(&|ints, x| {
        let (op, of, two) = (ints.fx.ctor(ints.ops[3]), x(ints), ints.int_lit(2));
        let computed = ints.call(ints.int_op, &[op, of, two]);
        let of = x(ints);
        let q = by_int(ints, ints.int_div, of, 2);
        ints.eq_int(computed, q)
    });
    holds(&named, same_term());
}

#[test]
fn an_int_div_by_zero_is_zero_and_reads_nothing() {
    // `FixedIntegerLessOrEqual(integer_total_quotient(x, 0), 0)`: the negated goal is `-1 >= 0`, and `x` is
    // not read: the problem has no unknown.
    let nothing = of_int(&|ints, x| {
        let of = x(ints);
        let q = by_int(ints, ints.int_div, of, 0);
        let zero = ints.int_lit(0);
        ints.int_le(q, zero)
    });
    holds(&nothing, end(p(0)));
    refused(&nothing, sum(&[(p(0), 1), (u(0), 0)], end(d(0))));
    // `FixedIntegerLessOrEqual(integer_total_remainder(x, 0), x)`: the remainder is the term of `x`, two
    // unknowns.
    let all = of_int(&|ints, x| {
        let of = x(ints);
        let r = by_int(ints, ints.int_rem, of, 0);
        let x = x(ints);
        ints.int_le(r, x)
    });
    holds(&all, end(p(0)));
    holds(&all, sum(&[(p(0), 1), (u(1), 0)], end(d(0))));
    refused(&all, sum(&[(p(0), 1), (u(2), 0)], end(d(0))));
}

#[test]
fn a_quotient_of_literals_computes() {
    // `integer_total_quotient(-7, 2)` is `-3` and `integer_total_remainder(-7, 2)` is `-1`; `floored_quotient(-7,
    // 2)` is `-4` and `int_mod(-7, 2)` is `1`. Each goal is `Eq` with that
    // number, the term `0`, in a problem with no unknown.
    let equal = |function: fn(&Ints) -> GlobalId, by_a_nat: bool, expected: i64| {
        move |ints: &mut Ints| {
            let int = ints.int();
            let seven = ints.int_lit(-7);
            let function = function(ints);
            let computed = if by_a_nat {
                by_nat(ints, function, seven, 2)
            } else {
                by_int(ints, function, seven, 2)
            };
            let expected = ints.int_lit(expected);
            let conclusion = ints.eq_int(computed, expected);
            (ints.under(&[int], conclusion), Vec::new())
        }
    };
    holds(&equal(|ints| ints.int_div, false, -3), same_term());
    refused(&equal(|ints| ints.int_div, false, -4), same_term());
    holds(&equal(|ints| ints.int_rem, false, -1), same_term());
    holds(&equal(|ints| ints.int_floor, true, -4), same_term());
    refused(&equal(|ints| ints.int_floor, true, -3), same_term());
    let rest = |ints: &mut Ints| {
        let int = ints.int();
        let seven = ints.int_lit(-7);
        let computed = by_nat(ints, ints.int_mod, seven, 2);
        let one = ints.lit(1);
        let conclusion = ints.eq_nat(computed, one);
        (ints.under(&[int], conclusion), Vec::new())
    };
    holds(&rest, same_term());
    refused(&rest, sum(&[(u(0), 0)], end(d(0))));
}

// ---- a constructor of `Integer` over a term -----------------------------------------------

#[test]
fn a_neg_of_what_is_not_closed_is_read_over_the_term_of_its_field() {
    // `function (n: Natural) -> FixedIntegerLess(.Negative(n), 0)`: `.Negative(n)` is `-n - 1` over
    // the one unknown of `n`, so the negated goal is `-n - 1 >= 0`.
    let below = |top: i64, strict: bool| {
        move |ints: &mut Ints| {
            let nat = ints.nat();
            let n = ints.var(0);
            let minus = ints.fx.ctor_app(ints.neg, &[n]);
            let top = ints.int_lit(top);
            let conclusion = if strict {
                ints.int_lt(minus, top)
            } else {
                ints.int_le(minus, top)
            };
            (ints.under(&[nat], conclusion), Vec::new())
        }
    };
    holds(&below(0, true), below_zero(&[p(0), u(0)]));
    // It makes no unknown of its own: the problem has the one of `n`.
    refused(
        &below(0, true),
        sum(&[(p(0), 1), (u(0), 1), (u(1), 0)], end(d(0))),
    );
    // `FixedIntegerLessOrEqual(.Negative(n), -2)` fails at `n = 0`: the negated goal is `-n >= 0`.
    refused(&below(-2, false), below_zero(&[p(0), u(0)]));
    // `Equal(Integer, .Negative(natural_sum(n, 1)), integer_difference(.Negative(n), 1))`: both are `-n - 2`.
    let moved = |ints: &mut Ints| {
        let nat = ints.nat();
        let (n, one) = (ints.var(0), ints.lit(1));
        let next = ints.call(ints.add, &[n, one]);
        let left = ints.fx.ctor_app(ints.neg, &[next]);
        let n = ints.var(0);
        let minus = ints.fx.ctor_app(ints.neg, &[n]);
        let one = ints.int_lit(1);
        let right = ints.call(ints.int_sub, &[minus, one]);
        let conclusion = ints.eq_int(left, right);
        (ints.under(&[nat], conclusion), Vec::new())
    };
    holds(&moved, same_term());
}

// ---- `integer(x)` of an unsigned type at any width ------------------------------------------

/// `function (width: Width, x: FixedInteger(.Unsigned, width)) -> conclusion`,
/// where the conclusion is made from `integer(x)` and `natural(x)`.
fn unsigned_at_any_width(
    conclusion: &'static dyn Fn(&mut Ints, TermId, TermId) -> TermId,
) -> impl Fn(&mut Ints) -> Stated {
    move |ints: &mut Ints| {
        let Some(width) = ints
            .fx
            .b
            .signature
            .builtins()
            .type_con(Known::FixedIntegersWidth)
        else {
            panic!("the fixture has Width");
        };
        let width = ints.fx.b.type_con(width);
        let sign = ints.fx.ctor(ints.signs[UNSIGNED]);
        let key = ints.var(0);
        let word = ints.fx.call(ints.integer, &[sign, key]);
        let sign = ints.fx.ctor(ints.signs[UNSIGNED]);
        let (key, x) = (ints.var(1), ints.var(0));
        let value = ints.fx.call(ints.int_of, &[sign, key, x]);
        let (key, x) = (ints.var(1), ints.var(0));
        let number = ints.fx.call(ints.nat_of, &[key, x]);
        let conclusion = conclusion(ints, value, number);
        (ints.under(&[width, word], conclusion), Vec::new())
    }
}

#[test]
fn an_int_of_an_unsigned_type_at_a_width_that_is_not_closed_is_the_unknown_of_its_nat() {
    // `FixedIntegerLessOrEqual(0, integer(x))`: `integer(x)` is one unknown `u`, at least zero, so the
    // negated goal is `-u - 1 >= 0`.
    let at_least_zero = unsigned_at_any_width(&|ints, value, _| {
        let zero = ints.int_lit(0);
        ints.int_le(zero, value)
    });
    holds(&at_least_zero, below_zero(&[p(0), u(0)]));
    // It is one unknown and not two.
    refused(
        &at_least_zero,
        sum(&[(p(0), 1), (u(0), 1), (u(1), 0)], end(d(0))),
    );
    // `FixedIntegerLessOrEqual(integer(x), .NonNegative(natural(x)))`: the two sides are the same unknown.
    let same = unsigned_at_any_width(&|ints, value, number| {
        let number = ints.non_neg(number);
        ints.int_le(value, number)
    });
    holds(&same, end(p(0)));
    // `FixedIntegerLess(integer(x), 256)`: the unknown has no bound, so the problem has
    // the negated goal and no fact after it.
    let below = unsigned_at_any_width(&|ints, value, _| {
        let top = ints.int_lit(256);
        ints.int_lt(value, top)
    });
    refused(&below, below_zero(&[p(0), p(1)]));
    refused(&below, below_zero(&[p(0), u(0)]));
}

// ---- a number first ----------------------------------------------------------------------

/// `function (a: Natural) -> Equal(Natural, call, expected)`, where the call names no
/// local.
fn is_the_number(call: fn(&mut Ints) -> TermId, expected: u64) -> impl Fn(&mut Ints) -> Stated {
    move |ints: &mut Ints| {
        let nat = ints.nat();
        let computed = call(ints);
        let expected = ints.lit(expected);
        let conclusion = ints.eq_nat(computed, expected);
        (ints.under(&[nat], conclusion), Vec::new())
    }
}

/// `truncated_difference` of the fixture.
fn sub_of(ints: &Ints) -> GlobalId {
    let Some(sub) = ints
        .fx
        .b
        .signature
        .builtins()
        .global(Known::PreludeTruncatedDifference)
    else {
        panic!("the fixture has sub");
    };
    sub
}

#[test]
fn a_call_on_closed_numbers_is_its_number_before_any_other_rule() {
    // `truncated_difference(5, 3)` is `2`: no unknown stands for the difference, so the
    // negated goal is the difference `ghost`, with no fact and no guarded fact.
    let difference: fn(&mut Ints) -> TermId = |ints| {
        let (five, three) = (ints.lit(5), ints.lit(3));
        let sub = sub_of(ints);
        ints.call(sub, &[five, three])
    };
    holds(&is_the_number(difference, 2), same_term());
    refused(&is_the_number(difference, 3), same_term());
    refused(
        &is_the_number(difference, 2),
        using(0, d(0), sum(&[], end(d(0)))),
    );
    // `truncated_difference(3, 5)` is truncated to `0`.
    let truncated: fn(&mut Ints) -> TermId = |ints| {
        let (three, five) = (ints.lit(3), ints.lit(5));
        let sub = sub_of(ints);
        ints.call(sub, &[three, five])
    };
    holds(&is_the_number(truncated, 0), same_term());
    // `half(6)` is `3`, and `half(7)` is `3` too.
    let half_of_six: fn(&mut Ints) -> TermId = |ints| {
        let six = ints.lit(6);
        ints.call(ints.half, &[six])
    };
    holds(&is_the_number(half_of_six, 3), same_term());
    refused(&is_the_number(half_of_six, 2), same_term());
    let half_of_seven: fn(&mut Ints) -> TermId = |ints| {
        let seven = ints.lit(7);
        ints.call(ints.half, &[seven])
    };
    holds(&is_the_number(half_of_seven, 3), same_term());
    // `half(a)` of what is not closed is still an unknown with two facts.
    let open = |ints: &mut Ints| {
        let nat = ints.nat();
        let a = ints.var(0);
        let halved = ints.call(ints.half, &[a]);
        let a = ints.var(0);
        let conclusion = ints.le(halved, a);
        (ints.under(&[nat], conclusion), Vec::new())
    };
    holds(&open, sum(&[(p(0), 1), (p(2), 2), (u(0), 1)], end(d(0))));
}

/// `floored_quotient` with a body in the place of the one of the fixture:
/// `function (x: Integer, m: Natural) -> Integer { .NonNegative(natural_sum(m, 7)) }`.
fn floor_with_a_body(ints: &mut Ints) -> GlobalId {
    let (int, nat) = (ints.int(), ints.nat());
    let x = ints.fx.erased("x", int);
    let m = ints.fx.erased("m", nat);
    let ty = ints.fx.b.pi(&[x, m], int);
    let (m_in_body, seven) = (ints.var(0), ints.lit(7));
    let more = ints.call(ints.add, &[m_in_body, seven]);
    let value = ints.non_neg(more);
    let body = ints.fx.b.lam(&[x, m], value);
    let floor = ints.fx.define("int_floor", ty, body, true);
    ints.fx
        .b
        .signature
        .builtins_mut()
        .set(Known::PreludeFlooredQuotient, Found::Global(floor));
    floor
}

#[test]
fn an_int_floor_by_zero_is_the_number_its_body_gives() {
    // `Equal(Integer, floored_quotient(5, 0), 7)`: the call is on closed numbers, so it is
    // the number the function computes to, and the rule by zero is not
    // asked.
    let closed = |expected: i64| {
        move |ints: &mut Ints| {
            let floor = floor_with_a_body(ints);
            let int = ints.int();
            let five = ints.int_lit(5);
            let q = by_nat(ints, floor, five, 0);
            let expected = ints.int_lit(expected);
            let conclusion = ints.eq_int(q, expected);
            (ints.under(&[int], conclusion), Vec::new())
        }
    };
    holds(&closed(7), same_term());
    refused(&closed(0), same_term());
    // `Equal(Integer, floored_quotient(x, 0), 7)`: by zero no rule reads the call, so it
    // is read through its definition where conversion reduces it. This body
    // takes nothing apart, so the call is `.NonNegative(natural_sum(0, 7))`, which is
    // `7`, whatever `x` is (`lang.md` 3.1).
    let open = |ints: &mut Ints| {
        let floor = floor_with_a_body(ints);
        let int = ints.int();
        let x = ints.var(0);
        let q = by_nat(ints, floor, x, 0);
        let seven = ints.int_lit(7);
        let conclusion = ints.eq_int(q, seven);
        (ints.under(&[int], conclusion), Vec::new())
    };
    holds(&open, same_term());
}

// ---- a term no rule reads is computed -------------------------------------------------

/// A function of one `Natural`, `function (n: Natural) -> Natural { natural_sum(n, n) }` when
/// `with_body` is true and declared with no body otherwise.
fn double(ints: &mut Ints, with_body: bool) -> GlobalId {
    let nat = ints.nat();
    let n = ints.fx.erased("n", nat);
    let ty = ints.fx.b.pi(&[n], nat);
    if !with_body {
        return ints.fx.b.declare("double", ty);
    }
    let (left, right) = (ints.var(0), ints.var(0));
    let sum = ints.call(ints.add, &[left, right]);
    let body = ints.fx.b.lam(&[n], sum);
    ints.fx.define("double", ty, body, true)
}

/// A function of one `Integer`, `function (x: Integer) -> Integer { integer_sum(x, x) }`
/// when `with_body` is true and declared with no body otherwise.
fn twice(ints: &mut Ints, with_body: bool) -> GlobalId {
    let int = ints.int();
    let x = ints.fx.erased("x", int);
    let ty = ints.fx.b.pi(&[x], int);
    if !with_body {
        return ints.fx.b.declare("twice", ty);
    }
    let (left, right) = (ints.var(0), ints.var(0));
    let sum = ints.call(ints.int_add, &[left, right]);
    let body = ints.fx.b.lam(&[x], sum);
    ints.fx.define("twice", ty, body, true)
}

#[test]
fn a_call_that_computes_to_a_call_a_rule_reads_is_read_by_that_rule() {
    // `function (n: Natural) -> NaturalLessOrEqual(n, double(n))`: no rule fits `double`, so the
    // call is computed, and `natural_sum(n, n)` is read as the sum. The negated goal
    // is `n - 2n - 1 >= 0`, over the one unknown of `n`.
    let below = |with_body: bool| {
        move |ints: &mut Ints| {
            let double = double(ints, with_body);
            let nat = ints.nat();
            let (n, of) = (ints.var(0), ints.var(0));
            let doubled = ints.call(double, &[of]);
            let conclusion = ints.le(n, doubled);
            (ints.under(&[nat], conclusion), Vec::new())
        }
    };
    holds(&below(true), below_zero(&[p(0), u(0)]));
    // The call is no atom: the problem has no second unknown.
    refused(
        &below(true),
        sum(&[(p(0), 1), (u(0), 1), (u(1), 0)], end(d(0))),
    );
    // With no body the call computes to nothing a rule reads: it is an
    // atom, and nothing holds it above `n`.
    refused(&below(false), below_zero(&[p(0), u(0)]));
    refused(&below(false), below_zero(&[p(0), u(0), u(1)]));
    // `function (x: Integer) -> Equal(Integer, twice(x), integer_product(2, x))`: the same over
    // `Integer`, where both sides are `2u - 2v`.
    let equal = |with_body: bool| {
        move |ints: &mut Ints| {
            let twice = twice(ints, with_body);
            let int = ints.int();
            let of = ints.var(0);
            let left = ints.call(twice, &[of]);
            let x = ints.var(0);
            let right = int_times(ints, 2, x);
            let conclusion = ints.eq_int(left, right);
            (ints.under(&[int], conclusion), Vec::new())
        }
    };
    holds(&equal(true), same_term());
    refused(&equal(false), same_term());
}

#[test]
fn the_argument_of_a_half_met_again_is_read_through_what_it_computes_to() {
    // `NaturalLessOrEqual(half(natural_sum(a, b)), natural_sum(half(pair(a, b)), c))` with `pair` a function
    // whose body is `natural_sum(a, b)`: the argument of the second `half` is read
    // as the sum of `a` and `b` and makes no unknown, and the `half` is the
    // one met before. So the unknowns are `a`, `b`, `h` and `c`, and the
    // negated goal, fact 2, is `-c - 1 >= 0`.
    let again = |ints: &mut Ints| {
        let nat = ints.nat();
        let x = ints.fx.erased("x", nat);
        let y = ints.fx.erased("y", nat);
        let ty = ints.fx.b.pi(&[x, y], nat);
        let (left, right) = (ints.var(1), ints.var(0));
        let sum = ints.call(ints.add, &[left, right]);
        let body = ints.fx.b.lam(&[x, y], sum);
        let pair = ints.fx.define("pair", ty, body, true);
        let (a, b) = (ints.var(2), ints.var(1));
        let written = ints.call(ints.add, &[a, b]);
        let first = ints.call(ints.half, &[written]);
        let (a, b) = (ints.var(2), ints.var(1));
        let called = ints.call(pair, &[a, b]);
        let second = ints.call(ints.half, &[called]);
        let c = ints.var(0);
        let more = ints.call(ints.add, &[second, c]);
        let conclusion = ints.le(first, more);
        (ints.under(&[nat, nat, nat], conclusion), Vec::new())
    };
    holds(&again, below_zero(&[p(2), u(3)]));
    // The problem has no fifth unknown.
    refused(&again, below_zero(&[p(2), u(4)]));
}

// ---- a goal `Not(P)` ------------------------------------------------------------------

/// `function (a: Natural, h: hypothesis(a)) -> Not(premise(a))`, with `h` the
/// one hypothesis the hole holds.
fn not_under(
    hypothesis: &'static dyn Fn(&mut Ints, TermId) -> TermId,
    premise: &'static dyn Fn(&mut Ints, TermId) -> TermId,
) -> impl Fn(&mut Ints) -> Stated {
    move |ints: &mut Ints| {
        let nat = ints.nat();
        let a = ints.var(0);
        let h = hypothesis(ints, a);
        let a = ints.var(1);
        let premise = premise(ints, a);
        let conclusion = ints.not(premise);
        let goal = ints.under(&[nat, h], conclusion);
        (goal, vec![ints.var(0)])
    }
}

/// `NaturalLessOrEqual(a, 3)`.
fn at_most_three(ints: &mut Ints, a: TermId) -> TermId {
    let three = ints.lit(3);
    ints.le(a, three)
}

#[test]
fn the_premise_of_a_not_is_a_hypothesis_read_after_the_others() {
    // With `h: NaturalLessOrEqual(a, 3)`, `Not(NaturalLess(3, a))`: fact 0 is `3 - a >= 0` and the
    // premise, read after it, is fact 1, `a - 4 >= 0`. Nothing comes after.
    let over = not_under(&at_most_three, &|ints, a| {
        let three = ints.lit(3);
        ints.lt(three, a)
    });
    holds(&over, below_zero(&[p(0), p(1)]));
    refused(&over, sum(&[(p(0), 1), (p(1), 1), (p(2), 0)], end(d(0))));
    // `Not(NaturalLess(2, a))` does not follow: `a` may be `3`.
    let under = not_under(&at_most_three, &|ints, a| {
        let two = ints.lit(2);
        ints.lt(two, a)
    });
    refused(&under, below_zero(&[p(0), p(1)]));
}

#[test]
fn a_hypothesis_that_is_a_not_of_a_not_is_the_claim() {
    // With `h: Not(Not(NaturalLessOrEqual(a, 3)))`, `Not(NaturalLess(3, a))`: `h` is read as
    // `NaturalLessOrEqual(a, 3)`, fact 0, `3 - a >= 0`, as each claim of the fragment is
    // decidable (`lang.md` 3.1). The premise is fact 1, `a - 4 >= 0`.
    let twice = not_under(
        &|ints, a| {
            let inner = at_most_three(ints, a);
            let once = ints.not(inner);
            ints.not(once)
        },
        &|ints, a| {
            let three = ints.lit(3);
            ints.lt(three, a)
        },
    );
    holds(&twice, below_zero(&[p(0), p(1)]));
}

#[test]
fn a_premise_that_is_a_not_is_read_as_the_hypothesis_it_is() {
    // With `h: NaturalLessOrEqual(a, 3)`, `Not(Not(NaturalLessOrEqual(a, 3)))`: the premise is the
    // hypothesis `Not(NaturalLessOrEqual(a, 3))`, `a - 4 >= 0`, and what the function type
    // ends in is `Empty`, which has nothing to negate.
    let twice = not_under(&at_most_three, &|ints, a| {
        let inner = at_most_three(ints, a);
        ints.not(inner)
    });
    holds(&twice, below_zero(&[p(0), p(1)]));
    refused(&twice, below_zero(&[p(0), u(0)]));
    // With `h: NaturalLessOrEqual(a, 4)` the two do not contradict each other.
    let loose = not_under(
        &|ints, a| {
            let four = ints.lit(4);
            ints.le(a, four)
        },
        &|ints, a| {
            let inner = at_most_three(ints, a);
            ints.not(inner)
        },
    );
    refused(&loose, below_zero(&[p(0), p(1)]));
}

#[test]
fn a_premise_that_is_no_goal_form_states_nothing() {
    // With `h: NaturalLess(a, 0)`, `Not(Natural)`: the premise states no fact, and the
    // hypotheses contradict each other alone: fact 0 is `-a - 1 >= 0`.
    let void = not_under(
        &|ints, a| {
            let zero = ints.lit(0);
            ints.lt(a, zero)
        },
        &|ints, _| ints.nat(),
    );
    holds(&void, below_zero(&[p(0), u(0)]));
    // With `h: NaturalLessOrEqual(a, 3)` nothing is refuted.
    let open = not_under(&at_most_three, &|ints, _| ints.nat());
    refused(&open, below_zero(&[p(0), u(0)]));
    refused(&open, below_zero(&[p(0), p(1)]));
}
