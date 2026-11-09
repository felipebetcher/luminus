//! The reading of `Integer`, of the integer types at every width, and of a
//! product and a division by a literal, as problems of linear arithmetic
//! (`lang.md` 3.1), on values built by hand with `lus_core::testing`.
//!
//! The fixture declares the names of `prelude.lus` and `fixed_integers.lus` that the
//! reading knows. The functions are declared with no body: the reading names
//! a call by its head and never computes one. `natural` and `integer` take the keys
//! of the type before the value, as `fixed_integers.lus` declares them.
//!
//! Every test checks the problem term by term. An unknown of the integer sort
//! is never below zero, so what is checked first is how a term of type `Integer`
//! is written with such unknowns.

use lus_core::arith::goal::{Head, Order, goal_head};
use lus_core::arith::translate::{Kind, Translated, translate};
use lus_core::eval::{Cx, eval};
use lus_core::level::LevelGraph;
use lus_core::region::Region;
use lus_core::testing::Prelude;
use lus_core::value::{Env, Value};
use lus_term::arith::linear::{BigInt, Linear, Unknown};
use lus_term::arith::problem::Guarded;
use lus_term::arith::rational::Rational;
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Lvl, Mark, TermId, TypeConId};
use lus_term::library::{Found, Known};

// ---- the fixture ------------------------------------------------------------

/// The names decided arithmetic reads of `Integer` and of the integer types.
struct Fixture {
    /// What made them. A test writes its terms with it.
    p: Prelude,
    /// The term `Natural`.
    nat_ty: TermId,
    /// The term `Integer`.
    int_ty: TermId,
    /// `.NonNegative` and `.Negative` of `Integer`.
    non_neg: CtorId,
    neg: CtorId,
    /// `NaturalLessOrEqual`, declared with no body: the reading takes it by its
    /// head, before anything unfolds it.
    le: GlobalId,
    /// `Equal`, the type former.
    eq: TypeConId,
    /// `Not`, the definition whose body is a function type.
    not: GlobalId,
    /// `.Unsigned` and `.Signed` of `Sign`.
    unsigned: CtorId,
    signed: CtorId,
    /// `.Bits8`, `.Bits16`, `.Bits32` and `.Bits64` of `Width`.
    widths: [CtorId; 4],
    /// `natural(width, x)` and `integer(sign, width, x)`.
    nat_of: GlobalId,
    int_of: GlobalId,
    /// The functions of `Natural` read by a literal.
    mul: GlobalId,
    div: GlobalId,
    rem: GlobalId,
    /// The functions of `Integer`.
    int_diff: GlobalId,
    int_neg: GlobalId,
    int_add: GlobalId,
    int_sub: GlobalId,
    int_mul: GlobalId,
    int_div: GlobalId,
    int_rem: GlobalId,
    int_floor: GlobalId,
    int_mod: GlobalId,
    /// The orders of `Integer`.
    int_le: GlobalId,
    int_lt: GlobalId,
    /// `FixedIntegerLess(a, b)`, a definition whose body is `FixedIntegerLess(integer(.Signed, .Bits8, a),
    /// int(.Signed, .Bits8, b))`.
    less: GlobalId,
}

/// Declares a function of `count` arguments with no body. The reading never
/// asks the type of an argument, so each one is written as a `Natural`.
fn declare(p: &mut Prelude, name: &str, count: usize) -> GlobalId {
    let nat_ty = p.nat_ty;
    let binders: Vec<_> = (0..count)
        .map(|_| p.b.binder(Mark::Many, "x", nat_ty))
        .collect();
    let ty = p.b.pi(&binders, nat_ty);
    p.b.declare(name, ty)
}

impl Fixture {
    fn new() -> Fixture {
        let mut p = Prelude::new(true);
        let nat_ty = p.nat_ty;

        // Integer = type { NonNeg(value: Natural), Neg(pred: Natural) };
        let int = p.b.declare_type("Integer", &[], &[]);
        let int_ty = p.b.type_con(int);
        let value = p.b.binder(Mark::Many, "value", nat_ty);
        let non_neg = p.b.declare_ctor(int, "NonNeg", &[value], &[]);
        let pred = p.b.binder(Mark::Many, "predecessor", nat_ty);
        let neg = p.b.declare_ctor(int, "Neg", &[pred], &[]);

        // NaturalLessOrEqual: function (m: Natural, n: Natural) -> Type;
        let m = p.b.binder(Mark::Many, "m", nat_ty);
        let n = p.b.binder(Mark::Many, "n", nat_ty);
        let sort = p.b.sort();
        let ty = p.b.pi(&[m, n], sort);
        let le = p.b.declare("NaturalLessOrEqual", ty);

        // Eq = type (T: Type, left: T, right: T) { .. };
        let sort = p.b.sort();
        let ty_param = p.b.binder(Mark::Many, "T", sort);
        let first = p.b.var(0);
        let left = p.b.binder(Mark::Many, "left", first);
        let second = p.b.var(1);
        let right = p.b.binder(Mark::Many, "right", second);
        let eq = p.b.declare_type("Equal", &[ty_param, left, right], &[]);

        // Empty = type { }; Not = function (P: Type) -> Type { .. };
        let empty_con = p.b.declare_type("Empty", &[], &[]);
        let sort = p.b.sort();
        let prop = p.b.binder(Mark::Many, "P", sort);
        let sort = p.b.sort();
        let ty = p.b.pi(&[prop], sort);
        let held = p.b.var(0);
        let proof = p.b.binder(Mark::Many, "proof", held);
        let empty = p.b.type_con(empty_con);
        let body = p.b.pi(&[proof], empty);
        let body = p.b.lam(&[prop], body);
        let not = p.b.define("Not", ty, body);

        // Sign = type { Unsigned, Signed }; Width = type { Bits8, Bits16, Bits32, Bits64 };
        let sign = p.b.declare_type("Sign", &[], &[]);
        let unsigned = p.b.declare_ctor(sign, "Unsigned", &[], &[]);
        let signed = p.b.declare_ctor(sign, "Signed", &[], &[]);
        let width = p.b.declare_type("Width", &[], &[]);
        let widths = [
            p.b.declare_ctor(width, "Bits8", &[], &[]),
            p.b.declare_ctor(width, "Bits16", &[], &[]),
            p.b.declare_ctor(width, "Bits32", &[], &[]),
            p.b.declare_ctor(width, "Bits64", &[], &[]),
        ];

        let nat_of = declare(&mut p, "natural", 2);
        let int_of = declare(&mut p, "integer", 3);
        let mul = declare(&mut p, "natural_product", 2);
        let div = declare(&mut p, "div", 2);
        let rem = declare(&mut p, "rem", 2);
        let int_diff = declare(&mut p, "int_diff", 2);
        let int_neg = declare(&mut p, "int_neg", 1);
        let int_add = declare(&mut p, "integer_sum", 2);
        // integer_difference = function (x, y) { integer_sum(x, int_neg(y)) };
        let x = p.b.binder(Mark::Many, "x", nat_ty);
        let y = p.b.binder(Mark::Many, "y", nat_ty);
        let ty = p.b.pi(&[x, y], nat_ty);
        let negated = p.b.var(0);
        let negated = p.call(int_neg, &[negated]);
        let first = p.b.var(1);
        let body = p.call(int_add, &[first, negated]);
        let body = p.b.lam(&[x, y], body);
        let int_sub = p.b.define("integer_difference", ty, body);
        let int_mul = declare(&mut p, "integer_product", 2);
        let int_div = declare(&mut p, "int_div", 2);
        let int_rem = declare(&mut p, "int_rem", 2);
        let int_floor = declare(&mut p, "int_floor", 2);
        let int_mod = declare(&mut p, "int_mod", 2);
        let int_le = declare(&mut p, "IntegerLessOrEqual", 2);
        let int_lt = declare(&mut p, "IntegerLess", 2);

        // Less = function (a, b) { IntegerLess(int(.Signed, .Bits8, a), int(.Signed, .Bits8, b)) };
        let a = p.b.binder(Mark::Many, "a", nat_ty);
        let b = p.b.binder(Mark::Many, "b", nat_ty);
        let sort = p.b.sort();
        let ty = p.b.pi(&[a, b], sort);
        let mut sides = Vec::new();
        for ix in [1, 0] {
            let sign = p.b.ctor(signed);
            let width = p.b.ctor(widths[0]);
            let of = p.b.var(ix);
            sides.push(p.call(int_of, &[sign, width, of]));
        }
        let body = p.call(int_lt, &sides);
        let body = p.b.lam(&[a, b], body);
        let less = p.b.define("FixedIntegerLess", ty, body);

        // The bounds of the integer types, as `fixed_integers.lus` states
        // them, each read through a function of the width whose match gives
        // the number at a closed width.
        let width_ty = p.b.type_con(width);
        let by_width = |p: &mut Prelude, name: &str, result: TermId, values: [TermId; 4]| {
            let w = p.b.binder(Mark::Many, "w", width_ty);
            let ty = p.b.pi(&[w], result);
            let scrutinee = p.b.var(0);
            let branches: Vec<_> = widths.iter().copied().zip(values).collect();
            let body = p.b.match_on(scrutinee, width, result, &branches);
            let body = p.b.lam(&[w], body);
            p.b.define(name, ty, body)
        };
        let tops = [255u64, 65_535, 4_294_967_295, u64::MAX].map(|top| p.b.nat_lit(top));
        let top = by_width(&mut p, "top", nat_ty, tops);
        let lows = [127u64, 32_767, 2_147_483_647, 9_223_372_036_854_775_807].map(|low| {
            let field = p.b.nat_lit(low);
            let head = p.b.ctor(neg);
            p.b.app(head, &[field])
        });
        let low = by_width(&mut p, "low", int_ty, lows);
        let highs = [127u64, 32_767, 2_147_483_647, 9_223_372_036_854_775_807].map(|high| {
            let field = p.b.nat_lit(high);
            let head = p.b.ctor(non_neg);
            p.b.app(head, &[field])
        });
        let high = by_width(&mut p, "high", int_ty, highs);
        let sign_ty = p.b.type_con(sign);
        // unsigned_value_is_below_power_of_two: function (w: Width, x) -> natural(w, x) <= top(w);
        let w = p.b.binder(Mark::Many, "w", width_ty);
        let x = p.b.binder(Mark::Many, "x", nat_ty);
        let (wv, xv) = (p.b.var(1), p.b.var(0));
        let value = p.call(nat_of, &[wv, xv]);
        let wv = p.b.var(1);
        let most = p.call(top, &[wv]);
        let said = p.call(le, &[value, most]);
        let ty = p.b.pi(&[w, x], said);
        let unsigned_bound = p.b.declare("unsigned_value_is_below_power_of_two", ty);
        // integer_range_low: function (s: Sign, w: Width, x) -> low(w) <= integer(s, w, x);
        // integer_range_high: function (s: Sign, w: Width, x) -> integer(s, w, x) <= high(w);
        let mut range = Vec::new();
        for (name, lower) in [("integer_range_low", true), ("integer_range_high", false)] {
            let s_b = p.b.binder(Mark::Many, "s", sign_ty);
            let w = p.b.binder(Mark::Many, "w", width_ty);
            let x = p.b.binder(Mark::Many, "x", nat_ty);
            let (sv, wv, xv) = (p.b.var(2), p.b.var(1), p.b.var(0));
            let value = p.call(int_of, &[sv, wv, xv]);
            let wv = p.b.var(1);
            let said = match lower {
                true => {
                    let least = p.call(low, &[wv]);
                    p.call(int_le, &[least, value])
                }
                false => {
                    let most = p.call(high, &[wv]);
                    p.call(int_le, &[value, most])
                }
            };
            let ty = p.b.pi(&[s_b, w, x], said);
            range.push(p.b.declare(name, ty));
        }
        // integer_natural: function (w: Width, x) -> Equal(Integer, integer(.Unsigned, w, x), .NonNegative(natural(w, x)));
        let w = p.b.binder(Mark::Many, "w", width_ty);
        let x = p.b.binder(Mark::Many, "x", nat_ty);
        let (wv, xv) = (p.b.var(1), p.b.var(0));
        let unsigned_sign = p.b.ctor(unsigned);
        let value = p.call(int_of, &[unsigned_sign, wv, xv]);
        let (wv, xv) = (p.b.var(1), p.b.var(0));
        let number = p.call(nat_of, &[wv, xv]);
        let head = p.b.ctor(non_neg);
        let number = p.b.app(head, &[number]);
        let eq_head = p.b.type_con(eq);
        let int_ty_again = p.b.type_con(int);
        let said = p.b.app(eq_head, &[int_ty_again, value, number]);
        let ty = p.b.pi(&[w, x], said);
        let integer_natural = p.b.declare("integer_natural", ty);

        let builtins = p.b.signature.builtins_mut();
        builtins.set(
            Known::FixedIntegersUnsignedValueIsBelowPowerOfTwo,
            Found::Global(unsigned_bound),
        );
        builtins.set(Known::FixedIntegersIntegerRangeLow, Found::Global(range[0]));
        builtins.set(
            Known::FixedIntegersIntegerRangeHigh,
            Found::Global(range[1]),
        );
        builtins.set(
            Known::FixedIntegersIntegerNatural,
            Found::Global(integer_natural),
        );
        builtins.set(Known::PreludeInteger, Found::Type(int));
        builtins.set(Known::PreludeIntegerNonNegative, Found::Ctor(non_neg));
        builtins.set(Known::PreludeIntegerNegative, Found::Ctor(neg));
        builtins.set(Known::PreludeNaturalLessOrEqual, Found::Global(le));
        builtins.set(Known::PreludeEqual, Found::Type(eq));
        builtins.set(Known::PreludeNot, Found::Global(not));
        builtins.set(Known::FixedIntegersSign, Found::Type(sign));
        builtins.set(Known::FixedIntegersSignUnsigned, Found::Ctor(unsigned));
        builtins.set(Known::FixedIntegersSignSigned, Found::Ctor(signed));
        builtins.set(Known::FixedIntegersWidth, Found::Type(width));
        builtins.set_all(Known::WIDTHS, widths.map(Found::Ctor));
        builtins.set(Known::FixedIntegersNatural, Found::Global(nat_of));
        builtins.set(Known::FixedIntegersInteger, Found::Global(int_of));
        builtins.set(Known::PreludeNaturalProduct, Found::Global(mul));
        builtins.set(Known::PreludeNaturalTotalQuotient, Found::Global(div));
        builtins.set(Known::PreludeNaturalTotalRemainder, Found::Global(rem));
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

        Fixture {
            p,
            nat_ty,
            int_ty,
            non_neg,
            neg,
            le,
            eq,
            not,
            unsigned,
            signed,
            widths,
            nat_of,
            int_of,
            mul,
            div,
            rem,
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
            less,
        }
    }

    // ---- terms -------------------------------------------------------------

    /// A local variable, by de Bruijn index.
    fn var(&mut self, ix: u32) -> TermId {
        self.p.b.var(ix)
    }

    /// A literal of type `Natural`.
    fn nat(&mut self, value: u64) -> TermId {
        self.p.b.nat_lit(value)
    }

    /// A literal of type `Integer`: `.NonNegative(n)`, or `.Negative(n - 1)` for `-n`.
    fn int(&mut self, value: i64) -> TermId {
        let (ctor, field) = match value < 0 {
            true => (self.neg, value.unsigned_abs() - 1),
            false => (self.non_neg, value.unsigned_abs()),
        };
        let field = self.p.b.nat_lit(field);
        let head = self.p.b.ctor(ctor);
        self.p.b.app(head, &[field])
    }

    /// `.NonNegative(n)` of a term of type `Natural`.
    fn non_neg(&mut self, n: TermId) -> TermId {
        let head = self.p.b.ctor(self.non_neg);
        self.p.b.app(head, &[n])
    }

    /// `natural(width, x)`, with the width by its place among the four.
    fn nat_of(&mut self, width: usize, x: TermId) -> TermId {
        let width = self.p.b.ctor(self.widths[width]);
        self.p.call(self.nat_of, &[width, x])
    }

    /// `integer(.Signed, width, x)`.
    fn int_of(&mut self, width: usize, x: TermId) -> TermId {
        let sign = self.p.b.ctor(self.signed);
        let width = self.p.b.ctor(self.widths[width]);
        self.p.call(self.int_of, &[sign, width, x])
    }

    /// `integer(.Unsigned, width, x)`.
    fn int_of_unsigned(&mut self, width: usize, x: TermId) -> TermId {
        let sign = self.p.b.ctor(self.unsigned);
        let width = self.p.b.ctor(self.widths[width]);
        self.p.call(self.int_of, &[sign, width, x])
    }

    /// A call of one of the functions of the fixture.
    fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        self.p.call(global, args)
    }

    /// `NaturalLessOrEqual(a, b)`.
    fn le(&mut self, a: TermId, b: TermId) -> TermId {
        self.p.call(self.le, &[a, b])
    }

    /// `FixedIntegerLessOrEqual(x, y)`.
    fn int_le(&mut self, x: TermId, y: TermId) -> TermId {
        self.p.call(self.int_le, &[x, y])
    }

    /// `FixedIntegerLess(x, y)`.
    fn int_lt(&mut self, x: TermId, y: TermId) -> TermId {
        self.p.call(self.int_lt, &[x, y])
    }

    /// `Equal(Integer, x, y)`.
    fn eq_int(&mut self, x: TermId, y: TermId) -> TermId {
        let ty = self.int_ty;
        let head = self.p.b.type_con(self.eq);
        self.p.b.app(head, &[ty, x, y])
    }

    /// `Equal(Natural, a, b)`.
    fn eq_nat(&mut self, a: TermId, b: TermId) -> TermId {
        let ty = self.nat_ty;
        let head = self.p.b.type_con(self.eq);
        self.p.b.app(head, &[ty, a, b])
    }

    /// `Not(P)`.
    fn not(&mut self, prop: TermId) -> TermId {
        self.p.call(self.not, &[prop])
    }

    /// The goal `FixedIntegerLessOrEqual(term, 0)`, whose negation is the one fact
    /// `term - 1 >= 0`: how a test reads one term of type `Integer` with nothing
    /// else in the problem.
    fn reads_int(&mut self, term: TermId) -> TermId {
        let zero = self.int(0);
        self.int_le(term, zero)
    }

    /// The same for a term of type `Natural`, with the goal `NaturalLessOrEqual(term, 0)`.
    fn reads_nat(&mut self, term: TermId) -> TermId {
        let zero = self.nat(0);
        self.le(term, zero)
    }

    /// The context the terms are evaluated in.
    fn take_cx<'r>(&mut self, region: &'r Region) -> (Cx<'r>, LevelGraph) {
        let levels = self.p.b.level_graph();
        (self.p.b.take_cx(region), levels)
    }
}

// ---- running one translation ------------------------------------------------

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The value of a term that stands under `depth` variables.
fn value<'r>(cx: &Cx<'r>, term: TermId, depth: u32) -> Value<'r> {
    let env = (0..depth).fold(Env::empty(), |env, level| {
        env.push(cx.region(), Value::var(Lvl(level)))
    });
    ok(eval(cx, &env, term))
}

/// The term `constant + sum of coefficient times unknown`.
fn lin(constant: i64, terms: &[(u32, i64)]) -> Linear {
    Linear::new(
        BigInt::from(constant),
        terms
            .iter()
            .map(|(unknown, coefficient)| (Unknown(*unknown), BigInt::from(*coefficient)))
            .collect(),
    )
}

/// `top - unknown >= 0`.
fn at_most(unknown: u32, top: u64) -> Linear {
    Linear::new(
        BigInt::from(top),
        vec![(Unknown(unknown), BigInt::from(-1))],
    )
}

/// The problem of a goal and the types of its hypotheses, every value read
/// under `depth` variables. The problem is checked before it is handed back.
fn run<'r>(
    region: &'r Region,
    f: &mut Fixture,
    depth: u32,
    goal: TermId,
    hypotheses: &[TermId],
) -> Translated<'r> {
    let (mut cx, mut levels) = f.take_cx(region);
    let goal = value(&cx, goal, depth);
    let hypotheses: Vec<(TermId, Value<'r>)> = hypotheses
        .iter()
        .map(|ty| (*ty, value(&cx, *ty, depth)))
        .collect();
    let answer = ok(translate(
        &mut cx,
        &mut levels,
        Lvl(depth),
        &goal,
        &hypotheses,
    ));
    match answer {
        Ok(translated) => {
            assert_eq!(translated.problem.check(), Ok(()));
            assert_eq!(translated.kinds.len(), translated.unknowns.len());
            assert_eq!(
                translated.problem.unknowns as usize,
                translated.unknowns.len()
            );
            translated
        }
        Err(reason) => panic!("the goal was not in the fragment: {reason:?}"),
    }
}

/// The first fact of a problem.
fn only_fact<'a>(out: &'a Translated<'_>) -> &'a Linear {
    match out.problem.facts.first() {
        Some(fact) => fact,
        None => panic!("the problem has no fact"),
    }
}

// ---- the bound of `natural` at every width --------------------------------------

#[test]
fn a_nat_is_below_pow2_of_the_width_of_its_type() {
    let region = Region::new();
    for (width, top) in [(0, 255), (1, 65_535), (2, 4_294_967_295), (3, u64::MAX)] {
        let mut f = Fixture::new();
        let x = f.var(0);
        let a = f.nat_of(width, x);
        let goal = f.reads_nat(a);
        let out = run(&region, &mut f, 1, goal, &[]);
        assert_eq!(out.kinds, vec![Kind::Atom]);
        // `natural(x) <= 0` negated, then the bound of the type, the
        // hypothesis the reading made of the atom.
        assert_eq!(
            out.problem.facts,
            vec![lin(-1, &[(0, 1)]), at_most(0, top)],
            "width {width}"
        );
        assert_eq!(out.facts, vec![None, Some(0)]);
    }
}

#[test]
fn a_nat_at_a_width_that_is_not_closed_is_bounded_by_an_atom() {
    let region = Region::new();
    let mut f = Fixture::new();
    // The width is a variable, so the bound of the type is a number that is
    // not known: `top(width)` is an atom, and `natural(x)` is at most it.
    let width = f.var(1);
    let x = f.var(0);
    let a = f.p.call(f.nat_of, &[width, x]);
    let goal = f.reads_nat(a);
    let out = run(&region, &mut f, 2, goal, &[]);
    assert_eq!(out.kinds, vec![Kind::Atom, Kind::Atom]);
    assert_eq!(
        out.problem.facts,
        vec![lin(-1, &[(0, 1)]), lin(0, &[(0, -1), (1, 1)])]
    );
}

#[test]
fn two_nats_of_two_widths_carry_each_its_own_bound() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(1);
    let y = f.var(0);
    let a = f.nat_of(0, x);
    let b = f.nat_of(2, y);
    let goal = f.le(a, b);
    let out = run(&region, &mut f, 2, goal, &[]);
    assert_eq!(
        out.problem.facts,
        vec![
            lin(-1, &[(0, 1), (1, -1)]),
            at_most(0, 255),
            at_most(1, 4_294_967_295),
        ]
    );
}

// ---- a product and a division by a literal ----------------------------------

#[test]
fn a_product_by_a_literal_is_a_multiple_on_either_side() {
    let region = Region::new();
    for literal_first in [true, false] {
        let mut f = Fixture::new();
        let x = f.var(0);
        let three = f.nat(3);
        let product = match literal_first {
            true => f.call(f.mul, &[three, x]),
            false => f.call(f.mul, &[x, three]),
        };
        let goal = f.reads_nat(product);
        let out = run(&region, &mut f, 1, goal, &[]);
        assert_eq!(out.kinds, vec![Kind::Atom]);
        assert_eq!(only_fact(&out), &lin(-1, &[(0, 3)]));
    }
}

#[test]
fn a_product_of_two_terms_that_are_not_literals_is_their_product() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(1);
    let y = f.var(0);
    let product = f.call(f.mul, &[x, y]);
    let goal = f.reads_nat(product);
    let out = run(&region, &mut f, 2, goal, &[]);
    // Both sides are read, and the product of the two is one unknown of
    // its own (`lang.md` 3.1).
    assert_eq!(out.kinds, vec![Kind::Atom, Kind::Atom, Kind::Product]);
    assert_eq!(only_fact(&out), &lin(-1, &[(2, 1)]));
    assert_eq!(out.problem.products.len(), 1);
}

#[test]
fn a_quotient_by_a_literal_is_an_unknown_with_two_plain_facts() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let four = f.nat(4);
    let quotient = f.call(f.div, &[x, four]);
    let goal = f.reads_nat(quotient);
    let out = run(&region, &mut f, 1, goal, &[]);
    // `x` is read first, then the quotient `q` is named.
    assert_eq!(out.kinds, vec![Kind::Atom, Kind::Quotient]);
    assert_eq!(
        out.problem.facts,
        vec![
            // `4q <= x` and `x <= 4q + 3`, what the rule of the quotient
            // states where it makes `q`.
            lin(0, &[(0, 1), (1, -4)]),
            lin(3, &[(0, -1), (1, 4)]),
            // `q <= 0` negated.
            lin(-1, &[(1, 1)]),
        ]
    );
    assert_eq!(out.facts, vec![None, None, None]);
    assert!(out.problem.guarded.is_empty());
}

#[test]
fn a_remainder_is_what_the_quotient_leaves_and_shares_its_unknown() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let four = f.nat(4);
    let remainder = f.call(f.rem, &[x, four]);
    let x = f.var(0);
    let four = f.nat(4);
    let quotient = f.call(f.div, &[x, four]);
    let goal = f.le(remainder, quotient);
    let out = run(&region, &mut f, 1, goal, &[]);
    // The remainder `r` is an unknown of its own, made with the quotient it
    // names, which the call of the quotient then is.
    assert_eq!(out.kinds, vec![Kind::Atom, Kind::Quotient, Kind::Remainder]);
    assert_eq!(
        out.problem.facts,
        vec![
            lin(0, &[(0, 1), (1, -4)]),
            lin(3, &[(0, -1), (1, 4)]),
            // `r = x - 4q`, as two facts.
            lin(0, &[(0, -1), (1, 4), (2, 1)]),
            lin(0, &[(0, 1), (1, -4), (2, -1)]),
            // `r <= q` negated is `r - q - 1 >= 0`.
            lin(-1, &[(1, -1), (2, 1)]),
        ]
    );
}

#[test]
fn a_division_by_zero_is_total() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let zero = f.nat(0);
    let quotient = f.call(f.div, &[x, zero]);
    let x = f.var(0);
    let zero = f.nat(0);
    let remainder = f.call(f.rem, &[x, zero]);
    // `natural_total_quotient(x, 0)` is `0` and `natural_total_remainder(x, 0)` is `x`.
    let goal = f.le(remainder, quotient);
    let out = run(&region, &mut f, 1, goal, &[]);
    assert_eq!(out.kinds, vec![Kind::Atom]);
    assert_eq!(out.problem.facts, vec![lin(-1, &[(0, 1)])]);
}

#[test]
fn a_division_by_a_term_that_is_no_literal_is_a_quotient_with_a_product() {
    // `x / y` is `q` with the product `y*q`: two guarded facts, one under
    // `y >= 1` and one under `y <= 0` (`lang.md` 3.1).
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(1);
    let y = f.var(0);
    let quotient = f.call(f.div, &[x, y]);
    let goal = f.reads_nat(quotient);
    let out = run(&region, &mut f, 2, goal, &[]);
    // The products the facts of products multiply into come after.
    assert_eq!(
        out.kinds.get(..4),
        Some(&[Kind::Atom, Kind::Atom, Kind::Quotient, Kind::Product][..])
    );
    assert_eq!(out.problem.guarded.len(), 2);
    assert_eq!(
        out.problem.products.first().map(|product| product.unknown),
        Some(Unknown(3))
    );
}

// ---- the orders of `Integer` ----------------------------------------------------

#[test]
fn an_atom_of_type_int_is_the_difference_of_two_unknowns() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let goal = f.reads_int(x);
    let out = run(&region, &mut f, 1, goal, &[]);
    // Neither unknown is below zero, and the difference is any integer.
    assert_eq!(out.kinds, vec![Kind::Int, Kind::Below]);
    assert_eq!(out.problem.facts, vec![lin(-1, &[(0, 1), (1, -1)])]);
}

#[test]
fn int_le_is_one_fact_and_its_not_is_the_other_way_round() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(1);
    let y = f.var(0);
    let le = f.int_le(x, y);
    let not_le = f.not(le);
    let zero = f.int(0);
    let other = f.int(0);
    let goal = f.int_le(zero, other);
    let out = run(&region, &mut f, 2, goal, &[le, not_le]);
    assert_eq!(
        out.kinds,
        vec![Kind::Int, Kind::Below, Kind::Int, Kind::Below]
    );
    assert_eq!(
        out.problem.facts,
        vec![
            // `y - x >= 0`.
            lin(0, &[(0, -1), (1, 1), (2, 1), (3, -1)]),
            // `x - y - 1 >= 0`.
            lin(-1, &[(0, 1), (1, -1), (2, -1), (3, 1)]),
            // `0 <= 0` negated.
            lin(-1, &[]),
        ]
    );
    assert_eq!(out.facts, vec![Some(0), Some(1), None]);
}

#[test]
fn int_lt_is_strict_by_one_and_its_not_is_int_le_turned() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(1);
    let y = f.var(0);
    let lt = f.int_lt(x, y);
    let not_lt = f.not(lt);
    let zero = f.int(0);
    let other = f.int(0);
    let goal = f.int_le(zero, other);
    let out = run(&region, &mut f, 2, goal, &[lt, not_lt]);
    assert_eq!(
        out.problem.facts,
        vec![
            // `y - x - 1 >= 0`.
            lin(-1, &[(0, -1), (1, 1), (2, 1), (3, -1)]),
            // `x - y >= 0`.
            lin(0, &[(0, 1), (1, -1), (2, -1), (3, 1)]),
            lin(-1, &[]),
        ]
    );
}

#[test]
fn an_equation_between_integers_is_two_facts_and_its_not_is_a_difference() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(1);
    let y = f.var(0);
    let same = f.eq_int(x, y);
    let differ = f.not(same);
    let zero = f.int(0);
    let other = f.int(0);
    let goal = f.int_le(zero, other);
    let out = run(&region, &mut f, 2, goal, &[same, differ]);
    let difference = lin(0, &[(0, 1), (1, -1), (2, -1), (3, 1)]);
    assert_eq!(
        out.problem.facts,
        vec![difference.clone(), difference.negate(), lin(-1, &[])]
    );
    assert_eq!(out.problem.differ, vec![difference]);
    assert_eq!(out.differ_from, vec![Some(1)]);
}

#[test]
fn an_order_of_int_is_read_through_the_definition_that_gives_it() {
    let region = Region::new();
    let mut f = Fixture::new();
    let a = f.var(1);
    let b = f.var(0);
    let goal = f.call(f.less, &[a, b]);
    let (cx, _) = f.take_cx(&region);
    let goal = value(&cx, goal, 2);
    // `FixedIntegerLess(a, b)` is `FixedIntegerLess(integer(a), integer(b))` after one step.
    assert!(
        matches!(
            ok(goal_head(&cx, &goal)),
            Head::Order(Order::IntegerLess, ..)
        ),
        "the definition was not read as an order of `Integer`"
    );
}

#[test]
fn a_type_that_is_no_order_of_int_is_not_read_as_one() {
    let region = Region::new();
    let mut f = Fixture::new();
    let a = f.var(1);
    let b = f.var(0);
    let le = f.le(a, b);
    let a = f.var(1);
    let b = f.var(0);
    let same = f.eq_int(a, b);
    let (cx, _) = f.take_cx(&region);
    for ty in [le, same] {
        let ty = value(&cx, ty, 2);
        assert!(!matches!(
            ok(goal_head(&cx, &ty)),
            Head::Order(Order::IntegerLess | Order::IntegerLessOrEqual, ..)
        ));
    }
}

// ---- the terms of `Integer` -----------------------------------------------------

#[test]
fn a_literal_of_either_sign_is_its_number() {
    let region = Region::new();
    let mut f = Fixture::new();
    let low = f.int(-3);
    let high = f.int(5);
    let goal = f.int_le(low, high);
    let out = run(&region, &mut f, 0, goal, &[]);
    // `-3 <= 5` negated is `-3 - 5 - 1 >= 0`.
    assert_eq!(out.problem.facts, vec![lin(-9, &[])]);
    assert!(out.unknowns.is_empty());
}

#[test]
fn non_neg_of_a_term_of_nat_is_that_term() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let a = f.nat_of(0, x);
    let term = f.non_neg(a);
    let goal = f.reads_int(term);
    let out = run(&region, &mut f, 1, goal, &[]);
    // The unknown is the one of `natural(x)`, at least zero and bounded.
    assert_eq!(out.kinds, vec![Kind::Atom]);
    assert_eq!(out.problem.facts, vec![lin(-1, &[(0, 1)]), at_most(0, 255)]);
}

#[test]
fn the_sum_the_difference_and_the_negation_are_interpreted() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(1);
    let y = f.var(0);
    let sum = f.call(f.int_add, &[x, y]);
    let x = f.var(1);
    let difference = f.call(f.int_sub, &[sum, x]);
    let y = f.var(0);
    let negation = f.call(f.int_neg, &[y]);
    // `(x + y) - x - (-y)` is `2y`, and the difference is not truncated.
    let term = f.call(f.int_sub, &[difference, negation]);
    let goal = f.reads_int(term);
    let out = run(&region, &mut f, 2, goal, &[]);
    assert_eq!(
        out.kinds,
        vec![Kind::Int, Kind::Below, Kind::Int, Kind::Below]
    );
    assert_eq!(out.problem.facts, vec![lin(-1, &[(2, 2), (3, -2)])]);
    assert!(out.problem.guarded.is_empty());
}

#[test]
fn the_difference_of_two_nats_is_not_truncated() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(1);
    let y = f.var(0);
    let a = f.nat_of(3, x);
    let b = f.nat_of(3, y);
    let term = f.call(f.int_diff, &[a, b]);
    let goal = f.reads_int(term);
    let out = run(&region, &mut f, 2, goal, &[]);
    assert_eq!(out.kinds, vec![Kind::Atom, Kind::Atom]);
    assert_eq!(only_fact(&out), &lin(-1, &[(0, 1), (1, -1)]));
    assert!(out.problem.guarded.is_empty());
}

#[test]
fn a_product_of_an_int_by_a_literal_of_either_sign_is_a_multiple() {
    let region = Region::new();
    for (by, literal_first) in [(3, true), (3, false), (-2, true), (-2, false)] {
        let mut f = Fixture::new();
        let x = f.var(0);
        let literal = f.int(by);
        let product = match literal_first {
            true => f.call(f.int_mul, &[literal, x]),
            false => f.call(f.int_mul, &[x, literal]),
        };
        let goal = f.reads_int(product);
        let out = run(&region, &mut f, 1, goal, &[]);
        assert_eq!(out.kinds, vec![Kind::Int, Kind::Below]);
        assert_eq!(only_fact(&out), &lin(-1, &[(0, by), (1, -by)]));
    }
}

#[test]
fn a_product_of_two_ints_that_are_not_literals_is_their_product_expanded() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(1);
    let y = f.var(0);
    let product = f.call(f.int_mul, &[x, y]);
    let goal = f.reads_int(product);
    let out = run(&region, &mut f, 2, goal, &[]);
    // `(u - v)(u' - v')` is `uu' - uv' - vu' + vv'`, four products.
    assert_eq!(
        out.kinds,
        vec![
            Kind::Int,
            Kind::Below,
            Kind::Int,
            Kind::Below,
            Kind::Product,
            Kind::Product,
            Kind::Product,
            Kind::Product,
        ]
    );
    assert_eq!(
        only_fact(&out),
        &lin(-1, &[(4, 1), (5, -1), (6, -1), (7, 1)])
    );
}

#[test]
fn the_same_atom_of_type_int_written_twice_is_one_pair_of_unknowns() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let other = f.var(0);
    let goal = f.int_lt(x, other);
    let out = run(&region, &mut f, 1, goal, &[]);
    assert_eq!(out.kinds, vec![Kind::Int, Kind::Below]);
    // `x < x` negated is `x - x >= 0`.
    assert_eq!(out.problem.facts, vec![lin(0, &[])]);
}

// ---- `integer(x)` ---------------------------------------------------------------

#[test]
fn an_int_of_a_signed_type_is_an_atom_between_the_bounds_of_its_type() {
    let region = Region::new();
    for (width, lowest) in [(0, 128i64), (1, 32_768), (2, 2_147_483_648)] {
        let mut f = Fixture::new();
        let x = f.var(0);
        let a = f.int_of(width, x);
        let goal = f.reads_int(a);
        let out = run(&region, &mut f, 1, goal, &[]);
        assert_eq!(out.kinds, vec![Kind::Int, Kind::Below]);
        assert_eq!(
            out.problem.facts,
            vec![
                // `integer(x) <= 0` negated, with `integer(x)` as `u - v`.
                lin(-1, &[(0, 1), (1, -1)]),
                // `integer_range_low` and `integer_range_high`, the hypotheses the
                // reading made of the atom.
                lin(lowest, &[(0, 1), (1, -1)]),
                lin(lowest - 1, &[(0, -1), (1, 1)]),
            ]
        );
        assert_eq!(out.facts, vec![None, Some(0), Some(1)]);
    }
}

#[test]
fn an_int_of_a_type_of_64_bits_goes_from_minus_2_to_the_63() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let a = f.int_of(3, x);
    let goal = f.reads_int(a);
    let out = run(&region, &mut f, 1, goal, &[]);
    let lowest = BigInt::from(1u8) << 63u32;
    let one = BigInt::from(1);
    let value = |sign: &BigInt| vec![(Unknown(0), sign.clone()), (Unknown(1), -sign.clone())];
    assert_eq!(
        out.problem.facts,
        vec![
            lin(-1, &[(0, 1), (1, -1)]),
            Linear::new(lowest.clone(), value(&one)),
            Linear::new(lowest - 1, value(&-one.clone())),
        ]
    );
}

#[test]
fn an_int_of_an_unsigned_type_is_the_unknown_of_its_nat() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let as_int = f.int_of_unsigned(1, x);
    let x = f.var(0);
    let as_nat = f.nat_of(1, x);
    let as_nat = f.non_neg(as_nat);
    let goal = f.eq_int(as_int, as_nat);
    let out = run(&region, &mut f, 1, goal, &[]);
    // `integer(x)` is an atom of its own, and `integer_natural` says it is
    // the number of `natural(x)`.
    assert_eq!(out.kinds, vec![Kind::Int, Kind::Below, Kind::Atom]);
    assert_eq!(
        out.problem.differ,
        vec![lin(0, &[(0, 1), (1, -1), (2, -1)])]
    );
    assert_eq!(
        out.problem.facts,
        vec![
            lin(0, &[(0, 1), (1, -1), (2, -1)]),
            lin(0, &[(0, -1), (1, 1), (2, 1)]),
            at_most(2, 65_535),
        ]
    );
}

#[test]
fn an_int_at_keys_that_are_not_closed_is_an_atom_with_no_bound() {
    let region = Region::new();
    let mut f = Fixture::new();
    let sign = f.var(2);
    let width = f.var(1);
    let x = f.var(0);
    let a = f.call(f.int_of, &[sign, width, x]);
    let goal = f.reads_int(a);
    let out = run(&region, &mut f, 3, goal, &[]);
    assert_eq!(out.kinds, vec![Kind::Int, Kind::Below]);
    assert_eq!(out.problem.facts, vec![lin(-1, &[(0, 1), (1, -1)])]);
}

#[test]
fn an_int_of_an_unsigned_type_at_a_width_that_is_not_closed_is_the_unknown_of_its_nat() {
    let region = Region::new();
    let mut f = Fixture::new();
    let sign = f.p.b.ctor(f.unsigned);
    let (width, x) = (f.var(1), f.var(0));
    let as_int = f.call(f.int_of, &[sign, width, x]);
    let (width, x) = (f.var(1), f.var(0));
    let as_nat = f.call(f.nat_of, &[width, x]);
    let as_nat = f.non_neg(as_nat);
    let goal = f.eq_int(as_int, as_nat);
    let out = run(&region, &mut f, 2, goal, &[]);
    // `integer(x)` is an atom of its own, `integer_natural` says it is the
    // number of `natural(x)`, and the bound of `natural(x)` is an atom too
    // where the width is not closed.
    assert_eq!(
        out.kinds,
        vec![Kind::Int, Kind::Below, Kind::Atom, Kind::Atom]
    );
    assert_eq!(
        out.problem.differ,
        vec![lin(0, &[(0, 1), (1, -1), (2, -1)])]
    );
    assert_eq!(out.problem.facts.len(), 3);
}

#[test]
fn an_int_of_a_signed_type_at_a_width_that_is_not_closed_is_an_atom() {
    let region = Region::new();
    let mut f = Fixture::new();
    let sign = f.p.b.ctor(f.signed);
    let (width, x) = (f.var(1), f.var(0));
    let a = f.call(f.int_of, &[sign, width, x]);
    let goal = f.reads_int(a);
    let out = run(&region, &mut f, 2, goal, &[]);
    // Its bounds are atoms too: `low(width)` and `high(width)`.
    assert_eq!(
        out.kinds,
        vec![
            Kind::Int,
            Kind::Below,
            Kind::Int,
            Kind::Below,
            Kind::Int,
            Kind::Below
        ]
    );
    assert_eq!(
        out.problem.facts.first(),
        Some(&lin(-1, &[(0, 1), (1, -1)]))
    );
}

#[test]
fn neg_of_a_term_of_nat_is_minus_that_term_less_one() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let pred = f.nat_of(1, x);
    let head = f.p.b.ctor(f.neg);
    let below = f.p.b.app(head, &[pred]);
    let goal = f.reads_int(below);
    let out = run(&region, &mut f, 1, goal, &[]);
    // `.Negative(p)` is `-(p + 1)` over the term of `p`, and makes no unknown of
    // its own. The negated goal is `-(p + 1) - 1 >= 0`.
    assert_eq!(out.kinds, vec![Kind::Atom]);
    assert_eq!(
        out.problem.facts,
        vec![lin(-2, &[(0, -1)]), at_most(0, 65_535)]
    );
}

#[test]
fn a_sum_of_two_ints_of_a_signed_type_is_read_with_both_bounds() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(1);
    let y = f.var(0);
    let a = f.int_of(0, x);
    let b = f.int_of(0, y);
    let sum = f.call(f.int_add, &[a, b]);
    // The sum is below one past the highest value of the type.
    let high = f.int(128);
    let goal = f.int_lt(sum, high);
    let out = run(&region, &mut f, 2, goal, &[]);
    assert_eq!(
        out.kinds,
        vec![Kind::Int, Kind::Below, Kind::Int, Kind::Below]
    );
    assert_eq!(
        out.problem.facts,
        vec![
            // `a + b < 128` negated is `a + b - 128 >= 0`, each of the two
            // the difference of its two unknowns.
            lin(-128, &[(0, 1), (1, -1), (2, 1), (3, -1)]),
            // The range of each, from -128 to 127.
            lin(128, &[(0, 1), (1, -1)]),
            lin(127, &[(0, -1), (1, 1)]),
            lin(128, &[(2, 1), (3, -1)]),
            lin(127, &[(2, -1), (3, 1)]),
        ]
    );
    // Both at 127 solve it: 127 + 127 does not fit the type.
    let values: Vec<Rational> = [127u64, 0, 127, 0]
        .iter()
        .map(|value| Rational::from(BigInt::from(*value)))
        .collect();
    assert!(out.problem.holds(&values));
}

// ---- a division of `Integer` by a literal ---------------------------------------

#[test]
fn a_quotient_rounded_down_is_a_pair_of_unknowns_with_two_plain_facts() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let four = f.nat(4);
    let quotient = f.call(f.int_floor, &[x, four]);
    let goal = f.reads_int(quotient);
    let out = run(&region, &mut f, 1, goal, &[]);
    assert_eq!(
        out.kinds,
        vec![Kind::Int, Kind::Below, Kind::Floor, Kind::Below]
    );
    assert_eq!(
        out.problem.facts,
        vec![
            // `4q <= x` and `x <= 4q + 3`.
            lin(0, &[(0, 1), (1, -1), (2, -4), (3, 4)]),
            lin(3, &[(0, -1), (1, 1), (2, 4), (3, -4)]),
            lin(-1, &[(2, 1), (3, -1)]),
        ]
    );
    assert!(out.problem.guarded.is_empty());
}

#[test]
fn what_a_quotient_rounded_down_leaves_is_a_nat_read_through_it() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let four = f.nat(4);
    let left = f.call(f.int_mod, &[x, four]);
    let goal = f.reads_nat(left);
    let out = run(&region, &mut f, 1, goal, &[]);
    assert_eq!(
        out.kinds,
        vec![
            Kind::Int,
            Kind::Below,
            Kind::Floor,
            Kind::Below,
            Kind::Modulo
        ]
    );
    // `r <= 0` negated, and `r = x - 4q` as two facts, what the rule of
    // `modulo` states.
    assert_eq!(out.problem.facts.last(), Some(&lin(-1, &[(4, 1)])));
    assert_eq!(
        out.problem.facts[2..4],
        [
            lin(0, &[(0, -1), (1, 1), (2, 4), (3, -4), (4, 1)]),
            lin(0, &[(0, 1), (1, -1), (2, -4), (3, 4), (4, -1)]),
        ]
    );
}

#[test]
fn a_quotient_rounded_towards_zero_is_two_guarded_facts() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let four = f.int(4);
    let quotient = f.call(f.int_div, &[x, four]);
    let goal = f.reads_int(quotient);
    let out = run(&region, &mut f, 1, goal, &[]);
    assert_eq!(
        out.kinds,
        vec![Kind::Int, Kind::Below, Kind::Towards, Kind::Below]
    );
    let x = lin(0, &[(0, 1), (1, -1)]);
    assert_eq!(
        out.problem.guarded,
        vec![
            // When `x >= 0`: `4q <= x <= 4q + 3`.
            Guarded {
                guards: vec![x.clone()],
                then: vec![
                    lin(0, &[(0, 1), (1, -1), (2, -4), (3, 4)]),
                    lin(3, &[(0, -1), (1, 1), (2, 4), (3, -4)]),
                ],
            },
            // When `x < 0`: `4q - 3 <= x <= 4q`.
            Guarded {
                guards: vec![lin(-1, &[(0, -1), (1, 1)])],
                then: vec![
                    lin(0, &[(0, -1), (1, 1), (2, 4), (3, -4)]),
                    lin(3, &[(0, 1), (1, -1), (2, -4), (3, 4)]),
                ],
            },
        ]
    );
    assert_eq!(out.problem.facts, vec![lin(-1, &[(2, 1), (3, -1)])]);
}

#[test]
fn a_quotient_by_a_literal_below_zero_has_the_other_sign_and_the_same_remainder() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let by = f.int(-4);
    let quotient = f.call(f.int_div, &[x, by]);
    let x = f.var(0);
    let by = f.int(-4);
    let remainder = f.call(f.int_rem, &[x, by]);
    let goal = f.int_le(quotient, remainder);
    let out = run(&region, &mut f, 1, goal, &[]);
    // One quotient `t`, the call by `-4` itself, which is minus the quotient
    // by four, and the remainder `r` it leaves, `x - 4(-t)`.
    assert_eq!(
        out.kinds,
        vec![
            Kind::Int,
            Kind::Below,
            Kind::Towards,
            Kind::Below,
            Kind::TowardsRemainder,
            Kind::Below,
        ]
    );
    assert_eq!(out.problem.guarded.len(), 2);
    // `r = x + 4t` as two facts, then `t <= r` negated, `t - r - 1 >= 0`.
    assert_eq!(
        out.problem.facts,
        vec![
            lin(0, &[(0, -1), (1, 1), (2, -4), (3, 4), (4, 1), (5, -1)]),
            lin(0, &[(0, 1), (1, -1), (2, 4), (3, -4), (4, -1), (5, 1)]),
            lin(-1, &[(2, 1), (3, -1), (4, -1), (5, 1)]),
        ]
    );
}

#[test]
fn a_division_of_an_int_by_zero_is_total() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let zero = f.int(0);
    let quotient = f.call(f.int_div, &[x, zero]);
    let x = f.var(0);
    let zero = f.int(0);
    let remainder = f.call(f.int_rem, &[x, zero]);
    // `integer_total_quotient(x, 0)` is `0` and `integer_total_remainder(x, 0)` is `x`: each is
    // made by its rule, which says so with plain facts.
    let goal = f.int_le(remainder, quotient);
    let out = run(&region, &mut f, 1, goal, &[]);
    assert!(out.kinds.contains(&Kind::Towards), "{:?}", out.kinds);
    assert!(
        out.kinds.contains(&Kind::TowardsRemainder),
        "{:?}",
        out.kinds
    );
    assert!(out.problem.guarded.is_empty());
}

#[test]
fn a_quotient_of_an_int_by_zero_is_zero_by_its_rule() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let zero = f.int(0);
    let quotient = f.call(f.int_div, &[x, zero]);
    let goal = f.reads_int(quotient);
    let out = run(&region, &mut f, 1, goal, &[]);
    // `integer_total_quotient(x, 0)` is a quotient whose rule says it is `0`: whoever checks
    // the certificate reads the call, which does not compute while `x` is
    // not closed.
    assert_eq!(
        out.kinds,
        vec![Kind::Int, Kind::Below, Kind::Towards, Kind::Below]
    );
    assert!(out.problem.guarded.is_empty());
}

#[test]
fn a_product_of_an_int_by_zero_reads_its_other_argument() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let zero = f.int(0);
    let product = f.call(f.int_mul, &[x, zero]);
    let goal = f.reads_int(product);
    let out = run(&region, &mut f, 1, goal, &[]);
    // `integer_product(x, 0)` is `0` too, and the unknowns of `x` are numbered.
    assert_eq!(out.kinds, vec![Kind::Int, Kind::Below]);
    assert_eq!(out.problem.facts, vec![lin(-1, &[])]);
}

// ---- what a model gives an atom ---------------------------------------------

#[test]
fn a_model_gives_an_atom_of_type_int_the_integer_its_unknowns_stand_for() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(1);
    let y = f.var(0);
    let a = f.int_of(0, y);
    let goal = f.int_le(x, a);
    let hypothesis = {
        let n = f.var(0);
        let n = f.nat_of(0, n);
        let zero = f.nat(0);
        f.eq_nat(n, zero)
    };
    let out = run(&region, &mut f, 2, goal, &[hypothesis]);
    assert_eq!(
        out.kinds,
        vec![Kind::Atom, Kind::Int, Kind::Below, Kind::Int, Kind::Below]
    );
    let values: Vec<Rational> = [7i64, 2, 5, 28, 128]
        .iter()
        .map(|value| Rational::from(BigInt::from(*value)))
        .collect();
    let number = |value: i64| Some(Rational::from(BigInt::from(value)));
    assert_eq!(out.value_of(0, &values), number(7));
    // `2 - 5`, and `28 - 128`.
    assert_eq!(out.value_of(1, &values), number(-3));
    assert_eq!(out.value_of(2, &values), None);
    assert_eq!(out.value_of(3, &values), number(-100));
    assert_eq!(out.value_of(4, &values), None);
}
