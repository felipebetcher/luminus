//! The evidence of decided holes (`lang.md` section 3): a certificate runs on
//! the negation of the goal the kernel translates itself (3.1), a `Lexicographic` case
//! owes what it says (2.8), a `NoSize` goal holds by the judgment of 3.3 and
//! an `Objective` goal by the judgment of 3.8, and a goal on `depth` owes one
//! case for each bound its type reaches (3.6).
//!
//! The problem a goal is read as numbers the facts of the hypotheses first,
//! in order, then the facts of the negated goal, then the bound of each atom
//! `natural(x)`; an unknown is numbered when it is first met, the two facts of a
//! `half` are stated right then, and `Equal(a, b)` is `a - b >= 0` then
//! `b - a >= 0`. The goal `Empty` has no negation, and its problem is the
//! facts of the hypotheses alone (`lang.md` 3.1). The certificates below are
//! written against that numbering.

use crate::fixture;
use fixture::{Fx, HERE, shift, unread};
use lus_core::arith::certificate::{Certificate, EndAt, FactRef};
use lus_core::arith::linear::{BigInt, Linear, Unknown};
use lus_core::arith::problem::Problem;
use lus_core::ids::{Class, CtorId, GlobalId, Mark, Origin, TermId};
use lus_core::library::{Found, Known};
use lus_core::signature::GlobalKind;
use lus_core::store::{Evidence, Refutation};
use lus_core::term::{SOME_VALUE, SortClass};
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::reading::{Differs, From, Statement};
use lus_kernel::typing::check_global;
use lus_kernel::{Kernel, Refusal, Why};
use num_bigint::BigUint;

/// The fixture with `natural_sum`, `truncated_difference`, `half` of the prelude, `natural` of
/// `machine.lus` and `Not`, known by name. The first four are declared
/// without a body: the translation reads them by their name.
struct Arith {
    fx: Fx,
    add: GlobalId,
    sub: GlobalId,
    half: GlobalId,
    nat_of: GlobalId,
    not: GlobalId,
}

fn arith() -> Arith {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let a = fx.many("a", nat);
    let b = fx.many("b", nat);
    let two = fx.b.pi(&[a, b], nat);
    let add = fx.b.declare("natural_sum", two);
    let sub = fx.b.declare("sub", two);
    let n = fx.many("n", nat);
    let one = fx.b.pi(&[n], nat);
    let half = fx.b.declare("half", one);
    let nat_of = fx.b.nat_of_integers(nat);
    // Not = function (P: Type) -> Type { function (proof: P) -> Empty; };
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
    let fx_empty = fx.empty;
    let builtins = fx.b.signature.builtins_mut();
    builtins.set(Known::PreludeAdd, Found::Global(add));
    builtins.set(Known::PreludeSub, Found::Global(sub));
    builtins.set(Known::PreludeHalf, Found::Global(half));
    builtins.set(Known::MachineNat, Found::Global(nat_of));
    builtins.set(Known::PreludeNot, Found::Global(not));
    builtins.set(Known::PreludeEmpty, Found::Type(fx_empty));
    Arith {
        fx,
        add,
        sub,
        half,
        nat_of,
        not,
    }
}

impl Arith {
    /// A lemma whose value is a hole of `goal` with this evidence and these
    /// hypotheses, the hole at `HERE`.
    fn lemma(
        &mut self,
        goal: TermId,
        hypotheses: &[TermId],
        evidence: Option<Evidence>,
    ) -> GlobalId {
        // Each certificate gets the problem the kernel reads beside it.
        let evidence = evidence.map(|evidence| self.fx.read(goal, hypotheses, evidence));
        let hole = self.fx.decided(goal, hypotheses, evidence);
        let hole = self.fx.here(hole);
        self.fx.define("lemma", goal, hole, true)
    }

    /// A lemma whose value is a hole of `goal` refuted with `certificate`,
    /// with the problem the kernel reads beside it.
    fn lemma_refuted(
        &mut self,
        goal: TermId,
        hypotheses: &[TermId],
        certificate: Certificate,
    ) -> GlobalId {
        let evidence = self.fx.refuted(goal, hypotheses, certificate);
        self.lemma(goal, hypotheses, Some(evidence))
    }

    fn verdict(&self, global: GlobalId) -> Result<(), Refusal> {
        let info = self.fx.info();
        let mut kernel = Kernel::new(&self.fx.b.store, &self.fx.b.signature, &info);
        check_global(&mut kernel, global)
    }

    fn accepted(&self, global: GlobalId) {
        assert_eq!(self.verdict(global), Ok(()));
    }

    fn refused(&self, global: GlobalId, why: Why) {
        assert_eq!(
            self.verdict(global)
                .map_err(|refusal| (refusal.origin, refusal.why)),
            Err((Origin(HERE), why))
        );
    }

    fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        self.fx.call(global, args)
    }

    /// `natural(.Bits64, x)` of a `u64`.
    fn nat_of(&mut self, x: TermId) -> TermId {
        self.fx.b.nat_of(self.nat_of, x)
    }
}

fn one() -> BigUint {
    BigUint::from(1u32)
}

/// The branch ends at a fact of the problem that is a negative constant.
fn ends_at(fact: u32) -> Certificate {
    Certificate::End(EndAt::Negative(FactRef::Problem(fact)))
}

fn add_then(parts: &[FactRef], then: Certificate) -> Certificate {
    Certificate::Add {
        parts: parts.iter().map(|&part| (part, one())).collect(),
        then: Box::new(then),
    }
}

// ---- a certificate proves its own goal -------------------------------------------

/// `function (a: Natural) -> goal(a)`, where `goal` makes the conclusion under
/// [a].
fn over_a(ar: &mut Arith, goal: impl FnOnce(&mut Arith) -> TermId) -> TermId {
    let nat = ar.fx.nat_ty();
    let a = ar.fx.erased("a", nat);
    let conclusion = goal(ar);
    ar.fx.b.pi(&[a], conclusion)
}

#[test]
fn a_certificate_for_a_below_a_plus_one_checks() {
    // The negation of `NaturalLessOrEqual(a, natural_sum(a, 1))` is `a - (a + 1) - 1 >= 0`, which is
    // `-2 >= 0`: fact 0 ends the one branch.
    let mut ar = arith();
    let goal = over_a(&mut ar, |ar| {
        let a = ar.fx.var(0);
        let one = ar.fx.lit(1);
        let a_plus_one = ar.call(ar.add, &[a, one]);
        ar.fx.le_of(a, a_plus_one)
    });
    let lemma = ar.lemma_refuted(goal, &[], ends_at(0));
    ar.accepted(lemma);
}

#[test]
fn the_same_certificate_on_another_goal_is_refused() {
    // The negation of `NaturalLess(natural_sum(a, 1), a)` is `a + 2 - a - 1 >= 0`, which is
    // `1 >= 0` and ends nothing.
    let mut ar = arith();
    let goal = over_a(&mut ar, |ar| {
        let a = ar.fx.var(0);
        let one = ar.fx.lit(1);
        let a_plus_one = ar.call(ar.add, &[a, one]);
        ar.fx.lt_of(a_plus_one, a)
    });
    let lemma = ar.lemma_refuted(goal, &[], ends_at(0));
    ar.refused(lemma, Why::Evidence);
}

// ---- the problem a certificate came with is compared ---------------------------

/// `function (a: Natural) -> NaturalLessOrEqual(a, natural_sum(a, 1))`, refuted at fact 0, with
/// `stated` as the problem the certificate came with. The kernel reads one
/// unknown, `a`, and one fact, `-2 >= 0`.
fn stated_as(stated: Problem) -> (Arith, GlobalId) {
    let mut ar = arith();
    let goal = over_a(&mut ar, |ar| {
        let a = ar.fx.var(0);
        let one = ar.fx.lit(1);
        let a_plus_one = ar.call(ar.add, &[a, one]);
        ar.fx.le_of(a, a_plus_one)
    });
    let evidence = Evidence::Refuted(Box::new(Refutation {
        problem: stated,
        certificate: ends_at(0),
    }));
    let lemma = ar.lemma(goal, &[], Some(evidence));
    (ar, lemma)
}

/// A problem of `unknowns` unknowns and the one fact `constant >= 0`.
fn one_fact(unknowns: u32, constant: i32) -> Problem {
    Problem {
        unknowns,
        facts: vec![Linear {
            constant: BigInt::from(constant),
            terms: Vec::new(),
        }],
        ..Problem::default()
    }
}

#[test]
fn a_certificate_with_the_problem_the_kernel_reads_checks() {
    let (ar, lemma) = stated_as(one_fact(1, -2));
    ar.accepted(lemma);
}

#[test]
fn a_stated_problem_with_another_fact_is_refused_at_that_fact() {
    // The certificate ends at `-3 >= 0` as well as at `-2 >= 0`: it holds on
    // both readings, and the two still differ.
    let (ar, lemma) = stated_as(one_fact(1, -3));
    ar.refused(
        lemma,
        Why::Reading(Differs {
            statement: Statement::Fact,
            number: 0,
            from: From::Goal,
            stated: 1,
            read: 1,
        }),
    );
}

#[test]
fn a_stated_problem_with_fewer_unknowns_is_refused_at_the_unknown() {
    // Every statement is the same, and the certificate names no unknown.
    let (ar, lemma) = stated_as(one_fact(0, -2));
    ar.refused(
        lemma,
        Why::Reading(Differs {
            statement: Statement::Unknown,
            number: 0,
            from: From::Bounds,
            stated: 0,
            read: 1,
        }),
    );
}

#[test]
fn a_stated_problem_with_one_more_fact_is_refused_past_the_last() {
    let mut stated = one_fact(1, -2);
    stated.facts.push(Linear {
        constant: BigInt::from(0),
        terms: Vec::new(),
    });
    let (ar, lemma) = stated_as(stated);
    ar.refused(
        lemma,
        Why::Reading(Differs {
            statement: Statement::Fact,
            number: 1,
            from: From::Bounds,
            stated: 1,
            read: 1,
        }),
    );
}

// ---- a truncated sub is two cases ----------------------------------------------------

/// `function (a: Natural, b: Natural) -> NaturalLessOrEqual(truncated_difference(a, b), a)`. The unknowns are `a`,
/// `b` and `d = truncated_difference(a, b)`; the guarded facts are `a - b >= 0` then `d = a -
/// b`, and `b - a - 1 >= 0` then `d = 0`; fact 0 is the negated goal,
/// `d - a - 1 >= 0`.
fn sub_goal(ar: &mut Arith, certificate: Certificate) -> GlobalId {
    let nat = ar.fx.nat_ty();
    let a = ar.fx.erased("a", nat);
    let b = ar.fx.erased("b", nat);
    let a_in_goal = ar.fx.var(1);
    let b_in_goal = ar.fx.var(0);
    let difference = ar.call(ar.sub, &[a_in_goal, b_in_goal]);
    let conclusion = ar.fx.le_of(difference, a_in_goal);
    let goal = ar.fx.b.pi(&[a, b], conclusion);
    ar.lemma_refuted(goal, &[], certificate)
}

/// The side where `a - b >= 0`: `d = a - b`, and the negated goal plus
/// `a - b - d >= 0` is `-b - 1 >= 0`, which `b >= 0` ends. `guard` is the
/// fact that is the guard.
fn when_a_is_above(guard: FactRef) -> Certificate {
    Certificate::Use {
        guarded: 0,
        guard,
        // The derived facts after `Use` are the guard's two, after the ones
        // already derived on this side.
        then: Box::new(add_then(
            &[
                FactRef::Problem(0),
                FactRef::Derived(2),
                FactRef::NonNegative(Unknown(1)),
            ],
            Certificate::End(EndAt::Negative(FactRef::Derived(3))),
        )),
    }
}

/// The side where `b - a - 1 >= 0`: `d = 0`, and the negated goal plus
/// `-d >= 0` is `-a - 1 >= 0`, which `a >= 0` ends.
fn when_a_is_below(guard: FactRef) -> Certificate {
    Certificate::Use {
        guarded: 1,
        guard,
        then: Box::new(add_then(
            &[
                FactRef::Problem(0),
                FactRef::Derived(2),
                FactRef::NonNegative(Unknown(0)),
            ],
            Certificate::End(EndAt::Negative(FactRef::Derived(3))),
        )),
    }
}

/// The cut on `a - b` at `-1`: `-1 - (a - b) >= 0` below, which is the guard
/// `b - a - 1 >= 0`, and `a - b >= 0` above.
fn cut(low: Certificate, high: Certificate) -> Certificate {
    Certificate::Split {
        term: Linear {
            constant: BigInt::ZERO,
            terms: vec![
                (Unknown(0), BigInt::from(1)),
                (Unknown(1), BigInt::from(-1)),
            ],
        },
        at: BigInt::from(-1),
        low: Box::new(low),
        high: Box::new(high),
    }
}

#[test]
fn a_truncated_sub_is_proved_on_both_of_its_cases() {
    let mut ar = arith();
    let certificate = cut(
        when_a_is_below(FactRef::Derived(0)),
        when_a_is_above(FactRef::Derived(0)),
    );
    // `Use` adds two facts after the cut's one, so the sum is derived fact
    // number 3; the numbers are the same on both sides.
    let lemma = sub_goal(&mut ar, certificate);
    ar.accepted(lemma);
}

#[test]
fn a_certificate_that_covers_one_case_of_a_sub_is_refused() {
    let mut ar = arith();
    // The low side does not read its guarded fact, so it ends nothing.
    let certificate = cut(
        add_then(
            &[FactRef::Problem(0), FactRef::NonNegative(Unknown(0))],
            Certificate::End(EndAt::Negative(FactRef::Derived(1))),
        ),
        when_a_is_above(FactRef::Derived(0)),
    );
    let lemma = sub_goal(&mut ar, certificate);
    ar.refused(lemma, Why::Evidence);
    // Nor may a side use the guarded fact of the other side.
    let mut ar = arith();
    let certificate = cut(
        when_a_is_above(FactRef::Derived(0)),
        when_a_is_above(FactRef::Derived(0)),
    );
    let lemma = sub_goal(&mut ar, certificate);
    ar.refused(lemma, Why::Evidence);
}

// ---- hypotheses ----------------------------------------------------------------------

#[test]
fn a_hypothesis_is_numbered_before_the_negated_goal() {
    // `function (x: Natural, y: Natural, h: NaturalLess(x, y)) -> NaturalLessOrEqual(x, y)`: fact 0 is
    // `y - x - 1 >= 0`, fact 1 is `x - y - 1 >= 0`.
    let mut ar = arith();
    let nat = ar.fx.nat_ty();
    let x = ar.fx.erased("x", nat);
    let y = ar.fx.erased("y", nat);
    let x_in_h = ar.fx.var(1);
    let y_in_h = ar.fx.var(0);
    let lt = ar.fx.lt_of(x_in_h, y_in_h);
    let h = ar.fx.erased("h", lt);
    let x_in_goal = ar.fx.var(2);
    let y_in_goal = ar.fx.var(1);
    let conclusion = ar.fx.le_of(x_in_goal, y_in_goal);
    let goal = ar.fx.b.pi(&[x, y, h], conclusion);
    let h_in_goal = ar.fx.var(0);
    let certificate = add_then(
        &[FactRef::Problem(0), FactRef::Problem(1)],
        Certificate::End(EndAt::Negative(FactRef::Derived(0))),
    );
    let lemma = ar.lemma_refuted(goal, &[h_in_goal], certificate.clone());
    ar.accepted(lemma);
    // Without the hypothesis the problem has one fact, and the certificate
    // names one it does not have.
    let mut ar = arith();
    let nat = ar.fx.nat_ty();
    let x = ar.fx.erased("x", nat);
    let y = ar.fx.erased("y", nat);
    let x_in_goal = ar.fx.var(1);
    let y_in_goal = ar.fx.var(0);
    let conclusion = ar.fx.le_of(x_in_goal, y_in_goal);
    let goal = ar.fx.b.pi(&[x, y], conclusion);
    let lemma = ar.lemma_refuted(goal, &[], certificate);
    ar.refused(lemma, Why::Evidence);
}

#[test]
fn an_equality_of_two_u64_states_no_fact() {
    // `function (x: u64, y: u64, h: Equal(u64, x, y)) -> Equal(Natural, natural(x),
    // natural(y))`. An equation at `u64` states no fact: what it says of the
    // numbers comes as a hypothesis `Equal(Natural, natural(x), natural(y))`. So the
    // problem is the negated goal `natural(x) - natural(y) != 0` and the two bounds,
    // and nothing ends it.
    let mut ar = arith();
    let Some(eq) = ar.fx.b.signature.builtins().type_con(Known::PreludeEq) else {
        panic!("the fixture has Equal");
    };
    let u64 = ar.fx.u64_ty();
    let x = ar.fx.erased("x", u64);
    let y = ar.fx.erased("y", u64);
    let x_in_h = ar.fx.var(1);
    let y_in_h = ar.fx.var(0);
    let equal = ar.fx.type_app(eq, &[u64, x_in_h, y_in_h]);
    let h = ar.fx.erased("h", equal);
    let x_in_goal = ar.fx.var(2);
    let y_in_goal = ar.fx.var(1);
    let nat_x = ar.nat_of(x_in_goal);
    let nat_y = ar.nat_of(y_in_goal);
    let nat = ar.fx.nat_ty();
    let conclusion = ar.fx.type_app(eq, &[nat, nat_x, nat_y]);
    let goal = ar.fx.b.pi(&[x, y, h], conclusion);
    let h_in_goal = ar.fx.var(0);
    let lemma = ar.lemma_refuted(goal, &[h_in_goal], same_number());
    ar.refused(lemma, Why::Evidence);
    // With the equation of the numbers as a hypothesis, facts 0 and 1 are
    // `natural(x) - natural(y) >= 0` and `natural(y) - natural(x) >= 0`, and they pin the
    // difference to zero.
    let mut ar = arith();
    let Some(eq) = ar.fx.b.signature.builtins().type_con(Known::PreludeEq) else {
        panic!("the fixture has Equal");
    };
    let u64 = ar.fx.u64_ty();
    let nat = ar.fx.nat_ty();
    let x = ar.fx.erased("x", u64);
    let y = ar.fx.erased("y", u64);
    let x_in_h = ar.fx.var(1);
    let y_in_h = ar.fx.var(0);
    let nat_x = ar.nat_of(x_in_h);
    let nat_y = ar.nat_of(y_in_h);
    let equal = ar.fx.type_app(eq, &[nat, nat_x, nat_y]);
    let h = ar.fx.erased("h", equal);
    let x_in_goal = ar.fx.var(2);
    let y_in_goal = ar.fx.var(1);
    let nat_x = ar.nat_of(x_in_goal);
    let nat_y = ar.nat_of(y_in_goal);
    let conclusion = ar.fx.type_app(eq, &[nat, nat_x, nat_y]);
    let goal = ar.fx.b.pi(&[x, y, h], conclusion);
    let h_in_goal = ar.fx.var(0);
    let certificate = Certificate::End(EndAt::Differ {
        differ: 0,
        up: FactRef::Problem(0),
        down: FactRef::Problem(1),
    });
    let lemma = ar.lemma_refuted(goal, &[h_in_goal], certificate);
    ar.accepted(lemma);
}

#[test]
fn the_bound_of_a_machine_number_comes_after_every_other_fact() {
    // `function (x: u64) -> NaturalLess(natural(x), 18446744073709551616)`: fact 0 is the
    // negated goal, `natural(x) + 1 - 2^64 - 1 >= 0`, and fact 1 the bound
    // `2^64 - 1 - natural(x) >= 0`. Their sum is `-1 >= 0`.
    let mut ar = arith();
    let u64 = ar.fx.u64_ty();
    let x = ar.fx.erased("x", u64);
    let x_in_goal = ar.fx.var(0);
    let nat_x = ar.nat_of(x_in_goal);
    let top = ar.fx.b.big_nat_lit(BigUint::from(1u32) << 64u32);
    let conclusion = ar.fx.lt_of(nat_x, top);
    let goal = ar.fx.b.pi(&[x], conclusion);
    let certificate = add_then(
        &[FactRef::Problem(0), FactRef::Problem(1)],
        Certificate::End(EndAt::Negative(FactRef::Derived(0))),
    );
    let lemma = ar.lemma_refuted(goal, &[], certificate);
    ar.accepted(lemma);
}

/// The type `MachineInteger(.Unsigned, width)` at the width of that number among
/// the four, and that width.
fn widths(ar: &mut Arith, number: usize) -> (TermId, TermId) {
    let builtins = *ar.fx.b.signature.builtins();
    let (Some(integer), Some(unsigned), Some(width)) = (
        builtins.global(Known::MachineInteger),
        builtins.ctor(Known::MachineSignCtorUnsigned),
        builtins.ctors(Known::WIDTHS)[number],
    ) else {
        panic!("the fixture has the integers");
    };
    let unsigned = ar.fx.ctor(unsigned);
    let chosen = ar.fx.ctor(width);
    (ar.fx.call(integer, &[unsigned, chosen]), chosen)
}

#[test]
fn the_bound_of_a_machine_number_is_that_of_its_width() {
    // `function (x: MachineInteger(.Unsigned, width)) -> NaturalLess(natural(x), top)`: fact 0
    // is the negated goal, `natural(x) - top >= 0`, and fact 1 the bound of the
    // width, `power_of_two(bits) - 1 - natural(x) >= 0`. Their sum is below zero when
    // `top` is `power_of_two(bits)`, and at no lower `top`.
    let lemma_at = |number: usize, top: BigUint| {
        let mut ar = arith();
        let (word, width) = widths(&mut ar, number);
        let x = ar.fx.erased("x", word);
        let x_in_goal = ar.fx.var(0);
        let nat_x = ar.call(ar.nat_of, &[width, x_in_goal]);
        let top = ar.fx.b.big_nat_lit(top);
        let conclusion = ar.fx.lt_of(nat_x, top);
        let goal = ar.fx.b.pi(&[x], conclusion);
        let certificate = add_then(
            &[FactRef::Problem(0), FactRef::Problem(1)],
            Certificate::End(EndAt::Negative(FactRef::Derived(0))),
        );
        let lemma = ar.lemma_refuted(goal, &[], certificate);
        (ar, lemma)
    };
    for (number, bits) in [(0, 8u32), (1, 16), (2, 32), (3, 64)] {
        let (ar, lemma) = lemma_at(number, one() << bits);
        ar.accepted(lemma);
        let (ar, lemma) = lemma_at(number, (one() << bits) - one());
        ar.refused(lemma, Why::Evidence);
    }
}

/// `Arithmetic` and `natural_operation` of `machine.lus`, with the body the library gives
/// it: a `match` on `operation`, whose branch the translation reads. `natural_product`, `natural_total_quotient`
/// and `natural_total_remainder` are declared with no rule, so a call of them is an atom. It
/// gives `natural_operation(operation, a, b)` at the operation of that number among the five.
fn nat_op(ar: &mut Arith, number: usize, a: TermId, b: TermId) -> TermId {
    let (add, sub) = (ar.add, ar.sub);
    let fx = &mut ar.fx;
    let ops = fx.b.declare_type("Arith", &[], &[]);
    let all =
        ["Add", "Sub", "Mul", "Div", "Rem"].map(|name| fx.b.declare_ctor(ops, name, &[], &[]));
    let ops_ty = fx.b.type_con(ops);
    let nat = fx.nat_ty();
    let x = fx.many("a", nat);
    let y = fx.many("b", nat);
    let two = fx.b.pi(&[x, y], nat);
    let [mul, div, rem] = ["natural_product", "div", "rem"].map(|name| fx.b.declare(name, two));
    let op = fx.many("operation", ops_ty);
    let ty = fx.b.pi(&[op, x, y], nat);
    let branches: Vec<(CtorId, TermId)> = all
        .into_iter()
        .zip([add, sub, mul, div, rem])
        .map(|(ctor, function)| {
            let (a, b) = (fx.var(1), fx.var(0));
            (ctor, fx.call(function, &[a, b]))
        })
        .collect();
    let on = fx.var(2);
    let by = fx.b.match_on(on, ops, nat, &branches);
    let body = fx.b.lam(&[op, x, y], by);
    let function = fx.b.define("natural_operation", ty, body);
    fx.b.signature
        .builtins_mut()
        .set(Known::MachineNatOp, Found::Global(function));
    let op = fx.ctor(all[number]);
    fx.call(function, &[op, a, b])
}

/// `function (a: Natural, b: Natural, h: NaturalLessOrEqual(natural_sum(a, b), 10)) -> NaturalLessOrEqual(natural_operation(operation, a, b),
/// 10)` at the operation of that number, with the certificate that adds
/// its two facts.
fn below_ten(number: usize) -> (Arith, GlobalId) {
    let mut ar = arith();
    let nat = ar.fx.nat_ty();
    let a = ar.fx.erased("a", nat);
    let b = ar.fx.erased("b", nat);
    let (a_in_h, b_in_h) = (ar.fx.var(1), ar.fx.var(0));
    let sum = ar.call(ar.add, &[a_in_h, b_in_h]);
    let ten = ar.fx.lit(10);
    let bounded = ar.fx.le_of(sum, ten);
    let h = ar.fx.erased("h", bounded);
    let (a_in_goal, b_in_goal) = (ar.fx.var(2), ar.fx.var(1));
    let computed = nat_op(&mut ar, number, a_in_goal, b_in_goal);
    let ten = ar.fx.lit(10);
    let conclusion = ar.fx.le_of(computed, ten);
    let goal = ar.fx.b.pi(&[a, b, h], conclusion);
    let h_in_goal = ar.fx.var(0);
    let certificate = add_then(
        &[FactRef::Problem(0), FactRef::Problem(1)],
        Certificate::End(EndAt::Negative(FactRef::Derived(0))),
    );
    let lemma = ar.lemma_refuted(goal, &[h_in_goal], certificate);
    (ar, lemma)
}

#[test]
fn a_nat_op_is_read_as_the_function_its_operation_names() {
    // Fact 0 is the hypothesis, `10 - a - b >= 0`, and fact 1 the negated
    // goal. At `.Sum` that is `a + b - 11 >= 0`, and the two sum to
    // `-1 >= 0`.
    let (ar, lemma) = below_ten(0);
    ar.accepted(lemma);
    // A product of two numbers that are not closed is an atom: the sum of
    // the two facts still names it.
    let (ar, lemma) = below_ten(2);
    ar.refused(lemma, Why::Evidence);
}

#[test]
fn a_nat_op_at_sub_is_the_truncated_difference() {
    // `function (a: Natural, b: Natural) -> NaturalLessOrEqual(natural_operation(.Difference, a, b), truncated_difference(a, b))`: the
    // two sides are one unknown, so the negated goal is `-1 >= 0`.
    let mut ar = arith();
    let nat = ar.fx.nat_ty();
    let a = ar.fx.erased("a", nat);
    let b = ar.fx.erased("b", nat);
    let (a_in_goal, b_in_goal) = (ar.fx.var(1), ar.fx.var(0));
    let computed = nat_op(&mut ar, 1, a_in_goal, b_in_goal);
    let (a_in_goal, b_in_goal) = (ar.fx.var(1), ar.fx.var(0));
    let difference = ar.call(ar.sub, &[a_in_goal, b_in_goal]);
    let conclusion = ar.fx.le_of(computed, difference);
    let goal = ar.fx.b.pi(&[a, b], conclusion);
    let lemma = ar.lemma_refuted(goal, &[], ends_at(0));
    ar.accepted(lemma);
}

#[test]
fn an_equation_states_its_left_side_minus_its_right_first() {
    // `function (a: Natural, b: Natural, h: Equal(Natural, a, b)) -> NaturalLessOrEqual(a, b)`: fact 0 is
    // `a - b >= 0`, fact 1 `b - a >= 0`, fact 2 the negated goal
    // `a - b - 1 >= 0`. Facts 1 and 2 sum to `-1 >= 0`; facts 0 and 2 do not.
    fn lemma_with(parts: &[FactRef]) -> (Arith, GlobalId) {
        let mut ar = arith();
        let Some(eq) = ar.fx.b.signature.builtins().type_con(Known::PreludeEq) else {
            panic!("the fixture has Equal");
        };
        let nat = ar.fx.nat_ty();
        let a = ar.fx.erased("a", nat);
        let b = ar.fx.erased("b", nat);
        let a_in_h = ar.fx.var(1);
        let b_in_h = ar.fx.var(0);
        let equal = ar.fx.type_app(eq, &[nat, a_in_h, b_in_h]);
        let h = ar.fx.erased("h", equal);
        let a_in_goal = ar.fx.var(2);
        let b_in_goal = ar.fx.var(1);
        let conclusion = ar.fx.le_of(a_in_goal, b_in_goal);
        let goal = ar.fx.b.pi(&[a, b, h], conclusion);
        let h_in_goal = ar.fx.var(0);
        let certificate = add_then(
            parts,
            Certificate::End(EndAt::Negative(FactRef::Derived(0))),
        );
        let lemma = ar.lemma_refuted(goal, &[h_in_goal], certificate);
        (ar, lemma)
    }
    let (ar, lemma) = lemma_with(&[FactRef::Problem(1), FactRef::Problem(2)]);
    ar.accepted(lemma);
    let (ar, lemma) = lemma_with(&[FactRef::Problem(0), FactRef::Problem(2)]);
    ar.refused(lemma, Why::Evidence);
}

#[test]
fn a_hole_of_a_function_type_is_decided_under_its_parameters() {
    // `function (a: Natural) -> function (b: Natural) -> NaturalLessOrEqual(b, natural_sum(b, 1))`, whose
    // negated goal is `-2 >= 0`.
    let mut ar = arith();
    let nat = ar.fx.nat_ty();
    let a = ar.fx.erased("a", nat);
    let b = ar.fx.erased("b", nat);
    let b_in_goal = ar.fx.var(0);
    let one = ar.fx.lit(1);
    let b_plus_one = ar.call(ar.add, &[b_in_goal, one]);
    let conclusion = ar.fx.le_of(b_in_goal, b_plus_one);
    let inner = ar.fx.b.pi(&[b], conclusion);
    let goal = ar.fx.b.pi(&[a], inner);
    let lemma = ar.lemma_refuted(goal, &[], ends_at(0));
    ar.accepted(lemma);
}

#[test]
fn a_parameter_of_a_hole_of_function_type_is_a_hypothesis() {
    // `function (a: Natural) -> function (h: NaturalLessOrEqual(a, 3)) -> NaturalLessOrEqual(a, 4)`: the
    // parameter `h` is a hypothesis like the rest of the scope, read after
    // it. Fact 0 is `3 - a >= 0` and fact 1 the negated goal `a - 5 >= 0`.
    let lemma_with = |certificate: Certificate| {
        let mut ar = arith();
        let nat = ar.fx.nat_ty();
        let a = ar.fx.erased("a", nat);
        let a_in_h = ar.fx.var(0);
        let three = ar.fx.lit(3);
        let below = ar.fx.le_of(a_in_h, three);
        let h = ar.fx.erased("h", below);
        let a_in_goal = ar.fx.var(1);
        let four = ar.fx.lit(4);
        let conclusion = ar.fx.le_of(a_in_goal, four);
        let inner = ar.fx.b.pi(&[h], conclusion);
        let goal = ar.fx.b.pi(&[a], inner);
        let lemma = ar.lemma_refuted(goal, &[], certificate);
        (ar, lemma)
    };
    let (ar, lemma) = lemma_with(add_then(
        &[FactRef::Problem(0), FactRef::Problem(1)],
        Certificate::End(EndAt::Negative(FactRef::Derived(0))),
    ));
    ar.accepted(lemma);
    // The negated goal alone ends nothing.
    let (ar, lemma) = lemma_with(add_then(
        &[FactRef::Problem(1)],
        Certificate::End(EndAt::Negative(FactRef::Derived(0))),
    ));
    ar.refused(lemma, Why::Evidence);
}

#[test]
fn a_negated_goal_and_half_are_read() {
    // `function (n: Natural) -> Not(NaturalLess(n, half(n)))`. `half(n)` is `h` with
    // `n - 2h >= 0` (fact 0) and `2h + 1 - n >= 0` (fact 1); the negated goal
    // is `NaturalLess(n, half(n))`, `h - n - 1 >= 0` (fact 2). Twice fact 2 plus
    // fact 0 is `-n - 2 >= 0`, and with `n >= 0` it is `-2 >= 0`.
    let mut ar = arith();
    let nat = ar.fx.nat_ty();
    let n = ar.fx.erased("n", nat);
    let n_in_goal = ar.fx.var(0);
    let halved = ar.call(ar.half, &[n_in_goal]);
    let lt = ar.fx.lt_of(n_in_goal, halved);
    let conclusion = ar.call(ar.not, &[lt]);
    let goal = ar.fx.b.pi(&[n], conclusion);
    let certificate = Certificate::Add {
        parts: vec![
            (FactRef::Problem(2), BigUint::from(2u32)),
            (FactRef::Problem(0), one()),
            (FactRef::NonNegative(Unknown(0)), one()),
        ],
        then: Box::new(Certificate::End(EndAt::Negative(FactRef::Derived(0)))),
    };
    let lemma = ar.lemma_refuted(goal, &[], certificate);
    ar.accepted(lemma);
}

// ---- Lexicographic ------------------------------------------------------------------------------

/// The six arguments of `Lexicographic(Natural, Natural, NaturalLess, NaturalLess, (a, b), (c, d))` of four
/// literals, and the goal.
fn lex_goal(ar: &mut Arith, small: [u64; 2], big: [u64; 2]) -> ([TermId; 6], TermId) {
    let fx = &mut ar.fx;
    let nat = fx.nat_ty();
    let first = fx.many("first", nat);
    let second = fx.many("second", nat);
    let pair = fx.b.tuple_ty(&[first, second]);
    let (a, b) = (fx.lit(small[0]), fx.lit(small[1]));
    let small = fx.b.tuple(pair, &[a, b]);
    let (c, d) = (fx.lit(big[0]), fx.lit(big[1]));
    let big = fx.b.tuple(pair, &[c, d]);
    let less = fx.b.global(fx.lt);
    let args = [nat, nat, less, less, small, big];
    (args, fx.type_app(fx.lex, &args))
}

/// `NaturalLess(m, n)` of two literals.
fn lt_of(ar: &mut Arith, m: u64, n: u64) -> TermId {
    let fx = &mut ar.fx;
    let (m, n) = (fx.lit(m), fx.lit(n));
    let head = fx.b.global(fx.lt);
    fx.b.app(head, &[m, n])
}

/// `Equal(Natural, m, n)` of two literals.
fn eq_of(ar: &mut Arith, m: u64, n: u64) -> TermId {
    let fx = &mut ar.fx;
    let nat = fx.nat_ty();
    let (m, n) = (fx.lit(m), fx.lit(n));
    let Some(eq) = fx.b.signature.builtins().type_con(Known::PreludeEq) else {
        panic!("the fixture declares `Equal`");
    };
    fx.type_app(eq, &[nat, m, n])
}

/// A lemma of the `Lexicographic` goal whose value is the constructor `ctor` at the
/// six arguments, with a decided hole of each goal of `fields`, refuted
/// with its certificate, the holes at `HERE`: the proof the checker writes
/// of a `Lexicographic` (`lang.md` 2.8), which the kernel types as any term.
fn lex_lemma(
    ar: &mut Arith,
    (args, goal): ([TermId; 6], TermId),
    ctor: CtorId,
    fields: &[(TermId, Certificate)],
) -> GlobalId {
    let mut terms = args.to_vec();
    for (field, certificate) in fields {
        let hole = ar.fx.decided_refuted(*field, &[], certificate.clone());
        terms.push(ar.fx.here(hole));
    }
    let head = ar.fx.b.ctor(ctor);
    let body = ar.fx.b.app(head, &terms);
    ar.fx.define("lemma", goal, body, true)
}

/// The certificate of `Equal(Natural, k, k)`: its negation is `0 != 0`, and the sum
/// of nothing is `0 >= 0` both ways.
fn same_number() -> Certificate {
    add_then(
        &[],
        Certificate::End(EndAt::Differ {
            differ: 0,
            up: FactRef::Derived(0),
            down: FactRef::Derived(0),
        }),
    )
}

#[test]
fn a_lex_first_case_owes_the_first_measure_going_down() {
    // `NaturalLess(2, 3)` is negated as `3 - 3 - 1 >= 0`.
    let mut ar = arith();
    let goal = lex_goal(&mut ar, [2, 9], [3, 1]);
    let down = lt_of(&mut ar, 2, 3);
    let first = ar.fx.lex_first;
    let lemma = lex_lemma(&mut ar, goal, first, &[(down, ends_at(0))]);
    ar.accepted(lemma);
    // With the first measure the same, the first case owes `NaturalLess(3, 3)`, and
    // no certificate refutes its negation.
    let mut ar = arith();
    let goal = lex_goal(&mut ar, [3, 1], [3, 5]);
    let down = lt_of(&mut ar, 3, 3);
    let first = ar.fx.lex_first;
    let lemma = lex_lemma(&mut ar, goal, first, &[(down, ends_at(0))]);
    ar.refused(lemma, Why::Evidence);
}

#[test]
fn a_lex_second_case_owes_the_same_first_and_a_smaller_second() {
    // `Equal(Natural, 3, 3)`, then `NaturalLess(1, 5)`, negated as `2 - 5 - 1 >= 0`.
    let mut ar = arith();
    let goal = lex_goal(&mut ar, [3, 1], [3, 5]);
    let (same, smaller) = (eq_of(&mut ar, 3, 3), lt_of(&mut ar, 1, 5));
    let second = ar.fx.lex_second;
    let fields = [(same, same_number()), (smaller, ends_at(0))];
    let lemma = lex_lemma(&mut ar, goal, second, &fields);
    ar.accepted(lemma);
    // The second measure going up is not owed by the same certificate.
    let mut ar = arith();
    let goal = lex_goal(&mut ar, [3, 5], [3, 1]);
    let (same, smaller) = (eq_of(&mut ar, 3, 3), lt_of(&mut ar, 5, 1));
    let second = ar.fx.lex_second;
    let fields = [(same, same_number()), (smaller, ends_at(0))];
    let lemma = lex_lemma(&mut ar, goal, second, &fields);
    ar.refused(lemma, Why::Evidence);
    // A hole of another goal than the field asks is no value of it.
    let mut ar = arith();
    let goal = lex_goal(&mut ar, [2, 1], [3, 5]);
    let (same, smaller) = (eq_of(&mut ar, 3, 3), lt_of(&mut ar, 1, 5));
    let second = ar.fx.lex_second;
    let fields = [(same, same_number()), (smaller, ends_at(0))];
    let lemma = lex_lemma(&mut ar, goal, second, &fields);
    ar.refused(lemma, Why::Mismatch);
}

#[test]
fn a_certificate_for_a_lex_goal_is_refused() {
    let mut ar = arith();
    let (_, goal) = lex_goal(&mut ar, [2, 9], [3, 1]);
    let lemma = ar.lemma_refuted(goal, &[], ends_at(0));
    ar.refused(lemma, Why::Evidence);
}

// ---- no evidence ----------------------------------------------------------------------

#[test]
fn a_hole_with_no_evidence_is_unproved() {
    let mut ar = arith();
    let two = ar.fx.lit(2);
    let three = ar.fx.lit(3);
    let goal = ar.fx.lt_of(two, three);
    let lemma = ar.lemma(goal, &[], None);
    ar.refused(lemma, Why::Unproved);
    let mut ar = arith();
    let two = ar.fx.lit(2);
    let three = ar.fx.lit(3);
    let goal = ar.fx.lt_of(two, three);
    let lemma = ar.lemma_refuted(goal, &[], ends_at(0));
    ar.accepted(lemma);
}

#[test]
fn evidence_of_the_wrong_kind_is_refused() {
    let mut ar = arith();
    let two = ar.fx.lit(2);
    let three = ar.fx.lit(3);
    let goal = ar.fx.lt_of(two, three);
    let lemma = ar.lemma(goal, &[], Some(Evidence::Splits));
    ar.refused(lemma, Why::Evidence);
    let mut ar = arith();
    let token = ar.fx.b.global(ar.fx.token);
    let goal = ar.call(ar.fx.no_size, &[token]);
    let lemma = ar.lemma_refuted(goal, &[], ends_at(0));
    ar.refused(lemma, Why::Evidence);
}

#[test]
fn an_atom_on_both_sides_cancels() {
    let mut ar = arith();
    let nat = ar.fx.nat_ty();
    let x = ar.fx.marked(Mark::Many, "x", nat);
    let x_in_goal = ar.fx.var(0);
    let conclusion = ar.fx.le_of(x_in_goal, x_in_goal);
    let goal = ar.fx.b.pi(&[x], conclusion);
    // `NaturalLessOrEqual(x, x)` negated is `x - x - 1 >= 0`, which is `-1 >= 0`.
    let lemma = ar.lemma_refuted(goal, &[], ends_at(0));
    ar.accepted(lemma);
}

// ---- a hole applied where it stands ------------------------------------------------

/// `function (n: Natural, k: Natural) -> NaturalLessOrEqual(successor(k), n)`, which is `NaturalLess(k, n)`.
fn below_goal(fx: &mut Fx) -> TermId {
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let k = fx.erased("k", nat);
    let k_in_goal = fx.var(0);
    let n_in_goal = fx.var(1);
    let succ_k = fx.succ_of(k_in_goal);
    let conclusion = fx.le_of(succ_k, n_in_goal);
    fx.b.pi(&[n, k], conclusion)
}

/// `function (n: Natural, * c: Count(n)) -> Natural { match c { at_zero => zero,
/// at_succ(k) => { proof = hole(n, k); zero } } }`, where the hole's goal is
/// `below_goal`. Closed, its negated goal is `k + 1 - n - 1 >= 0`, which
/// ends nothing; in the branch `n` is `successor(k)`, and read there it is
/// `-1 >= 0`. The certificate that ends at fact 0 holds only where the hole
/// stands.
fn in_branch(evidence: Evidence) -> (Arith, GlobalId) {
    let mut ar = arith();
    let fx = &mut ar.fx;
    let nat = fx.nat_ty();
    let index = fx.erased("n", nat);
    let count = fx.b.declare_type("Count", &[], &[index]);
    let zero = fx.ctor(fx.zero);
    let at_zero = fx.b.declare_ctor(count, "at_zero", &[], &[zero]);
    let k = fx.erased("k", nat);
    let k_var = fx.var(0);
    let succ_k = fx.succ_of(k_var);
    let at_succ = fx.b.declare_ctor(count, "at_succ", &[k], &[succ_k]);
    let goal = below_goal(fx);
    let hole = fx.decided(goal, &[], Some(evidence));
    let hole = fx.here(hole);
    let n = fx.erased("n", nat);
    let n_in_c = fx.var(0);
    let c_ty = fx.type_app(count, &[n_in_c]);
    let c = fx.many("c", c_ty);
    let result = fx.nat_ty();
    let ty = fx.b.pi(&[n, c], result);
    let motive = fx.nat_ty();
    let zero_body = fx.ctor(fx.zero);
    // The branch of `at_succ` stands under [n, c, k].
    let n_in_branch = fx.var(2);
    let k_in_branch = fx.var(0);
    let proof = fx.b.app(hole, &[n_in_branch, k_in_branch]);
    let succ_k_branch = fx.succ_of(k_in_branch);
    let proof_ty = fx.le_of(succ_k_branch, n_in_branch);
    // The rest stands under [n, c, k, proof].
    let rest = fx.ctor(fx.zero);
    let succ_body = fx.b.let_in("proof", proof_ty, proof, rest);
    let scrutinee = fx.var(0);
    let body = fx.b.match_on(
        scrutinee,
        count,
        motive,
        &[(at_zero, zero_body), (at_succ, succ_body)],
    );
    // The hypothesis of each branch stands after its fields.
    let c_ty_there = shift(&mut fx.b, c_ty, 1);
    let body = fx.with_eq(body, c_ty_there);
    let value = fx.b.lam(&[n, c], body);
    let global = fx.define("in_branch", ty, value, false);
    (ar, global)
}

#[test]
fn a_hole_applied_in_a_branch_is_checked_with_the_refinements_of_the_branch() {
    // The problem is the one the kernel reads where the hole stands.
    let (ar, global) = in_branch(unread(ends_at(0)));
    let info = ar.fx.info();
    let mut kernel = Kernel::new(&ar.fx.b.store, &ar.fx.b.signature, &info);
    let read = lus_kernel::arith::readings_of(&mut kernel, global);
    let Some(Some(problem)) = read.first().cloned() else {
        panic!("the hole in the branch is read as no problem: {read:?}");
    };
    let (ar, global) = in_branch(Evidence::Refuted(Box::new(Refutation {
        problem,
        certificate: ends_at(0),
    })));
    ar.accepted(global);
    // The same hole bare, on its closed goal, is refused.
    let mut closed = arith();
    let goal = below_goal(&mut closed.fx);
    let lemma = closed.lemma_refuted(goal, &[], ends_at(0));
    closed.refused(lemma, Why::Evidence);
}

/// `function (n: Natural) -> NaturalLessOrEqual(n, successor(n))`, refuted over its own binder:
/// negated it is `n - (n + 1) - 1 >= 0`, a negative constant over one
/// unknown.
fn below_its_successor(ar: &mut Arith) -> TermId {
    let fx = &mut ar.fx;
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let n_in_goal = fx.var(0);
    let succ_n = fx.succ_of(n_in_goal);
    let conclusion = fx.le_of(n_in_goal, succ_n);
    let goal = fx.b.pi(&[n], conclusion);
    let evidence = fx.read(goal, &[], unread(ends_at(0)));
    fx.decided(goal, &[], Some(evidence))
}

#[test]
fn a_hole_is_checked_over_its_own_binders_and_holds_at_any_arguments() {
    // `function () -> Natural { proof: NaturalLessOrEqual(3, successor(3)) = hole(3); zero }`. The
    // certificate was found over `n`; at `3` the goal reads as a problem of
    // no unknown, and the hole still proves it, by substitution (`lang.md`
    // 3, "Who checks it"): a hole in a signature is used so at a call with
    // numbers.
    let mut ar = arith();
    let hole = below_its_successor(&mut ar);
    let fx = &mut ar.fx;
    let three = fx.lit(3);
    let proof = fx.b.app(hole, &[three]);
    let three_again = fx.lit(3);
    let four = fx.succ_of(three_again);
    let three_there = fx.lit(3);
    let proof_ty = fx.le_of(three_there, four);
    let rest = fx.ctor(fx.zero);
    let body = fx.b.let_in("proof", proof_ty, proof, rest);
    let result = fx.nat_ty();
    let ty = fx.b.pi(&[], result);
    let value = fx.b.lam(&[], body);
    let global = fx.define("at_three", ty, value, false);
    ar.accepted(global);
}

// ---- the goal `Empty` ------------------------------------------------------------

/// `f: function (x: Natural) -> Natural` with no body, `Two = type Two(i: Natural, j:
/// Natural) { mk(c: Natural): Two(succ(c), 1); }`, and `function (k: Natural, * t:
/// Two(f(k), zero)) -> Natural { match t { mk(c) => match absurd { } } }`. The
/// equation `f(k) = successor(c)` is open, so the branch is required, with it and
/// `zero = 1` as its hypotheses `h` and `same` (`lang.md` 2.6). `absurd` is a
/// hole of `Empty` under [k, t, c, h, same], decided from the hypotheses
/// alone (3.1): there is no goal to negate.
///
/// With `both`, the hole reads `h` and `same`: facts 0 and 1 are `f(k) -
/// c - 1 >= 0` and `c + 1 - f(k) >= 0`, facts 2 and 3 are `-1 >= 0` and
/// `1 >= 0`, and the certificate ends at fact 2. Without it, the hole reads
/// `h` alone, which a model satisfies, and the certificate ends at fact 0,
/// which is no negative constant.
fn refuted_branch(both: bool) -> (Arith, GlobalId) {
    refuted_branch_of(both, false)
}

/// [`refuted_branch`], the hole of `Void = type Void { }` in the place of
/// `Empty` when `void` is true.
fn refuted_branch_of(both: bool, void: bool) -> (Arith, GlobalId) {
    let mut ar = arith();
    let fx = &mut ar.fx;
    let empty = if void {
        fx.b.declare_type("Void", &[], &[])
    } else {
        fx.empty
    };
    let nat = fx.nat_ty();
    let x = fx.many("x", nat);
    let f_ty = fx.b.pi(&[x], nat);
    let f = fx.declare("f", f_ty, None, GlobalKind::Extern, true);
    let i = fx.erased("i", nat);
    let j = fx.erased("j", nat);
    let two = fx.b.declare_type("Two", &[], &[i, j]);
    let c = fx.erased("c", nat);
    let c_var = fx.var(0);
    let succ_c = fx.succ_of(c_var);
    let one = fx.lit(1);
    let mk = fx.b.declare_ctor(two, "mk", &[c], &[succ_c, one]);
    let zero = fx.ctor(fx.zero);

    // The binders the hole stands under, each under the ones before it:
    // [k, t, c, h, same].
    let k = fx.erased("k", nat);
    let k_in_t = fx.var(0);
    let f_k = fx.call(f, &[k_in_t]);
    let t_ty = fx.type_app(two, &[f_k, zero]);
    let t = fx.many("t", t_ty);
    let k_in_h = fx.var(2);
    let f_k_h = fx.call(f, &[k_in_h]);
    let c_in_h = fx.var(0);
    let succ_c_h = fx.succ_of(c_in_h);
    let open = fx.eq_of(nat, f_k_h, succ_c_h);
    let h = fx.erased("h", open);
    let after = fx.eq_of(nat, zero, one);
    let same = fx.erased("same", after);
    let empty_ty = fx.b.type_con(empty);
    let goal = fx.b.pi(&[k, t, c, h, same], empty_ty);
    let (hypotheses, end) = if both {
        (vec![fx.var(1), fx.var(0)], 2)
    } else {
        (vec![fx.var(1)], 0)
    };
    let hole = fx.decided_refuted(goal, &hypotheses, ends_at(end));
    let hole = fx.here(hole);
    // The branch, under [k, t, c, h, same].
    let args: Vec<TermId> = (0..5u32).rev().map(|ix| fx.var(ix)).collect();
    let absurd = fx.b.app(hole, &args);
    let branch =
        fx.b.match_full(absurd, Some(empty), "absurd", nat, &[], None);
    let scrutinee = fx.var(0);
    let body = fx.b.match_on(scrutinee, two, nat, &[(mk, branch)]);
    let body = fx.b.with_hypotheses(body, 0, &[h, same]);
    let ty = fx.b.pi(&[k, t], nat);
    let value = fx.b.lam(&[k, t], body);
    let global = fx.define("refuted", ty, value, true);
    (ar, global)
}

#[test]
fn a_hole_of_empty_is_decided_from_the_hypotheses_alone() {
    let (ar, global) = refuted_branch(true);
    ar.accepted(global);
}

#[test]
fn a_certificate_of_empty_that_does_not_refute_the_hypotheses_is_refused() {
    let (ar, global) = refuted_branch(false);
    ar.refused(global, Why::Evidence);
}

#[test]
fn another_type_with_no_constructor_is_not_the_goal_empty() {
    // `Empty` of the prelude alone is decided from the hypotheses (`lang.md`
    // 3.1): the same certificate on a hole of `Void` proves nothing.
    let (ar, global) = refuted_branch_of(true, true);
    ar.refused(global, Why::Evidence);
}

/// `lemma: function (a: Natural, h: NaturalLessOrEqual(a, a)) -> G = hole(a, h)`, the hole
/// reading `h`, fact 0, `a - a >= 0`, with a certificate that ends at fact 1.
/// With `G = NaturalLessOrEqual(a, a)`, fact 1 is the negated goal `a - a - 1 >= 0`, which is
/// `-1 >= 0`. With `G = Empty` there is no goal to negate and no fact 1: the
/// problem is the hypotheses alone, which say nothing false.
fn empty_under(goal_is_empty: bool) -> (Arith, GlobalId) {
    let mut ar = arith();
    let nat = ar.fx.nat_ty();
    let a = ar.fx.erased("a", nat);
    let a_in_h = ar.fx.var(0);
    let le = ar.fx.le_of(a_in_h, a_in_h);
    let h = ar.fx.erased("h", le);
    let conclusion = if goal_is_empty {
        ar.fx.b.type_con(ar.fx.empty)
    } else {
        let a_in_goal = ar.fx.var(1);
        ar.fx.le_of(a_in_goal, a_in_goal)
    };
    let goal = ar.fx.b.pi(&[a, h], conclusion);
    let h_in_hole = ar.fx.var(0);
    let hole = ar.fx.decided_refuted(goal, &[h_in_hole], ends_at(1));
    let hole = ar.fx.here(hole);
    let a_arg = ar.fx.var(1);
    let h_arg = ar.fx.var(0);
    let body = ar.fx.b.app(hole, &[a_arg, h_arg]);
    let value = ar.fx.b.lam(&[a, h], body);
    let global = ar.fx.define("lemma", goal, value, true);
    (ar, global)
}

#[test]
fn a_certificate_of_empty_has_no_fact_for_a_goal() {
    let (ar, global) = empty_under(false);
    ar.accepted(global);
    let (ar, global) = empty_under(true);
    ar.refused(global, Why::Evidence);
}

// ---- a hole of function type under locals -----------------------------------------

/// `function (a: Natural, b: Natural, h: NaturalLessOrEqual(a, b)) -> function (c: Natural) -> NaturalLessOrEqual(a,
/// add(a, c)) { hole(a, b, h) }`, the hole holding `h` as its hypothesis,
/// or the same with no `h` when `with_h` is false. The hypothesis stands
/// under the locals `a, b, h` alone, and the goal is decided under `c` too.
/// With `h`, fact 0 is `b - a >= 0` and fact 1 the negated goal
/// `a - (a + c) - 1 >= 0`, with `c` the unknown 2; without it, the negated
/// goal is fact 0 and `c` the unknown 1. Either way the negated goal and
/// `c >= 0` sum to `-1 >= 0`.
fn under_locals(with_h: bool) -> (Arith, GlobalId) {
    let mut ar = arith();
    let nat = ar.fx.nat_ty();
    let a = ar.fx.erased("a", nat);
    let b = ar.fx.erased("b", nat);
    let mut locals = vec![a, b];
    if with_h {
        let a_in_h = ar.fx.var(1);
        let b_in_h = ar.fx.var(0);
        let le = ar.fx.le_of(a_in_h, b_in_h);
        locals.push(ar.fx.erased("h", le));
    }
    let count = u32::try_from(locals.len()).unwrap_or(u32::MAX);
    // The inner goal stands under the locals and `c`.
    let c = ar.fx.erased("c", nat);
    let a_in_goal = ar.fx.var(count);
    let c_in_goal = ar.fx.var(0);
    let sum = ar.call(ar.add, &[a_in_goal, c_in_goal]);
    let conclusion = ar.fx.le_of(a_in_goal, sum);
    let function = ar.fx.b.pi(&[c], conclusion);
    let goal = ar.fx.b.pi(&locals, function);
    let (fact, unknown) = if with_h { (1, 2) } else { (0, 1) };
    let certificate = add_then(
        &[
            FactRef::Problem(fact),
            FactRef::NonNegative(Unknown(unknown)),
        ],
        Certificate::End(EndAt::Negative(FactRef::Derived(0))),
    );
    let hypotheses: Vec<TermId> = if with_h {
        vec![ar.fx.var(0)]
    } else {
        Vec::new()
    };
    let hole = ar.fx.decided_refuted(goal, &hypotheses, certificate);
    let hole = ar.fx.here(hole);
    // The body stands under the locals; the type of the definition is the
    // goal itself.
    let args: Vec<TermId> = (0..count).rev().map(|ix| ar.fx.var(ix)).collect();
    let body = ar.fx.b.app(hole, &args);
    let value = ar.fx.b.lam(&locals, body);
    let global = ar.fx.define("under_locals", goal, value, true);
    (ar, global)
}

#[test]
fn the_hypotheses_of_a_hole_of_function_type_stand_under_the_locals_alone() {
    let (ar, global) = under_locals(true);
    ar.accepted(global);
    let (ar, global) = under_locals(false);
    ar.accepted(global);
}

// ---- programs through the checker and the kernel -------------------------------------

/// What the kernel says of a program the checker accepts with no error: the
/// file `main.lus` holding `text`, checked with the library of the
/// repository.
fn through_the_checker(name: &str, text: &str) -> Result<(), Vec<Refusal>> {
    over_the_library(name, text, |run| {
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name| ctx.text_of(name) == SOME_VALUE;
        // Each definition named `main` is the `main` of its program
        // (`lang.md` 4.2).
        let mains: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| ctx.text_of(defined.name) == "main")
            .map(|defined| defined.global)
            .collect();
        lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &globals,
            &some_value,
            &mains,
        )
    })
}

/// The problem the kernel reads for each certificate of the definition
/// `definition` of a program the checker accepts with no error, as
/// [`through_the_checker`] checks it. No certificate is run.
fn kernel_readings(name: &str, text: &str, definition: &str) -> Vec<Option<Problem>> {
    over_the_library(name, text, |run| {
        let ctx = run.ctx();
        let cx = ctx.cx();
        let Some(global) = run
            .definitions()
            .iter()
            .find(|defined| ctx.text_of(defined.name) == definition)
            .map(|defined| defined.global)
        else {
            panic!("the program defines no `{definition}`");
        };
        let mut kernel = Kernel::new(cx.store(), cx.signature(), run.check_info());
        lus_kernel::arith::readings_of(&mut kernel, global)
    })
}

/// `then` of the elaboration of the file `main.lus` holding `text`, over the
/// library of the repository. The checker accepts it with no error, or the
/// test stops.
fn over_the_library<T: Send>(
    name: &str,
    text: &str,
    then: impl FnOnce(&lus_elab::Elaboration) -> T + Send,
) -> T {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-kernel-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(error) = std::fs::create_dir_all(&dir) {
        panic!("cannot make {}: {error}", dir.display());
    }
    let file = dir.join("main.lus");
    if let Err(error) = std::fs::write(&file, text) {
        panic!("cannot write {}: {error}", file.display());
    }
    let roots = vec![(
        "std".to_string(),
        repo.join("std").to_string_lossy().into_owned(),
    )];
    let inputs = vec![dir.to_string_lossy().into_owned()];
    let answer = lus_testkit::with_big_stack(|| {
        let mut session = load(&DiskFiles, &roots, &inputs);
        collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
        assert!(passes.is_empty(), "{passes:?}");
        then(&run)
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

#[test]
fn a_hole_of_function_type_is_checked_with_the_certificate_the_checker_stores() {
    let with_h = "\
use_it = function (a: Natural, b: Natural, f: function (c: Natural) -> a <= a + c, x: u64) -> u64 {
    0
};

public probe = function (a: Natural, b: Natural, h: a <= b, x: u64) -> u64 {
    use_it(x, a = a, b = b)
};
";
    assert_eq!(through_the_checker("function-hole", with_h), Ok(()));
    let alone = "\
use_it = function (a: Natural, b: Natural, f: function (c: Natural) -> a <= a + c, x: u64) -> u64 {
    0
};

public probe = function (a: Natural, b: Natural, x: u64) -> u64 {
    use_it(x, a = a, b = b)
};
";
    assert_eq!(through_the_checker("function-hole-alone", alone), Ok(()));
}

#[test]
fn every_atom_whose_normal_form_is_nat_is_bounded() {
    // `len_nat(x)` computes to `natural(x)`, so it is below `2^64` as `natural(x)`
    // is (`lang.md` 3.1, "Built in"). In `met_twice` the atom is met first
    // as `len_nat(x)`, in the hypothesis, and then as `natural(x)`.
    let text = "\
needlt = function (m: Natural, n: Natural, p: m < n, x: u64) -> u64 {
    0
};

public len_nat = function (x: u64) -> Natural {
    x
};

public through_a_definition = function (x: u64) -> u64 {
    needlt(x, m = len_nat(x), n = pow2(64))
};

public met_twice = function (x: u64, h: len_nat(x) <= len_nat(x)) -> u64 {
    needlt(x, m = x, n = pow2(64))
};
";
    assert_eq!(through_the_checker("natural-bound", text), Ok(()));
}

#[test]
fn a_hole_under_a_match_on_a_recursive_call_is_checked() {
    // The hole reads the hypothesis `Equal(Natural, self(k), .Successor(j))` of its
    // branch; the call there is no call of the recursion (`lang.md` 2.6,
    // 2.8).
    let text = "\
g = function (n: Natural) -> Natural {
    match n {
        .Zero { 0 }
        .Successor(k) {
            match self(k) {
                .Zero { 1 }
                .Successor(j) { fact: j < j + 1 = _; j }
            }
        }
    }
};
";
    assert_eq!(through_the_checker("hole-under-self", text), Ok(()));
}

#[test]
fn a_product_of_a_succ_is_read_through_its_definition_by_both_checkers() {
    // No rule of 3.1 reads `natural_product(.Successor(k1), s)`, and conversion reduces it:
    // it is `natural_sum(s, natural_product(k1, s))` (`lang.md` 3.1). So `room` alone gives the
    // goal, and the step holds with no hypothesis.
    let text = "\
public f = function (k1: Natural, s: Natural, at: Natural, n: Natural, room: at + .Successor(k1) * s <= n) -> at + s <= n {
    _
};

public step = function (k1: Natural, s: Natural) -> .Successor(k1) * s == s + k1 * s {
    _
};
";
    assert_eq!(through_the_checker("product-step", text), Ok(()));
}

#[test]
fn pow2_of_a_succ_is_read_through_its_definition_by_both_checkers() {
    // `power_of_two(w)` is a closed number at a closed `w`. At `.Successor(k)` no rule
    // reads it and conversion reduces it to the sum of two `power_of_two(k)`
    // (`lang.md` 3.1), as a side of its own or inside a `.Successor`.
    let text = "\
public twice = function (k: Natural) -> pow2(.Successor(k)) == pow2(k) + pow2(k) {
    _
};

public under_succ = function (k: Natural, n: Natural, h: pow2(.Successor(k)) < n) -> .Successor(pow2(k) + pow2(k)) <= n {
    _
};

public closed = function (n: Natural, h: pow2(2 + 1) <= n) -> 8 <= n {
    _
};
";
    assert_eq!(through_the_checker("pow2-step", text), Ok(()));
}

#[test]
fn the_kernel_reads_a_named_function_no_rule_fits_through_its_definition_until_it_is_stuck() {
    // A call of a function the table of 3.1 names that no rule reads is
    // read through its definition where conversion reduces it, and is one
    // atom where it is stuck (`lang.md` 3.1). `natural_product(a, b)` waits on `a` and
    // `power_of_two(w)` on `w`, so each problem is the atom `x` and `n`:
    // `n - x >= 0` from `h`, and `x - n - 1 >= 0` from the negated goal.
    // `natural_product(.Successor(k), s)` is `natural_sum(s, natural_product(k, s))`: `s`, the atom `natural_product(k, s)`
    // and `n`. `power_of_two(.Successor(k))` is twice the atom `power_of_two(k)`, then `n`.
    let text = "\
public open_product = function (a: Natural, b: Natural, n: Natural, h: a * b <= n) -> a * b <= n {
    _
};

public open_power = function (w: Natural, n: Natural, h: pow2(w) <= n) -> pow2(w) <= n {
    _
};

public product = function (k: Natural, s: Natural, n: Natural, h: .Successor(k) * s <= n) -> .Successor(k) * s <= n {
    _
};

public power = function (k: Natural, n: Natural, h: pow2(.Successor(k)) <= n) -> pow2(.Successor(k)) <= n {
    _
};
";
    let atom_and_n = Problem {
        unknowns: 2,
        facts: vec![
            linear_of(0, &[(0, -1), (1, 1)]),
            linear_of(-1, &[(0, 1), (1, -1)]),
        ],
        ..Problem::new()
    };
    let sum = Problem {
        unknowns: 3,
        facts: vec![
            linear_of(0, &[(0, -1), (1, -1), (2, 1)]),
            linear_of(-1, &[(0, 1), (1, 1), (2, -1)]),
        ],
        ..Problem::new()
    };
    let twice = Problem {
        unknowns: 2,
        facts: vec![
            linear_of(0, &[(0, -2), (1, 1)]),
            linear_of(-1, &[(0, 2), (1, -1)]),
        ],
        ..Problem::new()
    };
    for (definition, problem) in [
        ("open_product", &atom_and_n),
        ("open_power", &atom_and_n),
        ("product", &sum),
        ("power", &twice),
    ] {
        let read = kernel_readings("named-step", text, definition);
        assert_eq!(read, vec![Some(problem.clone())], "{definition}");
    }
}

#[test]
fn a_call_no_rule_reads_is_read_through_its_definition_by_both_checkers() {
    // Each call takes a step of its definition where its argument is a
    // constructor (`lang.md` 3.1): `floored_quotient` by zero and by a term that
    // is no literal, `length` of a `.Prepend`, `modulo` of a `.Negative`, `natural_product` of
    // a `.Successor`, and `natural_total_remainder` by a `.Successor`.
    let text = "\
(Natural, Integer, Equal, NaturalLessOrEqual, NaturalLess, IntegerLessOrEqual, List, length, natural_product, rem, int_floor, int_mod, div) = std.prelude;
public a = function (y: Natural) -> int_floor(.NonNeg(y), 0) == 0 { _ };
public b = function (y: Natural, m: Natural) -> int_floor(.NonNeg(y), .Successor(m)) == .NonNeg(div(y, .Successor(m))) { _ };
public c = function (x: u64, l: List(u64)) -> length(l) < length(.Prepend(x, l)) { _ };
public d = function (p: Natural, m: Natural) -> int_mod(.Neg(p), m) <= m { _ };
public e = function (a: Natural, b: Natural) -> b <= .Successor(a) * b { _ };
public f = function (a: Natural, m: Natural) -> rem(a, .Successor(m)) < .Successor(m) { _ };
";
    assert_eq!(through_the_checker("through-definition", text), Ok(()));
}

// ---- Objective ------------------------------------------------------------------------

/// The fixture with `Objective` of the prelude and two declared tokens the
/// list of `lang.md` 3.8 names: `Stake`, which is objective, and `Access`,
/// which is not. Both are of class `tracked`, so only the list says that a
/// `Stake` is. They are known by name, and the elaborator's table of what
/// the list answers is left empty: the kernel reads the list itself.
struct Tokens {
    ar: Arith,
    objective: GlobalId,
    stake: GlobalId,
    access: GlobalId,
}

fn tokens() -> Tokens {
    let mut ar = arith();
    let tracked = ar.fx.b.sort_of(SortClass::Tracked);
    let stake = ar
        .fx
        .declare("Stake", tracked, None, GlobalKind::Extern, true);
    let tracked = ar.fx.b.sort_of(SortClass::Tracked);
    let access = ar
        .fx
        .declare("Access", tracked, None, GlobalKind::Extern, true);
    // Objective: function (P: tracked Type) -> ghost Type;
    let tracked = ar.fx.b.sort_of(SortClass::Tracked);
    let p = ar.fx.erased("P", tracked);
    let fact = ar.fx.b.sort_of(SortClass::Zero);
    let former = ar.fx.b.pi(&[p], fact);
    let objective = ar
        .fx
        .declare("Objective", former, None, GlobalKind::Extern, true);
    let signature = &mut ar.fx.b.signature;
    signature
        .builtins_mut()
        .set(Known::InvariantStake, Found::Global(stake));
    signature
        .builtins_mut()
        .set(Known::MemoryAccess, Found::Global(access));
    signature
        .builtins_mut()
        .set(Known::PreludeObjective, Found::Global(objective));
    Tokens {
        ar,
        objective,
        stake,
        access,
    }
}

impl Tokens {
    /// `Objective((first: A, second: B))`.
    fn of_pair(&mut self, first: GlobalId, second: GlobalId) -> TermId {
        let a = self.ar.fx.b.global(first);
        let a = self.ar.fx.many("first", a);
        let b = self.ar.fx.b.global(second);
        let b = self.ar.fx.many("second", b);
        let pair = self.ar.fx.b.tuple_ty(&[a, b]);
        self.ar.call(self.objective, &[pair])
    }

    /// `function (P: tracked Type, Q: tracked Type, known: Objective(..))
    /// -> Objective(P)`, the fact said of `P` or of `Q`.
    fn generic(&mut self, of_p: bool) -> TermId {
        let tracked = self.ar.fx.b.sort_of(SortClass::Tracked);
        let p = self.ar.fx.erased("P", tracked);
        let tracked = self.ar.fx.b.sort_of(SortClass::Tracked);
        let q = self.ar.fx.erased("Q", tracked);
        let said_of = self.ar.fx.var(if of_p { 1 } else { 0 });
        let fact = self.ar.call(self.objective, &[said_of]);
        let known = self.ar.fx.erased("known", fact);
        let p_in_goal = self.ar.fx.var(2);
        let conclusion = self.ar.call(self.objective, &[p_in_goal]);
        self.ar.fx.b.pi(&[p, q, known], conclusion)
    }
}

#[test]
fn the_list_of_objective_types_is_the_kernels_own() {
    // The elaborator's table says the opposite of 3.8 of both tokens. The
    // kernel answers by the list of 3.8, so a wrong entry there does not
    // fool it.
    let wrong = |tk: &mut Tokens| {
        let (stake, access) = (tk.stake, tk.access);
        let signature = &mut tk.ar.fx.b.signature;
        signature.set_objective(stake, false);
        signature.set_objective(access, true);
    };
    let mut tk = tokens();
    wrong(&mut tk);
    let goal = tk.of_pair(tk.stake, tk.stake);
    let lemma = tk.ar.lemma(goal, &[], Some(Evidence::Objective));
    tk.ar.accepted(lemma);
    let mut tk = tokens();
    wrong(&mut tk);
    let goal = tk.of_pair(tk.stake, tk.access);
    let lemma = tk.ar.lemma(goal, &[], Some(Evidence::Objective));
    tk.ar.refused(lemma, Why::Evidence);
}

#[test]
fn a_type_variable_is_objective_by_a_stored_hypothesis_of_that_type() {
    let mut tk = tokens();
    let goal = tk.generic(true);
    let known = tk.ar.fx.var(0);
    let lemma = tk.ar.lemma(goal, &[known], Some(Evidence::Objective));
    tk.ar.accepted(lemma);
    // The fact is in scope and the hole did not store it.
    let mut tk = tokens();
    let goal = tk.generic(true);
    let lemma = tk.ar.lemma(goal, &[], Some(Evidence::Objective));
    tk.ar.refused(lemma, Why::Evidence);
    // The stored fact says it of another type.
    let mut tk = tokens();
    let goal = tk.generic(false);
    let known = tk.ar.fx.var(0);
    let lemma = tk.ar.lemma(goal, &[known], Some(Evidence::Objective));
    tk.ar.refused(lemma, Why::Evidence);
}

#[test]
fn evidence_of_objective_proves_no_other_goal() {
    let mut tk = tokens();
    let two = tk.ar.fx.lit(2);
    let three = tk.ar.fx.lit(3);
    let goal = tk.ar.fx.lt_of(two, three);
    let lemma = tk.ar.lemma(goal, &[], Some(Evidence::Objective));
    tk.ar.refused(lemma, Why::Evidence);
}

// ---- depth ----------------------------------------------------------------------------

/// The fixture with `depth` of the prelude, `ThreadId`, `Bound` and `Mask`.
struct Masks {
    ar: Arith,
    depth: GlobalId,
    thread: GlobalId,
    mask: GlobalId,
    at: CtorId,
}

fn masks() -> Masks {
    let mut ar = arith();
    // depth: function (P: Type) -> Natural;
    let sort = ar.fx.sort();
    let p = ar.fx.erased("P", sort);
    let nat = ar.fx.nat_ty();
    let depth_ty = ar.fx.b.pi(&[p], nat);
    let depth = ar
        .fx
        .declare("depth", depth_ty, None, GlobalKind::Extern, true);
    let fact = ar.fx.b.sort_of(SortClass::Zero);
    let thread = ar
        .fx
        .declare("ThreadId", fact, None, GlobalKind::Extern, true);
    // Bound = ghost type { Top, At(level: Natural) };
    let bound_con = ar
        .fx
        .b
        .declare_type_of("Bound", &[], &[], Some(Class::Zero));
    ar.fx.b.declare_ctor(bound_con, "Top", &[], &[]);
    let nat = ar.fx.nat_ty();
    let level = ar.fx.erased("level", nat);
    let at = ar.fx.b.declare_ctor(bound_con, "At", &[level], &[]);
    // Mask: function (thread: ThreadId, bound: Bound) -> tracked Type;
    let thread_ty = ar.fx.b.global(thread);
    let t = ar.fx.erased("thread", thread_ty);
    let bound_ty = ar.fx.b.type_con(bound_con);
    let bound = ar.fx.erased("bound", bound_ty);
    let tracked = ar.fx.b.sort_of(SortClass::Tracked);
    let mask_ty = ar.fx.b.pi(&[t, bound], tracked);
    let mask = ar
        .fx
        .declare("Mask", mask_ty, None, GlobalKind::Extern, true);
    let builtins = ar.fx.b.signature.builtins_mut();
    builtins.set(Known::PreludeDepth, Found::Global(depth));
    builtins.set(Known::InvariantMask, Found::Global(mask));
    builtins.set(Known::InvariantBound, Found::Type(bound_con));
    builtins.set(Known::InvariantBoundCtorAt, Found::Ctor(at));
    Masks {
        ar,
        depth,
        thread,
        mask,
        at,
    }
}

impl Masks {
    /// `Mask(t, .At(bound))`, with `t` the variable of index `thread`.
    fn mask_of(&mut self, thread: u32, bound: u64) -> TermId {
        let t = self.ar.fx.var(thread);
        let bound = self.ar.fx.lit(bound);
        let at = self.ar.fx.b.ctor(self.at);
        let bound = self.ar.fx.b.app(at, &[bound]);
        self.ar.call(self.mask, &[t, bound])
    }

    /// `(first: Mask(t, .At(a)), second: Mask(t, .At(b)))`, with `t` the
    /// variable of index `thread` where the tuple type stands.
    fn pair(&mut self, thread: u32, a: u64, b: u64) -> TermId {
        let first = self.mask_of(thread, a);
        let first = self.ar.fx.many("first", first);
        let second = self.mask_of(thread + 1, b);
        let second = self.ar.fx.many("second", second);
        self.ar.fx.b.tuple_ty(&[first, second])
    }

    /// `function (t: ThreadId) -> NaturalLess(depth(content), level)`, the content
    /// made under [t].
    fn below(&mut self, content: impl FnOnce(&mut Masks) -> TermId, level: u64) -> TermId {
        let thread = self.ar.fx.b.global(self.thread);
        let t = self.ar.fx.erased("t", thread);
        let content = content(self);
        let depth = self.ar.call(self.depth, &[content]);
        let level = self.ar.fx.lit(level);
        let conclusion = self.ar.fx.lt_of(depth, level);
        self.ar.fx.b.pi(&[t], conclusion)
    }

    /// `function (t: ThreadId, l: Natural, h: NaturalLess(2, l)) ->
    /// NaturalLess(depth((first: Mask(t, .At(a)), second: Mask(t, .At(b)))), l)`.
    fn below_a_level(&mut self, a: u64, b: u64) -> TermId {
        let thread = self.ar.fx.b.global(self.thread);
        let t = self.ar.fx.erased("t", thread);
        let nat = self.ar.fx.nat_ty();
        let l = self.ar.fx.erased("l", nat);
        let two = self.ar.fx.lit(2);
        let l_in_h = self.ar.fx.var(0);
        let fact = self.ar.fx.lt_of(two, l_in_h);
        let h = self.ar.fx.erased("h", fact);
        let content = self.pair(2, a, b);
        let depth = self.ar.call(self.depth, &[content]);
        let l_in_goal = self.ar.fx.var(1);
        let conclusion = self.ar.fx.lt_of(depth, l_in_goal);
        self.ar.fx.b.pi(&[t, l, h], conclusion)
    }
}

/// The certificate of `NaturalLess(a, b)` on two literals with `a < b`: the negation
/// is a negative constant.
fn literal() -> Evidence {
    unread(ends_at(0))
}

/// The certificate of `NaturalLess(n, l)` under `h: NaturalLess(2, l)` for `n <= 2`: fact 0
/// is `l - 3 >= 0`, fact 1 is `n - l >= 0`, and their sum is `n - 3 >= 0`.
fn by_the_hypothesis() -> Evidence {
    unread(add_then(
        &[FactRef::Problem(0), FactRef::Problem(1)],
        Certificate::End(EndAt::Negative(FactRef::Derived(0))),
    ))
}

#[test]
fn a_goal_on_depth_owes_one_case_for_each_bound_reached() {
    let mut mk = masks();
    let goal = mk.below(|mk| mk.pair(0, 1, 2), 3);
    let evidence = Evidence::Depth(vec![literal(), literal()]);
    let lemma = mk.ar.lemma(goal, &[], Some(evidence));
    mk.ar.accepted(lemma);
    // A case is missing.
    let mut mk = masks();
    let goal = mk.below(|mk| mk.pair(0, 1, 2), 3);
    let evidence = Evidence::Depth(vec![literal()]);
    let lemma = mk.ar.lemma(goal, &[], Some(evidence));
    mk.ar.refused(lemma, Why::Evidence);
    // And one too many.
    let mut mk = masks();
    let goal = mk.below(|mk| mk.pair(0, 1, 2), 3);
    let evidence = Evidence::Depth(vec![literal(), literal(), literal()]);
    let lemma = mk.ar.lemma(goal, &[], Some(evidence));
    mk.ar.refused(lemma, Why::Evidence);
}

#[test]
fn a_content_that_reaches_no_mask_owes_zero_below_the_level() {
    let mut mk = masks();
    let goal = mk.below(|mk| mk.ar.fx.b.global(mk.thread), 1);
    let lemma = mk
        .ar
        .lemma(goal, &[], Some(Evidence::Depth(vec![literal()])));
    mk.ar.accepted(lemma);
    let mut mk = masks();
    let goal = mk.below(|mk| mk.ar.fx.b.global(mk.thread), 1);
    let lemma = mk.ar.lemma(goal, &[], Some(Evidence::Depth(Vec::new())));
    mk.ar.refused(lemma, Why::Evidence);
    // No level is above zero when it is zero.
    let mut mk = masks();
    let goal = mk.below(|mk| mk.ar.fx.b.global(mk.thread), 0);
    let lemma = mk
        .ar
        .lemma(goal, &[], Some(Evidence::Depth(vec![literal()])));
    mk.ar.refused(lemma, Why::Evidence);
}

#[test]
fn a_case_on_depth_is_checked_against_the_bound_of_its_number() {
    // Both bounds are at most 2, and the hypothesis puts each below `l`.
    let mut mk = masks();
    let goal = mk.below_a_level(2, 1);
    let h = mk.ar.fx.var(0);
    let evidence = Evidence::Depth(vec![by_the_hypothesis(), by_the_hypothesis()]);
    let lemma = mk.ar.lemma(goal, &[h], Some(evidence));
    mk.ar.accepted(lemma);
    // The second bound is 5, and its case proves `NaturalLess(2, l)`.
    let mut mk = masks();
    let goal = mk.below_a_level(2, 5);
    let h = mk.ar.fx.var(0);
    let evidence = Evidence::Depth(vec![by_the_hypothesis(), by_the_hypothesis()]);
    let lemma = mk.ar.lemma(goal, &[h], Some(evidence));
    mk.ar.refused(lemma, Why::Evidence);
}

#[test]
fn a_content_that_reaches_a_mask_at_the_level_is_refused() {
    let mut mk = masks();
    let goal = mk.below(|mk| mk.mask_of(0, 3), 4);
    let lemma = mk
        .ar
        .lemma(goal, &[], Some(Evidence::Depth(vec![literal()])));
    mk.ar.accepted(lemma);
    let mut mk = masks();
    let goal = mk.below(|mk| mk.mask_of(0, 3), 3);
    let lemma = mk
        .ar
        .lemma(goal, &[], Some(Evidence::Depth(vec![literal()])));
    mk.ar.refused(lemma, Why::Evidence);
    // The second field is the one at the level.
    let mut mk = masks();
    let goal = mk.below(|mk| mk.pair(0, 1, 3), 3);
    let evidence = Evidence::Depth(vec![literal(), literal()]);
    let lemma = mk.ar.lemma(goal, &[], Some(evidence));
    mk.ar.refused(lemma, Why::Evidence);
}

// ---- a hypothesis of function type is a guarded fact -------------------------

/// `function (a: Natural, b: Natural, c: Natural, h: function (g: NaturalLessOrEqual(a, b)) -> NaturalLessOrEqual(c, a),
/// k: NaturalLessOrEqual(a, b)) -> NaturalLessOrEqual(c, b)`, with `h` and `k` held, or `h` alone taking
/// `more` parameters after `g`. The unknowns are `a`, `b`, then `c`; the
/// guarded fact 0 is `b - a >= 0` then `a - c >= 0`; fact 0 is `k`,
/// `b - a >= 0`, and fact 1 the negated goal, `c - b - 1 >= 0`.
fn guarded_goal(ar: &mut Arith, two_parameters: bool, evidence: Evidence) -> GlobalId {
    let nat = ar.fx.nat_ty();
    let a = ar.fx.erased("a", nat);
    let b = ar.fx.erased("b", nat);
    let c = ar.fx.erased("c", nat);
    // Under [a, b, c]: the type of `g`.
    let (a_in_g, b_in_g) = (ar.fx.var(2), ar.fx.var(1));
    let guard = ar.fx.le_of(a_in_g, b_in_g);
    let g = ar.fx.erased("g", guard);
    let rule = match two_parameters {
        false => {
            // Under [a, b, c, g].
            let (c_in_r, a_in_r) = (ar.fx.var(1), ar.fx.var(3));
            let result = ar.fx.le_of(c_in_r, a_in_r);
            ar.fx.b.pi(&[g], result)
        }
        true => {
            // Under [a, b, c, g]: the type of a second parameter, then the
            // result under it.
            let (a_in_s, b_in_s) = (ar.fx.var(3), ar.fx.var(2));
            let second = ar.fx.le_of(a_in_s, b_in_s);
            let s = ar.fx.erased("s", second);
            let (c_in_r, a_in_r) = (ar.fx.var(2), ar.fx.var(4));
            let result = ar.fx.le_of(c_in_r, a_in_r);
            ar.fx.b.pi(&[g, s], result)
        }
    };
    let h = ar.fx.erased("h", rule);
    // Under [a, b, c, h].
    let (a_in_k, b_in_k) = (ar.fx.var(3), ar.fx.var(2));
    let known = ar.fx.le_of(a_in_k, b_in_k);
    let k = ar.fx.erased("k", known);
    // Under [a, b, c, h, k].
    let (c_in_goal, b_in_goal) = (ar.fx.var(2), ar.fx.var(3));
    let conclusion = ar.fx.le_of(c_in_goal, b_in_goal);
    let goal = ar.fx.b.pi(&[a, b, c, h, k], conclusion);
    let (h_in_goal, k_in_goal) = (ar.fx.var(1), ar.fx.var(0));
    ar.lemma(goal, &[h_in_goal, k_in_goal], Some(evidence))
}

/// The guarded fact is used with `k` as its guard: `a - c >= 0` is derived
/// fact 0, and with `k` and the negated goal it sums to `-1 >= 0`.
fn through_the_guard() -> Certificate {
    Certificate::Use {
        guarded: 0,
        guard: FactRef::Problem(0),
        then: Box::new(add_then(
            &[
                FactRef::Problem(0),
                FactRef::Problem(1),
                FactRef::Derived(0),
            ],
            Certificate::End(EndAt::Negative(FactRef::Derived(1))),
        )),
    }
}

/// `sum of coefficient * unknown + constant`.
fn linear_of(constant: i32, terms: &[(u32, i32)]) -> Linear {
    Linear {
        constant: BigInt::from(constant),
        terms: terms
            .iter()
            .map(|&(unknown, coefficient)| (Unknown(unknown), BigInt::from(coefficient)))
            .collect(),
    }
}

/// The problem of [`guarded_goal`] as the text reads it.
fn guarded_problem() -> Problem {
    Problem {
        unknowns: 3,
        facts: vec![
            linear_of(0, &[(0, -1), (1, 1)]),
            linear_of(-1, &[(1, -1), (2, 1)]),
        ],
        guarded: vec![lus_core::arith::problem::Guarded {
            guard: linear_of(0, &[(0, -1), (1, 1)]),
            then: vec![linear_of(0, &[(0, 1), (2, -1)])],
        }],
        ..Problem::default()
    }
}

#[test]
fn a_hypothesis_from_an_order_to_an_order_is_a_guarded_fact() {
    let mut ar = arith();
    let lemma = guarded_goal(&mut ar, false, unread(through_the_guard()));
    ar.accepted(lemma);
    // The same with the problem stated as the text reads it.
    let mut ar = arith();
    let evidence = Evidence::Refuted(Box::new(Refutation {
        problem: guarded_problem(),
        certificate: through_the_guard(),
    }));
    let lemma = guarded_goal(&mut ar, false, evidence);
    ar.accepted(lemma);
}

#[test]
fn a_stated_problem_with_no_guarded_fact_for_the_hypothesis_is_refused_there() {
    let mut ar = arith();
    let mut stated = guarded_problem();
    stated.guarded.clear();
    let evidence = Evidence::Refuted(Box::new(Refutation {
        problem: stated,
        certificate: through_the_guard(),
    }));
    let lemma = guarded_goal(&mut ar, false, evidence);
    ar.refused(
        lemma,
        Why::Reading(Differs {
            statement: Statement::Guarded,
            number: 0,
            from: From::Hypothesis(0),
            stated: 3,
            read: 3,
        }),
    );
}

#[test]
fn a_function_type_of_two_parameters_is_no_guarded_fact() {
    // Nothing is read of `h`: the certificate names a guarded fact the
    // problem does not have.
    let mut ar = arith();
    let lemma = guarded_goal(&mut ar, true, unread(through_the_guard()));
    ar.refused(lemma, Why::Evidence);
}
