//! Certificates over the two sorts of unknown (`lang.md` 3.1), run on
//! problems written by hand.
//!
//! A fact of the problem is numbered in the order it is stated, strict or
//! not, and the `p > 0` of a part comes after every other fact. A derived
//! fact is numbered from zero along its branch, and each side of a split
//! starts with one more. The certificates below are written against that
//! numbering.

use std::collections::BTreeSet;

use lus_kernel::certificate::{CertificateError, check};
use lus_term::arith::certificate::{Certificate, EndAt, FactRef};
use lus_term::arith::linear::{BigInt, Linear, Unknown};
use lus_term::arith::problem::{Guarded, Problem};
use lus_term::arith::rational::Rational;
use num_bigint::BigUint;

/// What running a certificate on a problem ends with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Checked {
    /// Every branch ends at a fact that cannot hold.
    Refuted,
    /// A step is not sound, or a branch does not end where it says.
    Wrong,
    /// The problem is refused before any step.
    Unfit,
}

/// The checker of the kernel, its answer read as one of three.
fn check_certificate(problem: &Problem, certificate: &Certificate) -> Checked {
    match check(problem, certificate) {
        Ok(()) => Checked::Refuted,
        Err(CertificateError::BadProblem(_)) => Checked::Unfit,
        Err(_) => Checked::Wrong,
    }
}

/// `constant + sum of terms`, the unknowns in rising order.
fn term(constant: i64, terms: &[(u32, i64)]) -> Linear {
    Linear {
        constant: BigInt::from(constant),
        terms: terms
            .iter()
            .map(|&(unknown, coefficient)| (Unknown(unknown), BigInt::from(coefficient)))
            .collect(),
    }
}

fn ratio(top: i64, bottom: i64) -> Rational {
    match Rational::new(BigInt::from(top), BigInt::from(bottom)) {
        Some(ratio) => ratio,
        None => panic!("{top}/{bottom} is no rational"),
    }
}

fn whole(value: i64) -> Rational {
    ratio(value, 1)
}

/// A problem whose unknowns are all of the rational sort.
fn over_rationals(unknowns: u32, facts: Vec<Linear>, strict: &[u32]) -> Problem {
    Problem {
        unknowns,
        rational: (0..unknowns).map(Unknown).collect(),
        facts,
        strict: strict.iter().copied().collect(),
        ..Problem::new()
    }
}

/// A problem whose unknowns are all of the integer sort.
fn over_integers(unknowns: u32, facts: Vec<Linear>) -> Problem {
    Problem {
        unknowns,
        facts,
        ..Problem::new()
    }
}

/// A fact the problem states.
fn stated(index: u32) -> FactRef {
    FactRef::Problem(index)
}

/// A fact derived along the branch.
fn made(index: u32) -> FactRef {
    FactRef::Derived(index)
}

/// A sum over rationals, and the rest of the branch under it.
fn sum(parts: &[(FactRef, Rational)], then: Certificate) -> Certificate {
    Certificate::AddRational {
        parts: parts.to_vec(),
        then: Box::new(then),
    }
}

/// A sum over integers, each fact once.
fn add(parts: &[FactRef], then: Certificate) -> Certificate {
    Certificate::Add {
        parts: parts
            .iter()
            .map(|&part| (part, BigUint::from(1u32)))
            .collect(),
        then: Box::new(then),
    }
}

fn divide(fact: FactRef, by: u32, then: Certificate) -> Certificate {
    Certificate::Divide {
        fact,
        by: BigUint::from(by),
        then: Box::new(then),
    }
}

fn cut(term: Linear, at: Rational, low: Certificate, high: Certificate) -> Certificate {
    Certificate::SplitRational {
        term,
        at,
        low: Box::new(low),
        high: Box::new(high),
    }
}

fn cut_whole(term: Linear, at: i64, low: Certificate, high: Certificate) -> Certificate {
    Certificate::Split {
        term,
        at: BigInt::from(at),
        low: Box::new(low),
        high: Box::new(high),
    }
}

/// The branch ends at a constant below zero.
fn below_zero(fact: FactRef) -> Certificate {
    Certificate::End(EndAt::Negative(fact))
}

/// The branch ends at `0 < 0`.
fn zero_above_zero(fact: FactRef) -> Certificate {
    Certificate::End(EndAt::NotPositive(fact))
}

fn accepted(problem: &Problem, certificate: &Certificate) {
    assert_eq!(check_certificate(problem, certificate), Checked::Refuted);
}

fn refused(problem: &Problem, certificate: &Certificate) {
    assert_eq!(check_certificate(problem, certificate), Checked::Wrong);
}

fn unfit(problem: &Problem, certificate: &Certificate) {
    assert_eq!(check_certificate(problem, certificate), Checked::Unfit);
}

// ---- sums over rationals --------------------------------------------------------

#[test]
fn a_part_above_and_below_zero_is_refuted_by_one_sum() {
    // p > 0 and -p > 0 add to 0 > 0.
    let problem = over_rationals(1, vec![term(0, &[(0, 1)]), term(0, &[(0, -1)])], &[0, 1]);
    let certificate = sum(
        &[(stated(0), whole(1)), (stated(1), whole(1))],
        zero_above_zero(made(0)),
    );
    accepted(&problem, &certificate);
    // One of the two alone leaves `p` in the fact.
    let short = sum(&[(stated(0), whole(1))], zero_above_zero(made(0)));
    refused(&problem, &short);
}

#[test]
fn two_parts_that_sum_to_one_are_each_below_one() {
    // p + q = 1 as two facts, the negation of p < 1, then p > 0 and q > 0.
    let problem = over_rationals(
        2,
        vec![
            term(-1, &[(0, 1), (1, 1)]),
            term(1, &[(0, -1), (1, -1)]),
            term(-1, &[(0, 1)]),
            term(0, &[(0, 1)]),
            term(0, &[(1, 1)]),
        ],
        &[3, 4],
    );
    // (1 - p - q) + (p - 1) + q is 0, and q > 0 makes it strict.
    let certificate = sum(
        &[
            (stated(1), whole(1)),
            (stated(2), whole(1)),
            (stated(4), whole(1)),
        ],
        zero_above_zero(made(0)),
    );
    accepted(&problem, &certificate);
    // With p > 0 in the place of q > 0 the sum is p - q > 0.
    let other = sum(
        &[
            (stated(1), whole(1)),
            (stated(2), whole(1)),
            (stated(3), whole(1)),
        ],
        zero_above_zero(made(0)),
    );
    refused(&problem, &other);
}

#[test]
fn a_sum_takes_a_fraction_as_a_multiplier() {
    // 2p - 1 >= 0 and 1 - 3p > 0: a half of the first and a third of the
    // second add to -1/6 > 0.
    let problem = over_rationals(1, vec![term(-1, &[(0, 2)]), term(1, &[(0, -3)])], &[1]);
    let certificate = sum(
        &[(stated(0), ratio(1, 2)), (stated(1), ratio(1, 3))],
        below_zero(made(0)),
    );
    accepted(&problem, &certificate);
    // A third of each leaves -p/3 in the fact.
    let uneven = sum(
        &[(stated(0), ratio(1, 3)), (stated(1), ratio(1, 3))],
        below_zero(made(0)),
    );
    refused(&problem, &uneven);
}

#[test]
fn a_derived_fact_keeps_fractions_as_coefficients() {
    // 3p - q >= 0, q - 3 >= 0 and 1 - 2p > 0.
    let problem = over_rationals(
        2,
        vec![
            term(0, &[(0, 3), (1, -1)]),
            term(-3, &[(1, 1)]),
            term(1, &[(0, -2)]),
        ],
        &[2],
    );
    // A third of the first is p - q/3 >= 0, and nothing scales it back. A
    // third of the second takes q out of it exactly: p - 1 >= 0.
    let rest = |by: Rational| {
        sum(
            &[(stated(0), ratio(1, 3))],
            sum(
                &[(made(0), whole(1)), (stated(1), by)],
                sum(
                    &[(made(1), whole(2)), (stated(2), whole(1))],
                    below_zero(made(2)),
                ),
            ),
        )
    };
    accepted(&problem, &rest(ratio(1, 3)));
    refused(&problem, &rest(ratio(1, 2)));
}

#[test]
fn a_multiplier_below_zero_is_refused() {
    // p > 0 has a solution. Times -1 it would be -p > 0, and the two would
    // add to 0 > 0.
    let problem = over_rationals(1, vec![term(0, &[(0, 1)])], &[0]);
    let certificate = sum(
        &[(stated(0), whole(-1)), (stated(0), whole(1))],
        zero_above_zero(made(0)),
    );
    refused(&problem, &certificate);
}

#[test]
fn a_strict_fact_times_zero_makes_no_sum_strict() {
    // p > 0, 1 - p >= 0 and p - 1 >= 0 hold at p = 1. The last two add to
    // 0 >= 0, and p > 0 times zero does not make that 0 > 0.
    let problem = over_rationals(
        1,
        vec![term(0, &[(0, 1)]), term(1, &[(0, -1)]), term(-1, &[(0, 1)])],
        &[0],
    );
    let certificate = sum(
        &[
            (stated(0), whole(0)),
            (stated(1), whole(1)),
            (stated(2), whole(1)),
        ],
        zero_above_zero(made(0)),
    );
    refused(&problem, &certificate);
}

// ---- ends -----------------------------------------------------------------------

#[test]
fn a_branch_ends_at_zero_above_zero() {
    // The fact 0 > 0, with no unknown.
    let problem = over_rationals(0, vec![term(0, &[])], &[0]);
    accepted(&problem, &zero_above_zero(stated(0)));
    // Its constant is not below zero.
    refused(&problem, &below_zero(stated(0)));
    // 0 >= 0 holds.
    let holds = over_rationals(0, vec![term(0, &[])], &[]);
    refused(&holds, &zero_above_zero(stated(0)));
}

#[test]
fn a_strict_fact_with_a_constant_below_zero_ends_a_branch_both_ways() {
    let problem = over_rationals(0, vec![term(-1, &[])], &[0]);
    accepted(&problem, &below_zero(stated(0)));
    accepted(&problem, &zero_above_zero(stated(0)));
}

/// `p <= q`, `q <= p` and the difference `p - q`, then `p > 0` and `q > 0`.
fn two_parts_that_differ() -> Problem {
    Problem {
        differ: vec![term(0, &[(0, 1), (1, -1)])],
        ..over_rationals(
            2,
            vec![
                term(0, &[(0, -1), (1, 1)]),
                term(0, &[(0, 1), (1, -1)]),
                term(0, &[(0, 1)]),
                term(0, &[(1, 1)]),
            ],
            &[2, 3],
        )
    }
}

/// The refutation of a difference `t` over rationals: a split on `-t` at
/// zero, and under its low side a split on `t` at zero. `end` closes the
/// side where `t >= 0` is derived fact 0 and `-t >= 0` is derived fact 1.
fn through_the_difference(end: Certificate) -> Certificate {
    cut(
        term(0, &[(0, -1), (1, 1)]),
        whole(0),
        cut(
            term(0, &[(0, 1), (1, -1)]),
            whole(0),
            end,
            // p - q > 0 and q - p >= 0.
            sum(
                &[(made(1), whole(1)), (stated(0), whole(1))],
                zero_above_zero(made(2)),
            ),
        ),
        // q - p > 0 and p - q >= 0.
        sum(
            &[(made(0), whole(1)), (stated(1), whole(1))],
            zero_above_zero(made(1)),
        ),
    )
}

#[test]
fn two_parts_each_at_most_the_other_are_equal() {
    let problem = two_parts_that_differ();
    let certificate = through_the_difference(Certificate::End(EndAt::Differ {
        differ: 0,
        up: made(0),
        down: made(1),
    }));
    accepted(&problem, &certificate);
}

#[test]
fn a_difference_ends_with_no_split_where_both_facts_are_in_hand() {
    let problem = two_parts_that_differ();
    let certificate = Certificate::End(EndAt::Differ {
        differ: 0,
        up: stated(1),
        down: stated(0),
    });
    accepted(&problem, &certificate);
}

#[test]
fn the_two_facts_of_a_difference_in_the_wrong_order_are_refused() {
    let problem = two_parts_that_differ();
    let certificate = through_the_difference(Certificate::End(EndAt::Differ {
        differ: 0,
        up: made(1),
        down: made(0),
    }));
    refused(&problem, &certificate);
    let at_once = Certificate::End(EndAt::Differ {
        differ: 0,
        up: stated(0),
        down: stated(1),
    });
    refused(&problem, &at_once);
}

#[test]
fn one_side_of_a_split_does_not_see_what_the_other_derived() {
    // The high side of the outer split derives its sum as fact 1. On the
    // low side fact 1 is `-t >= 0` of the inner split, which is not strict.
    let problem = two_parts_that_differ();
    let certificate = through_the_difference(zero_above_zero(made(1)));
    refused(&problem, &certificate);
}

// ---- each step reads its own sort -----------------------------------------------

#[test]
fn a_step_that_rounds_a_fact_with_a_rational_unknown_is_refused() {
    // 2p - 1 >= 0 and 1 - 2p >= 0 hold at p = 1/2. Rounded, they would be
    // p - 1 >= 0 and -p >= 0.
    let facts = vec![term(-1, &[(0, 2)]), term(1, &[(0, -2)])];
    let certificate = divide(
        stated(0),
        2,
        divide(stated(1), 2, add(&[made(0), made(1)], below_zero(made(2)))),
    );
    refused(&over_rationals(1, facts.clone(), &[]), &certificate);
    // Over integers the same facts have no solution, and the same
    // certificate says so.
    accepted(&over_integers(1, facts), &certificate);
}

#[test]
fn a_step_over_integers_does_not_read_a_strict_fact() {
    // -1 > 0, with no unknown.
    let problem = over_rationals(0, vec![term(-1, &[])], &[0]);
    refused(&problem, &add(&[stated(0)], below_zero(made(0))));
    refused(&problem, &divide(stated(0), 1, below_zero(made(0))));
    accepted(
        &problem,
        &sum(&[(stated(0), whole(1))], below_zero(made(0))),
    );
}

#[test]
fn a_step_over_rationals_does_not_read_a_fact_with_an_integer_unknown() {
    // -n - 1 >= 0, which no natural number meets.
    let problem = over_integers(1, vec![term(-1, &[(0, -1)])]);
    let nonnegative = FactRef::NonNegative(Unknown(0));
    let over_the_wrong_sort = sum(
        &[(stated(0), whole(1)), (nonnegative, whole(1))],
        below_zero(made(0)),
    );
    refused(&problem, &over_the_wrong_sort);
    accepted(
        &problem,
        &add(&[stated(0), nonnegative], below_zero(made(0))),
    );
}

#[test]
fn a_step_over_rationals_does_not_read_a_derived_fact_of_the_integer_sort() {
    // -1 >= 0, with no unknown: a fact of the problem, which a step of
    // either sort reads.
    let problem = over_integers(0, vec![term(-1, &[])]);
    accepted(
        &problem,
        &sum(&[(stated(0), whole(1))], below_zero(made(0))),
    );
    // The same fact derived by a step over integers is of the integer sort,
    // and has no unknown either.
    let through_a_derived_fact = add(
        &[stated(0)],
        sum(&[(made(0), whole(1))], below_zero(made(1))),
    );
    refused(&problem, &through_a_derived_fact);
}

#[test]
fn a_fact_a_step_does_not_read_is_refused_even_times_zero() {
    // -n - 1 >= 0 and -1 >= 0.
    let problem = over_integers(1, vec![term(-1, &[(0, -1)]), term(-1, &[])]);
    let unread = sum(
        &[(stated(1), whole(1)), (stated(0), whole(0))],
        below_zero(made(0)),
    );
    refused(&problem, &unread);
    let read = sum(&[(stated(1), whole(1))], below_zero(made(0)));
    accepted(&problem, &read);
}

#[test]
fn a_rational_unknown_has_no_fact_that_it_is_at_least_zero() {
    // -p - 1 >= 0 holds at p = -1.
    let problem = over_rationals(1, vec![term(-1, &[(0, -1)])], &[]);
    let nonnegative = FactRef::NonNegative(Unknown(0));
    refused(
        &problem,
        &sum(
            &[(stated(0), whole(1)), (nonnegative, whole(1))],
            below_zero(made(0)),
        ),
    );
    refused(
        &problem,
        &add(&[stated(0), nonnegative], below_zero(made(0))),
    );
}

/// An integer unknown `n`, a rational unknown `p`, and the fact `-1 >= 0`.
fn one_of_each_sort() -> Problem {
    Problem {
        unknowns: 2,
        rational: BTreeSet::from([Unknown(1)]),
        facts: vec![term(-1, &[])],
        ..Problem::new()
    }
}

#[test]
fn a_split_over_rationals_is_on_no_integer_unknown() {
    let problem = one_of_each_sort();
    let on = |unknown: u32| {
        cut(
            term(0, &[(unknown, 1)]),
            whole(0),
            below_zero(stated(0)),
            below_zero(stated(0)),
        )
    };
    accepted(&problem, &on(1));
    refused(&problem, &on(0));
}

#[test]
fn a_split_over_integers_is_on_no_rational_unknown() {
    let problem = one_of_each_sort();
    let on = |unknown: u32| {
        cut_whole(
            term(0, &[(unknown, 1)]),
            0,
            below_zero(stated(0)),
            below_zero(stated(0)),
        )
    };
    accepted(&problem, &on(0));
    refused(&problem, &on(1));
}

#[test]
fn a_split_over_rationals_adds_nothing_above_the_cut() {
    // 1 - 2p >= 0 and p > 0 hold at p = 1/2. Above a cut at zero the fact
    // is p > 0 and not p - 1 >= 0, so that side does not end.
    let problem = over_rationals(1, vec![term(1, &[(0, -2)]), term(0, &[(0, 1)])], &[1]);
    let certificate = cut(
        term(0, &[(0, 1)]),
        whole(0),
        // -p >= 0 and p > 0.
        sum(
            &[(made(0), whole(1)), (stated(1), whole(1))],
            zero_above_zero(made(1)),
        ),
        sum(
            &[(made(0), whole(2)), (stated(0), whole(1))],
            below_zero(made(1)),
        ),
    );
    refused(&problem, &certificate);
}

#[test]
fn a_split_over_rationals_cuts_at_a_fraction() {
    // 3p - 2 >= 0 and 1 - 2p >= 0: p is at least 2/3 and at most 1/2.
    let problem = over_rationals(1, vec![term(-2, &[(0, 3)]), term(1, &[(0, -2)])], &[]);
    let certificate = cut(
        term(0, &[(0, 1)]),
        ratio(3, 5),
        // 3/5 - p >= 0, three times, and 3p - 2 >= 0.
        sum(
            &[(made(0), whole(3)), (stated(0), whole(1))],
            below_zero(made(1)),
        ),
        // p - 3/5 > 0, twice, and 1 - 2p >= 0.
        sum(
            &[(made(0), whole(2)), (stated(1), whole(1))],
            below_zero(made(1)),
        ),
    );
    accepted(&problem, &certificate);
}

// ---- both sorts in one problem ----------------------------------------------------

#[test]
fn a_problem_holds_both_sorts_in_separate_facts() {
    // Over the integer n: n - 1 >= 0. Over the rational p: 2p - 1 >= 0 and
    // 1 - 3p > 0.
    let problem = Problem {
        unknowns: 2,
        rational: BTreeSet::from([Unknown(1)]),
        facts: vec![
            term(-1, &[(0, 1)]),
            term(-1, &[(1, 2)]),
            term(1, &[(1, -3)]),
        ],
        strict: BTreeSet::from([2]),
        ..Problem::new()
    };
    let certificate = cut_whole(
        term(0, &[(0, 1)]),
        0,
        // -n >= 0 and n - 1 >= 0.
        add(&[made(0), stated(0)], below_zero(made(1))),
        sum(
            &[(stated(1), ratio(1, 2)), (stated(2), ratio(1, 3))],
            below_zero(made(1)),
        ),
    );
    accepted(&problem, &certificate);
    // The fact of the split is of the integer sort, on both sides.
    let mixed = cut_whole(
        term(0, &[(0, 1)]),
        0,
        add(&[made(0), stated(0)], below_zero(made(1))),
        sum(
            &[
                (stated(1), ratio(1, 2)),
                (stated(2), ratio(1, 3)),
                (made(0), whole(1)),
            ],
            below_zero(made(1)),
        ),
    );
    refused(&problem, &mixed);
}

// ---- problems refused before any step ---------------------------------------------

/// The certificate that ends at fact 0, which is `-1 >= 0` in each problem
/// below: only the problem is at fault.
fn at_once() -> Certificate {
    below_zero(stated(0))
}

#[test]
fn a_fact_or_a_difference_of_both_sorts_is_no_problem() {
    let both = term(0, &[(0, 1), (1, -1)]);
    let fits = one_of_each_sort();
    accepted(&fits, &at_once());
    let fact = Problem {
        facts: vec![term(-1, &[]), both.clone()],
        ..one_of_each_sort()
    };
    unfit(&fact, &at_once());
    let differ = Problem {
        differ: vec![both],
        ..one_of_each_sort()
    };
    unfit(&differ, &at_once());
}

#[test]
fn a_strict_fact_over_an_integer_unknown_is_no_problem() {
    let facts = vec![term(-1, &[]), term(0, &[(0, 1)])];
    let strict = Problem {
        strict: BTreeSet::from([1]),
        ..over_integers(1, facts.clone())
    };
    unfit(&strict, &at_once());
    accepted(&over_integers(1, facts), &at_once());
}

#[test]
fn a_guarded_fact_with_a_rational_unknown_is_no_problem() {
    let guarded = |guard: Linear, then: Linear| Problem {
        guarded: vec![Guarded {
            guards: vec![guard],
            then: vec![then],
        }],
        ..one_of_each_sort()
    };
    let integer = term(0, &[(0, 1)]);
    let rational = term(0, &[(1, 1)]);
    accepted(&guarded(integer.clone(), integer.clone()), &at_once());
    unfit(&guarded(rational.clone(), integer.clone()), &at_once());
    unfit(&guarded(integer, rational), &at_once());
}

#[test]
fn a_term_over_an_unknown_the_problem_does_not_have_is_no_problem() {
    let problem = over_rationals(1, vec![term(-1, &[]), term(0, &[(1, 1)])], &[]);
    unfit(&problem, &at_once());
}

#[test]
fn a_sort_or_a_strictness_of_what_the_problem_does_not_have_is_no_problem() {
    let sort = Problem {
        rational: BTreeSet::from([Unknown(1)]),
        ..over_integers(1, vec![term(-1, &[])])
    };
    unfit(&sort, &at_once());
    let strict = Problem {
        strict: BTreeSet::from([1]),
        ..over_integers(1, vec![term(-1, &[])])
    };
    unfit(&strict, &at_once());
}
