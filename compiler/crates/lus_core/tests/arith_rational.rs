//! Decided arithmetic over rationals (`lang.md` 3.1): the second sort of
//! unknown, strict facts, and the steps of a certificate that never round.
//!
//! The problems are written by hand the way a goal over parts is read. A part
//! `p` is an unknown of the rational sort with the fact `p > 0`; `PartLe(p,
//! q)` is `q - p >= 0`, `PartLt(p, q)` is `q - p > 0`, an `Eq` is two facts,
//! and a fraction is cleared by its denominator: `p <= 1/2` is `1 - 2p >= 0`.
//! Each certificate is followed by the ways it can be cheated.

use std::collections::BTreeSet;

use lus_core::arith::certificate::{Certificate, CertificateError, EndAt, FactRef, check};
use lus_core::arith::linear::{BigInt, Linear, Unknown};
use lus_core::arith::problem::{Place, Problem};
use lus_core::arith::rational::Rational;
use lus_core::nat::BigUint;

/// A whole number.
fn int(value: i64) -> BigInt {
    BigInt::from(value)
}

/// The rational `numerator / denominator`.
fn ratio(numerator: i64, denominator: i64) -> Rational {
    match Rational::new(int(numerator), int(denominator)) {
        Some(rational) => rational,
        None => panic!("{numerator}/{denominator} has a denominator of zero"),
    }
}

/// The term `constant + sum of coefficient times unknown`.
fn lin(constant: i64, terms: &[(u32, i64)]) -> Linear {
    Linear::new(
        int(constant),
        terms
            .iter()
            .map(|(unknown, coefficient)| (Unknown(*unknown), int(*coefficient)))
            .collect(),
    )
}

/// `term >= 0`.
fn weak(term: Linear) -> (Linear, bool) {
    (term, false)
}

/// `term > 0`.
fn strict(term: Linear) -> (Linear, bool) {
    (term, true)
}

/// A problem whose unknowns are all rationals, from its facts and which of
/// them are strict.
fn parts(unknowns: u32, facts: Vec<(Linear, bool)>) -> Problem {
    let mut problem = Problem {
        unknowns,
        rational: (0..unknowns).map(Unknown).collect(),
        ..Problem::new()
    };
    for (index, (term, is_strict)) in facts.into_iter().enumerate() {
        problem.facts.push(term);
        if is_strict {
            problem.strict.insert(index as u32);
        }
    }
    problem
}

/// The sum of facts, each times a rational, and the rest of the proof.
fn sum(facts: &[(FactRef, Rational)], then: Certificate) -> Certificate {
    Certificate::AddRational {
        parts: facts.to_vec(),
        then: Box::new(then),
    }
}

/// The sum of facts, each times one.
fn sum_once(facts: &[FactRef], then: Certificate) -> Certificate {
    let once: Vec<(FactRef, Rational)> =
        facts.iter().map(|fact| (*fact, Rational::one())).collect();
    sum(&once, then)
}

/// A branch that ends at `0 < 0`.
fn not_positive(fact: FactRef) -> Certificate {
    Certificate::End(EndAt::NotPositive(fact))
}

/// A branch that ends at a constant below zero.
fn negative(fact: FactRef) -> Certificate {
    Certificate::End(EndAt::Negative(fact))
}

// ---- a sum that is strict ----------------------------------------------------

/// `p + q = 1`, `p > 0`, `q > 0`, and the negated goal `PartLt(p, 1)`, which
/// is `p >= 1`.
fn split_in_two() -> Problem {
    parts(
        2,
        vec![
            weak(lin(-1, &[(0, 1), (1, 1)])),
            weak(lin(1, &[(0, -1), (1, -1)])),
            strict(lin(0, &[(0, 1)])),
            strict(lin(0, &[(1, 1)])),
            weak(lin(-1, &[(0, 1)])),
        ],
    )
}

#[test]
fn a_part_of_a_whole_cut_in_two_is_below_one() {
    // `1 - p - q >= 0`, `q > 0` and `p - 1 >= 0` add up to `0 > 0`.
    let proof = sum_once(
        &[
            FactRef::Problem(1),
            FactRef::Problem(3),
            FactRef::Problem(4),
        ],
        not_positive(FactRef::Derived(0)),
    );
    assert_eq!(check(&split_in_two(), &proof), Ok(()));
}

#[test]
fn a_sum_with_no_strict_fact_in_it_does_not_end_at_zero() {
    // `p + q - 1 >= 0` and `1 - p - q >= 0` add up to `0 >= 0`, which holds.
    let proof = sum_once(
        &[FactRef::Problem(0), FactRef::Problem(1)],
        not_positive(FactRef::Derived(0)),
    );
    assert_eq!(
        check(&split_in_two(), &proof),
        Err(CertificateError::NotNegative { at: vec![0] })
    );
}

#[test]
fn a_strict_fact_times_zero_does_not_make_a_sum_strict() {
    // The same sum with `q > 0` named and multiplied by zero: nothing of it
    // is in the sum, and its strictness is not either.
    let proof = sum(
        &[
            (FactRef::Problem(0), Rational::one()),
            (FactRef::Problem(1), Rational::one()),
            (FactRef::Problem(3), Rational::zero()),
        ],
        not_positive(FactRef::Derived(0)),
    );
    assert_eq!(
        check(&split_in_two(), &proof),
        Err(CertificateError::NotNegative { at: vec![0] })
    );
}

#[test]
fn a_strict_fact_alone_does_not_end_a_branch_while_it_has_an_unknown() {
    let proof = not_positive(FactRef::Problem(2));
    assert_eq!(
        check(&split_in_two(), &proof),
        Err(CertificateError::NotNegative { at: Vec::new() })
    );
}

#[test]
fn a_part_above_zero_and_below_zero_is_refuted() {
    // `p > 0` and `-p > 0`.
    let problem = parts(
        1,
        vec![strict(lin(0, &[(0, 1)])), strict(lin(0, &[(0, -1)]))],
    );
    let proof = sum_once(
        &[FactRef::Problem(0), FactRef::Problem(1)],
        not_positive(FactRef::Derived(0)),
    );
    assert_eq!(check(&problem, &proof), Ok(()));
}

#[test]
fn two_parts_each_below_the_other_are_refuted() {
    // `q - p > 0` and `p - q > 0`.
    let problem = parts(
        2,
        vec![
            strict(lin(0, &[(0, -1), (1, 1)])),
            strict(lin(0, &[(0, 1), (1, -1)])),
        ],
    );
    let proof = sum_once(
        &[FactRef::Problem(0), FactRef::Problem(1)],
        not_positive(FactRef::Derived(0)),
    );
    assert_eq!(check(&problem, &proof), Ok(()));
}

// ---- multipliers that are fractions -------------------------------------------

/// `p >= 1/3` and `p <= 1/4`, each cleared of its denominator.
fn a_third_and_a_quarter() -> Problem {
    parts(1, vec![weak(lin(-1, &[(0, 3)])), weak(lin(1, &[(0, -4)]))])
}

#[test]
fn facts_are_multiplied_by_fractions() {
    // A third of `3p - 1 >= 0` and a quarter of `1 - 4p >= 0` add up to
    // `-1/12 >= 0`.
    let proof = sum(
        &[
            (FactRef::Problem(0), ratio(1, 3)),
            (FactRef::Problem(1), ratio(1, 4)),
        ],
        negative(FactRef::Derived(0)),
    );
    assert_eq!(check(&a_third_and_a_quarter(), &proof), Ok(()));
}

#[test]
fn multipliers_that_leave_the_unknown_in_are_refused() {
    // A half and a quarter: `p/2 - 1/4 >= 0` still names `p`.
    let proof = sum(
        &[
            (FactRef::Problem(0), ratio(1, 2)),
            (FactRef::Problem(1), ratio(1, 4)),
        ],
        negative(FactRef::Derived(0)),
    );
    assert_eq!(
        check(&a_third_and_a_quarter(), &proof),
        Err(CertificateError::NotNegative { at: vec![0] })
    );
}

#[test]
fn multipliers_that_give_a_constant_above_zero_are_refused() {
    // `p >= 1/4` and `p <= 1/3`, which a part meets: the same multipliers
    // give `1/12 >= 0`.
    let problem = parts(1, vec![weak(lin(-1, &[(0, 4)])), weak(lin(1, &[(0, -3)]))]);
    let proof = sum(
        &[
            (FactRef::Problem(0), ratio(1, 4)),
            (FactRef::Problem(1), ratio(1, 3)),
        ],
        negative(FactRef::Derived(0)),
    );
    assert!(problem.holds(&[ratio(1, 3)]));
    assert_eq!(
        check(&problem, &proof),
        Err(CertificateError::NotNegative { at: vec![0] })
    );
}

#[test]
fn a_multiplier_below_zero_is_refused() {
    // `p >= 1/3` times minus one would say `p <= 1/3`.
    let proof = sum(
        &[(FactRef::Problem(0), ratio(-1, 1))],
        negative(FactRef::Derived(0)),
    );
    assert_eq!(
        check(&a_third_and_a_quarter(), &proof),
        Err(CertificateError::NegativeMultiplier { at: Vec::new() })
    );
}

// ---- no rounding ---------------------------------------------------------------

/// `2p = 1`. Over whole numbers nothing meets it; a half does.
fn a_half() -> Problem {
    parts(1, vec![weak(lin(-1, &[(0, 2)])), weak(lin(1, &[(0, -2)]))])
}

#[test]
fn a_division_that_would_round_a_rational_is_refused() {
    // Over integers this is the proof that `2x = 1` has no solution: each
    // half divided by two, the constant rounded down, and the two added.
    let proof = Certificate::Divide {
        fact: FactRef::Problem(0),
        by: BigUint::from(2u32),
        then: Box::new(Certificate::Divide {
            fact: FactRef::Problem(1),
            by: BigUint::from(2u32),
            then: Box::new(Certificate::Add {
                parts: vec![
                    (FactRef::Derived(0), BigUint::from(1u32)),
                    (FactRef::Derived(1), BigUint::from(1u32)),
                ],
                then: Box::new(negative(FactRef::Derived(2))),
            }),
        }),
    };
    let problem = a_half();
    assert!(problem.holds(&[ratio(1, 2)]));
    assert_eq!(
        check(&problem, &proof),
        Err(CertificateError::WrongSort {
            at: Vec::new(),
            fact: FactRef::Problem(0),
        })
    );
    // The same certificate is a proof when the unknown is a whole number.
    let whole = Problem {
        rational: BTreeSet::new(),
        ..problem
    };
    assert_eq!(check(&whole, &proof), Ok(()));
}

#[test]
fn a_sum_over_rationals_is_not_divided_either() {
    // The sum is made by a step over rationals, so a step over integers does
    // not read it, whatever its coefficients are.
    let proof = sum_once(
        &[FactRef::Problem(0)],
        Certificate::Divide {
            fact: FactRef::Derived(0),
            by: BigUint::from(2u32),
            then: Box::new(negative(FactRef::Derived(1))),
        },
    );
    assert_eq!(
        check(&a_half(), &proof),
        Err(CertificateError::WrongSort {
            at: vec![0],
            fact: FactRef::Derived(0),
        })
    );
}

#[test]
fn a_rational_carries_no_bound_of_its_own() {
    // `p <= -1`. A natural number is at least zero and a rational is not:
    // that a part is above zero is a fact the problem states.
    let problem = parts(1, vec![weak(lin(-1, &[(0, -1)]))]);
    assert!(problem.holds(&[ratio(-1, 1)]));
    let proof = sum_once(
        &[FactRef::Problem(0), FactRef::NonNegative(Unknown(0))],
        negative(FactRef::Derived(0)),
    );
    assert_eq!(
        check(&problem, &proof),
        Err(CertificateError::WrongSort {
            at: Vec::new(),
            fact: FactRef::NonNegative(Unknown(0)),
        })
    );
}

#[test]
fn a_bound_a_rational_does_not_carry_pins_no_difference() {
    // `p <= 0` and `p != 0`. With `p >= 0` it would be pinned to zero, and
    // nothing says so.
    let mut problem = parts(1, vec![weak(lin(0, &[(0, -1)]))]);
    problem.differ.push(lin(0, &[(0, 1)]));
    assert!(problem.holds(&[ratio(-1, 1)]));
    let proof = Certificate::End(EndAt::Differ {
        differ: 0,
        up: FactRef::NonNegative(Unknown(0)),
        down: FactRef::Problem(0),
    });
    assert_eq!(
        check(&problem, &proof),
        Err(CertificateError::WrongSort {
            at: Vec::new(),
            fact: FactRef::NonNegative(Unknown(0)),
        })
    );
}

// ---- an equality between parts ---------------------------------------------------

/// `PartLe(p, q)` and `PartLe(q, p)`, and the negated goal `Eq(p, q)`, which
/// is a difference.
fn each_at_most_the_other() -> Problem {
    let mut problem = parts(
        2,
        vec![
            weak(lin(0, &[(0, -1), (1, 1)])),
            weak(lin(0, &[(0, 1), (1, -1)])),
        ],
    );
    problem.differ.push(lin(0, &[(0, 1), (1, -1)]));
    problem
}

#[test]
fn two_parts_each_at_most_the_other_are_equal() {
    let proof = Certificate::End(EndAt::Differ {
        differ: 0,
        up: FactRef::Problem(1),
        down: FactRef::Problem(0),
    });
    assert_eq!(check(&each_at_most_the_other(), &proof), Ok(()));
    let swapped = Certificate::End(EndAt::Differ {
        differ: 0,
        up: FactRef::Problem(0),
        down: FactRef::Problem(1),
    });
    assert_eq!(
        check(&each_at_most_the_other(), &swapped),
        Err(CertificateError::NotTheDiffer {
            at: Vec::new(),
            differ: 0,
        })
    );
}

#[test]
fn two_halves_sum_to_the_whole() {
    // `h` is the half of `p`, `2h = p`, and `s = h + h`. The negated goal is
    // `s != p`. Each side of it is a sum of two facts.
    let mut problem = parts(
        3,
        vec![
            weak(lin(0, &[(0, -1), (1, 2)])),
            weak(lin(0, &[(0, 1), (1, -2)])),
            weak(lin(0, &[(2, 1), (1, -2)])),
            weak(lin(0, &[(2, -1), (1, 2)])),
        ],
    );
    problem.differ.push(lin(0, &[(2, 1), (0, -1)]));
    let proof = sum_once(
        &[FactRef::Problem(2), FactRef::Problem(0)],
        sum_once(
            &[FactRef::Problem(3), FactRef::Problem(1)],
            Certificate::End(EndAt::Differ {
                differ: 0,
                up: FactRef::Derived(0),
                down: FactRef::Derived(1),
            }),
        ),
    );
    assert_eq!(check(&problem, &proof), Ok(()));
}

// ---- a split over rationals ------------------------------------------------------

/// `p != q` with `p <= q` and `q <= p`, cut in three: `p - q < 0`, then
/// `p - q > 0`, and the middle.
fn cut_in_three(middle: Certificate) -> Certificate {
    Certificate::SplitRational {
        term: lin(0, &[(0, -1), (1, 1)]),
        at: Rational::zero(),
        low: Box::new(Certificate::SplitRational {
            term: lin(0, &[(0, 1), (1, -1)]),
            at: Rational::zero(),
            low: Box::new(middle),
            // `p - q > 0` and `q - p >= 0`.
            high: Box::new(sum_once(
                &[FactRef::Derived(1), FactRef::Problem(0)],
                not_positive(FactRef::Derived(2)),
            )),
        }),
        // `q - p > 0` and `p - q >= 0`.
        high: Box::new(sum_once(
            &[FactRef::Derived(0), FactRef::Problem(1)],
            not_positive(FactRef::Derived(1)),
        )),
    }
}

#[test]
fn a_difference_is_cut_in_three_with_a_strict_side_each_way() {
    let proof = cut_in_three(Certificate::End(EndAt::Differ {
        differ: 0,
        up: FactRef::Derived(0),
        down: FactRef::Derived(1),
    }));
    assert_eq!(check(&each_at_most_the_other(), &proof), Ok(()));
}

#[test]
fn the_low_side_of_a_split_over_rationals_is_not_strict() {
    // The middle holds `p - q >= 0` and `q - p >= 0`, which add up to
    // `0 >= 0`: without the difference it is no contradiction.
    let proof = cut_in_three(sum_once(
        &[FactRef::Derived(0), FactRef::Derived(1)],
        not_positive(FactRef::Derived(2)),
    ));
    assert_eq!(
        check(&each_at_most_the_other(), &proof),
        Err(CertificateError::NotNegative { at: vec![0, 0, 0] })
    );
}

#[test]
fn a_split_over_rationals_cuts_at_a_fraction_and_adds_nothing_to_it() {
    // `0 < p` and `p < 1`, which a half meets. Over integers the high side
    // of a cut at zero is `p >= 1`, and that would refute it; over rationals
    // it is `p > 0`, and the branch does not end.
    let problem = parts(
        1,
        vec![strict(lin(0, &[(0, 1)])), strict(lin(1, &[(0, -1)]))],
    );
    assert!(problem.holds(&[ratio(1, 2)]));
    let low = sum_once(
        &[FactRef::Derived(0), FactRef::Problem(0)],
        not_positive(FactRef::Derived(1)),
    );
    let at_zero = Certificate::SplitRational {
        term: lin(0, &[(0, 1)]),
        at: Rational::zero(),
        low: Box::new(low.clone()),
        high: Box::new(sum_once(
            &[FactRef::Derived(0), FactRef::Problem(1)],
            negative(FactRef::Derived(1)),
        )),
    };
    assert_eq!(
        check(&problem, &at_zero),
        Err(CertificateError::NotNegative { at: vec![1, 0] })
    );
    // The split over integers is not read on a rational at all.
    let over_integers = Certificate::Split {
        term: lin(0, &[(0, 1)]),
        at: int(0),
        low: Box::new(low),
        high: Box::new(sum_once(
            &[FactRef::Derived(0), FactRef::Problem(1)],
            negative(FactRef::Derived(1)),
        )),
    };
    assert_eq!(
        check(&problem, &over_integers),
        Err(CertificateError::BadSplit { at: Vec::new() })
    );
    // A cut at two thirds leaves `2/3 - p >= 0` on the low side, which with
    // a quarter of `4p - 3 >= 0` is `-1/12 >= 0`. The high side is
    // `p - 2/3 > 0`, which can hold, so the split proves nothing.
    let above = parts(1, vec![weak(lin(-3, &[(0, 4)]))]);
    let at_two_thirds = Certificate::SplitRational {
        term: lin(0, &[(0, 1)]),
        at: ratio(2, 3),
        low: Box::new(sum(
            &[
                (FactRef::Derived(0), Rational::one()),
                (FactRef::Problem(0), ratio(1, 4)),
            ],
            negative(FactRef::Derived(1)),
        )),
        high: Box::new(negative(FactRef::Derived(0))),
    };
    assert_eq!(
        check(&above, &at_two_thirds),
        Err(CertificateError::NotNegative { at: vec![1] })
    );
}

// ---- the two sorts in one problem --------------------------------------------------

/// A natural number `n` with `n <= 3`, and a part `p` with `p > 0` and
/// `p <= 1`, which say nothing of each other.
fn both_sorts() -> Problem {
    let mut problem = Problem {
        unknowns: 2,
        rational: BTreeSet::from([Unknown(1)]),
        facts: vec![lin(3, &[(0, -1)]), lin(0, &[(1, 1)]), lin(1, &[(1, -1)])],
        ..Problem::new()
    };
    problem.strict.insert(1);
    problem
}

#[test]
fn a_product_of_two_parts_is_an_atom_like_any_other() {
    // `p`, `q` and `r`, which stands for `part_of(p, q)`. Nothing here says
    // what `r` is a product of: `r > 0`, `r <= p`, and the negated goal
    // `p <= 0` are facts about three unknowns.
    let problem = parts(
        3,
        vec![
            strict(lin(0, &[(2, 1)])),
            weak(lin(0, &[(0, 1), (2, -1)])),
            weak(lin(0, &[(0, -1)])),
        ],
    );
    let proof = sum_once(
        &[
            FactRef::Problem(0),
            FactRef::Problem(1),
            FactRef::Problem(2),
        ],
        not_positive(FactRef::Derived(0)),
    );
    assert_eq!(check(&problem, &proof), Ok(()));
    // The values of a solution are not multiplied either.
    let free = parts(3, vec![strict(lin(0, &[(2, 1)]))]);
    assert!(free.holds(&[ratio(1, 2), ratio(1, 2), ratio(1, 1)]));
}

#[test]
fn each_sort_is_refuted_by_its_own_steps() {
    // The negated goal `n >= 4` goes by a step over integers, and `p > 1` by
    // one over rationals.
    let mut integers = both_sorts();
    integers.facts.push(lin(-4, &[(0, 1)]));
    let proof = Certificate::Add {
        parts: vec![
            (FactRef::Problem(0), BigUint::from(1u32)),
            (FactRef::Problem(3), BigUint::from(1u32)),
        ],
        then: Box::new(negative(FactRef::Derived(0))),
    };
    assert_eq!(check(&integers, &proof), Ok(()));

    let mut rationals = both_sorts();
    rationals.facts.push(lin(-1, &[(1, 1)]));
    rationals.strict.insert(3);
    let proof = sum_once(
        &[FactRef::Problem(2), FactRef::Problem(3)],
        not_positive(FactRef::Derived(0)),
    );
    assert_eq!(check(&rationals, &proof), Ok(()));
}

#[test]
fn a_step_does_not_read_a_fact_of_the_other_sort() {
    let problem = both_sorts();
    let over_integers = Certificate::Add {
        parts: vec![(FactRef::Problem(2), BigUint::from(1u32))],
        then: Box::new(negative(FactRef::Derived(0))),
    };
    assert_eq!(
        check(&problem, &over_integers),
        Err(CertificateError::WrongSort {
            at: Vec::new(),
            fact: FactRef::Problem(2),
        })
    );
    let over_rationals = sum_once(&[FactRef::Problem(0)], negative(FactRef::Derived(0)));
    assert_eq!(
        check(&problem, &over_rationals),
        Err(CertificateError::WrongSort {
            at: Vec::new(),
            fact: FactRef::Problem(0),
        })
    );
    let split = Certificate::SplitRational {
        term: lin(0, &[(0, 1)]),
        at: Rational::zero(),
        low: Box::new(negative(FactRef::Derived(0))),
        high: Box::new(negative(FactRef::Derived(0))),
    };
    assert_eq!(
        check(&problem, &split),
        Err(CertificateError::BadSplit { at: Vec::new() })
    );
}

#[test]
fn a_fact_with_no_unknown_is_read_by_both_kinds_of_step() {
    // `-1 >= 0` is of no sort.
    let mut problem = both_sorts();
    problem.facts.push(lin(-1, &[]));
    let over_integers = Certificate::Add {
        parts: vec![(FactRef::Problem(3), BigUint::from(2u32))],
        then: Box::new(negative(FactRef::Derived(0))),
    };
    assert_eq!(check(&problem, &over_integers), Ok(()));
    let over_rationals = sum(
        &[(FactRef::Problem(3), ratio(1, 2))],
        negative(FactRef::Derived(0)),
    );
    assert_eq!(check(&problem, &over_rationals), Ok(()));
    assert_eq!(check(&problem, &negative(FactRef::Problem(3))), Ok(()));
}

#[test]
fn a_derived_fact_of_the_integer_sort_with_no_unknown_is_not_read_over_rationals() {
    // `-1 >= 0` again. A step over integers derives `-2 >= 0` from it, a fact
    // of the integer sort with no unknown. A step over rationals reads the
    // fact of the problem and not the derived one, which has the sort of the
    // step that derived it (`lang.md` 3.1).
    let mut problem = both_sorts();
    problem.facts.push(lin(-1, &[]));
    let derived_then = |then: Certificate| Certificate::Add {
        parts: vec![(FactRef::Problem(3), BigUint::from(2u32))],
        then: Box::new(then),
    };
    let over_rationals = derived_then(sum_once(
        &[FactRef::Derived(0)],
        negative(FactRef::Derived(1)),
    ));
    assert_eq!(
        check(&problem, &over_rationals),
        Err(CertificateError::WrongSort {
            at: vec![0],
            fact: FactRef::Derived(0),
        })
    );
    // It is refused where it is multiplied by zero too.
    let by_zero = derived_then(sum(
        &[(FactRef::Derived(0), Rational::zero())],
        negative(FactRef::Problem(3)),
    ));
    assert_eq!(
        check(&problem, &by_zero),
        Err(CertificateError::WrongSort {
            at: vec![0],
            fact: FactRef::Derived(0),
        })
    );
    // `0 >= 0` from a sum of nothing over integers is refused the same way,
    // and the one from a sum of nothing over rationals is read.
    let nothing = Certificate::Add {
        parts: Vec::new(),
        then: Box::new(sum_once(
            &[FactRef::Derived(0)],
            negative(FactRef::Problem(3)),
        )),
    };
    assert_eq!(
        check(&problem, &nothing),
        Err(CertificateError::WrongSort {
            at: vec![0],
            fact: FactRef::Derived(0),
        })
    );
    let nothing = sum_once(
        &[],
        sum_once(&[FactRef::Derived(0)], negative(FactRef::Problem(3))),
    );
    assert_eq!(check(&problem, &nothing), Ok(()));
    // An end reads a fact of either sort, so the derived fact still ends a
    // branch.
    assert_eq!(
        check(&problem, &derived_then(negative(FactRef::Derived(0)))),
        Ok(())
    );
}

#[test]
fn a_fact_over_both_sorts_is_refused_before_the_certificate() {
    // `p <= n`, a part against a natural number.
    let mut problem = both_sorts();
    problem.facts.push(lin(0, &[(0, 1), (1, -1)]));
    assert_eq!(problem.check(), Err(Place::Fact(3)));
    assert_eq!(
        check(&problem, &negative(FactRef::Problem(3))),
        Err(CertificateError::BadProblem(Place::Fact(3)))
    );
}

#[test]
fn nothing_on_a_grid_solves_the_problems_that_were_proved() {
    // A certificate says a problem has no solution at all. A grid of
    // fractions cannot show that, but it catches a problem written down
    // wrong, which would make the proofs above prove nothing.
    let grid: Vec<Rational> = (-8..=8).map(|numerator| ratio(numerator, 4)).collect();
    let mut proved = vec![split_in_two(), a_third_and_a_quarter()];
    proved.push(each_at_most_the_other());
    for problem in proved {
        let mut all: Vec<Vec<Rational>> = vec![Vec::new()];
        for _ in 0..problem.unknowns {
            all = all
                .iter()
                .flat_map(|values| {
                    grid.iter().map(|value| {
                        let mut one = values.clone();
                        one.push(value.clone());
                        one
                    })
                })
                .collect();
        }
        for values in all {
            assert!(!problem.holds(&values), "{values:?} solves {problem:?}");
        }
    }
}
