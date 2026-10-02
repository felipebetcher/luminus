//! Decided arithmetic (`lang.md` 3.1): linear terms, problems, and the
//! certificates that show a problem has no solution.
//!
//! The certificates here are written by hand, step by step, the way the
//! checker has to read them. They stand for the four steps of 3.1 and for the
//! two readings that feed them: a truncated `sub`, and a `Not(Eq(Nat, a, b))`.
//! Each one is followed by the ways it can be cheated, because the checker is
//! trusted and refusing is the whole of its job.

use lus_core::arith::certificate::{Certificate, CertificateError, EndAt, FactRef, check};
use lus_core::arith::linear::{BigInt, Linear, Unknown, gcd};
use lus_core::arith::problem::{Guarded, Place, Problem};
use lus_core::arith::rational::Rational;
use lus_core::error::MAX_DEPTH;
use lus_core::nat::BigUint;

/// A whole number.
fn int(value: i64) -> BigInt {
    BigInt::from(value)
}

/// A natural number.
fn nat(value: u64) -> BigUint {
    BigUint::from(value)
}

/// An assignment of natural numbers, one for each unknown.
fn whole(values: &[u64]) -> Vec<Rational> {
    values
        .iter()
        .map(|value| Rational::from(nat(*value)))
        .collect()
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

/// A branch that ends at a fact with no unknown and a constant below zero.
fn negative(fact: FactRef) -> Box<Certificate> {
    Box::new(Certificate::End(EndAt::Negative(fact)))
}

/// The sum of facts, each times one.
fn add_once(facts: &[FactRef], then: Box<Certificate>) -> Box<Certificate> {
    Box::new(Certificate::Add {
        parts: facts.iter().map(|fact| (*fact, nat(1))).collect(),
        then,
    })
}

// ---- linear terms ----------------------------------------------------------

#[test]
fn a_term_is_normalized_when_it_is_built() {
    let term = lin(5, &[(3, 2), (1, -1), (3, -2), (0, 4)]);
    assert_eq!(term.terms, lin(0, &[(0, 4), (1, -1)]).terms);
    assert_eq!(term.constant, int(5));
    assert!(term.is_normal());
    assert_eq!(term.last_unknown(), Some(Unknown(1)));
    assert_eq!(lin(5, &[]).last_unknown(), None);
}

#[test]
fn a_term_written_by_hand_out_of_shape_is_not_normal() {
    // The fields are public, so a term can be put together without the
    // constructor that sorts and folds.
    let zero = Linear {
        constant: int(0),
        terms: vec![(Unknown(0), int(0))],
    };
    let repeated = Linear {
        constant: int(0),
        terms: vec![(Unknown(0), int(1)), (Unknown(0), int(2))],
    };
    let unsorted = Linear {
        constant: int(0),
        terms: vec![(Unknown(1), int(1)), (Unknown(0), int(2))],
    };
    assert!(!zero.is_normal());
    assert!(!repeated.is_normal());
    assert!(!unsorted.is_normal());
    assert!(lin(0, &[(0, 2), (1, 1)]).is_normal());
}

#[test]
fn terms_add_and_scale() {
    let left = lin(1, &[(0, 2), (1, 3)]);
    let right = lin(-4, &[(1, -3), (2, 1)]);
    assert_eq!(left.add(&right), lin(-3, &[(0, 2), (2, 1)]));
    assert_eq!(left.scale(&nat(3)), lin(3, &[(0, 6), (1, 9)]));
    assert_eq!(left.scale(&nat(0)), Linear::zero());
    assert_eq!(left.negate(), lin(-1, &[(0, -2), (1, -3)]));
}

#[test]
fn a_term_is_evaluated_under_an_assignment() {
    let term = lin(-5, &[(0, 2), (2, -1)]);
    assert_eq!(term.evaluate(&[nat(4), nat(9), nat(1)]), Some(int(2)));
    // The assignment gives no value to unknown 2.
    assert_eq!(term.evaluate(&[nat(4), nat(9)]), None);
}

#[test]
fn the_gcd_of_the_coefficients_leaves_the_constant_out() {
    assert_eq!(lin(7, &[(0, 6), (1, -9)]).gcd(), nat(3));
    assert_eq!(lin(7, &[(0, 5)]).gcd(), nat(5));
    assert_eq!(lin(7, &[]).gcd(), nat(0));
    assert_eq!(gcd(&nat(12), &nat(18)), nat(6));
}

#[test]
fn dividing_rounds_the_constant_down_and_refuses_a_non_factor() {
    let term = lin(-1, &[(0, 2), (1, -4)]);
    assert_eq!(term.divide(&nat(2)), Some(lin(-1, &[(0, 1), (1, -2)])));
    assert_eq!(lin(5, &[(0, 2)]).divide(&nat(2)), Some(lin(2, &[(0, 1)])));
    assert_eq!(lin(1, &[(0, 3)]).divide(&nat(2)), None);
    assert_eq!(term.divide(&nat(0)), None);
}

// ---- problems --------------------------------------------------------------

#[test]
fn a_problem_says_which_assignments_solve_it() {
    // `a >= b`, `a != b`, and `d = 0` when `a < b`.
    let problem = Problem {
        unknowns: 3,
        facts: vec![lin(0, &[(0, 1), (1, -1)])],
        differ: vec![lin(0, &[(0, 1), (1, -1)])],
        guarded: vec![Guarded {
            guard: lin(-1, &[(0, -1), (1, 1)]),
            then: vec![lin(0, &[(2, -1)])],
        }],
        ..Problem::new()
    };
    assert_eq!(problem.check(), Ok(()));
    assert!(problem.holds(&whole(&[3, 1, 7])));
    // `a == b` breaks the difference.
    assert!(!problem.holds(&whole(&[3, 3, 7])));
    // `a < b` breaks the first fact.
    assert!(!problem.holds(&whole(&[0, 1, 0])));
    // An assignment that leaves an unknown out is no solution.
    assert!(!problem.holds(&whole(&[3, 1])));
}

#[test]
fn a_guard_that_does_not_hold_carries_nothing() {
    // `d = 0` when `a < b`, with `a >= b`: `d` is free.
    let problem = Problem {
        unknowns: 3,
        guarded: vec![Guarded {
            guard: lin(-1, &[(0, -1), (1, 1)]),
            then: vec![lin(0, &[(2, -1)])],
        }],
        ..Problem::new()
    };
    assert!(problem.holds(&whole(&[5, 1, 9])));
    assert!(!problem.holds(&whole(&[1, 5, 9])));
    assert!(problem.holds(&whole(&[1, 5, 0])));
}

#[test]
fn a_problem_whose_term_does_not_fit_is_refused_before_the_certificate() {
    let problem = Problem {
        unknowns: 1,
        facts: vec![lin(0, &[(4, 1)])],
        ..Problem::new()
    };
    let answer = check(
        &problem,
        &Certificate::End(EndAt::Negative(FactRef::Problem(0))),
    );
    assert_eq!(answer, Err(CertificateError::BadProblem(Place::Fact(0))));
}

#[test]
fn every_kind_of_term_of_a_problem_is_checked() {
    let past = lin(0, &[(4, 1)]);
    let differ = Problem {
        unknowns: 1,
        differ: vec![lin(0, &[(0, 1)]), past.clone()],
        ..Problem::new()
    };
    assert_eq!(differ.check(), Err(Place::Differ(1)));
    let guard = Problem {
        unknowns: 1,
        guarded: vec![Guarded {
            guard: past,
            then: Vec::new(),
        }],
        ..Problem::new()
    };
    assert_eq!(guard.check(), Err(Place::Guard(0)));
}

#[test]
fn a_term_written_by_hand_out_of_shape_does_not_pass_a_problem() {
    // Two terms that mean the same thing have to compare equal, or a `Use`
    // and an `End` on a difference could be met by a term written another
    // way, so a term that is not in normal form is refused here.
    for terms in [
        vec![(Unknown(0), int(0))],
        vec![(Unknown(0), int(1)), (Unknown(0), int(2))],
        vec![(Unknown(1), int(1)), (Unknown(0), int(2))],
    ] {
        let problem = Problem {
            unknowns: 2,
            facts: vec![Linear {
                constant: int(0),
                terms,
            }],
            ..Problem::new()
        };
        assert_eq!(problem.check(), Err(Place::Fact(0)));
    }
}

#[test]
fn the_very_last_unknown_a_number_can_name_is_still_past_the_end() {
    // The largest unknown is compared with the count and never counted up to
    // it, so a term over `u32::MAX` cannot slip past by wrapping around.
    let problem = Problem {
        unknowns: u32::MAX,
        facts: vec![Linear::unknown(Unknown(u32::MAX))],
        ..Problem::new()
    };
    assert_eq!(problem.check(), Err(Place::Fact(0)));
    let problem = Problem {
        unknowns: u32::MAX,
        facts: vec![Linear::unknown(Unknown(u32::MAX - 1))],
        ..Problem::new()
    };
    assert_eq!(problem.check(), Ok(()));
}

// ---- `a <= b` and `b <= c` give `a <= c` -----------------------------------

/// `a <= b`, `b <= c`, and the negated goal `a > c`, over `a`, `b`, `c`.
fn chain() -> Problem {
    Problem {
        unknowns: 3,
        facts: vec![
            lin(0, &[(0, -1), (1, 1)]),
            lin(0, &[(1, -1), (2, 1)]),
            lin(-1, &[(0, 1), (2, -1)]),
        ],
        ..Problem::new()
    }
}

#[test]
fn adding_the_two_bounds_and_the_negated_goal_gives_minus_one() {
    let sum = add_once(
        &[
            FactRef::Problem(0),
            FactRef::Problem(1),
            FactRef::Problem(2),
        ],
        negative(FactRef::Derived(0)),
    );
    assert_eq!(check(&chain(), &sum), Ok(()));
}

#[test]
fn a_fact_that_the_problem_does_not_have_is_refused() {
    let out = add_once(&[FactRef::Problem(9)], negative(FactRef::Derived(0)));
    assert_eq!(
        check(&chain(), &out),
        Err(CertificateError::NoFact {
            at: vec![],
            fact: FactRef::Problem(9),
        })
    );
}

#[test]
fn an_unknown_the_problem_does_not_have_carries_no_fact() {
    let out = add_once(
        &[FactRef::NonNegative(Unknown(7))],
        negative(FactRef::Derived(0)),
    );
    assert_eq!(
        check(&chain(), &out),
        Err(CertificateError::NoFact {
            at: vec![],
            fact: FactRef::NonNegative(Unknown(7)),
        })
    );
}

#[test]
fn a_derived_fact_that_was_never_made_is_refused() {
    let out = add_once(&[FactRef::Problem(0)], negative(FactRef::Derived(4)));
    assert_eq!(
        check(&chain(), &out),
        Err(CertificateError::NoFact {
            at: vec![0],
            fact: FactRef::Derived(4),
        })
    );
}

#[test]
fn a_branch_that_ends_at_a_fact_which_can_hold_is_refused() {
    // `b - a >= 0` has an unknown, so it is no contradiction.
    let out = Certificate::End(EndAt::Negative(FactRef::Problem(0)));
    assert_eq!(
        check(&chain(), &out),
        Err(CertificateError::NotNegative { at: vec![] })
    );
    // `x >= 0` is built in for every unknown and can always hold.
    let out = Certificate::End(EndAt::Negative(FactRef::NonNegative(Unknown(0))));
    assert_eq!(
        check(&chain(), &out),
        Err(CertificateError::NotNegative { at: vec![] })
    );
    // A constant that is not below zero is no contradiction either.
    let out = add_once(&[], negative(FactRef::Derived(0)));
    assert_eq!(
        check(&chain(), &out),
        Err(CertificateError::NotNegative { at: vec![0] })
    );
}

// ---- integers of either sign ------------------------------------------------

/// `x < y`, `y < z`, and the negated goal `x >= z`, over three integers of
/// either sign. An unknown is never below zero, so each integer is two
/// unknowns, the first less the second: `x` is `0` and `1`, `y` is `2` and
/// `3`, `z` is `4` and `5`.
fn signed_chain() -> Problem {
    Problem {
        unknowns: 6,
        facts: vec![
            lin(-1, &[(0, -1), (1, 1), (2, 1), (3, -1)]),
            lin(-1, &[(2, -1), (3, 1), (4, 1), (5, -1)]),
            lin(0, &[(0, 1), (1, -1), (4, -1), (5, 1)]),
        ],
        ..Problem::new()
    }
}

#[test]
fn a_strict_order_of_integers_of_either_sign_is_transitive() {
    let sum = add_once(
        &[
            FactRef::Problem(0),
            FactRef::Problem(1),
            FactRef::Problem(2),
        ],
        negative(FactRef::Derived(0)),
    );
    assert_eq!(check(&signed_chain(), &sum), Ok(()));
    // No `x >= 0` was used: the proof says nothing of the sign of a side.
    // With the middle fact left out the two that remain can hold together.
    let short = add_once(
        &[FactRef::Problem(0), FactRef::Problem(2)],
        negative(FactRef::Derived(0)),
    );
    assert_eq!(
        check(&signed_chain(), &short),
        Err(CertificateError::NotNegative { at: vec![0] })
    );
}

/// The sum of two integers of a signed type of 8 bits against a bound. Each
/// integer is its unknown less 128, so `x >= 0` of the unknown is the lowest
/// value of the type, and the fact `255 - x >= 0` is the highest.
fn signed_sum(negated_goal: Linear) -> Problem {
    Problem {
        unknowns: 2,
        facts: vec![negated_goal, lin(255, &[(0, -1)]), lin(255, &[(1, -1)])],
        ..Problem::new()
    }
}

#[test]
fn a_sum_of_two_signed_bytes_is_at_least_twice_the_lowest_value() {
    // `-256 <= a + b` negated is `a + b <= -257`, which is `-u - v - 1 >= 0`.
    let problem = signed_sum(lin(-1, &[(0, -1), (1, -1)]));
    let sum = add_once(
        &[
            FactRef::Problem(0),
            FactRef::NonNegative(Unknown(0)),
            FactRef::NonNegative(Unknown(1)),
        ],
        negative(FactRef::Derived(0)),
    );
    assert_eq!(check(&problem, &sum), Ok(()));
}

#[test]
fn a_sum_of_two_signed_bytes_that_does_not_fit_a_byte_has_no_proof() {
    // `a + b < 128` negated is `a + b - 128 >= 0`, which is `u + v - 384 >= 0`.
    let problem = signed_sum(lin(-384, &[(0, 1), (1, 1)]));
    // 127 and 127 solve it, so it is a counterexample and not a proof.
    assert!(problem.holds(&whole(&[255, 255])));
    assert!(!problem.holds(&whole(&[255, 128])));
    let sum = add_once(
        &[
            FactRef::Problem(0),
            FactRef::Problem(1),
            FactRef::Problem(2),
        ],
        negative(FactRef::Derived(0)),
    );
    assert_eq!(
        check(&problem, &sum),
        Err(CertificateError::NotNegative { at: vec![0] })
    );
}

// ---- `2x = 2y + 1` ---------------------------------------------------------

/// The equality `2x = 2y + 1`, read as two facts. It has no solution in whole
/// numbers, and only the rounding of `Divide` shows it.
fn odd() -> Problem {
    Problem {
        unknowns: 2,
        facts: vec![lin(-1, &[(0, 2), (1, -2)]), lin(1, &[(0, -2), (1, 2)])],
        ..Problem::new()
    }
}

#[test]
fn dividing_the_two_halves_of_an_odd_equality_refutes_it() {
    // `2x - 2y - 1 >= 0` divided by two is `x - y - 1 >= 0`: the constant is
    // rounded down, which is where the parity is lost and the proof is found.
    let proof = Certificate::Divide {
        fact: FactRef::Problem(0),
        by: nat(2),
        then: Box::new(Certificate::Divide {
            fact: FactRef::Problem(1),
            by: nat(2),
            then: add_once(
                &[FactRef::Derived(0), FactRef::Derived(1)],
                negative(FactRef::Derived(2)),
            ),
        }),
    };
    assert_eq!(check(&odd(), &proof), Ok(()));
}

#[test]
fn a_division_by_a_number_that_is_no_common_factor_is_refused() {
    let proof = Certificate::Divide {
        fact: FactRef::Problem(0),
        by: nat(4),
        then: negative(FactRef::Derived(0)),
    };
    assert_eq!(
        check(&odd(), &proof),
        Err(CertificateError::NotAFactor {
            at: vec![],
            by: nat(4),
        })
    );
    let proof = Certificate::Divide {
        fact: FactRef::Problem(0),
        by: nat(0),
        then: negative(FactRef::Derived(0)),
    };
    assert_eq!(
        check(&odd(), &proof),
        Err(CertificateError::NotAFactor {
            at: vec![],
            by: nat(0),
        })
    );
}

// ---- a truncated `sub` -----------------------------------------------------

/// `d = sub(a, b)` over `a`, `b`, `d`, with the negated goal `d > a`.
///
/// `sub` truncates, so it is an unknown with two guarded facts
/// (`lang.md` 3.1): `d = a - b` when `a >= b`, and `d = 0` when `a < b`.
fn truncated() -> Problem {
    Problem {
        unknowns: 3,
        facts: vec![lin(-1, &[(0, -1), (2, 1)])],
        guarded: vec![
            Guarded {
                guard: lin(0, &[(0, 1), (1, -1)]),
                then: vec![
                    lin(0, &[(0, -1), (1, 1), (2, 1)]),
                    lin(0, &[(0, 1), (1, -1), (2, -1)]),
                ],
            },
            Guarded {
                guard: lin(-1, &[(0, -1), (1, 1)]),
                then: vec![lin(0, &[(2, -1)])],
            },
        ],
        ..Problem::new()
    }
}

/// The low side of the split below: `a < b`, so `d = 0`, and `d > a` would
/// need `a < 0`.
fn truncated_low() -> Box<Certificate> {
    Box::new(Certificate::Use {
        guarded: 1,
        guard: FactRef::Derived(0),
        then: add_once(
            &[
                FactRef::Problem(0),
                FactRef::Derived(1),
                FactRef::NonNegative(Unknown(0)),
            ],
            negative(FactRef::Derived(2)),
        ),
    })
}

/// The proof that `sub(a, b) <= a`: split at the guard, and use one guarded
/// fact on each side.
fn truncated_proof() -> Certificate {
    Certificate::Split {
        term: lin(0, &[(0, 1), (1, -1)]),
        at: int(-1),
        low: truncated_low(),
        // `a >= b`, so `d = a - b`, and `d > a` needs `b < 0`.
        high: Box::new(Certificate::Use {
            guarded: 0,
            guard: FactRef::Derived(0),
            then: add_once(
                &[
                    FactRef::Problem(0),
                    FactRef::Derived(2),
                    FactRef::NonNegative(Unknown(1)),
                ],
                negative(FactRef::Derived(3)),
            ),
        }),
    }
}

#[test]
fn both_cases_of_a_truncated_sub_are_used_under_one_split() {
    assert_eq!(check(&truncated(), &truncated_proof()), Ok(()));
}

#[test]
fn a_use_whose_fact_is_not_the_guard_is_refused() {
    // `d > a` is a fact of the problem, but it is not the guard `a >= b`.
    let proof = Certificate::Use {
        guarded: 0,
        guard: FactRef::Problem(0),
        then: negative(FactRef::Derived(0)),
    };
    assert_eq!(
        check(&truncated(), &proof),
        Err(CertificateError::NotTheGuard {
            at: vec![],
            guarded: 0,
        })
    );
    // The high side of a split at the guard is `a >= b`, which is the guard
    // of the first guarded fact and not of the second.
    let proof = Certificate::Split {
        term: lin(0, &[(0, 1), (1, -1)]),
        at: int(-1),
        low: truncated_low(),
        high: Box::new(Certificate::Use {
            guarded: 1,
            guard: FactRef::Derived(0),
            then: negative(FactRef::Derived(1)),
        }),
    };
    assert_eq!(
        check(&truncated(), &proof),
        Err(CertificateError::NotTheGuard {
            at: vec![1],
            guarded: 1,
        })
    );
}

#[test]
fn a_use_whose_fact_only_implies_the_guard_is_refused() {
    // `a - b - 1 >= 0` is stronger than the guard `a - b >= 0`, so the guard
    // does hold. The step is still refused: it has to name the guard itself,
    // term for term, and a step that adds the missing `1` first is what a
    // proof of this shape looks like.
    let problem = Problem {
        unknowns: 2,
        facts: vec![lin(-1, &[(0, 1), (1, -1)])],
        guarded: vec![Guarded {
            guard: lin(0, &[(0, 1), (1, -1)]),
            then: vec![lin(-1, &[])],
        }],
        ..Problem::new()
    };
    let proof = Certificate::Use {
        guarded: 0,
        guard: FactRef::Problem(0),
        then: negative(FactRef::Derived(0)),
    };
    assert_eq!(
        check(&problem, &proof),
        Err(CertificateError::NotTheGuard {
            at: vec![],
            guarded: 0,
        })
    );
    // Splitting at the guard puts the guard itself in hand, and then the same
    // guarded fact goes through.
    let proof = Certificate::Split {
        term: lin(0, &[(0, 1), (1, -1)]),
        at: int(-1),
        low: add_once(
            &[FactRef::Derived(0), FactRef::Problem(0)],
            negative(FactRef::Derived(1)),
        ),
        high: Box::new(Certificate::Use {
            guarded: 0,
            guard: FactRef::Derived(0),
            then: negative(FactRef::Derived(1)),
        }),
    };
    assert_eq!(check(&problem, &proof), Ok(()));
}

#[test]
fn a_use_of_a_guarded_fact_the_problem_does_not_have_is_refused() {
    let proof = Certificate::Use {
        guarded: 5,
        guard: FactRef::Problem(0),
        then: negative(FactRef::Derived(0)),
    };
    assert_eq!(
        check(&truncated(), &proof),
        Err(CertificateError::NoStatement { at: vec![] })
    );
}

#[test]
fn a_split_whose_one_branch_proves_nothing_is_refused() {
    // The low side is taken, the high side ends at a fact that can hold.
    let proof = Certificate::Split {
        term: lin(0, &[(0, 1), (1, -1)]),
        at: int(-1),
        low: truncated_low(),
        high: negative(FactRef::Derived(0)),
    };
    assert_eq!(
        check(&truncated(), &proof),
        Err(CertificateError::NotNegative { at: vec![1] })
    );
}

#[test]
fn a_split_on_a_term_the_problem_cannot_read_is_refused() {
    let proof = Certificate::Split {
        term: lin(0, &[(8, 1)]),
        at: int(0),
        low: negative(FactRef::Derived(0)),
        high: negative(FactRef::Derived(0)),
    };
    assert_eq!(
        check(&truncated(), &proof),
        Err(CertificateError::BadSplit { at: vec![] })
    );
}

#[test]
fn one_side_of_a_split_does_not_see_what_the_other_derived() {
    // The high side makes a second derived fact; the low side has only the
    // one the split gave it, so `Derived(1)` is out of range there.
    let proof = Certificate::Split {
        term: lin(0, &[(0, 1), (1, -1)]),
        at: int(-1),
        low: negative(FactRef::Derived(1)),
        high: add_once(&[FactRef::Problem(0)], negative(FactRef::Derived(1))),
    };
    assert_eq!(
        check(&truncated(), &proof),
        Err(CertificateError::NoFact {
            at: vec![0],
            fact: FactRef::Derived(1),
        })
    );
}

// ---- a difference ----------------------------------------------------------

/// `a - b` is even, lies between `-1` and `1`, and is not zero. Over `a`, `b`
/// and `k`, with `a - b = 2k`.
///
/// `a != b` is what the `no` branch of `==` leaves behind (`lang.md` 3.1), and
/// only the middle of a three-way split meets it.
fn difference() -> Problem {
    Problem {
        unknowns: 3,
        facts: vec![
            lin(1, &[(0, 1), (1, -1)]),
            lin(1, &[(0, -1), (1, 1)]),
            lin(0, &[(0, -1), (1, 1), (2, 2)]),
            lin(0, &[(0, 1), (1, -1), (2, -2)]),
        ],
        differ: vec![lin(0, &[(0, 1), (1, -1)])],
        ..Problem::new()
    }
}

#[test]
fn the_middle_of_a_three_way_split_ends_at_the_difference() {
    let term = lin(0, &[(0, 1), (1, -1)]);
    let proof = Certificate::Split {
        term: term.clone(),
        at: int(-1),
        // `a - b <= -1`, against `a - b = 2k` and `k >= 0`.
        low: Box::new(Certificate::Add {
            parts: vec![
                (FactRef::Derived(0), nat(1)),
                (FactRef::Problem(3), nat(1)),
                (FactRef::NonNegative(Unknown(2)), nat(2)),
            ],
            then: negative(FactRef::Derived(1)),
        }),
        high: Box::new(Certificate::Split {
            term,
            at: int(0),
            // `a - b <= 0` and `a - b >= 0`, so `a - b = 0`, against `a != b`.
            low: Box::new(Certificate::End(EndAt::Differ {
                differ: 0,
                up: FactRef::Derived(0),
                down: FactRef::Derived(1),
            })),
            // `a - b >= 1`, against `a - b = 2k` and `a - b <= 1`.
            high: add_once(
                &[FactRef::Derived(1), FactRef::Problem(2)],
                Box::new(Certificate::Divide {
                    fact: FactRef::Derived(2),
                    by: nat(2),
                    then: Box::new(Certificate::Add {
                        parts: vec![
                            (FactRef::Derived(3), nat(2)),
                            (FactRef::Problem(3), nat(1)),
                            (FactRef::Problem(1), nat(1)),
                        ],
                        then: negative(FactRef::Derived(4)),
                    }),
                }),
            ),
        }),
    };
    assert_eq!(check(&difference(), &proof), Ok(()));
}

#[test]
fn a_difference_the_problem_does_not_have_is_refused() {
    let proof = Certificate::End(EndAt::Differ {
        differ: 3,
        up: FactRef::Problem(0),
        down: FactRef::Problem(1),
    });
    assert_eq!(
        check(&difference(), &proof),
        Err(CertificateError::NoStatement { at: vec![] })
    );
}

#[test]
fn two_facts_that_do_not_pin_the_difference_to_zero_are_refused() {
    // `a - b + 1 >= 0` and `-a + b + 1 >= 0` leave `a - b` in `-1 .. 1`.
    let proof = Certificate::End(EndAt::Differ {
        differ: 0,
        up: FactRef::Problem(0),
        down: FactRef::Problem(1),
    });
    assert_eq!(
        check(&difference(), &proof),
        Err(CertificateError::NotTheDiffer {
            at: vec![],
            differ: 0,
        })
    );
}

#[test]
fn a_difference_needs_both_halves_and_not_one_twice() {
    let proof = Certificate::Split {
        term: lin(0, &[(0, 1), (1, -1)]),
        at: int(0),
        low: Box::new(Certificate::End(EndAt::Differ {
            differ: 0,
            up: FactRef::Derived(0),
            down: FactRef::Derived(0),
        })),
        high: negative(FactRef::Derived(0)),
    };
    assert_eq!(
        check(&difference(), &proof),
        Err(CertificateError::NotTheDiffer {
            at: vec![0],
            differ: 0,
        })
    );
}

// ---- the problems that were proved -----------------------------------------

/// Every assignment of values up to `top`, one number for each unknown.
fn assignments(unknowns: u32, top: u64) -> Vec<Vec<Rational>> {
    let mut all = vec![Vec::new()];
    for _ in 0..unknowns {
        let mut next = Vec::new();
        for values in &all {
            for value in 0..=top {
                let mut one = values.clone();
                one.push(Rational::from(nat(value)));
                next.push(one);
            }
        }
        all = next;
    }
    all
}

#[test]
fn nothing_small_solves_the_problems_that_were_proved() {
    // A certificate says a problem has no solution at all. Searching small
    // numbers cannot show that, but it catches a problem written down wrong,
    // which would make the proofs above prove nothing.
    for problem in [chain(), odd(), truncated(), difference()] {
        for values in assignments(problem.unknowns, 6) {
            assert!(!problem.holds(&values), "{values:?} solves {problem:?}");
        }
    }
}

// ---- depth -----------------------------------------------------------------

/// A chain of `steps` sums of nothing, ending at a fact that can hold. The
/// chain is built from the inside out, so building it does not recurse.
fn chain_of(steps: u32) -> Certificate {
    let mut proof = Certificate::End(EndAt::Negative(FactRef::Problem(0)));
    for _ in 0..steps {
        proof = Certificate::Add {
            parts: Vec::new(),
            then: Box::new(proof),
        };
    }
    proof
}

/// A problem whose one fact is `-1 >= 0`, so any branch of it can end.
fn already_false() -> Problem {
    Problem {
        unknowns: 1,
        facts: vec![lin(-1, &[])],
        ..Problem::new()
    }
}

/// `splits` splits on the same term, each one under the low side of the one
/// before. Built from the inside out, so building it does not recurse.
fn splits_of(splits: u32) -> Certificate {
    let mut proof = Certificate::End(EndAt::Negative(FactRef::Problem(0)));
    for _ in 0..splits {
        proof = Certificate::Split {
            term: lin(0, &[(0, 1)]),
            at: int(0),
            low: Box::new(proof),
            high: negative(FactRef::Problem(0)),
        };
    }
    proof
}

#[test]
fn a_deep_chain_of_splits_costs_its_depth_and_not_its_square() {
    // Each side of a split starts from the facts derived above it. Those are
    // shared by the whole walk and cut back when a side ends, so a chain of
    // nine thousand splits holds nine thousand facts and not forty million.
    let problem = already_false();
    let (answer, spent) = lus_testkit::with_big_stack(|| {
        let proof = splits_of(9_000);
        let started = std::time::Instant::now();
        let answer = check(&problem, &proof);
        (answer, started.elapsed())
    });
    assert_eq!(answer, Ok(()));
    assert!(spent < std::time::Duration::from_secs(1), "took {spent:?}");
}

#[test]
fn the_high_side_of_a_split_does_not_see_what_the_low_side_derived() {
    // The low side is read first and derives a second fact; the high side is
    // read after it and has only the one the split gave it.
    let proof = Certificate::Split {
        term: lin(0, &[(0, 1)]),
        at: int(0),
        low: add_once(&[FactRef::Problem(0)], negative(FactRef::Derived(1))),
        high: negative(FactRef::Derived(1)),
    };
    assert_eq!(
        check(&already_false(), &proof),
        Err(CertificateError::NoFact {
            at: vec![1],
            fact: FactRef::Derived(1),
        })
    );
}

#[test]
fn a_certificate_nested_past_the_limit_is_an_error_and_not_a_crash() {
    let problem = Problem {
        unknowns: 0,
        facts: vec![lin(-1, &[])],
        ..Problem::new()
    };
    // Reading the chain never recurses, but dropping it does, so this runs on
    // a stack of its own.
    let (deep, shallow) = lus_testkit::with_big_stack(|| {
        let deep = check(&problem, &chain_of(MAX_DEPTH.saturating_add(20))).err();
        let shallow = check(&problem, &chain_of(MAX_DEPTH.saturating_sub(1)));
        (deep, shallow)
    });
    assert_eq!(
        deep,
        Some(CertificateError::TooDeep {
            at: vec![0; MAX_DEPTH as usize + 1],
        })
    );
    assert_eq!(shallow, Ok(()));
}
