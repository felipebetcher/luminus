//! The search over decided arithmetic (`lang.md` 3.1): a certificate, or a
//! counterexample, and never a third answer.
//!
//! The problems here are written by hand the way the checker reads them:
//! `NaturalLessOrEqual(a, b)` is `b - a >= 0`, `NaturalLess(a, b)` is `b - a - 1 >= 0`, `Not(NaturalLessOrEqual(a, b))`
//! is `a - b - 1 >= 0`, an `Equal(Natural, a, b)` is two facts, and a truncated `truncated_difference`
//! is an unknown with two guarded facts.
//!
//! Every answer is read back: a proof goes through the trusted checker again,
//! and a counterexample through `Problem::holds`.

use lus_core::nat::BigUint;
use lus_decide::omega::{
    BUDGET, Decided, Decision, Solved, decide, decide_remembering, decide_within,
};
use lus_kernel::certificate::check;
use lus_term::arith::certificate::Certificate;
use lus_term::arith::linear::{BigInt, Linear, Unknown};
use lus_term::arith::problem::{Guarded, Problem};
use lus_term::arith::rational::Rational;

// ---- writing a problem down -------------------------------------------------

/// A whole number.
fn int(value: i64) -> BigInt {
    BigInt::from(value)
}

/// A natural number.
fn nat(value: u64) -> BigUint {
    BigUint::from(value)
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

/// The term `constant + sum of coefficient times unknown`, with a constant
/// that does not fit in a machine word.
fn wide(constant: BigInt, terms: &[(u32, i64)]) -> Linear {
    Linear::new(
        constant,
        terms
            .iter()
            .map(|(unknown, coefficient)| (Unknown(*unknown), int(*coefficient)))
            .collect(),
    )
}

/// `2^64`, which is `pow2_64` of `fixed_integers.lus`.
fn pow2_64() -> BigInt {
    BigInt::from(1u128 << 64)
}

/// `NaturalLess(natural(x), pow2_64)`, the fact every atom `natural(x)` carries
/// (`lang.md` 3.1, "Built in").
fn bound(unknown: u32) -> Linear {
    wide(pow2_64() - 1u32, &[(unknown, -1)])
}

/// `d = truncated_difference(a, b)`: the two guarded facts of `lang.md` 3.1. `truncated_difference` truncates,
/// so `d = a - b` holds only when `a >= b`, and `d = 0` on the other side.
fn truncated(d: u32, a: u32, b: u32) -> [Guarded; 2] {
    [
        Guarded {
            guards: vec![lin(0, &[(a, 1), (b, -1)])],
            then: vec![
                lin(0, &[(d, 1), (a, -1), (b, 1)]),
                lin(0, &[(d, -1), (a, 1), (b, -1)]),
            ],
        },
        Guarded {
            guards: vec![lin(-1, &[(a, -1), (b, 1)])],
            then: vec![lin(0, &[(d, -1)])],
        },
    ]
}

/// The certificate, or the name of what came instead.
fn proved(problem: &Problem) {
    match decide(problem, &[]) {
        Decision::Proved(certificate) => {
            assert_eq!(check(problem, &certificate), Ok(()), "{problem:?}");
        }
        Decision::Counterexample(values) => {
            panic!("expected a proof, found the solution {values:?} of {problem:?}");
        }
        Decision::Undecided(values) => panic!("not decided: {values:?}"),
        Decision::Fault(why) => panic!("the search failed on {problem:?}: {why}"),
    }
}

/// Natural numbers as the values of an assignment.
fn whole(values: &[BigUint]) -> Vec<Rational> {
    values.iter().cloned().map(Rational::from).collect()
}

/// The counterexample, which has to be a solution. Every unknown here is of
/// the integer sort, so each value is a natural number.
fn counterexample(problem: &Problem) -> Vec<BigUint> {
    match decide(problem, &[]) {
        Decision::Counterexample(values) => {
            assert!(
                problem.holds(&values),
                "{values:?} is no solution of {problem:?}"
            );
            values
                .iter()
                .map(|value| match value.natural() {
                    Some(natural) => natural,
                    None => panic!("{value} is no natural number in {problem:?}"),
                })
                .collect()
        }
        Decision::Proved(_) => panic!("expected a counterexample of {problem:?}"),
        Decision::Undecided(values) => panic!("not decided: {values:?}"),
        Decision::Fault(why) => panic!("the search failed on {problem:?}: {why}"),
    }
}

// ---- a goal of `array_list.lus` -----------------------------------------------------

#[test]
fn every_capacity_is_at_least_zero() {
    // `NaturalLessOrEqual(0, natural(capacity))` of `array_list.lus`, negated: `0 - natural(capacity) - 1 >= 0`. It is
    // the fact every unknown carries that refutes it (`lang.md` 3.1).
    let problem = Problem {
        unknowns: 1,
        facts: vec![lin(-1, &[(0, -1)]), bound(0)],
        ..Problem::new()
    };
    proved(&problem);
}

#[test]
fn a_vector_that_is_not_full_has_room() {
    // `NaturalLess(natural(count), natural(capacity))` under `NaturalLessOrEqual(natural(count), natural(capacity))` and
    // `Not(Equal(Natural, natural(count), natural(capacity)))`, which is what the `no` branch of
    // `==` leaves behind. It takes the split in three and `End::Differ`.
    let problem = Problem {
        unknowns: 2,
        facts: vec![lin(0, &[(1, 1), (0, -1)]), lin(0, &[(0, 1), (1, -1)])],
        differ: vec![lin(0, &[(0, 1), (1, -1)])],
        ..Problem::new()
    };
    proved(&problem);
}

// ---- problems with a real solution and no whole one --------------------------

#[test]
fn an_odd_multiple_of_two_is_refused() {
    // `2x = 2y + 1`: only the rounding of `Divide` shows it.
    let problem = Problem {
        unknowns: 2,
        facts: vec![lin(-1, &[(0, 2), (1, -2)]), lin(1, &[(0, -2), (1, 2)])],
        ..Problem::new()
    };
    proved(&problem);
}

#[test]
fn a_gap_of_three_that_holds_no_multiple_of_three_is_refused() {
    // `4 <= 3x - 3y <= 5`. There is a real solution and no whole one.
    let problem = Problem {
        unknowns: 2,
        facts: vec![lin(-4, &[(0, 3), (1, -3)]), lin(5, &[(0, -3), (1, 3)])],
        ..Problem::new()
    };
    proved(&problem);
}

#[test]
fn an_elimination_that_is_not_exact_still_finds_its_solution() {
    // `2x >= y`, `3x <= y + 1`, `y >= 1`, `y <= 2`. The dark shadow is empty
    // and the real shadow is not, so the answer is behind the splinters:
    // `y = 2`, `x = 1`.
    let problem = Problem {
        unknowns: 2,
        facts: vec![
            lin(0, &[(0, 2), (1, -1)]),
            lin(1, &[(0, -3), (1, 1)]),
            lin(-1, &[(1, 1)]),
            lin(2, &[(1, -1)]),
        ],
        ..Problem::new()
    };
    let values = counterexample(&problem);
    assert_eq!(values, vec![nat(1), nat(2)]);
}

#[test]
fn an_elimination_that_is_not_exact_is_refuted_where_it_must_be() {
    // The same with `y = 1`, where nothing fits: `2x >= 1` and `3x <= 2`.
    let problem = Problem {
        unknowns: 2,
        facts: vec![
            lin(0, &[(0, 2), (1, -1)]),
            lin(1, &[(0, -3), (1, 1)]),
            lin(-1, &[(1, 1)]),
            lin(1, &[(1, -1)]),
        ],
        ..Problem::new()
    };
    proved(&problem);
}

// ---- atoms with no upper bound -----------------------------------------------

#[test]
fn a_chain_of_bounds_over_atoms_that_have_no_top_is_proved() {
    // `a <= b`, `b <= c`, `c <= d`, and the negated goal `a > d`. Nothing here
    // bounds any atom from above, which is why the search has to be complete
    // over unbounded unknowns (`lang.md` 3.1).
    let problem = Problem {
        unknowns: 4,
        facts: vec![
            lin(0, &[(0, -1), (1, 1)]),
            lin(0, &[(1, -1), (2, 1)]),
            lin(0, &[(2, -1), (3, 1)]),
            lin(-1, &[(0, 1), (3, -1)]),
        ],
        ..Problem::new()
    };
    proved(&problem);
}

/// Three hypotheses over unknowns 2 and 3 that no search of ours settles:
/// `2000x - 1999y` between three and five pins its unknown to more values
/// than the search will try.
fn beyond_the_search() -> Vec<Linear> {
    vec![
        lin(-3, &[(2, 2000), (3, -1999)]),
        lin(5, &[(2, -2000), (3, 1999)]),
        lin(0, &[(2, 1), (3, -1)]),
    ]
}

#[test]
fn hypotheses_the_search_cannot_settle_do_not_sink_the_goal() {
    // The goal is `a <= c` from `a <= b` and `b <= c`, over unknowns 0 and 1;
    // beside it stand hypotheses over other unknowns that the search gives up
    // on. They share no unknown with the goal, so they cannot break it
    // (`lang.md` 3.1) and the goal is proved all the same.
    let mut facts = vec![lin(0, &[(0, -1), (1, 1)]), lin(-1, &[(0, 1), (1, -1)])];
    facts.extend(beyond_the_search());
    let problem = Problem {
        unknowns: 4,
        facts,
        ..Problem::new()
    };
    // Fact 1 is the negated goal.
    match decide(&problem, &[1]) {
        Decision::Proved(certificate) => {
            assert_eq!(check(&problem, &certificate), Ok(()));
        }
        other => panic!("expected a proof, found {other:?}"),
    }
    // With no word on where the goal is, the larger part answers first, and
    // that is the one the search gives up on.
    assert!(matches!(decide(&problem, &[]), Decision::Fault(_)));
}

#[test]
fn a_counterexample_of_the_goal_reports_what_was_set_aside() {
    // The goal holds, so it has a counterexample; the hypotheses set aside
    // were never settled, and that is what the answer says.
    let mut facts = vec![lin(0, &[(0, -1), (1, 1)])];
    facts.extend(beyond_the_search());
    let problem = Problem {
        unknowns: 4,
        facts,
        ..Problem::new()
    };
    assert!(matches!(decide(&problem, &[0]), Decision::Fault(_)));
}

#[test]
fn hypotheses_that_share_no_unknown_are_read_on_their_own() {
    // The goal is about `a` and `b`; the contradiction is among `c` and `d`,
    // which share no unknown with it. The search still finds it.
    let problem = Problem {
        unknowns: 4,
        facts: vec![
            lin(0, &[(0, -1), (1, 1)]),
            lin(0, &[(2, 1), (3, -1)]),
            lin(-1, &[(2, -1), (3, 1)]),
            lin(-1, &[(0, 1), (1, -1)]),
        ],
        ..Problem::new()
    };
    proved(&problem);
}

#[test]
fn a_component_found_to_have_a_solution_is_not_searched_again() {
    // The goal `a <= b` does not hold; beside it, `c <= d <= c + 5` and
    // `c <= 7` share no unknown with it and have a solution. The search
    // keeps that component, and the answer is the one a search with
    // nothing kept gives.
    let goal_and_one = vec![
        lin(0, &[(0, -1), (1, 1)]),
        lin(0, &[(2, -1), (3, 1)]),
        lin(5, &[(2, 1), (3, -1)]),
        lin(7, &[(2, -1)]),
    ];
    let problem = Problem {
        unknowns: 4,
        facts: goal_and_one.clone(),
        ..Problem::new()
    };
    let mut solved = Solved::default();
    let first = decide_remembering(&problem, &[0], BUDGET, &mut solved);
    assert_eq!(first, decide(&problem, &[0]));
    assert!(matches!(first, Decision::Counterexample(_)), "{first:?}");
    assert_eq!(solved.len(), 1);
    // A later hole: the same component, and a contradiction in a third one,
    // `e <= f` and `f < e`. The kept component has more facts, so its turn
    // comes first and it is not searched; the contradiction still proves
    // the goal.
    let mut facts = goal_and_one;
    facts.extend([lin(0, &[(4, -1), (5, 1)]), lin(-1, &[(4, 1), (5, -1)])]);
    let later = Problem {
        unknowns: 6,
        facts,
        ..Problem::new()
    };
    let again = decide_remembering(&later, &[0], BUDGET, &mut solved);
    assert_eq!(again, decide(&later, &[0]));
    match again {
        Decision::Proved(certificate) => assert_eq!(check(&later, &certificate), Ok(())),
        other => panic!("expected a proof, found {other:?}"),
    }
    assert_eq!(solved.len(), 1);
}

#[test]
fn a_problem_asked_again_is_answered_as_it_was() {
    // `a <= b` does not hold, and `c <= d`, `d < c` is a contradiction. Each
    // is asked twice; the second answer of each is the first one, and the
    // budget is part of what is asked.
    let open = Problem {
        unknowns: 2,
        facts: vec![lin(0, &[(0, -1), (1, 1)])],
        ..Problem::new()
    };
    let refuted = Problem {
        unknowns: 2,
        facts: vec![lin(0, &[(0, -1), (1, 1)]), lin(-1, &[(0, 1), (1, -1)])],
        ..Problem::new()
    };
    let mut decided = Decided::default();
    let mut solved = Solved::default();
    for problem in [&open, &refuted, &open, &refuted] {
        let found = decided.decide(problem, &[0], BUDGET, &mut solved);
        assert_eq!(found, decide(problem, &[0]));
    }
    assert_eq!(decided.len(), 2);
    let small = decided.decide(&open, &[0], 1, &mut solved);
    assert_eq!(small, decide_within(&open, &[0], 1));
    assert_eq!(decided.len(), 3);
}

// ---- a chain of `truncated_difference` ---------------------------------------------------------

/// `d1 = truncated_difference(a, b1)`, `d2 = truncated_difference(d1, b2)`, up to `steps` of them. Unknown 0 is
/// `a`, 1 to `steps` are what is taken off, and the rests follow. The last
/// rest is the unknown `2 * steps`.
fn chain(steps: u32) -> Vec<Guarded> {
    let mut guarded = truncated(steps + 1, 0, 1).to_vec();
    for step in 1..steps {
        guarded.extend(truncated(steps + 1 + step, steps + step, 1 + step));
    }
    guarded
}

#[test]
fn a_chain_of_five_truncated_subtractions_can_stand_still() {
    // The goal `d5 < a` does not hold: taking zero off five times leaves the
    // first number alone.
    let problem = Problem {
        unknowns: 11,
        facts: vec![lin(0, &[(10, 1), (0, -1)])],
        guarded: chain(5),
        ..Problem::new()
    };
    counterexample(&problem);
}

#[test]
fn a_chain_of_two_hundred_truncated_subtractions_is_still_proved() {
    // Each `truncated_difference` in play is a case of its own, so a branch of this proof is
    // two hundred splits deep. Nothing counts the facts a branch derives, so a
    // chain this long is a proof and not a third answer. The work grows as the
    // cube of the chain, where splitting every `truncated_difference` would double it at each
    // link: the proof fits in four times the cube of its length.
    let links: u64 = 200;
    let problem = Problem {
        unknowns: 401,
        facts: vec![lin(-1, &[(400, 1), (0, -1)])],
        guarded: chain(200),
        ..Problem::new()
    };
    match decide_within(&problem, &[], 4 * links.pow(3)) {
        Decision::Proved(certificate) => {
            assert_eq!(check(&problem, &certificate), Ok(()), "{problem:?}");
        }
        other => panic!("expected a proof within the budget, found {other:?}"),
    }
}

// ---- equalities ---------------------------------------------------------------

#[test]
fn an_equality_with_a_coefficient_of_one_is_substituted_away() {
    // `x = y + 3`, `y <= 2`, and the negated goal `x > 5`.
    let problem = Problem {
        unknowns: 2,
        facts: vec![
            lin(-3, &[(0, 1), (1, -1)]),
            lin(3, &[(0, -1), (1, 1)]),
            lin(2, &[(1, -1)]),
            lin(-6, &[(0, 1)]),
        ],
        ..Problem::new()
    };
    proved(&problem);
}

#[test]
fn an_equality_with_no_coefficient_of_one_goes_by_mod_hat() {
    // `3x = 2y` and `y = 1`, so `3x = 2`, which no whole number meets.
    let problem = Problem {
        unknowns: 2,
        facts: vec![
            lin(0, &[(0, 3), (1, -2)]),
            lin(0, &[(0, -3), (1, 2)]),
            lin(-1, &[(1, 1)]),
            lin(1, &[(1, -1)]),
        ],
        ..Problem::new()
    };
    proved(&problem);
}

#[test]
fn an_equality_with_no_coefficient_of_one_that_holds_is_solved() {
    // `3x = 2y` by itself: zero and zero.
    let problem = Problem {
        unknowns: 2,
        facts: vec![lin(0, &[(0, 3), (1, -2)]), lin(0, &[(0, -3), (1, 2)])],
        ..Problem::new()
    };
    assert_eq!(counterexample(&problem), vec![nat(0), nat(0)]);
}

#[test]
fn an_equality_that_no_natural_number_meets_is_refuted() {
    // `3x + 5y = 7`. Over whole numbers `x = 4, y = -1` meets it, so nothing
    // but the sign of the unknowns refutes it, and the divisibility that is
    // left when one unknown goes is what `mod hat` carries.
    let problem = Problem {
        unknowns: 2,
        facts: vec![lin(-7, &[(0, 3), (1, 5)]), lin(7, &[(0, -3), (1, -5)])],
        ..Problem::new()
    };
    proved(&problem);
    // The proof is one straight line over `x` and `y`, though the search made
    // two unknowns of its own on the way. It is the rounding of `Divide` that
    // carries the divisibility those unknowns stood for: `3x + 6y - 7 >= 0`
    // over three and `-5x - 10y + 14 >= 0` over five add up to minus one.
    // That the certificate names no unknown but the problem's is what `check`
    // says by accepting it, since it reads every term against the problem.
    let Decision::Proved(certificate) = decide(&problem, &[]) else {
        panic!("expected a proof");
    };
    let mut divisors: Vec<BigUint> = Vec::new();
    let mut step = &certificate;
    loop {
        step = match step {
            Certificate::Add { then, .. } => then,
            Certificate::Divide { by, then, .. } => {
                divisors.push(by.clone());
                then
            }
            Certificate::Use { then, .. } => then,
            Certificate::Multiply { .. } => panic!("no product to multiply: {certificate:?}"),
            Certificate::Split { .. } => panic!("no case to split on: {certificate:?}"),
            Certificate::AddRational { .. } | Certificate::SplitRational { .. } => {
                panic!("no rational unknown to step over: {certificate:?}")
            }
            Certificate::End(_) => break,
        };
    }
    assert!(divisors.contains(&nat(3)), "{certificate:?}");
    assert!(divisors.contains(&nat(5)), "{certificate:?}");
}

#[test]
fn a_narrow_pair_of_inequalities_finds_its_solution() {
    // `31x - 29y >= 1` and `31x - 29y <= 7`. The pin a splinter leaves is an
    // equality with no coefficient of one, and without `mod hat` the walk
    // back has no whole value for the unknown it pins.
    let problem = Problem {
        unknowns: 2,
        facts: vec![lin(-1, &[(0, 31), (1, -29)]), lin(7, &[(0, -31), (1, 29)])],
        ..Problem::new()
    };
    counterexample(&problem);
}

#[test]
fn a_bound_with_a_large_coefficient_is_still_searched() {
    // `50x - 7y` between three and forty. Pugh's range belongs to the bound
    // it comes from, so two bounds that each pin a few dozen values are still
    // a search and not a third answer.
    let problem = Problem {
        unknowns: 2,
        facts: vec![lin(-3, &[(0, 50), (1, -7)]), lin(40, &[(0, -50), (1, 7)])],
        ..Problem::new()
    };
    match decide(&problem, &[]) {
        Decision::Proved(certificate) => {
            assert_eq!(check(&problem, &certificate), Ok(()));
        }
        Decision::Counterexample(values) => assert!(problem.holds(&values)),
        Decision::Undecided(values) => panic!("not decided: {values:?}"),
        Decision::Fault(why) => panic!("the search failed: {why}"),
    }
}

// ---- statements with no unknown ------------------------------------------------

#[test]
fn a_problem_with_nothing_in_it_is_solved_by_nothing() {
    let problem = Problem::new();
    assert_eq!(decide(&problem, &[]), Decision::Counterexample(Vec::new()));
}

#[test]
fn a_fact_that_is_already_false_is_refuted_on_its_own() {
    let problem = Problem {
        unknowns: 2,
        facts: vec![lin(0, &[(0, 1), (1, -1)]), lin(-1, &[])],
        ..Problem::new()
    };
    proved(&problem);
}

#[test]
fn a_difference_that_is_zero_whatever_the_unknowns_are_is_refuted() {
    // `Not(Equal(Natural, a, a))` reads as `0 != 0`, which nothing meets.
    let problem = Problem {
        unknowns: 1,
        differ: vec![lin(0, &[])],
        ..Problem::new()
    };
    proved(&problem);
}

// ---- many small problems against a search over small numbers -------------------

/// A stream of numbers from a fixed seed, so the problems below are the same
/// on every run.
struct Seed(u64);

impl Seed {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 17
    }

    /// A number from `low` to `high`, both ends taken.
    fn between(&mut self, low: i64, high: i64) -> i64 {
        let width = (high - low + 1) as u64;
        low + (self.next() % width) as i64
    }
}

/// A small problem: up to four unknowns, coefficients from -3 to 3, constants
/// from -6 to 6, and, often enough to matter, an equality whose coefficients
/// reach six, two differences, and a chain of truncated `truncated_difference`s whose guards
/// read one another.
fn small(seed: &mut Seed) -> Problem {
    let unknowns = seed.between(1, 4) as u32;
    let term = |seed: &mut Seed, width: i64| {
        let terms: Vec<(u32, i64)> = (0..unknowns)
            .map(|unknown| (unknown, seed.between(-width, width)))
            .collect();
        lin(seed.between(-6, 6), &terms)
    };
    let mut facts: Vec<Linear> = (0..seed.between(1, 4)).map(|_| term(seed, 3)).collect();
    // An equality with no coefficient of one is what needs `mod hat`, and a
    // term drawn on its own is almost never the negation of another.
    if seed.between(0, 2) == 0 {
        let pinned = term(seed, 6);
        facts.push(pinned.negate());
        facts.push(pinned);
    }
    let differ: Vec<Linear> = (0..seed.between(0, 2)).map(|_| term(seed, 3)).collect();
    // A chain: the rest of the first `truncated_difference` is what the second takes from.
    let guarded = if unknowns >= 3 && seed.between(0, 2) == 0 {
        let mut chain = truncated(2, 0, 1).to_vec();
        if unknowns >= 4 {
            chain.extend(truncated(3, 2, 0));
        }
        chain
    } else {
        Vec::new()
    };
    Problem {
        unknowns,
        facts,
        differ,
        guarded,
        ..Problem::new()
    }
}

/// The first solution with every unknown at most `top`, or `None`.
fn small_solution(problem: &Problem, top: u64) -> Option<Vec<BigUint>> {
    let mut values = vec![BigUint::ZERO; problem.unknowns as usize];
    loop {
        if problem.holds(&whole(&values)) {
            return Some(values);
        }
        let mut at = 0;
        loop {
            match values.get_mut(at) {
                None => return None,
                Some(slot) if *slot < nat(top) => {
                    *slot += 1u32;
                    break;
                }
                Some(slot) => {
                    *slot = BigUint::ZERO;
                    at += 1;
                }
            }
        }
    }
}

#[test]
fn small_problems_agree_with_a_search_over_small_numbers() {
    let mut seed = Seed(0x005e_ed0f_0e9a_u64);
    for round in 0..5_000 {
        let problem = small(&mut seed);
        assert_eq!(problem.check(), Ok(()), "round {round}: {problem:?}");
        let answer = decide(&problem, &[]);
        match (&answer, small_solution(&problem, 6)) {
            (Decision::Proved(certificate), found) => {
                assert_eq!(found, None, "round {round}: {problem:?} has {found:?}");
                assert_eq!(check(&problem, certificate), Ok(()), "round {round}");
            }
            (Decision::Counterexample(values), _) => {
                assert!(problem.holds(values), "round {round}: {problem:?}");
            }
            (Decision::Undecided(values), _) => panic!("not decided: {values:?}"),
            (Decision::Fault(why), _) => panic!("round {round}: {problem:?} failed: {why}"),
        }
    }
}

#[test]
fn small_problems_give_the_same_answer_twice() {
    let mut seed = Seed(0x0dd5_eed1);
    for _ in 0..200 {
        let problem = small(&mut seed);
        assert_eq!(decide(&problem, &[]), decide(&problem, &[]));
    }
}
