//! The search over rationals (`lang.md` 3.1): the second sort of unknown,
//! which is what a part is.
//!
//! The problems are written by hand the way a goal over parts is read. A part
//! `p` is an unknown of the rational sort with the fact `p > 0`; `PartLe(p,
//! q)` is `q - p >= 0`, `PartLt(p, q)` is `q - p > 0`, an `Eq` is two facts
//! and its negation a difference, and a fraction is cleared by its
//! denominator: `p <= 1/2` is `1 - 2p >= 0`.
//!
//! Every answer is read back: a proof goes through the trusted checker again,
//! and a counterexample through `Problem::holds`.

use std::collections::BTreeSet;

use lus_core::arith::certificate::{Certificate, EndAt, check};
use lus_core::arith::linear::{BigInt, Linear, Unknown};
use lus_core::arith::problem::{Guarded, Place, Problem};
use lus_core::arith::rational::Rational;
use lus_decide::omega::{Decision, decide};

// ---- writing a problem down -------------------------------------------------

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

/// `p > 0`, the fact every part carries (`lang.md` 3.1, "Built in"). It is a
/// fact of the problem and nothing the sort has.
fn part(unknown: u32) -> (Linear, bool) {
    strict(lin(0, &[(unknown, 1)]))
}

/// `left = right` as its two facts.
fn same(left: &Linear, right: &Linear) -> [(Linear, bool); 2] {
    let difference = left.add(&right.negate());
    [weak(difference.clone()), weak(difference.negate())]
}

/// Adds facts to a problem, each strict or not.
fn state(problem: &mut Problem, facts: impl IntoIterator<Item = (Linear, bool)>) {
    for (term, is_strict) in facts {
        if is_strict {
            problem.strict.insert(problem.facts.len() as u32);
        }
        problem.facts.push(term);
    }
}

/// A problem whose unknowns are all rationals.
fn parts(unknowns: u32, facts: Vec<(Linear, bool)>) -> Problem {
    let mut problem = Problem {
        unknowns,
        rational: (0..unknowns).map(Unknown).collect(),
        ..Problem::new()
    };
    state(&mut problem, facts);
    problem
}

/// The certificate, or the name of what came instead.
fn proved(problem: &Problem) -> Certificate {
    match decide(problem, &[]) {
        Decision::Proved(certificate) => {
            assert_eq!(check(problem, &certificate), Ok(()), "{problem:?}");
            certificate
        }
        Decision::Counterexample(values) => {
            panic!("expected a proof, found the solution {values:?} of {problem:?}");
        }
        Decision::Fault(why) => panic!("the search failed on {problem:?}: {why}"),
    }
}

/// The counterexample, which has to be a solution.
fn counterexample(problem: &Problem) -> Vec<Rational> {
    match decide(problem, &[]) {
        Decision::Counterexample(values) => {
            assert!(
                problem.holds(&values),
                "{values:?} is no solution of {problem:?}"
            );
            values
        }
        Decision::Proved(_) => panic!("expected a counterexample of {problem:?}"),
        Decision::Fault(why) => panic!("the search failed on {problem:?}: {why}"),
    }
}

/// The values the way an error shows them.
fn shown(values: &[Rational]) -> Vec<String> {
    values.iter().map(Rational::to_string).collect()
}

// ---- goals over parts ----------------------------------------------------------

#[test]
fn a_part_of_a_whole_cut_in_two_is_below_one() {
    // `PartLt(p, 1)` under `Eq(part_sum(p, q), 1)`, negated: `p >= 1`.
    let mut facts = vec![part(0), part(1)];
    facts.extend(same(&lin(0, &[(0, 1), (1, 1)]), &lin(1, &[])));
    facts.push(weak(lin(-1, &[(0, 1)])));
    proved(&parts(2, facts));
}

#[test]
fn a_refutation_with_no_difference_is_one_sum() {
    // What refutes the problem is a sum of its facts, each times a rational
    // above zero. Nothing is divided and nothing is split.
    let mut facts = vec![part(0), part(1)];
    facts.extend(same(&lin(0, &[(0, 1), (1, 1)]), &lin(1, &[])));
    facts.push(weak(lin(-1, &[(0, 1)])));
    let certificate = proved(&parts(2, facts));
    let Certificate::AddRational { parts, then } = &certificate else {
        panic!("expected one sum: {certificate:?}");
    };
    assert!(parts.iter().all(|(_, times)| times.is_positive()));
    assert!(matches!(**then, Certificate::End(EndAt::NotPositive(_))));
}

#[test]
fn two_halves_sum_to_the_whole() {
    // `h` is `part_half(p)`, `2h = p`, and `s` is `part_sum(h, h)`. The goal
    // `Eq(s, p)` negated is the difference `s != p`.
    let mut facts = vec![part(0), part(1), part(2)];
    facts.extend(same(&lin(0, &[(1, 2)]), &lin(0, &[(0, 1)])));
    facts.extend(same(&lin(0, &[(2, 1)]), &lin(0, &[(1, 2)])));
    let mut problem = parts(3, facts);
    problem.differ.push(lin(0, &[(2, 1), (0, -1)]));
    proved(&problem);
}

#[test]
fn two_parts_at_most_one_may_sum_to_more_than_one() {
    // `p <= 1`, `q <= 1` and `p + q > 1`: two whole cells are such parts.
    let problem = parts(
        2,
        vec![
            part(0),
            part(1),
            weak(lin(1, &[(0, -1)])),
            weak(lin(1, &[(1, -1)])),
            strict(lin(-1, &[(0, 1), (1, 1)])),
        ],
    );
    let values = counterexample(&problem);
    let sum = values
        .iter()
        .fold(Rational::zero(), |sum, value| sum.add(value));
    assert!(sum > Rational::one(), "{values:?}");
}

#[test]
fn a_part_above_zero_and_below_zero_is_refuted() {
    proved(&parts(1, vec![part(0), strict(lin(0, &[(0, -1)]))]));
}

#[test]
fn two_parts_each_below_the_other_are_refuted() {
    // `PartLt(p, q)` and `PartLt(q, p)`.
    proved(&parts(
        2,
        vec![
            strict(lin(0, &[(0, -1), (1, 1)])),
            strict(lin(0, &[(0, 1), (1, -1)])),
        ],
    ));
}

#[test]
fn two_parts_each_at_most_the_other_are_equal() {
    // `PartLe(p, q)` and `PartLe(q, p)` give `Eq(p, q)`, whose negation is
    // the difference `p != q`. It takes the split in three and `End::Differ`.
    let mut problem = parts(
        2,
        vec![
            weak(lin(0, &[(0, -1), (1, 1)])),
            weak(lin(0, &[(0, 1), (1, -1)])),
        ],
    );
    problem.differ.push(lin(0, &[(0, 1), (1, -1)]));
    proved(&problem);
    // Without `PartLe(q, p)` the two may differ.
    let mut open = parts(2, vec![weak(lin(0, &[(0, -1), (1, 1)]))]);
    open.differ.push(lin(0, &[(0, 1), (1, -1)]));
    let values = counterexample(&open);
    assert_ne!(values.first(), values.get(1));
}

#[test]
fn a_part_strictly_between_zero_and_one_is_a_fraction() {
    // `0 < p` and `p < 1`. Read over integers, where `a < b` is `a + 1 <= b`,
    // this is `1 <= p <= 0` and has no solution. Over rationals a half meets
    // it.
    let problem = parts(1, vec![part(0), strict(lin(1, &[(0, -1)]))]);
    assert_eq!(shown(&counterexample(&problem)), vec!["1/2"]);
    // The integer reading of the same two facts is refuted, which is why a
    // strict fact is not written that way here.
    let integers = Problem {
        unknowns: 1,
        facts: vec![lin(-1, &[(0, 1)]), lin(0, &[(0, -1)])],
        ..Problem::new()
    };
    assert!(matches!(decide(&integers, &[]), Decision::Proved(_)));
}

#[test]
fn an_equality_no_whole_number_meets_has_a_fraction() {
    // `2p = 1`. Over integers only rounding refutes it; here nothing rounds.
    let problem = parts(1, same(&lin(0, &[(0, 2)]), &lin(1, &[])).to_vec());
    assert_eq!(shown(&counterexample(&problem)), vec!["1/2"]);
}

#[test]
fn equalities_with_no_coefficient_of_one_give_their_unknowns_exactly() {
    // `3p = 2q`, `5q = 7r` and `7r = 1`: `q` is a fifth and `p` is two
    // fifteenths, and the goal `Eq(p, 2/15)` holds.
    let mut facts = Vec::new();
    facts.extend(same(&lin(0, &[(0, 3)]), &lin(0, &[(1, 2)])));
    facts.extend(same(&lin(0, &[(1, 5)]), &lin(0, &[(2, 7)])));
    facts.extend(same(&lin(0, &[(2, 7)]), &lin(1, &[])));
    let open = parts(3, facts.clone());
    assert_eq!(shown(&counterexample(&open)), vec!["2/15", "1/5", "1/7"]);
    let mut closed = parts(3, facts);
    closed.differ.push(lin(-2, &[(0, 15)]));
    proved(&closed);
}

#[test]
fn a_whole_value_is_shown_with_no_denominator() {
    // `p > 0` and `p <= 1`: the whole cell.
    let problem = parts(1, vec![part(0), weak(lin(1, &[(0, -1)]))]);
    assert_eq!(shown(&counterexample(&problem)), vec!["1"]);
    // `4p = 2` is shown in lowest terms.
    let half = parts(1, same(&lin(0, &[(0, 4)]), &lin(2, &[])).to_vec());
    assert_eq!(shown(&counterexample(&half)), vec!["1/2"]);
}

#[test]
fn a_part_that_is_not_stated_to_be_above_zero_may_be_below_it() {
    // The sort builds nothing in: `p <= -1` alone has a solution.
    let problem = parts(1, vec![weak(lin(-1, &[(0, -1)]))]);
    assert_eq!(shown(&counterexample(&problem)), vec!["-1"]);
    proved(&parts(1, vec![part(0), weak(lin(-1, &[(0, -1)]))]));
}

// ---- a product is an atom ---------------------------------------------------------

/// `p`, `q`, and `r`, which stands for `part_of(p, q)`: one unknown, and a
/// part like the others.
fn product() -> Vec<(Linear, bool)> {
    vec![part(0), part(1), part(2)]
}

#[test]
fn a_product_of_two_parts_is_used_as_an_atom() {
    // `Eq(part_sum(r, s), p)` with a part `s` gives `PartLt(r, p)`.
    let mut facts = product();
    facts.push(part(3));
    facts.extend(same(&lin(0, &[(2, 1), (3, 1)]), &lin(0, &[(0, 1)])));
    facts.push(weak(lin(0, &[(2, 1), (0, -1)])));
    proved(&parts(4, facts));
}

#[test]
fn nothing_is_known_of_a_product_but_what_is_stated() {
    // `PartLe(part_of(p, q), q)` is true of numbers and is not decided: the
    // product is opaque, and the counterexample gives it a number that no
    // product has (`lang.md` 3.1). The missing fact is a lemma.
    let mut facts = product();
    facts.push(weak(lin(1, &[(0, -1)])));
    facts.push(strict(lin(0, &[(2, 1), (1, -1)])));
    let values = counterexample(&parts(3, facts.clone()));
    assert!(values.get(2) > values.get(1), "{values:?}");
    // With the lemma's fact in scope the hole closes.
    facts.push(weak(lin(0, &[(1, 1), (2, -1)])));
    proved(&parts(3, facts));
}

// ---- the two sorts in one problem ----------------------------------------------------

/// A natural number `n` with `n <= 3`, and a part `p` with `p < 1`.
fn both_sorts() -> Problem {
    let mut problem = Problem {
        unknowns: 2,
        rational: BTreeSet::from([Unknown(1)]),
        ..Problem::new()
    };
    state(
        &mut problem,
        vec![
            weak(lin(3, &[(0, -1)])),
            part(1),
            strict(lin(1, &[(1, -1)])),
        ],
    );
    problem
}

#[test]
fn each_sort_of_a_problem_gets_its_kind_of_number() {
    // `n >= 2` beside the part: a natural number and a fraction.
    let mut problem = both_sorts();
    state(&mut problem, vec![weak(lin(-2, &[(0, 1)]))]);
    assert_eq!(shown(&counterexample(&problem)), vec!["2", "1/2"]);
}

#[test]
fn a_contradiction_in_either_sort_refutes_the_problem() {
    // `n >= 4` against `n <= 3`.
    let mut integers = both_sorts();
    state(&mut integers, vec![weak(lin(-4, &[(0, 1)]))]);
    proved(&integers);
    // `p >= 1` against `p < 1`.
    let mut rationals = both_sorts();
    state(&mut rationals, vec![weak(lin(-1, &[(1, 1)]))]);
    proved(&rationals);
    // The goal is among the integers and the contradiction among the parts.
    match decide(&rationals, &[0]) {
        Decision::Proved(certificate) => assert_eq!(check(&rationals, &certificate), Ok(())),
        other => panic!("expected a proof, found {other:?}"),
    }
}

#[test]
fn the_integers_beside_a_part_are_still_whole() {
    // `2n = 1` has no natural number, whatever the part beside it is, and
    // the same equation over the part has a half.
    let mut problem = both_sorts();
    state(&mut problem, same(&lin(0, &[(0, 2)]), &lin(1, &[])));
    proved(&problem);
    let mut problem = both_sorts();
    state(&mut problem, same(&lin(0, &[(1, 2)]), &lin(1, &[])));
    assert_eq!(shown(&counterexample(&problem)), vec!["0", "1/2"]);
}

#[test]
fn a_truncated_sub_beside_a_part_is_still_read() {
    // `d = sub(n, m)` with `m > n`, and the negated goal `d >= 1`.
    let mut problem = Problem {
        unknowns: 4,
        rational: BTreeSet::from([Unknown(3)]),
        guarded: vec![
            Guarded {
                guard: lin(0, &[(0, 1), (1, -1)]),
                then: vec![
                    lin(0, &[(2, 1), (0, -1), (1, 1)]),
                    lin(0, &[(2, -1), (0, 1), (1, -1)]),
                ],
            },
            Guarded {
                guard: lin(-1, &[(0, -1), (1, 1)]),
                then: vec![lin(0, &[(2, -1)])],
            },
        ],
        ..Problem::new()
    };
    state(
        &mut problem,
        vec![
            weak(lin(-1, &[(0, -1), (1, 1)])),
            weak(lin(-1, &[(2, 1)])),
            part(3),
        ],
    );
    proved(&problem);
}

#[test]
fn a_fact_over_both_sorts_is_refused() {
    // `PartLe(p, n)` with `n` a natural number relates the two sorts, which
    // no statement may. It is a mistake of what wrote the problem, and no
    // verdict on it.
    let mut problem = both_sorts();
    state(&mut problem, vec![weak(lin(0, &[(0, 1), (1, -1)]))]);
    assert_eq!(problem.check(), Err(Place::Fact(3)));
    match decide(&problem, &[]) {
        Decision::Fault(why) => assert!(why.contains("both sorts"), "{why}"),
        other => panic!("expected a refusal, found {other:?}"),
    }
    // A difference over both is refused the same way.
    let mut problem = both_sorts();
    problem.differ.push(lin(0, &[(0, 1), (1, -1)]));
    match decide(&problem, &[]) {
        Decision::Fault(why) => assert!(why.contains("both sorts"), "{why}"),
        other => panic!("expected a refusal, found {other:?}"),
    }
}

#[test]
fn a_strict_fact_over_integers_and_a_guard_over_a_part_are_refused() {
    let mut problem = both_sorts();
    state(&mut problem, vec![strict(lin(0, &[(0, 1)]))]);
    assert!(matches!(decide(&problem, &[]), Decision::Fault(_)));
    let mut problem = both_sorts();
    problem.guarded.push(Guarded {
        guard: lin(0, &[(1, 1)]),
        then: Vec::new(),
    });
    assert!(matches!(decide(&problem, &[]), Decision::Fault(_)));
}

// ---- statements with no unknown ------------------------------------------------

#[test]
fn a_strict_fact_that_is_already_false_is_refuted_on_its_own() {
    // `0 > 0`, beside a part, beside a natural number, and alone.
    let mut beside_a_part = parts(1, vec![part(0)]);
    state(&mut beside_a_part, vec![strict(lin(0, &[]))]);
    proved(&beside_a_part);
    let mut beside_a_number = Problem {
        unknowns: 1,
        facts: vec![lin(3, &[(0, -1)])],
        ..Problem::new()
    };
    state(&mut beside_a_number, vec![strict(lin(0, &[]))]);
    proved(&beside_a_number);
    let mut alone = Problem::new();
    state(&mut alone, vec![strict(lin(0, &[]))]);
    proved(&alone);
    // `1 > 0` says nothing.
    let mut holds = parts(1, vec![part(0)]);
    state(&mut holds, vec![strict(lin(1, &[]))]);
    counterexample(&holds);
}

#[test]
fn a_difference_that_is_zero_whatever_the_parts_are_is_refuted() {
    // `Not(Eq(p, p))` reads as `0 != 0`.
    let mut problem = parts(1, vec![part(0)]);
    problem.differ.push(lin(0, &[]));
    proved(&problem);
}

// ---- differences ----------------------------------------------------------------

#[test]
fn a_difference_moves_a_part_off_the_end_of_its_range() {
    // `p <= 1` and `Not(Eq(p, 1))`: the closed end is taken first, the
    // difference refuses it, and the part is found below it.
    let mut problem = parts(1, vec![part(0), weak(lin(1, &[(0, -1)]))]);
    problem.differ.push(lin(-1, &[(0, 1)]));
    let values = counterexample(&problem);
    assert!(values.first().is_some_and(|value| *value < Rational::one()));
}

#[test]
fn several_differences_are_each_split() {
    // `0 <= p <= 1` with `p != 0`, `p != 1` and `2p != 1`.
    let mut problem = parts(1, vec![weak(lin(0, &[(0, 1)])), weak(lin(1, &[(0, -1)]))]);
    problem.differ.push(lin(0, &[(0, 1)]));
    problem.differ.push(lin(-1, &[(0, 1)]));
    problem.differ.push(lin(-1, &[(0, 2)]));
    let values = counterexample(&problem);
    let value = values.first().cloned().unwrap_or_else(Rational::zero);
    assert!(value.is_positive() && value < Rational::one() && value != ratio(1, 2));
}

// ---- a long chain ----------------------------------------------------------------

#[test]
fn a_ring_of_two_hundred_parts_each_below_the_next_is_refuted() {
    // `p0 < p1 < ... < p199 < p0`.
    let count = 200;
    let facts = (0..count)
        .map(|at| strict(lin(0, &[(at, -1), ((at + 1) % count, 1)])))
        .collect();
    let problem = parts(count, facts);
    let started = std::time::Instant::now();
    proved(&problem);
    let spent = started.elapsed();
    assert!(spent < std::time::Duration::from_secs(5), "took {spent:?}");
}

#[test]
fn a_chain_of_halves_gives_each_part_exactly() {
    // `p0 = 1` and each part the half of the one before: the last of thirty
    // is one over two to the twenty-nine.
    let count = 30;
    let mut facts: Vec<(Linear, bool)> = same(&lin(0, &[(0, 1)]), &lin(1, &[])).to_vec();
    for at in 1..count {
        facts.extend(same(&lin(0, &[(at, 2)]), &lin(0, &[(at - 1, 1)])));
    }
    let values = counterexample(&parts(count, facts));
    assert_eq!(values.last(), Some(&ratio(1, 1 << 29)));
}

// ---- the same problem gives the same answer -----------------------------------

#[test]
fn the_same_problem_twice_gives_the_same_answer() {
    let mut seed = Seed(0x0dd5_eed2);
    for _ in 0..200 {
        let (problem, _) = small(&mut seed);
        assert_eq!(decide(&problem, &[]), decide(&problem, &[]));
    }
}

// ---- many small problems against a search over a grid ---------------------------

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

/// A term the slow way: a constant and one coefficient for each unknown.
#[derive(Clone, Debug)]
struct Row {
    constant: i64,
    coefficients: Vec<i64>,
}

/// A problem the slow way, written beside the `Problem` and never read from
/// it, so that the answer below does not rest on what it checks.
#[derive(Debug)]
struct Slow {
    /// Each row and whether it is strict.
    facts: Vec<(Row, bool)>,
    differ: Vec<Row>,
}

impl Row {
    fn linear(&self) -> Linear {
        let terms: Vec<(u32, i64)> = self
            .coefficients
            .iter()
            .enumerate()
            .map(|(unknown, coefficient)| (unknown as u32, *coefficient))
            .collect();
        lin(self.constant, &terms)
    }

    /// The sign of the row at values given as numerators over `over`.
    fn at(&self, numerators: &[i64], over: i64) -> i64 {
        let mut total = self.constant * over;
        for (coefficient, numerator) in self.coefficients.iter().zip(numerators) {
            total += coefficient * numerator;
        }
        total.signum()
    }
}

impl Slow {
    /// True when the values, each a numerator over `over`, solve the problem.
    fn holds(&self, numerators: &[i64], over: i64) -> bool {
        self.facts.iter().all(|(row, is_strict)| {
            let sign = row.at(numerators, over);
            if *is_strict { sign > 0 } else { sign >= 0 }
        }) && self.differ.iter().all(|row| row.at(numerators, over) != 0)
    }

    /// The first solution on the grid of sixths from minus three to three, or
    /// `None`. A sixth is what coefficients up to three leave between two
    /// bounds.
    fn on_the_grid(&self, unknowns: usize) -> Option<Vec<i64>> {
        let mut numerators = vec![-18i64; unknowns];
        loop {
            if self.holds(&numerators, 6) {
                return Some(numerators);
            }
            let mut at = 0;
            loop {
                match numerators.get_mut(at) {
                    None => return None,
                    Some(slot) if *slot < 18 => {
                        *slot += 1;
                        break;
                    }
                    Some(slot) => {
                        *slot = -18;
                        at += 1;
                    }
                }
            }
        }
    }
}

/// A rational as a numerator and a denominator that fit a machine word.
fn fraction(value: &Rational) -> (i128, i128) {
    let text = value.to_string();
    let (top, bottom) = text.split_once('/').unwrap_or((text.as_str(), "1"));
    match (top.parse::<i128>(), bottom.parse::<i128>()) {
        (Ok(top), Ok(bottom)) => (top, bottom),
        _ => panic!("{value} does not fit a machine word"),
    }
}

/// True when the values solve the slow problem, by cross multiplication over
/// machine words and nothing of the rationals but their two numbers.
fn solves(slow: &Slow, values: &[Rational]) -> bool {
    let fractions: Vec<(i128, i128)> = values.iter().map(fraction).collect();
    let over: i128 = fractions.iter().map(|(_, bottom)| bottom).product();
    let sign = |row: &Row| {
        let mut total = i128::from(row.constant) * over;
        for (coefficient, (top, bottom)) in row.coefficients.iter().zip(&fractions) {
            total += i128::from(*coefficient) * top * (over / bottom);
        }
        total.signum()
    };
    slow.facts.iter().all(|(row, is_strict)| {
        if *is_strict {
            sign(row) > 0
        } else {
            sign(row) >= 0
        }
    }) && slow.differ.iter().all(|row| sign(row) != 0)
}

/// A small problem over parts: up to three unknowns, most of them stated to
/// be above zero, coefficients from -3 to 3, constants from -4 to 4, each
/// fact strict half the time, and, often enough to matter, an equality and a
/// difference that sits on a fact, which is what makes a closed end open.
fn small(seed: &mut Seed) -> (Problem, Slow) {
    let unknowns = seed.between(1, 3) as usize;
    let row = |seed: &mut Seed| Row {
        constant: seed.between(-4, 4),
        coefficients: (0..unknowns).map(|_| seed.between(-3, 3)).collect(),
    };
    let mut facts: Vec<(Row, bool)> = Vec::new();
    for unknown in 0..unknowns {
        if seed.between(0, 2) != 0 {
            let mut coefficients = vec![0; unknowns];
            if let Some(slot) = coefficients.get_mut(unknown) {
                *slot = 1;
            }
            facts.push((
                Row {
                    constant: 0,
                    coefficients,
                },
                true,
            ));
        }
    }
    for _ in 0..seed.between(1, 5) {
        let fact = row(seed);
        facts.push((fact, seed.between(0, 1) == 0));
    }
    if seed.between(0, 2) == 0 {
        let pinned = row(seed);
        let negated = Row {
            constant: -pinned.constant,
            coefficients: pinned.coefficients.iter().map(|at| -at).collect(),
        };
        facts.push((negated, false));
        facts.push((pinned, false));
    }
    let mut differ: Vec<Row> = (0..seed.between(0, 1)).map(|_| row(seed)).collect();
    if seed.between(0, 2) == 0 {
        let at = seed.between(0, facts.len() as i64 - 1) as usize;
        if let Some((fact, _)) = facts.get(at) {
            differ.push(fact.clone());
        }
    }
    let mut problem = parts(
        unknowns as u32,
        facts
            .iter()
            .map(|(row, is_strict)| (row.linear(), *is_strict))
            .collect(),
    );
    problem.differ = differ.iter().map(Row::linear).collect();
    (problem, Slow { facts, differ })
}

#[test]
fn small_problems_agree_with_a_search_over_a_grid_of_fractions() {
    let mut seed = Seed(0x005e_ed0f_9a47_u64);
    let (mut proofs, mut models, mut on_the_grid) = (0, 0, 0);
    for round in 0..5_000 {
        let (problem, slow) = small(&mut seed);
        assert_eq!(problem.check(), Ok(()), "round {round}: {problem:?}");
        let found = slow.on_the_grid(problem.unknowns as usize);
        on_the_grid += usize::from(found.is_some());
        match decide(&problem, &[]) {
            Decision::Proved(certificate) => {
                assert_eq!(found, None, "round {round}: {problem:?} has {found:?}");
                assert_eq!(check(&problem, &certificate), Ok(()), "round {round}");
                proofs += 1;
            }
            Decision::Counterexample(values) => {
                assert!(problem.holds(&values), "round {round}: {problem:?}");
                assert!(solves(&slow, &values), "round {round}: {values:?}");
                models += 1;
            }
            Decision::Fault(why) => panic!("round {round}: {problem:?} failed: {why}"),
        }
    }
    // Both answers come up often, and the grid finds most of what has a
    // solution, so it is a real check on the proofs.
    assert!(proofs > 1_000, "{proofs} proofs");
    assert!(models > 1_000, "{models} counterexamples");
    assert!(on_the_grid * 5 > models * 4, "{on_the_grid} of {models}");
}
