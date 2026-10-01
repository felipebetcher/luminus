//! Fourier and Motzkin over the rational unknowns of a problem
//! (`lang.md` 3.1).
//!
//! Over rationals taking an unknown out loses nothing: between a lower and an
//! upper bound that do not cross there is always a rational. So there is no
//! rounding, no dark shadow and no splinter here; those are what whole
//! numbers cost. What has to be kept instead is strictness, because `a < b`
//! is not `a + 1 <= b`: a fact made of two is strict when either is, and the
//! search ends at `0 < 0` as well as at a constant below zero.
//!
//! The shape of the search:
//!
//! - **Facts carry their proof.** A fact in hand is its term together with
//!   the sum of named facts, each times a rational above zero, that makes it.
//!   Nothing is written down until a branch ends, so a refutation with no
//!   difference in it is one `AddRational` and its `End`: the multipliers
//!   that Farkas' lemma promises.
//! - **Facts are kept whole.** A fact over rationals times a number above
//!   zero is the same fact, so each one is held with whole coefficients that
//!   share no factor, and the factor taken out goes into its multipliers.
//!   That keeps the numbers small and lets two facts over the same term be
//!   told apart by their constants alone.
//! - **Unknowns go one at a time.** An equality gives one of its unknowns
//!   exactly, whatever its coefficient, and is substituted away. Otherwise the
//!   unknown with the fewest pairs of bounds goes, each lower bound with each
//!   upper bound.
//! - **Differences are read last.** A difference is read only when the values
//!   found break it, and is then a split in three: below zero, above zero,
//!   and the middle, where `End::Differ` closes the branch.

use std::collections::BTreeMap;

use lus_core::arith::certificate::{Certificate, EndAt, FactRef};
use lus_core::arith::linear::{BigInt, Linear, Unknown, gcd};
use lus_core::arith::problem::Problem;
use lus_core::arith::rational::Rational;
use lus_core::error::MAX_DEPTH;
use lus_core::nat::BigUint;

use crate::model::{RationalBound, RationalElimination, reconstruct_rational};

/// How deep the certificate may grow, which is where the checker stops
/// reading. Only a difference nests: it is two splits, one under the other.
const MAX_CERTIFICATE: u32 = MAX_DEPTH;

/// How much the search does before it gives up, so a problem that grows
/// without end is a fault and not a hang. It counts facts read, and for a
/// fact made the named facts its sum is over: each pair of bounds makes one,
/// and the sums are what the facts of a long elimination are made of.
const BUDGET: u64 = 10_000_000;

/// What the search over one component found.
pub enum Outcome {
    /// The component has no solution, and here is why.
    NoSolution(Certificate),
    /// A value for each unknown of the problem. The ones the component does
    /// not name are zero.
    Model(Vec<Rational>),
}

/// Searches the facts and the differences of one component whose unknowns
/// are all of the rational sort, each named by its index in the problem.
///
/// The answer is not trusted here: what calls this puts a certificate through
/// the checker and a model through `Problem::holds`.
///
/// `budget` is what the caller allows the search, which takes the lesser of
/// it and its own.
pub fn search(
    problem: &Problem,
    facts: &[u32],
    differ: &[u32],
    budget: u64,
) -> Result<Outcome, String> {
    let mut search = Search {
        problem,
        differ,
        budget: budget.min(BUDGET),
    };
    let mut start: Vec<Fact> = Vec::with_capacity(facts.len());
    for index in facts {
        if let Some(term) = problem.facts.get(*index as usize) {
            start.push(Fact {
                term: term.clone(),
                strict: problem.strict.contains(index),
                parts: named(FactRef::Problem(*index)),
            });
        }
    }
    search.branch(start, 0, 0)
}

/// A fact in hand: `term >= 0`, or `term > 0` when it is strict, and the sum
/// of named facts that makes it.
#[derive(Clone)]
struct Fact {
    term: Linear,
    strict: bool,
    parts: Vec<(FactRef, Rational)>,
}

/// A fact that is named already, and nothing else.
fn named(reference: FactRef) -> Vec<(FactRef, Rational)> {
    vec![(reference, Rational::one())]
}

/// The facts in hand, each under its coefficients: two facts over the same
/// coefficients differ in the constant and the strictness only, and the
/// stronger of them is the one kept.
type Held = BTreeMap<Vec<(Unknown, BigInt)>, Fact>;

/// What taking the unknowns out came to.
enum Found {
    /// A fact with no unknown that cannot hold.
    NoSolution(Fact),
    /// Every fact is gone, and this is what each unknown was bound by.
    Model(Vec<RationalElimination>),
}

/// The search over one component of one problem.
struct Search<'a> {
    problem: &'a Problem,
    differ: &'a [u32],
    budget: u64,
}

impl Search<'_> {
    /// Counts work against the budget.
    fn spend(&mut self, amount: u64) -> Result<(), String> {
        self.budget = self.budget.saturating_sub(amount);
        if self.budget == 0 {
            Err("the search did more work than it allows itself".to_owned())
        } else {
            Ok(())
        }
    }

    /// Searches the facts in hand, and reads a difference only when what it
    /// found breaks one. `next` is the number the next derived fact of this
    /// branch will have.
    fn branch(&mut self, facts: Vec<Fact>, next: u32, depth: u32) -> Result<Outcome, String> {
        // A branch ends in at most an `AddRational` and an `End`.
        if depth.saturating_add(2) > MAX_CERTIFICATE {
            return Err("the proof the search was building grew too deep".to_owned());
        }
        let eliminations = match self.eliminate(facts.clone())? {
            Found::NoSolution(bad) => return Ok(Outcome::NoSolution(end(&bad, next))),
            Found::Model(eliminations) => eliminations,
        };
        let values = reconstruct_rational(self.problem.unknowns, &eliminations)
            .ok_or_else(|| "the walk back found no value for an unknown".to_owned())?;
        if !facts.iter().all(|fact| holds_at(fact, &values)) {
            return Err("the values the search found break a fact it started from".to_owned());
        }
        match self.broken_differ(&values) {
            Some(index) => self.split_differ(facts, index, next, depth),
            None => Ok(Outcome::Model(values)),
        }
    }

    /// The first difference of the component that `values` makes zero.
    fn broken_differ(&self, values: &[Rational]) -> Option<u32> {
        self.differ.iter().copied().find(|index| {
            self.problem
                .differ
                .get(*index as usize)
                .and_then(|term| term.evaluate_at(values))
                .is_some_and(|value| value.is_zero())
        })
    }

    /// Splits a difference `t != 0` in three. The first cut is on `-t` at
    /// zero, which leaves `t >= 0` on its low side and `t < 0` on its high
    /// side; the second is on `t` at zero under that low side, which leaves
    /// `t <= 0`, where the two pin `t` to zero and `End::Differ` closes the
    /// branch, and `t > 0`.
    fn split_differ(
        &mut self,
        facts: Vec<Fact>,
        index: u32,
        next: u32,
        depth: u32,
    ) -> Result<Outcome, String> {
        let term = self
            .problem
            .differ
            .get(index as usize)
            .ok_or_else(|| "a difference the problem does not have".to_owned())?
            .clone();
        let second = next.saturating_add(1);

        let mut below_facts = facts.clone();
        below_facts.push(Fact {
            term: term.negate(),
            strict: true,
            parts: named(FactRef::Derived(next)),
        });
        let below = match self.branch(below_facts, second, depth.saturating_add(1))? {
            Outcome::Model(values) => return Ok(Outcome::Model(values)),
            Outcome::NoSolution(certificate) => certificate,
        };

        // `t >= 0` is in hand there too, as the fact before, and `t > 0`
        // says all of it.
        let mut above_facts = facts;
        above_facts.push(Fact {
            term: term.clone(),
            strict: true,
            parts: named(FactRef::Derived(second)),
        });
        let above = match self.branch(
            above_facts,
            second.saturating_add(1),
            depth.saturating_add(2),
        )? {
            Outcome::Model(values) => return Ok(Outcome::Model(values)),
            Outcome::NoSolution(certificate) => certificate,
        };

        let middle = Certificate::End(EndAt::Differ {
            differ: index,
            up: FactRef::Derived(next),
            down: FactRef::Derived(second),
        });
        Ok(Outcome::NoSolution(Certificate::SplitRational {
            term: term.negate(),
            at: Rational::zero(),
            low: Box::new(Certificate::SplitRational {
                term,
                at: Rational::zero(),
                low: Box::new(middle),
                high: Box::new(above),
            }),
            high: Box::new(below),
        }))
    }

    /// Takes the unknowns out one at a time until the facts are gone or one
    /// of them cannot hold.
    fn eliminate(&mut self, facts: Vec<Fact>) -> Result<Found, String> {
        let mut held: Held = BTreeMap::new();
        let mut coming = facts;
        let mut eliminations: Vec<RationalElimination> = Vec::new();
        loop {
            self.spend(held.len() as u64 + coming.len() as u64 + 1)?;
            // Each round takes one unknown out for good, so there are no
            // more rounds than unknowns.
            if eliminations.len() > self.problem.unknowns as usize {
                return Err("the search took more unknowns out than there are".to_owned());
            }
            if let Some(bad) = absorb(&mut held, coming) {
                return Ok(Found::NoSolution(bad));
            }
            if held.is_empty() {
                return Ok(Found::Model(eliminations));
            }
            if let Some((up, down)) = equality(&held) {
                let (elimination, changed) = substitute(&mut held, &up, &down)?;
                self.spend(weight(&changed))?;
                eliminations.push(elimination);
                coming = changed;
                continue;
            }
            let Some(chosen) = choose(&held) else {
                return Err("no unknown to take out of a problem that has facts".to_owned());
            };
            let (lowers, uppers) = split_on(&mut held, chosen);
            self.spend(
                weight(&lowers)
                    .saturating_mul(uppers.len() as u64)
                    .saturating_add(weight(&uppers).saturating_mul(lowers.len() as u64)),
            )?;
            eliminations.push(bounds(&lowers, &uppers, chosen));
            // With bounds on one side only the unknown is taken far enough
            // that way, and nothing is left to say.
            coming = shadow(&lowers, &uppers, chosen);
        }
    }
}

/// How many named facts the sums of these facts are over, which is what
/// making a fact out of them costs.
fn weight(facts: &[Fact]) -> u64 {
    facts
        .iter()
        .map(|fact| fact.parts.len() as u64 + 1)
        .fold(0, u64::saturating_add)
}

/// True when the fact holds under the assignment.
fn holds_at(fact: &Fact, values: &[Rational]) -> bool {
    fact.term.evaluate_at(values).is_some_and(|value| {
        if fact.strict {
            value.is_positive()
        } else {
            !value.is_negative()
        }
    })
}

/// The last steps of a branch, at a fact with no unknown that cannot hold:
/// the sum that makes it, when it is not one named fact already, and the
/// `End` that fits it. A constant below zero ends at `Negative` whether the
/// fact is strict or not, and zero ends at `NotPositive`, which only a strict
/// fact can.
fn end(bad: &Fact, next: u32) -> Certificate {
    let at = |reference: FactRef| {
        Certificate::End(if bad.term.constant < BigInt::ZERO {
            EndAt::Negative(reference)
        } else {
            EndAt::NotPositive(reference)
        })
    };
    if let [(reference, times)] = bad.parts.as_slice()
        && *times == Rational::one()
    {
        return at(*reference);
    }
    Certificate::AddRational {
        parts: bad.parts.clone(),
        then: Box::new(at(FactRef::Derived(next))),
    }
}

// ---- one round of the elimination -------------------------------------------

/// Puts each fact that came in among the ones in hand, and gives back the
/// first one with no unknown that cannot hold.
///
/// A fact with no unknown that holds says nothing and is dropped. Of two
/// facts over the same coefficients the stronger is kept: the smaller
/// constant, and the strict one when the constants are the same.
fn absorb(held: &mut Held, coming: Vec<Fact>) -> Option<Fact> {
    for fact in coming {
        if fact.term.is_constant() {
            let holds = if fact.strict {
                fact.term.constant > BigInt::ZERO
            } else {
                fact.term.constant >= BigInt::ZERO
            };
            if !holds {
                return Some(fact);
            }
            continue;
        }
        let fact = whole(fact);
        let stronger = held.get(&fact.term.terms).is_none_or(|had| {
            fact.term.constant < had.term.constant
                || (fact.term.constant == had.term.constant && fact.strict && !had.strict)
        });
        if stronger {
            held.insert(fact.term.terms.clone(), fact);
        }
    }
    None
}

/// The fact with the common factor of its coefficients and its constant taken
/// out. Dividing by a number above zero keeps a fact over rationals what it
/// was, and nothing is rounded: the factor divides the constant too.
fn whole(fact: Fact) -> Fact {
    let factor = gcd(&fact.term.gcd(), fact.term.constant.magnitude());
    if factor <= BigUint::from(1u32) {
        return fact;
    }
    let by = BigInt::from(factor);
    let Some(inverse) = Rational::new(BigInt::from(1), by.clone()) else {
        return fact;
    };
    Fact {
        term: Linear {
            constant: &fact.term.constant / &by,
            terms: fact
                .term
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, coefficient / &by))
                .collect(),
        },
        strict: fact.strict,
        parts: fact
            .parts
            .iter()
            .map(|(reference, times)| (*reference, times.times(&inverse)))
            .collect(),
    }
}

/// What the facts say is zero: a pair `t >= 0` and `-t >= 0`, neither strict.
/// A pair with a strict half has no solution, and the elimination finds that
/// by itself.
fn equality(held: &Held) -> Option<(Fact, Fact)> {
    for fact in held.values() {
        if fact.strict {
            continue;
        }
        let against = fact.term.negate();
        if let Some(other) = held.get(&against.terms)
            && !other.strict
            && other.term.constant == against.constant
        {
            return Some((fact.clone(), other.clone()));
        }
    }
    None
}

/// Takes one unknown of an equality out of every fact that names it. The
/// right multiple of the half that has the opposite sign cancels it, so every
/// multiplier is above zero. Over rationals any coefficient will do: the
/// equality gives the unknown exactly.
fn substitute(
    held: &mut Held,
    up: &Fact,
    down: &Fact,
) -> Result<(RationalElimination, Vec<Fact>), String> {
    let Some((unknown, _)) = up.term.terms.first() else {
        return Err("an equality with no unknown".to_owned());
    };
    let unknown = *unknown;
    held.remove(&up.term.terms);
    held.remove(&down.term.terms);
    let elimination = bounds(
        std::slice::from_ref(up),
        std::slice::from_ref(down),
        unknown,
    );
    let pinned = up.term.coefficient(unknown);
    let touched: Vec<Fact> = held
        .extract_if(.., |_, fact| fact.term.coefficient(unknown) != BigInt::ZERO)
        .map(|(_, fact)| fact)
        .collect();
    let mut changed: Vec<Fact> = Vec::with_capacity(touched.len());
    for fact in touched {
        let coefficient = fact.term.coefficient(unknown);
        let same_sign = (coefficient > BigInt::ZERO) == (pinned > BigInt::ZERO);
        let half = if same_sign { down } else { up };
        changed.push(combine(
            &fact,
            pinned.magnitude(),
            half,
            coefficient.magnitude(),
        ));
    }
    Ok((elimination, changed))
}

/// The unknown to take out next: the one with the fewest pairs of a lower
/// and an upper bound, and the first of those.
fn choose(held: &Held) -> Option<Unknown> {
    let mut sides: BTreeMap<Unknown, (usize, usize)> = BTreeMap::new();
    for fact in held.values() {
        for (unknown, coefficient) in &fact.term.terms {
            let (lowers, uppers) = sides.entry(*unknown).or_insert((0, 0));
            if *coefficient > BigInt::ZERO {
                *lowers = lowers.saturating_add(1);
            } else {
                *uppers = uppers.saturating_add(1);
            }
        }
    }
    sides
        .into_iter()
        .min_by_key(|(unknown, (lowers, uppers))| (lowers.saturating_mul(*uppers), *unknown))
        .map(|(unknown, _)| unknown)
}

/// Takes the facts that name the unknown out of the ones in hand, as its
/// lower bounds and its upper bounds.
fn split_on(held: &mut Held, unknown: Unknown) -> (Vec<Fact>, Vec<Fact>) {
    let mut lowers = Vec::new();
    let mut uppers = Vec::new();
    let touched = held.extract_if(.., |_, fact| fact.term.coefficient(unknown) != BigInt::ZERO);
    for (_, fact) in touched {
        if fact.term.coefficient(unknown) > BigInt::ZERO {
            lowers.push(fact);
        } else {
            uppers.push(fact);
        }
    }
    (lowers, uppers)
}

/// What the unknown was bound by, for the walk back.
fn bounds(lowers: &[Fact], uppers: &[Fact], unknown: Unknown) -> RationalElimination {
    let bounds = lowers
        .iter()
        .chain(uppers.iter())
        .map(|fact| RationalBound {
            coefficient: fact.term.coefficient(unknown),
            rest: Linear {
                constant: fact.term.constant.clone(),
                terms: fact
                    .term
                    .terms
                    .iter()
                    .filter(|(at, _)| *at != unknown)
                    .cloned()
                    .collect(),
            },
            strict: fact.strict,
        })
        .collect();
    RationalElimination { unknown, bounds }
}

/// Each lower bound with each upper bound, multiplied so that the unknown
/// cancels. Over rationals this is all that taking the unknown out leaves,
/// and it loses no solution.
fn shadow(lowers: &[Fact], uppers: &[Fact], unknown: Unknown) -> Vec<Fact> {
    let mut out = Vec::with_capacity(lowers.len().saturating_mul(uppers.len()));
    for low in lowers {
        let a = low.term.coefficient(unknown);
        for up in uppers {
            let b = up.term.coefficient(unknown);
            out.push(combine(up, a.magnitude(), low, b.magnitude()));
        }
    }
    out
}

/// `a * by_a + b * by_b`, with both multipliers above zero. It is a fact
/// again, and a strict one when either is: something above zero plus
/// something at least zero is above zero.
fn combine(a: &Fact, by_a: &BigUint, b: &Fact, by_b: &BigUint) -> Fact {
    let mut parts: BTreeMap<FactRef, Rational> = BTreeMap::new();
    for (fact, by) in [(a, by_a), (b, by_b)] {
        let by = Rational::from(by.clone());
        for (reference, times) in &fact.parts {
            let more = times.times(&by);
            let total = parts.entry(*reference).or_insert_with(Rational::zero);
            *total = total.add(&more);
        }
    }
    Fact {
        term: a.term.scale(by_a).add(&b.term.scale(by_b)),
        strict: a.strict || b.strict,
        parts: parts.into_iter().collect(),
    }
}
