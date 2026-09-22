//! A problem: facts, differences and guarded facts over unknowns
//! (`lang.md` 3.1).
//!
//! A problem is the hypotheses of a hole together with its negated goal, read
//! as inequalities. A certificate shows that it has no solution in natural
//! numbers, which is what proves the goal; an assignment that satisfies it is
//! a counterexample instead.
//!
//! Three kinds of statement are needed, and 3.1 names them all. A plain fact
//! `t >= 0` is what a `Le`, a `Lt` and each half of an `Eq` become. A
//! `differ` is what `Not(Eq(Nat, a, b))` becomes: `a - b != 0`. A guarded
//! fact is how a truncated `sub(a, b)` is read: a new unknown `d` with
//! `d = a - b` when `a >= b`, and `d = 0` when `a < b`.

use crate::arith::linear::{BigInt, Linear, Unknown};
use crate::nat::BigUint;

/// Facts, differences and guarded facts over the unknowns of one hole.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Problem {
    /// How many unknowns the problem has. Every unknown is a natural number,
    /// so `x >= 0` is built in and is never a fact here.
    pub unknowns: u32,
    /// Each one means `linear >= 0`.
    pub facts: Vec<Linear>,
    /// Each one means `linear != 0`.
    pub differ: Vec<Linear>,
    /// Each one means: when `guard >= 0`, then every `then >= 0`.
    pub guarded: Vec<Guarded>,
}

/// Facts that hold only when a guard does.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Guarded {
    /// The guard, which means `guard >= 0`.
    pub guard: Linear,
    /// What holds under the guard, each meaning `linear >= 0`.
    pub then: Vec<Linear>,
}

/// Where a linear term sits in a problem. A failure names one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Place {
    /// `facts[index]`.
    Fact(u32),
    /// `differ[index]`.
    Differ(u32),
    /// The guard of `guarded[index]`.
    Guard(u32),
    /// One of the facts under a guard.
    Then {
        /// Which guarded fact.
        guarded: u32,
        /// Which of its facts.
        then: u32,
    },
}

impl Problem {
    /// A problem with no unknown and no fact, which every assignment solves.
    pub fn new() -> Problem {
        Problem::default()
    }

    /// `Ok` when every term is in normal form and mentions only unknowns
    /// below `unknowns`, and the place of the first term that is not
    /// otherwise.
    ///
    /// Nothing else reads a term of a problem before this has passed, so an
    /// unknown that has no value cannot reach evaluation, and two terms that
    /// mean the same thing compare equal.
    pub fn check(&self) -> Result<(), Place> {
        for (index, fact) in self.facts.iter().enumerate() {
            fits_at(fact, self.unknowns, Place::Fact(at(index)))?;
        }
        for (index, differ) in self.differ.iter().enumerate() {
            fits_at(differ, self.unknowns, Place::Differ(at(index)))?;
        }
        for (index, guarded) in self.guarded.iter().enumerate() {
            let index = at(index);
            fits_at(&guarded.guard, self.unknowns, Place::Guard(index))?;
            for (then, fact) in guarded.then.iter().enumerate() {
                let place = Place::Then {
                    guarded: index,
                    then: at(then),
                };
                fits_at(fact, self.unknowns, place)?;
            }
        }
        Ok(())
    }

    /// True when the assignment is a solution: every fact is at least zero,
    /// every difference is not zero, and under every guard that holds, so
    /// does every fact it carries.
    ///
    /// An assignment that gives no value to every unknown is not a solution.
    /// This is how the search checks a counterexample before it reports one.
    pub fn holds(&self, values: &[BigUint]) -> bool {
        if values.len() < self.unknowns as usize {
            return false;
        }
        let at_least_zero = |fact: &Linear| {
            fact.evaluate(values)
                .is_some_and(|value| value >= BigInt::ZERO)
        };
        self.facts.iter().all(at_least_zero)
            && self.differ.iter().all(|differ| {
                differ
                    .evaluate(values)
                    .is_some_and(|value| value != BigInt::ZERO)
            })
            && self.guarded.iter().all(|guarded| {
                !at_least_zero(&guarded.guard) || guarded.then.iter().all(at_least_zero)
            })
    }
}

/// True when the term is in normal form and every unknown it mentions is
/// below `unknowns`.
pub(crate) fn fits(term: &Linear, unknowns: u32) -> bool {
    term.is_normal()
        && match term.last_unknown() {
            Some(Unknown(last)) => last < unknowns,
            None => true,
        }
}

/// The same, naming the place when it does not.
fn fits_at(term: &Linear, unknowns: u32, place: Place) -> Result<(), Place> {
    if fits(term, unknowns) {
        Ok(())
    } else {
        Err(place)
    }
}

/// An index of a problem as a number. A problem never has `u32::MAX` terms,
/// so the saturation below is not reachable; it only keeps this total.
fn at(index: usize) -> u32 {
    u32::try_from(index).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(value: i64) -> BigInt {
        BigInt::from(value)
    }

    fn nat(value: u64) -> BigUint {
        BigUint::from(value)
    }

    #[test]
    fn a_term_past_the_last_unknown_is_named() {
        let problem = Problem {
            unknowns: 1,
            facts: vec![Linear::unknown(Unknown(3))],
            ..Problem::new()
        };
        assert_eq!(problem.check(), Err(Place::Fact(0)));
    }

    #[test]
    fn a_guarded_fact_past_the_last_unknown_is_named() {
        let problem = Problem {
            unknowns: 1,
            guarded: vec![Guarded {
                guard: Linear::unknown(Unknown(0)),
                then: vec![Linear::constant(int(0)), Linear::unknown(Unknown(9))],
            }],
            ..Problem::new()
        };
        assert_eq!(
            problem.check(),
            Err(Place::Then {
                guarded: 0,
                then: 1
            })
        );
    }

    #[test]
    fn an_assignment_that_is_too_short_is_no_solution() {
        let problem = Problem {
            unknowns: 2,
            ..Problem::new()
        };
        assert!(!problem.holds(&[nat(0)]));
        assert!(problem.holds(&[nat(0), nat(0)]));
    }
}
