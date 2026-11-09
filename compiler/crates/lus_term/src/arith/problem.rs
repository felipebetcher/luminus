//! A problem: facts, differences and guarded facts over unknowns
//! (`lang.md` 3.1).
//!
//! A problem is the hypotheses of a hole together with its negated goal, read
//! as inequalities. A certificate shows that it has no solution, which is what
//! proves the goal; an assignment that satisfies it is a counterexample
//! instead.
//!
//! Each unknown has a sort. One of the integer sort stands for a natural
//! number, and carries its `x >= 0`. One of the rational sort stands for a
//! rational and carries nothing: that a part is above zero is a strict fact,
//! stated where the unknown comes in. A product of two parts that are not
//! literals is one more unknown of that sort, and the problem says no more of
//! what it is a product of than it says of what an atom is.
//!
//! Three kinds of statement are needed, and 3.1 names them all. A plain fact
//! `t >= 0` is what a `NaturalLessOrEqual`, a `NaturalLess` and each half of an `Equal` become. A
//! `differ` is what `Not(Equal(Natural, a, b))` becomes: `a - b != 0`. A guarded
//! fact is how a truncated `truncated_difference(a, b)` is read: a new unknown `d` with
//! `d = a - b` when `a >= b`, and `d = 0` when `a < b`.
//!
//! Over rationals a fact may be strict, `t > 0`, because there `a < b` is not
//! `a + 1 <= b`. A statement relates unknowns of one sort only.

use std::collections::BTreeSet;

use crate::arith::linear::{Linear, Unknown};
use crate::arith::rational::Rational;

/// Which numbers an unknown stands for (`lang.md` 3.1).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Sort {
    /// A natural number, so `x >= 0` is built in and is never a fact.
    Integer,
    /// A rational, with no bound built in.
    Rational,
}

/// Facts, differences and guarded facts over the unknowns of one hole.
///
/// # Invariants
///
/// A problem a certificate is run on has to keep to this, and
/// [`Problem::check`] says whether it does: every term in normal form, naming
/// only unknowns below `unknowns`; a fact or a difference naming unknowns of
/// one sort; an index of `strict` that is a fact of `facts`, and a strict fact
/// naming no unknown of the integer sort; a guarded fact naming no unknown of
/// the rational sort; every entry of `rational` an unknown of the problem.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Problem {
    /// How many unknowns the problem has.
    pub unknowns: u32,
    /// The unknowns of the rational sort. Every other one is of the integer
    /// sort.
    pub rational: BTreeSet<Unknown>,
    /// Each one means `linear >= 0`, or `linear > 0` when `strict` names it.
    pub facts: Vec<Linear>,
    /// The facts that are strict, each by its index in `facts`. Only a fact
    /// with no unknown of the integer sort may be: over integers `a < b` is
    /// written `a + 1 <= b`.
    pub strict: BTreeSet<u32>,
    /// Each one means `linear != 0`.
    pub differ: Vec<Linear>,
    /// Each one means: when every `guard >= 0`, then every `then >= 0`. A guarded
    /// fact is how a truncated `truncated_difference` is read, so it is over integers only.
    pub guarded: Vec<Guarded>,
    /// The unknowns that are products of others: each is the product of its
    /// factors, which are no products, of one sort (`lang.md` 3.1). A step
    /// that multiplies two facts names the product of two unknowns by it.
    pub products: Vec<Product>,
    /// The pairs of unknowns of the integer sort that are one integer of
    /// either sign, `u - v`. The facts of products read them; no step does.
    pub signed: Vec<(Unknown, Unknown)>,
}

/// An unknown that is a product of unknowns.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Product {
    /// The unknown.
    pub unknown: Unknown,
    /// Its factors, in order, each as often as it divides it: two or more.
    pub factors: Vec<Unknown>,
}

/// Facts that hold only when a guard does.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Guarded {
    /// The guards, each meaning `guard >= 0`: one or more.
    pub guards: Vec<Linear>,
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
    /// An entry of `rational` that is no unknown of the problem.
    Rational(Unknown),
    /// An entry of `strict` that is no fact of the problem.
    Strict(u32),
    /// An entry of `products` that is not written as one: its unknown or a
    /// factor is no unknown of the problem, its factors are fewer than two,
    /// out of order, a product, or of two sorts, or its unknown is named by
    /// an entry before it.
    Product(u32),
}

impl Problem {
    /// A problem with no unknown and no fact, which every assignment solves.
    pub fn new() -> Problem {
        Problem::default()
    }

    /// The sort of an unknown.
    ///
    /// # Cost
    ///
    /// One lookup in the set of rational unknowns: logarithmic in its size.
    pub fn sort(&self, unknown: Unknown) -> Sort {
        if self.rational.contains(&unknown) {
            Sort::Rational
        } else {
            Sort::Integer
        }
    }

    /// True when the term names an unknown of that sort.
    ///
    /// # Cost
    ///
    /// Walks the terms until one is of that sort, one [`Problem::sort`] for
    /// each.
    pub fn names(&self, term: &Linear, sort: Sort) -> bool {
        term.terms
            .iter()
            .any(|(unknown, _)| self.sort(*unknown) == sort)
    }

    /// `Ok` when every term is in normal form and mentions only unknowns
    /// below `unknowns`, and every statement keeps to one sort: a fact and a
    /// difference name unknowns of one sort, a strict fact names no integer,
    /// and a guarded fact names no rational. Otherwise the place of the first
    /// thing that does not fit.
    ///
    /// Nothing else reads a term of a problem before this has passed, so an
    /// unknown that has no value cannot reach evaluation, two terms that mean
    /// the same thing compare equal, and no step has to ask what a fact over
    /// both sorts would mean.
    ///
    /// # Cost
    ///
    /// One pass over every fact, difference and guarded fact: [`fits`] on each
    /// is one pass over its terms. Then [`Problem::mixed`] over the facts and
    /// differences, then [`Problem::names`] over the strict facts and every
    /// guarded fact. Each term is read a fixed number of times and each unknown
    /// looked up in `rational` once per reading: linear in the terms of the
    /// problem, times the logarithm of the rational unknowns. It stops at the
    /// first fault.
    ///
    /// # Called by
    ///
    /// `lus_kernel::certificate::check`,
    /// `lus_core::arith::translate::Translation::finish`.
    pub fn check(&self) -> Result<(), Place> {
        if let Some(unknown) = self.rational.iter().find(|at| at.0 >= self.unknowns) {
            return Err(Place::Rational(*unknown));
        }
        if let Some(index) = self
            .strict
            .iter()
            .find(|at| **at as usize >= self.facts.len())
        {
            return Err(Place::Strict(*index));
        }
        for (index, fact) in self.facts.iter().enumerate() {
            fits_at(fact, self.unknowns, Place::Fact(at(index)))?;
        }
        for (index, differ) in self.differ.iter().enumerate() {
            fits_at(differ, self.unknowns, Place::Differ(at(index)))?;
        }
        for (index, guarded) in self.guarded.iter().enumerate() {
            let index = at(index);
            for guard in &guarded.guards {
                fits_at(guard, self.unknowns, Place::Guard(index))?;
            }
            for (then, fact) in guarded.then.iter().enumerate() {
                let place = Place::Then {
                    guarded: index,
                    then: at(then),
                };
                fits_at(fact, self.unknowns, place)?;
            }
        }
        if let Some(place) = self.mixed() {
            return Err(place);
        }
        for index in &self.strict {
            let integer = self
                .facts
                .get(*index as usize)
                .is_some_and(|fact| self.names(fact, Sort::Integer));
            if integer {
                return Err(Place::Fact(*index));
            }
        }
        if let Some(index) = self.badly_written_product() {
            return Err(Place::Product(index));
        }
        for (index, guarded) in self.guarded.iter().enumerate() {
            let index = at(index);
            if guarded
                .guards
                .iter()
                .any(|guard| self.names(guard, Sort::Rational))
            {
                return Err(Place::Guard(index));
            }
            for (then, fact) in guarded.then.iter().enumerate() {
                if self.names(fact, Sort::Rational) {
                    return Err(Place::Then {
                        guarded: index,
                        then: at(then),
                    });
                }
            }
        }
        Ok(())
    }

    /// The first entry of `products` that is not written as one, by its
    /// number.
    fn badly_written_product(&self) -> Option<u32> {
        let mut seen = BTreeSet::new();
        let is_product: BTreeSet<Unknown> = self.products.iter().map(|p| p.unknown).collect();
        for (index, product) in self.products.iter().enumerate() {
            let within = |unknown: &Unknown| unknown.0 < self.unknowns;
            let sorted = product.factors.windows(2).all(|pair| pair[0] <= pair[1]);
            let one_sort = product
                .factors
                .iter()
                .all(|factor| self.sort(*factor) == self.sort(product.unknown));
            let fits = within(&product.unknown)
                && product.factors.len() >= 2
                && sorted
                && one_sort
                && product.factors.iter().all(within)
                && !product
                    .factors
                    .iter()
                    .any(|factor| is_product.contains(factor))
                && seen.insert(product.unknown);
            if !fits {
                return Some(at(index));
            }
        }
        None
    }

    /// The first fact or difference that names unknowns of both sorts, which
    /// no statement may (`lang.md` 3.1).
    ///
    /// # Cost
    ///
    /// One pass over the facts and the differences, two [`Problem::names`] on
    /// each term.
    pub fn mixed(&self) -> Option<Place> {
        let both =
            |term: &Linear| self.names(term, Sort::Integer) && self.names(term, Sort::Rational);
        if let Some(index) = self.facts.iter().position(both) {
            return Some(Place::Fact(at(index)));
        }
        self.differ
            .iter()
            .position(both)
            .map(|index| Place::Differ(at(index)))
    }

    /// True when the assignment is a solution: every unknown of the integer
    /// sort has a natural number, every fact is at least zero, and above it
    /// when it is strict, every difference is not zero, and under every guard
    /// that holds, so does every fact it carries.
    ///
    /// An assignment that gives no value to every unknown is not a solution.
    /// This is how the search checks a counterexample before it reports one.
    ///
    /// # Cost
    ///
    /// One [`Linear::evaluate_at`] for each fact and each difference, and for
    /// the guard of each guarded fact, and for its facts only when the guard
    /// holds. Linear in the terms of the problem, with exact rational
    /// arithmetic for each term, and a check that every unknown has a natural
    /// number first.
    pub fn holds(&self, values: &[Rational]) -> bool {
        if values.len() < self.unknowns as usize {
            return false;
        }
        let natural = |(index, value): (usize, &Rational)| {
            self.sort(Unknown(at(index))) == Sort::Rational || value.natural().is_some()
        };
        if !values
            .iter()
            .take(self.unknowns as usize)
            .enumerate()
            .all(natural)
        {
            return false;
        }
        let at_least_zero = |fact: &Linear| {
            fact.evaluate_at(values)
                .is_some_and(|value| !value.is_negative())
        };
        let stated = |(index, fact): (usize, &Linear)| {
            fact.evaluate_at(values).is_some_and(|value| {
                if self.strict.contains(&at(index)) {
                    value.is_positive()
                } else {
                    !value.is_negative()
                }
            })
        };
        self.facts.iter().enumerate().all(stated)
            && self.differ.iter().all(|differ| {
                differ
                    .evaluate_at(values)
                    .is_some_and(|value| !value.is_zero())
            })
            && self.guarded.iter().all(|guarded| {
                !guarded.guards.iter().all(at_least_zero) || guarded.then.iter().all(at_least_zero)
            })
    }
}

/// True when the term is in normal form and every unknown it mentions is
/// below `unknowns`.
///
/// # Cost
///
/// One [`Linear::is_normal`] pass over the term.
///
/// # Called by
///
/// [`Problem::check`], `lus_kernel::certificate::check`.
pub fn fits(term: &Linear, unknowns: u32) -> bool {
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

lus_image::image_struct!(Problem {
    unknowns,
    rational,
    facts,
    strict,
    differ,
    guarded,
    products,
    signed
});
lus_image::image_struct!(Guarded { guards, then });
lus_image::image_struct!(Product { unknown, factors });

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arith::linear::BigInt;

    fn int(value: i64) -> BigInt {
        BigInt::from(value)
    }

    fn nat(value: u64) -> Rational {
        Rational::from(BigInt::from(value))
    }

    #[test]
    fn a_guarded_fact_past_the_last_unknown_is_named() {
        let problem = Problem {
            unknowns: 1,
            guarded: vec![Guarded {
                guards: vec![Linear::unknown(Unknown(0))],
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
    fn an_unknown_of_the_integer_sort_takes_no_fraction_and_no_negative_number() {
        let half = Rational::new(int(1), int(2)).unwrap_or_else(Rational::zero);
        let problem = Problem {
            unknowns: 2,
            rational: BTreeSet::from([Unknown(1)]),
            ..Problem::new()
        };
        assert!(problem.holds(&[nat(3), half.clone()]));
        assert!(problem.holds(&[nat(3), half.negate()]));
        assert!(!problem.holds(&[half.clone(), half.clone()]));
        assert!(!problem.holds(&[nat(1).negate(), half]));
    }

    #[test]
    fn a_strict_fact_is_not_met_at_zero() {
        // `p > 0` and `1 - p >= 0`.
        let problem = Problem {
            unknowns: 1,
            rational: BTreeSet::from([Unknown(0)]),
            facts: vec![
                Linear::unknown(Unknown(0)),
                Linear::new(int(1), vec![(Unknown(0), int(-1))]),
            ],
            strict: BTreeSet::from([0]),
            ..Problem::new()
        };
        assert_eq!(problem.check(), Ok(()));
        assert!(!problem.holds(&[nat(0)]));
        assert!(problem.holds(&[nat(1)]));
        assert!(!problem.holds(&[nat(2)]));
    }

    #[test]
    fn a_statement_over_both_sorts_is_named() {
        let both = Linear::new(int(0), vec![(Unknown(0), int(1)), (Unknown(1), int(-1))]);
        let fact = Problem {
            unknowns: 2,
            rational: BTreeSet::from([Unknown(1)]),
            facts: vec![Linear::unknown(Unknown(0)), both.clone()],
            ..Problem::new()
        };
        assert_eq!(fact.mixed(), Some(Place::Fact(1)));
        assert_eq!(fact.check(), Err(Place::Fact(1)));
        let differ = Problem {
            unknowns: 2,
            rational: BTreeSet::from([Unknown(1)]),
            differ: vec![both],
            ..Problem::new()
        };
        assert_eq!(differ.check(), Err(Place::Differ(0)));
    }

    #[test]
    fn a_strict_fact_over_integers_and_a_guard_over_rationals_are_named() {
        let strict = Problem {
            unknowns: 1,
            facts: vec![Linear::unknown(Unknown(0))],
            strict: BTreeSet::from([0]),
            ..Problem::new()
        };
        assert_eq!(strict.check(), Err(Place::Fact(0)));
        let guarded = Problem {
            unknowns: 1,
            rational: BTreeSet::from([Unknown(0)]),
            guarded: vec![Guarded {
                guards: vec![Linear::constant(int(0))],
                then: vec![Linear::unknown(Unknown(0))],
            }],
            ..Problem::new()
        };
        assert_eq!(
            guarded.check(),
            Err(Place::Then {
                guarded: 0,
                then: 0
            })
        );
    }

    #[test]
    fn a_sort_or_a_strictness_of_what_the_problem_does_not_have_is_named() {
        let sort = Problem {
            unknowns: 1,
            rational: BTreeSet::from([Unknown(1)]),
            ..Problem::new()
        };
        assert_eq!(sort.check(), Err(Place::Rational(Unknown(1))));
        let strict = Problem {
            unknowns: 1,
            strict: BTreeSet::from([0]),
            ..Problem::new()
        };
        assert_eq!(strict.check(), Err(Place::Strict(0)));
    }
}
