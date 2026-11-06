//! A certificate and its checker, the trusted page of `lang.md` 3.1.
//!
//! A certificate is a tree of steps that shows a problem has no solution.
//! Each step makes a new fact out of facts already in hand, and each branch
//! ends at a fact that cannot hold. Nothing here searches: the search lives
//! outside the core and is not trusted, and what it hands back is read here
//! before it is believed (`lang.md` section 0).
//!
//! Every step is sound on its own, which is why the page stays short:
//!
//! - `Sum` sums facts, each times a natural number. `t >= 0` times a number
//!   that is not negative is still at least zero, and so is a sum of such.
//! - `Divide` divides a fact by a common factor of its coefficients. The sum
//!   of the divided terms is a whole number, so the constant is rounded down.
//! - `Split` cuts on a term: either `t <= at` or `t >= at + 1`, and there is
//!   no third case over whole numbers.
//! - `Use` reads one guarded fact, which is how a truncated `truncated_difference` enters
//!   (`lang.md` 3.1): with its guard in hand as a fact, what it carries is a
//!   fact too.
//! - `End` closes a branch, either at a constant fact that cannot hold, or at
//!   a term that a `differ` says is not zero and that two facts pin to zero.
//!
//! Each step that makes a fact is in one sort, and its name says which.
//! `Sum`, `Divide`, `Split` and `Use` are over integers. Over rationals there
//! are two, and neither rounds:
//!
//! - `AddRational` sums facts, each times a rational that is not negative.
//!   The sum is strict when a fact with a multiplier above zero is: `t > 0`
//!   plus `u >= 0` is above zero, and `t > 0` times zero says nothing.
//! - `SplitRational` cuts on a term: either `t <= at` or `t > at`.
//!
//! A step over integers reads no fact that is strict or names a rational
//! unknown, and a step over rationals reads no fact of the integer sort but
//! a fact of the problem that has no unknown. So `Divide`, which is true of whole numbers only, never rounds a
//! rational, and no fact in hand is over both sorts.
//!
//! The walk uses a stack of its own and never recurses, so a certificate that
//! is nested deeply is an error and not a crash.

use crate::arith::linear::{BigInt, Linear, Unknown};
use crate::arith::problem::{Place, Problem, Sort, fits};
use crate::arith::rational::Rational;
use crate::error::MAX_DEPTH;
use crate::nat::BigUint;
use std::collections::BTreeMap;
use std::fmt;

/// One step of a certificate, with the rest of the proof under it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Certificate {
    /// A new fact: the sum of the facts named, each times a number.
    Add {
        /// The facts and what each is multiplied by.
        parts: Vec<(FactRef, BigUint)>,
        /// The rest of the proof, with the sum as its last derived fact.
        then: Box<Certificate>,
    },
    /// A new fact: the fact named with every coefficient divided by `by` and
    /// the constant divided and rounded down.
    Divide {
        /// The fact to divide.
        fact: FactRef,
        /// The common factor, which is above zero.
        by: BigUint,
        /// The rest of the proof, with the divided fact as its last one.
        then: Box<Certificate>,
    },
    /// Two branches: `at - term >= 0` on one side, `term - at - 1 >= 0` on
    /// the other.
    Split {
        /// The term the cut is on.
        term: Linear,
        /// Where it is cut.
        at: BigInt,
        /// The branch where the term is at most `at`.
        low: Box<Certificate>,
        /// The branch where the term is above `at`.
        high: Box<Certificate>,
    },
    /// A new fact over rationals: the sum of the facts named, each times a
    /// rational that is not negative. It is strict when one of the facts with
    /// a multiplier above zero is.
    AddRational {
        /// The facts and what each is multiplied by.
        parts: Vec<(FactRef, Rational)>,
        /// The rest of the proof, with the sum as its last derived fact.
        then: Box<Certificate>,
    },
    /// Two branches over rationals: `at - term >= 0` on one side,
    /// `term - at > 0` on the other.
    SplitRational {
        /// The term the cut is on.
        term: Linear,
        /// Where it is cut.
        at: Rational,
        /// The branch where the term is at most `at`.
        low: Box<Certificate>,
        /// The branch where the term is above `at`.
        high: Box<Certificate>,
    },
    /// One guarded fact of the problem, with its guard already in hand: each
    /// fact it carries becomes a derived fact.
    Use {
        /// Which guarded fact of the problem.
        guarded: u32,
        /// The fact in hand, which is the guard of that guarded fact.
        guard: FactRef,
        /// The rest of the proof.
        then: Box<Certificate>,
    },
    /// The branch ends here.
    End(EndAt),
}

/// How a branch ends: a fact that cannot hold.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EndAt {
    /// A fact with no unknown and a constant below zero: `0 <= -c` with `c`
    /// above zero.
    Negative(FactRef),
    /// A strict fact with no unknown and a constant that is not above zero:
    /// `0 < 0`, which only a sum over rationals comes to.
    NotPositive(FactRef),
    /// A term the problem says is not zero, with `t >= 0` and `-t >= 0` both
    /// in hand.
    Differ {
        /// Which difference of the problem.
        differ: u32,
        /// The fact `t >= 0`.
        up: FactRef,
        /// The fact `-t >= 0`.
        down: FactRef,
    },
}

/// Which fact a step reads.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FactRef {
    /// A fact the problem states, strict when the problem says it is.
    Problem(u32),
    /// `x >= 0`, which every unknown of the integer sort carries
    /// (`lang.md` 3.1). An unknown of the rational sort has no such fact.
    NonNegative(Unknown),
    /// A fact made on the way down this branch, counted from zero. A `Split`
    /// gives each side the facts derived above it, and what a side derives is
    /// gone when that side ends.
    Derived(u32),
}

/// Why a certificate is not a proof. Each case names the step it is at.
///
/// A step is named by the path from the root: which child was taken at each
/// level. A `Split` numbers its low side 0 and its high side 1; every other
/// step has one child, numbered 0.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CertificateError {
    /// The problem itself is not well formed, so the certificate was never
    /// read. `Problem::check` names the place.
    BadProblem(Place),
    /// The certificate is nested past the limit the core recurses to.
    TooDeep {
        /// The path to the step.
        at: Vec<u32>,
    },
    /// A step names a fact the branch does not have.
    NoFact {
        /// The path to the step.
        at: Vec<u32>,
        /// The reference that is out of range.
        fact: FactRef,
    },
    /// A `Divide` whose number is zero, or that does not divide every
    /// coefficient of the fact.
    NotAFactor {
        /// The path to the step.
        at: Vec<u32>,
        /// What the step divided by.
        by: BigUint,
    },
    /// A step that reads a fact of the other sort: a step over integers a
    /// fact that is strict or names a rational unknown, which is how a
    /// `Divide` that would round a rational is refused, or a step over
    /// rationals a fact that names an integer unknown.
    WrongSort {
        /// The path to the step.
        at: Vec<u32>,
        /// The fact the step may not read.
        fact: FactRef,
    },
    /// An `AddRational` with a multiplier below zero, which would turn its
    /// fact around.
    NegativeMultiplier {
        /// The path to the step.
        at: Vec<u32>,
    },
    /// A split on a term that is not in normal form, that mentions an unknown
    /// the problem does not have, or that names an unknown of the other sort.
    BadSplit {
        /// The path to the step.
        at: Vec<u32>,
    },
    /// A `Use` or an `End` that names a guarded fact or a difference the
    /// problem does not have.
    NoStatement {
        /// The path to the step.
        at: Vec<u32>,
    },
    /// A `Use` whose fact in hand is not the guard of the guarded fact.
    NotTheGuard {
        /// The path to the step.
        at: Vec<u32>,
        /// Which guarded fact the step named.
        guarded: u32,
    },
    /// An `End` at a fact that can hold: it has an unknown, or its constant is
    /// not below zero, and it is not a strict fact at zero.
    NotNegative {
        /// The path to the step.
        at: Vec<u32>,
    },
    /// An `End` whose two facts are not the difference and its negation, so
    /// they do not pin it to zero.
    NotTheDiffer {
        /// The path to the step.
        at: Vec<u32>,
        /// Which difference the step named.
        differ: u32,
    },
}

impl fmt::Display for CertificateError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CertificateError::BadProblem(place) => {
                write!(out, "the problem has a term that does not fit: {place:?}")
            }
            CertificateError::TooDeep { at } => {
                write!(out, "the step at {at:?} is nested too deep")
            }
            CertificateError::NoFact { at, fact } => {
                write!(out, "the step at {at:?} has no fact {fact:?}")
            }
            CertificateError::NotAFactor { at, by } => {
                write!(out, "the step at {at:?} does not divide by {by}")
            }
            CertificateError::WrongSort { at, fact } => {
                write!(
                    out,
                    "the step at {at:?} reads {fact:?}, a fact of the other sort"
                )
            }
            CertificateError::NegativeMultiplier { at } => {
                write!(
                    out,
                    "the step at {at:?} multiplies a fact by less than zero"
                )
            }
            CertificateError::BadSplit { at } => {
                write!(out, "the step at {at:?} splits on a term that does not fit")
            }
            CertificateError::NoStatement { at } => {
                write!(
                    out,
                    "the step at {at:?} names a statement the problem does not make"
                )
            }
            CertificateError::NotTheGuard { at, guarded } => {
                write!(out, "the step at {at:?} has not the guard of {guarded}")
            }
            CertificateError::NotNegative { at } => {
                write!(out, "the step at {at:?} ends at a fact that can hold")
            }
            CertificateError::NotTheDiffer { at, differ } => {
                write!(
                    out,
                    "the step at {at:?} does not pin the difference {differ} to zero"
                )
            }
        }
    }
}

impl std::error::Error for CertificateError {}

/// `Ok` when the certificate shows that the problem has no solution: no
/// natural number for each unknown of the integer sort and rational for each
/// of the rational sort meets it.
///
/// This is the trusted checker of `lang.md` 3.1. It reads the certificate and
/// nothing else: what found it does not matter, and a certificate that does
/// not fit is refused with the step it fails at.
///
/// # Cost
///
/// One [`Problem::check`] over the whole problem, then one pass over the
/// certificate, a step at a time on a stack of its own: each step is read once
/// and nothing recurses.
///
/// The facts in hand are one list for the whole walk. A branch cuts it back
/// with `truncate` to the length the branch starts at, so a branch costs only
/// what it derives, and a certificate that splits `n` times in a row costs no
/// copy of the list. A step reads each fact it names with [`fact`], which
/// copies that one fact. An `Sum` step sums its `p` parts with [`Linear::natural_sum`],
/// which copies and sorts both terms each time, so it costs `p` times the size
/// of the growing sum. `Divide` and `Split` are one pass over the terms of
/// their fact. The path of a step is built only for an error. A path past
/// [`MAX_DEPTH`] steps is refused with `TooDeep`.
///
/// # Invariants
///
/// Reads the certificate and the problem and nothing else. The problem is
/// checked first, so no step reads a term out of normal form or over an unknown
/// the problem does not have.
///
/// # Mirrors
///
/// `lus_kernel::arith::check_certificate` checks this again: a certificate
/// refutes the problem it is run on (`lang.md` 3.1).
pub fn check(problem: &Problem, certificate: &Certificate) -> Result<(), CertificateError> {
    problem.check().map_err(CertificateError::BadProblem)?;
    let mut walk = Walk {
        problem,
        derived: Vec::new(),
        at: Vec::new(),
        stack: vec![Branch {
            step: certificate,
            above: 0,
            depth: 0,
            which: None,
            enters: Vec::new(),
        }],
    };
    while let Some(branch) = walk.stack.pop() {
        walk.enter(branch)?;
    }
    Ok(())
}

/// One place still to read: a step, what it starts with, and where it sits.
///
/// The facts and the path themselves are shared by the whole walk, so a
/// branch holds only the two lengths it starts at. That keeps a deep
/// certificate linear in its depth (`lang.md` 3.1: the checker multiplies and
/// adds, and nothing else).
struct Branch<'a> {
    /// The step to read.
    step: &'a Certificate,
    /// How many facts were derived above this branch.
    above: usize,
    /// How many steps were taken above this branch.
    depth: usize,
    /// Which child of its parent this is, or `None` for the root.
    which: Option<u32>,
    /// The facts this branch starts with: what its parent derived for it.
    enters: Vec<Held>,
}

/// A fact in hand, in the sort of what made it.
#[derive(Clone)]
enum Held {
    /// `term >= 0` over integers.
    Whole(Linear),
    /// A fact over rationals.
    Fraction(Sum),
}

/// A fact over rationals: `constant + sum of terms >= 0`, or `> 0` when it is
/// strict. The terms are sorted by unknown and no coefficient is zero, as in
/// a `Linear`, so two sums that mean the same thing are the same value.
#[derive(Clone, PartialEq, Eq)]
struct Sum {
    constant: Rational,
    terms: Vec<(Unknown, Rational)>,
    strict: bool,
}

impl Sum {
    /// A term of whole coefficients as a fact over rationals.
    fn of(term: &Linear, strict: bool) -> Sum {
        Sum {
            constant: Rational::from(term.constant.clone()),
            terms: term
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, Rational::from(coefficient.clone())))
                .collect(),
            strict,
        }
    }

    /// True when the two are the same term, whatever their strictness.
    fn same_term(&self, other: &Sum) -> bool {
        self.constant == other.constant && self.terms == other.terms
    }
}

/// The walk: the problem, the facts in hand, the path to where it stands, and
/// what is left to read.
struct Walk<'a> {
    problem: &'a Problem,
    derived: Vec<Held>,
    at: Vec<u32>,
    stack: Vec<Branch<'a>>,
}

impl<'a> Walk<'a> {
    /// The path to where the walk stands. It is built only for an error.
    fn here(&self) -> Vec<u32> {
        self.at.clone()
    }

    /// Reads one step and pushes what is left to do.
    ///
    /// The stack is last in, first out, so the whole subtree of a branch is
    /// read before its next sibling is popped. Cutting the facts and the path
    /// back to the lengths the branch starts at therefore drops exactly what
    /// the branches before it derived, which is what `lang.md` 3.1 means by a
    /// branch: the low side of a `Split` never sees what the high side made.
    fn enter(&mut self, branch: Branch<'a>) -> Result<(), CertificateError> {
        self.derived.truncate(branch.above);
        self.derived.extend(branch.enters);
        self.at.truncate(branch.depth);
        if let Some(which) = branch.which {
            self.at.push(which);
        }
        if self.at.len() > MAX_DEPTH as usize {
            return Err(CertificateError::TooDeep { at: self.here() });
        }
        match branch.step {
            Certificate::Add { parts, then } => {
                let mut sum = Linear::zero();
                for (reference, times) in parts {
                    let part = self.whole(*reference)?;
                    sum = sum.add(&part.scale(times));
                }
                self.down(then, vec![Held::Whole(sum)]);
            }
            Certificate::AddRational { parts, then } => {
                let mut constant = Rational::zero();
                let mut terms: BTreeMap<Unknown, Rational> = BTreeMap::new();
                let mut strict = false;
                for (reference, times) in parts {
                    if times.is_negative() {
                        return Err(CertificateError::NegativeMultiplier { at: self.here() });
                    }
                    let part = self.fraction(*reference)?;
                    // A fact times zero adds nothing, and its strictness with
                    // it: `0 * t > 0` is not true.
                    if times.is_zero() {
                        continue;
                    }
                    constant = constant.add(&part.constant.times(times));
                    for (unknown, coefficient) in &part.terms {
                        let more = coefficient.times(times);
                        let total = terms.entry(*unknown).or_insert_with(Rational::zero);
                        *total = total.add(&more);
                    }
                    strict |= part.strict;
                }
                let sum = Sum {
                    constant,
                    terms: terms
                        .into_iter()
                        .filter(|(_, coefficient)| !coefficient.is_zero())
                        .collect(),
                    strict,
                };
                self.down(then, vec![Held::Fraction(sum)]);
            }
            Certificate::Divide {
                fact: reference,
                by,
                then,
            } => {
                // Rounding is true of whole numbers only, and `whole` gives no
                // fact with a rational unknown in it (`lang.md` 3.1).
                let whole = self.whole(*reference)?;
                let divided = whole
                    .divide(by)
                    .ok_or_else(|| CertificateError::NotAFactor {
                        at: self.here(),
                        by: by.clone(),
                    })?;
                self.down(then, vec![Held::Whole(divided)]);
            }
            Certificate::Split {
                term,
                at,
                low,
                high,
            } => {
                if !fits(term, self.problem.unknowns) || self.problem.names(term, Sort::Rational) {
                    return Err(CertificateError::BadSplit { at: self.here() });
                }
                // The two sides are exhaustive over whole numbers: `term <= at`
                // and `term >= at + 1`.
                let below = Linear::constant(at.clone()).add(&term.negate());
                let above = term.add(&Linear::constant(-at.clone() - 1u32));
                self.side(high, 1, Held::Whole(above));
                self.side(low, 0, Held::Whole(below));
            }
            Certificate::SplitRational {
                term,
                at,
                low,
                high,
            } => {
                if !fits(term, self.problem.unknowns) || self.problem.names(term, Sort::Integer) {
                    return Err(CertificateError::BadSplit { at: self.here() });
                }
                // The two sides are exhaustive over rationals: `term <= at`
                // and `term > at`. Nothing is added to `at` on the high side,
                // because there is no next rational.
                let mut below = Sum::of(&term.negate(), false);
                below.constant = below.constant.add(at);
                let mut above = Sum::of(term, true);
                above.constant = above.constant.add(&at.negate());
                self.side(high, 1, Held::Fraction(above));
                self.side(low, 0, Held::Fraction(below));
            }
            Certificate::Use {
                guarded,
                guard,
                then,
            } => {
                let held = self
                    .problem
                    .guarded
                    .get(*guarded as usize)
                    .ok_or_else(|| CertificateError::NoStatement { at: self.here() })?;
                // The fact in hand has to be the guard itself, term for term.
                // A fact that only implies it is not enough: the problem
                // states what holds under that guard and under no other.
                if self.whole(*guard)? != held.guard {
                    return Err(CertificateError::NotTheGuard {
                        at: self.here(),
                        guarded: *guarded,
                    });
                }
                let carried = held.then.iter().cloned().map(Held::Whole).collect();
                self.down(then, carried);
            }
            Certificate::End(EndAt::Negative(reference)) => {
                let below_zero = match self.fact(*reference)? {
                    Held::Whole(last) => last.is_constant() && last.constant < BigInt::ZERO,
                    Held::Fraction(last) => last.terms.is_empty() && last.constant.is_negative(),
                };
                if !below_zero {
                    return Err(CertificateError::NotNegative { at: self.here() });
                }
            }
            Certificate::End(EndAt::NotPositive(reference)) => {
                // `c > 0` cannot hold when `c` is zero or below. A fact that
                // is not strict holds at zero, so it does not end a branch
                // here.
                let cannot_hold = match self.fact(*reference)? {
                    Held::Whole(_) => false,
                    Held::Fraction(last) => {
                        last.strict && last.terms.is_empty() && !last.constant.is_positive()
                    }
                };
                if !cannot_hold {
                    return Err(CertificateError::NotNegative { at: self.here() });
                }
            }
            Certificate::End(EndAt::Differ { differ, up, down }) => {
                let term = self
                    .problem
                    .differ
                    .get(*differ as usize)
                    .ok_or_else(|| CertificateError::NoStatement { at: self.here() })?;
                // A strict fact says more than the same fact that is not, so
                // either pins its side.
                let above = self.fact(*up)?.sum();
                let below = self.fact(*down)?.sum();
                if !above.same_term(&Sum::of(term, false))
                    || !below.same_term(&Sum::of(&term.negate(), false))
                {
                    return Err(CertificateError::NotTheDiffer {
                        at: self.here(),
                        differ: *differ,
                    });
                }
            }
        }
        Ok(())
    }

    /// Pushes the one child of a step, with the facts the step derived.
    fn down(&mut self, step: &'a Certificate, enters: Vec<Held>) {
        self.stack.push(Branch {
            step,
            above: self.derived.len(),
            depth: self.at.len(),
            which: Some(0),
            enters,
        });
    }

    /// Pushes one side of a `Split`, with the fact that side stands for.
    fn side(&mut self, step: &'a Certificate, which: u32, enters: Held) {
        self.stack.push(Branch {
            step,
            above: self.derived.len(),
            depth: self.at.len(),
            which: Some(which),
            enters: vec![enters],
        });
    }

    /// The fact a reference names, or the error that names the step.
    fn fact(&self, reference: FactRef) -> Result<Held, CertificateError> {
        match fact(self.problem, &self.derived, reference) {
            Ok(Some(held)) => Ok(held),
            Ok(None) => Err(CertificateError::NoFact {
                at: self.here(),
                fact: reference,
            }),
            Err(WrongSort) => Err(self.wrong_sort(reference)),
        }
    }

    /// The fact a step over integers reads: one that is not strict and names
    /// no rational unknown.
    fn whole(&self, reference: FactRef) -> Result<Linear, CertificateError> {
        match self.fact(reference)? {
            Held::Whole(term) => Ok(term),
            Held::Fraction(_) => Err(self.wrong_sort(reference)),
        }
    }

    /// The fact a step over rationals reads: one of the rational sort, and a
    /// fact of the problem that has no unknown, which says the same of both
    /// sorts. A derived fact of the integer sort is not read, with an
    /// unknown or without: it has the sort of the step that derived it
    /// (`lang.md` 3.1).
    fn fraction(&self, reference: FactRef) -> Result<Sum, CertificateError> {
        match self.fact(reference)? {
            Held::Fraction(sum) => Ok(sum),
            Held::Whole(term) if term.is_constant() && matches!(reference, FactRef::Problem(_)) => {
                Ok(Sum::of(&term, false))
            }
            Held::Whole(_) => Err(self.wrong_sort(reference)),
        }
    }

    /// The error of a step that reads a fact of the other sort.
    fn wrong_sort(&self, reference: FactRef) -> CertificateError {
        CertificateError::WrongSort {
            at: self.here(),
            fact: reference,
        }
    }
}

impl Held {
    /// The fact as one over rationals, which is how two facts of either sort
    /// are compared.
    fn sum(self) -> Sum {
        match self {
            Held::Whole(term) => Sum::of(&term, false),
            Held::Fraction(sum) => sum,
        }
    }
}

/// A reference to the `x >= 0` of an unknown that carries none.
struct WrongSort;

/// The fact a reference names, `None` when the branch does not have it.
///
/// A fact of the problem is over rationals when it is strict or names a
/// rational unknown, and over integers otherwise; `Problem::check` has seen
/// that it names one sort only.
fn fact(
    problem: &Problem,
    derived: &[Held],
    reference: FactRef,
) -> Result<Option<Held>, WrongSort> {
    match reference {
        FactRef::Problem(index) => Ok(problem.facts.get(index as usize).map(|term| {
            let strict = problem.strict.contains(&index);
            if strict || problem.names(term, Sort::Rational) {
                Held::Fraction(Sum::of(term, strict))
            } else {
                Held::Whole(term.clone())
            }
        })),
        FactRef::NonNegative(Unknown(unknown)) => {
            if unknown >= problem.unknowns {
                Ok(None)
            } else if problem.sort(Unknown(unknown)) == Sort::Rational {
                // Nothing is built into a rational: that a part is above
                // zero is a fact the problem states (`lang.md` 3.1).
                Err(WrongSort)
            } else {
                Ok(Some(Held::Whole(Linear::unknown(Unknown(unknown)))))
            }
        }
        FactRef::Derived(index) => Ok(derived.get(index as usize).cloned()),
    }
}

lus_image::image_enum!(Certificate { 0 = Add { parts, then }, 1 = Divide { fact, by, then }, 2 = Split { term, at, low, high }, 3 = AddRational { parts, then }, 4 = SplitRational { term, at, low, high }, 5 = Use { guarded, guard, then }, 6 = End(a0) });
lus_image::image_enum!(EndAt { 0 = Negative(a0), 1 = NotPositive(a0), 2 = Differ { differ, up, down } });
lus_image::image_enum!(FactRef { 0 = Problem(a0), 1 = NonNegative(a0), 2 = Derived(a0) });
