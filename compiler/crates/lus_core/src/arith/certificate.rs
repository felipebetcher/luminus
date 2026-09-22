//! A certificate and its checker, the trusted page of `lang.md` 3.1.
//!
//! A certificate is a tree of steps that shows a problem has no solution in
//! natural numbers. Each step makes a new fact out of facts already in hand,
//! and each branch ends at a fact that cannot hold. Nothing here searches:
//! the search lives outside the core and is not trusted, and what it hands
//! back is read here before it is believed (`lang.md` section 0).
//!
//! Every step is sound on its own, which is why the page stays short:
//!
//! - `Add` sums facts, each times a natural number. `t >= 0` times a number
//!   that is not negative is still at least zero, and so is a sum of such.
//! - `Divide` divides a fact by a common factor of its coefficients. The sum
//!   of the divided terms is a whole number, so the constant is rounded down.
//! - `Split` cuts on a term: either `t <= at` or `t >= at + 1`, and there is
//!   no third case over whole numbers.
//! - `Use` reads one guarded fact, which is how a truncated `sub` enters
//!   (`lang.md` 3.1): with its guard in hand as a fact, what it carries is a
//!   fact too.
//! - `End` closes a branch, either at a constant fact below zero, or at a
//!   term that a `differ` says is not zero and that two facts pin to zero.
//!
//! The walk uses a stack of its own and never recurses, so a certificate that
//! is nested deeply is an error and not a crash.

use crate::arith::linear::{BigInt, Linear, Unknown};
use crate::arith::problem::{Place, Problem, fits};
use crate::error::MAX_DEPTH;
use crate::nat::BigUint;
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
    /// A fact with no unknown and a constant below zero.
    Negative(FactRef),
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
    /// A fact the problem states.
    Problem(u32),
    /// `x >= 0`, which every unknown carries (`lang.md` 3.1).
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
    /// A `Split` on a term that is not in normal form or that mentions an
    /// unknown the problem does not have.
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
    /// An `End` at a fact that has an unknown or whose constant is not below
    /// zero, so the fact can hold.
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

/// `Ok` when the certificate shows that the problem has no solution in
/// natural numbers.
///
/// This is the trusted checker of `lang.md` 3.1. It reads the certificate and
/// nothing else: what found it does not matter, and a certificate that does
/// not fit is refused with the step it fails at.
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
    enters: Vec<Linear>,
}

/// The walk: the problem, the facts in hand, the path to where it stands, and
/// what is left to read.
struct Walk<'a> {
    problem: &'a Problem,
    derived: Vec<Linear>,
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
                    let part = self.fact(*reference)?;
                    sum = sum.add(&part.scale(times));
                }
                self.down(then, vec![sum]);
            }
            Certificate::Divide {
                fact: reference,
                by,
                then,
            } => {
                let whole = self.fact(*reference)?;
                let divided = whole
                    .divide(by)
                    .ok_or_else(|| CertificateError::NotAFactor {
                        at: self.here(),
                        by: by.clone(),
                    })?;
                self.down(then, vec![divided]);
            }
            Certificate::Split {
                term,
                at,
                low,
                high,
            } => {
                if !fits(term, self.problem.unknowns) {
                    return Err(CertificateError::BadSplit { at: self.here() });
                }
                // The two sides are exhaustive over whole numbers: `term <= at`
                // and `term >= at + 1`.
                let below = Linear::constant(at.clone()).add(&term.negate());
                let above = term.add(&Linear::constant(-at.clone() - 1u32));
                self.side(high, 1, above);
                self.side(low, 0, below);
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
                if self.fact(*guard)? != held.guard {
                    return Err(CertificateError::NotTheGuard {
                        at: self.here(),
                        guarded: *guarded,
                    });
                }
                let carried = held.then.clone();
                self.down(then, carried);
            }
            Certificate::End(EndAt::Negative(reference)) => {
                let last = self.fact(*reference)?;
                if !last.is_constant() || last.constant >= BigInt::ZERO {
                    return Err(CertificateError::NotNegative { at: self.here() });
                }
            }
            Certificate::End(EndAt::Differ { differ, up, down }) => {
                let term = self
                    .problem
                    .differ
                    .get(*differ as usize)
                    .ok_or_else(|| CertificateError::NoStatement { at: self.here() })?;
                let above = self.fact(*up)?;
                let below = self.fact(*down)?;
                if above != *term || below != term.negate() {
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
    fn down(&mut self, step: &'a Certificate, enters: Vec<Linear>) {
        self.stack.push(Branch {
            step,
            above: self.derived.len(),
            depth: self.at.len(),
            which: Some(0),
            enters,
        });
    }

    /// Pushes one side of a `Split`, with the fact that side stands for.
    fn side(&mut self, step: &'a Certificate, which: u32, enters: Linear) {
        self.stack.push(Branch {
            step,
            above: self.derived.len(),
            depth: self.at.len(),
            which: Some(which),
            enters: vec![enters],
        });
    }

    /// The fact a reference names, or the error that names the step.
    fn fact(&self, reference: FactRef) -> Result<Linear, CertificateError> {
        fact(self.problem, &self.derived, reference).ok_or_else(|| CertificateError::NoFact {
            at: self.here(),
            fact: reference,
        })
    }
}

/// The fact a reference names, or `None` when the branch does not have it.
fn fact(problem: &Problem, derived: &[Linear], reference: FactRef) -> Option<Linear> {
    match reference {
        FactRef::Problem(index) => problem.facts.get(index as usize).cloned(),
        FactRef::NonNegative(Unknown(unknown)) => {
            if unknown < problem.unknowns {
                Some(Linear::unknown(Unknown(unknown)))
            } else {
                None
            }
        }
        FactRef::Derived(index) => derived.get(index as usize).cloned(),
    }
}
