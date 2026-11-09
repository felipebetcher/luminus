//! The format of a certificate of `lang.md` 3.1: a tree of steps that shows
//! a problem has no solution. Each step makes a new fact out of facts
//! already in hand, and each branch ends at a fact that cannot hold. The
//! kernel reads one in `lus_kernel::arith`; why each step is sound is said
//! at the checker of the certificate, `lus_kernel::certificate`.

use crate::arith::linear::{BigInt, Linear, Unknown};
use crate::arith::rational::Rational;
use num_bigint::BigUint;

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
    /// A new fact: the product of two facts, each at least zero, expanded,
    /// with each product of unknowns the unknown the problem says it is
    /// (`lang.md` 3.1, "The facts of products").
    Multiply {
        /// The first fact.
        left: FactRef,
        /// The second fact.
        right: FactRef,
        /// The rest of the proof, with the product as its last derived fact.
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
    /// One guarded fact of the problem, with its guards already in hand: each
    /// fact it carries becomes a derived fact.
    Use {
        /// Which guarded fact of the problem.
        guarded: u32,
        /// The facts in hand, one for each guard of that guarded fact, in its
        /// order.
        guards: Vec<FactRef>,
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

lus_image::image_enum!(Certificate { 0 = Add { parts, then }, 1 = Divide { fact, by, then }, 2 = Split { term, at, low, high }, 3 = AddRational { parts, then }, 4 = SplitRational { term, at, low, high }, 5 = Use { guarded, guards, then }, 6 = End(a0), 7 = Multiply { left, right, then } });
lus_image::image_enum!(EndAt { 0 = Negative(a0), 1 = NotPositive(a0), 2 = Differ { differ, up, down } });
lus_image::image_enum!(FactRef { 0 = Problem(a0), 1 = NonNegative(a0), 2 = Derived(a0) });
