//! Where two readings of the problem of a decided hole differ (`lang.md`
//! 3.1).
//!
//! A certificate names the unknowns and the facts of a problem by number, so
//! it means something only to a reader that numbers them as the one who
//! found it did. The evidence holds the problem as it was read there. The
//! kernel reads the problem again from the goal and the hypotheses and
//! compares the two: a difference is a fault of the compiler, and it is
//! named here, at the first statement that differs, where a certificate run
//! on the wrong problem would only fail to prove its goal.

/// The first difference between the problem the kernel read and the one the
/// certificate came with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Differs {
    /// What differs.
    pub statement: Statement,
    /// The number of that statement in its list: of the fact, of the
    /// difference, of the guarded fact or of the unknown.
    pub number: u32,
    /// What the kernel read that statement from.
    pub from: From,
    /// How many unknowns the problem the certificate came with has.
    pub stated: u32,
    /// How many unknowns the problem the kernel read has.
    pub read: u32,
}

/// Which statement of a problem differs between two readings.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Statement {
    /// A fact: its term, whether it is strict, or whether there is one.
    Fact,
    /// A difference.
    Difference,
    /// A guarded fact.
    Guarded,
    /// An unknown: its sort, or whether there is one. Every statement is
    /// the same in the two readings.
    Unknown,
    /// The problem the certificate came with is not written as a problem
    /// is: a term of it is not in normal form over its unknowns.
    Written,
}

/// What a statement of the problem was read from, in the order of the
/// reading (`lang.md` 3.1, "Numbering").
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum From {
    /// The hypothesis of this number: those the decided hole holds, then
    /// the parameters of a goal of function type.
    Hypothesis(u32),
    /// The goal.
    Goal,
    /// The bounds, stated last, or nothing the kernel read.
    Bounds,
}

impl std::fmt::Display for Differs {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let what = match self.statement {
            Statement::Fact => "fact",
            Statement::Difference => "difference",
            Statement::Guarded => "guarded fact",
            Statement::Unknown => "unknown",
            Statement::Written => "problem, which is not written as one, at statement",
        };
        write!(f, "{what} {}", self.number)?;
        match self.from {
            From::Hypothesis(number) => write!(f, ", read from hypothesis {number}")?,
            From::Goal => write!(f, ", read from the goal")?,
            From::Bounds => write!(f, ", among the bounds")?,
        }
        write!(
            f,
            "; the checker read {} unknowns and the kernel {}",
            self.stated, self.read
        )
    }
}
