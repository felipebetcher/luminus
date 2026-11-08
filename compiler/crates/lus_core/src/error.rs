//! What the core reports when it cannot go on. These are not diagnostics: the
//! elaborator turns them into one, because only it knows the spans.

use std::fmt;

/// How deep the core recurses before it gives up. Nothing here recurses on the
/// Rust stack without counting against this.
pub const MAX_DEPTH: u32 = 10_000;

/// A failure of the core. Every operation that can recurse or that reads an id
/// returns one of these instead of panicking.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CoreError {
    /// An operation went past `MAX_DEPTH`, or an evaluation past the calls
    /// its caller allowed.
    TooDeep,
    /// A function was applied to the wrong number of arguments. Terms the
    /// elaborator made cannot do this.
    Arity,
    /// An id or a range that the store or the signature does not hold. It
    /// means an id from another store, so it is a fault of the compiler.
    BadId,
    /// The body of a global was set a second time.
    BodyAlreadySet,
    /// A metavariable was solved a second time.
    AlreadySolved,
    /// A core term that cannot be: a `Proj` on a number, a `match` on a value
    /// with no branch for it. The elaborator never makes one, so it is a fault
    /// of the compiler.
    Malformed,
    /// A branch that index unification refutes: the indices of the
    /// scrutinee's type rule out its constructor (`lang.md` 2.6). A body is
    /// checked once, generic in its keys, so this only meets a copy of a
    /// checked body with values in place of its keys (`lang.md` 2.15), and
    /// the branch cannot be reached in that copy.
    Unreachable,
    /// A mention of a global, a former or a constructor of another statement
    /// that writes no instance though it has a scheme (`lang.md` 1.4). The
    /// checker writes one at every such mention, so it is a fault of the
    /// compiler.
    NoInstance,
}

impl fmt::Display for CoreError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = match self {
            CoreError::TooDeep => "the term is nested too deep",
            CoreError::Arity => "a function got the wrong number of arguments",
            CoreError::BadId => "an id that this store does not hold",
            CoreError::BodyAlreadySet => "the body of this global was already set",
            CoreError::AlreadySolved => "this metavariable was solved already",
            CoreError::Malformed => "a core term that cannot be",
            CoreError::Unreachable => "a branch that the indices rule out",
            CoreError::NoInstance => "a mention of another statement that writes no instance",
        };
        out.write_str(text)
    }
}

impl std::error::Error for CoreError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_error_says_something() {
        for error in [
            CoreError::TooDeep,
            CoreError::Arity,
            CoreError::BadId,
            CoreError::BodyAlreadySet,
            CoreError::AlreadySolved,
            CoreError::Malformed,
            CoreError::Unreachable,
            CoreError::NoInstance,
        ] {
            assert!(!error.to_string().is_empty());
        }
    }
}
