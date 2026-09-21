//! What the core reports when it cannot go on. These are not diagnostics: the
//! elaborator turns them into one, because only it knows the spans.

use std::fmt;

/// How deep the core recurses before it gives up. Nothing here recurses on the
/// Rust stack without counting against this (m2.md A1).
pub const MAX_DEPTH: u32 = 10_000;

/// A failure of the core. Every operation that can recurse or that reads an id
/// returns one of these instead of panicking.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CoreError {
    /// An operation went past `MAX_DEPTH`.
    TooDeep,
    /// A function was applied to the wrong number of arguments. Terms the
    /// elaborator made cannot do this.
    Arity,
    /// An id or a range that the store or the signature does not hold. It
    /// means an id from another store, so it is a fault of the compiler.
    BadId,
    /// The body of a global was set a second time.
    BodyAlreadySet,
}

impl fmt::Display for CoreError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = match self {
            CoreError::TooDeep => "the term is nested too deep",
            CoreError::Arity => "a function got the wrong number of arguments",
            CoreError::BadId => "an id that this store does not hold",
            CoreError::BodyAlreadySet => "the body of this global was already set",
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
        ] {
            assert!(!error.to_string().is_empty());
        }
    }

    #[test]
    fn the_depth_limit_is_the_one_the_plan_fixes() {
        assert_eq!(MAX_DEPTH, 10_000);
    }
}
