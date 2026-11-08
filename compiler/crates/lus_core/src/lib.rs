//! The core language: terms, values, evaluation, conversion. It knows no
//! spans and no files, and depends on no other crate of the workspace.

pub mod arith;
pub mod check;
pub mod children;
pub mod class;
pub mod closed;
pub mod components;
pub mod conv;
pub mod depth;
pub mod equality;
pub mod error;
pub mod eval;
pub mod filled;
pub mod float;
pub mod ids;
pub mod index_unify;
pub mod instance;
pub mod integer;
pub mod layout;
pub mod level;
pub mod library;
pub mod make;
pub mod meta;
mod named;
pub mod nat;
pub mod objective;
pub mod part;
pub mod print;
pub mod quote;
pub mod quotient;
pub mod read_set;
pub mod region;
pub mod rewrite;
pub mod signature;
pub mod simd;
pub mod store;
pub mod strict;
pub mod term;
pub mod valid;
pub mod valid_proof;
pub mod value;
mod walk;
pub mod weaken;
pub mod zonk;

#[cfg(any(test, feature = "testing"))]
pub mod testing;

/// A length as a `u32`. A program never holds more of anything than that, so
/// the saturation is not reachable; it only keeps this total.
pub(crate) fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
