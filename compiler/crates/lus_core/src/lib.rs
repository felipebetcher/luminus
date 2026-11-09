//! The checker's logic over the core: values, evaluation, conversion,
//! levels and the passes. The data it works on is `lus_term`. It knows no
//! spans and no files.

pub mod arith;
pub mod check;
pub mod class;
pub mod closed;
pub use lus_term::components;
pub mod conv;
pub mod depth;
pub mod equality;
pub mod eval;
pub mod filled;
pub mod float;
pub mod index_unify;
pub mod instance;
pub mod integer;
pub mod layout;
pub mod level;
pub mod make;
pub mod meta;
mod named;
pub mod nat;
pub mod objective;
pub mod operators;
pub mod part;
pub mod print;
pub mod quote;
pub mod quotient;
pub mod rebuild;
pub mod region;
pub mod rewrite;
pub mod simd;
pub mod strict;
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
