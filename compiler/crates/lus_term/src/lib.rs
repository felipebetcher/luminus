//! The data of the core: ids, terms and their store, the signature, the
//! tables the passes of the checker fill, and the formats of what the
//! checker hands the kernel. It evaluates nothing and searches nothing:
//! `lus_kernel` reads it and checks it, and `lus_core` is the checker's
//! logic over it (`docs/compiler.md` section 2).

#![forbid(unsafe_code)]

pub mod arith;
pub mod bits;
pub mod check;
pub mod children;
pub mod components;
pub mod error;
pub mod float;
pub mod ids;
pub mod instance;
pub mod integer;
pub mod library;
pub mod read_set;
pub mod rewrite;
pub mod signature;
pub mod store;
pub mod term;

/// A length as a `u32`. A program never holds more of anything than that, so
/// the saturation is not reachable; it only keeps this total.
pub(crate) fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
