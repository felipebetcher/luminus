//! The core language: terms, values, evaluation, conversion. It knows no
//! spans and no files, and depends on no other crate of the workspace.

#![forbid(unsafe_code)]

pub mod arith;
pub mod check;
pub mod children;
pub mod class;
pub mod components;
pub mod conv;
pub mod depth;
pub mod error;
pub mod eval;
pub mod filled;
pub mod ids;
pub mod index_unify;
pub mod integer;
pub mod layout;
pub mod level;
pub mod library;
pub mod meta;
mod named;
pub mod nat;
pub mod objective;
pub mod part;
pub mod print;
pub mod quote;
pub mod signature;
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
