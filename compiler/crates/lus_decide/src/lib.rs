//! The search behind a decided hole (`lang.md` section 3): the congruence
//! closure over equalities, the Omega test over linear arithmetic, with
//! Fourier and Motzkin for its rational unknowns, and the proof terms and
//! certificates they hand back.
//!
//! Nothing here is trusted. The certificate a search finds is checked by
//! `lus_core::arith::certificate`, and a proof term it builds has the type of
//! its goal, which the checker reads. This crate depends on `lus_core` and on
//! nothing else of the workspace.

#![forbid(unsafe_code)]

pub mod closed;
pub mod closure;
pub mod contents;
mod fourier;
pub mod full;
pub mod model;
pub mod omega;
pub mod proof;
