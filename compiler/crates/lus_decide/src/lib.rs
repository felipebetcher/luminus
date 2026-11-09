//! The search behind a decided hole (`lang.md` section 3): the congruence
//! closure over equalities, the Omega test over linear arithmetic, with
//! Fourier and Motzkin for its rational unknowns, and the proof terms and
//! certificates they hand back.
//!
//! Nothing here is trusted. The certificate a search finds is checked by
//! `lus_kernel::certificate::check`, and a proof term it builds has the type of
//! its goal, which the checker reads. This crate depends on `lus_core` and on
//! nothing else of the workspace.

pub mod closed;
pub mod closure;
pub mod contents;
mod fourier;
pub mod full;
pub mod model;
pub mod omega;
pub mod products;
pub mod proof;
mod row;

use lus_core::eval::Cx;
use lus_term::ids::{Origin, TermId};
use lus_term::term::Term;

/// A head applied to every argument (`lang.md` 2.3).
fn app<'r>(cx: &mut Cx<'r>, head: Term, args: &[TermId]) -> TermId {
    let head = cx.store_mut().add(head, Origin::CHECKER);
    apply(cx, head, args)
}

/// A head already made applied to every argument.
fn apply<'r>(cx: &mut Cx<'r>, head: TermId, args: &[TermId]) -> TermId {
    let range = cx.store_mut().add_terms(args);
    cx.store_mut().add(Term::App(head, range), Origin::CHECKER)
}
