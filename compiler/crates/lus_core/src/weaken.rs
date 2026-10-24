//! Moving a term under binders it did not stand under.
//!
//! `weaken` copies a term so that it stands under `by` more binders, put
//! between it and the scope it was written in: every variable that names a
//! binder of that scope moves past the new ones, and nothing else changes.
//! Evaluating the term and quoting it under the new binders would give the
//! same meaning, and would inline every `Let` on the way: a term that runs
//! would then run the definition of a local where the program reads the
//! local (`zonk.rs` says the same of a whole body).
//!
//! A meta is closed and takes the variables it may use as arguments, and the
//! goal of a decided hole is closed, so neither moves (`children.rs` gives
//! neither a child). A subterm that holds no variable of the outer scope is
//! given back as the id it was.

use crate::children::{Child, map_children};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::Cx;
use crate::ids::{Ix, TermId};
use crate::term::Term;

/// A copy of `term` that stands under `by` more binders than `term` does.
pub fn weaken(cx: &mut Cx, term: TermId, by: u32) -> Result<TermId, CoreError> {
    if by == 0 {
        return Ok(term);
    }
    weaken_at(cx, term, (0, by), 0)
}

/// The same for a term under `inside` binders of its own: a variable below
/// `inside` names one of them and stays.
fn weaken_at(
    cx: &mut Cx,
    term: TermId,
    (inside, by): (u32, u32),
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    let moved = match node {
        Term::Var(Ix(ix)) if ix < inside => return Ok(term),
        Term::Var(Ix(ix)) => Term::Var(Ix(ix.checked_add(by).ok_or(CoreError::TooDeep)?)),
        _ => {
            let mut one = |cx: &mut Cx, child: Child| {
                let under = inside.saturating_add(child.binders);
                weaken_at(cx, child.term, (under, by), rec.saturating_add(1))
            };
            match map_children(cx, node, &mut one)? {
                Some(moved) => moved,
                None => return Ok(term),
            }
        }
    };
    // The copy stands where the term it was copied from stood.
    let origin = cx.store().origin(term).ok_or(CoreError::BadId)?;
    Ok(cx.store_mut().add(moved, origin))
}
