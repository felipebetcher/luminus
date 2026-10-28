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
///
/// # Cost
///
/// Free when `by` is 0. Otherwise one [`rename`] walk: it visits every node
/// of `term` as a tree, a node shared in the store once per place it is
/// read from, and adds one node to the store per node that changes. There
/// is no memo table.
///
/// # Called by
///
/// `lus_elab::loops::value_first`, `lus_elab::matching::hypotheses_at`,
/// `lus_elab::memory::Write::here`, `lus_elab::cases::rebind`.
pub fn weaken(cx: &mut Cx, term: TermId, by: u32) -> Result<TermId, CoreError> {
    if by == 0 {
        return Ok(term);
    }
    rename_at(
        cx,
        term,
        0,
        &mut |Ix(ix)| ix.checked_add(by).map(Ix).ok_or(CoreError::TooDeep),
        0,
    )
}

/// A copy of `term` with each variable of the scope it was written in
/// renamed as `map` says, by its index as the term sees it. A variable of a
/// binder inside the term stays. It is what moving a term onto other
/// binders comes to, with nothing evaluated on the way.
///
/// # Cost
///
/// Walks the whole of `term` once as a tree: a node shared in the store is
/// visited once per place it is read from, with no memo table. Calls `map`
/// once per occurrence of a variable of the outer scope, and adds to the
/// store one node per node that changes, through [`map_children`]. A
/// subterm with nothing renamed is given back as it was, without a new node.
///
/// # Called by
///
/// [`weaken`].
pub fn rename(
    cx: &mut Cx,
    term: TermId,
    map: &mut dyn FnMut(Ix) -> Result<Ix, CoreError>,
) -> Result<TermId, CoreError> {
    rename_at(cx, term, 0, map, 0)
}

/// The same for a term under `inside` binders of its own: a variable below
/// `inside` names one of them and stays.
fn rename_at(
    cx: &mut Cx,
    term: TermId,
    inside: u32,
    map: &mut dyn FnMut(Ix) -> Result<Ix, CoreError>,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    let moved = match node {
        Term::Var(Ix(ix)) if ix < inside => return Ok(term),
        Term::Var(Ix(ix)) => {
            let Ix(outer) = map(Ix(ix.saturating_sub(inside)))?;
            let renamed = Term::Var(Ix(outer.checked_add(inside).ok_or(CoreError::TooDeep)?));
            if renamed == node {
                return Ok(term);
            }
            renamed
        }
        _ => {
            let mut one = |cx: &mut Cx, child: Child| {
                let under = inside.saturating_add(child.binders);
                rename_at(cx, child.term, under, map, rec.saturating_add(1))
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
