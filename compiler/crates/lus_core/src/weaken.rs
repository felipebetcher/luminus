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
//! Only an index moves. A local of the elaborator is named by `Free`, and an
//! unknown names the locals of its scope by name too (`lang.md` 2.3), so a
//! `Free` and a `Meta` stay as they are: a binder put between a term and its
//! scope changes no name. A `MetaIn` gives terms to some locals of its
//! scope, and those are renamed as every term the node holds is. The goal of
//! a decided hole is closed, so it does not move. A subterm whose summary
//! names no variable of the outer scope is given back as the id it was.

use crate::children::{Child, map_children};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::Cx;
use crate::ids::{Ix, TermId};
use crate::term::Term;

/// A copy of `term` that stands under `by` more binders than `term` does,
/// put between it and the scope it was written in.
///
/// # Cost
///
/// Free when `by` is 0. Otherwise one [`rename`] walk.
///
/// # Called by
///
/// `lus_elab::loops::value_first`, `lus_elab::matching::hypotheses_at`,
/// `lus_elab::memory::Write::here`, `lus_elab::cases::rebind`,
/// `crate::abstraction::substitute_locals`.
pub fn weaken<'r>(cx: &mut Cx<'r>, term: TermId, by: u32) -> Result<TermId, CoreError> {
    if by == 0 {
        return Ok(term);
    }
    let mut map = |Ix(ix): Ix| ix.checked_add(by).map(Ix).ok_or(CoreError::TooDeep);
    rename_at(cx, term, 0, &mut map, 0)
}

/// A copy of `term` with each variable of the scope it was written in
/// renamed as `map` says, by its index as the term sees it. A variable of a
/// binder inside the term stays, and so do a local of the elaborator and an
/// unknown, which name no index. It is what moving a term onto other binders
/// comes to, with nothing evaluated on the way.
///
/// # Cost
///
/// Walks `term` as a tree, but for a subterm whose summary names no variable
/// of the outer scope, which costs one read and is given back as it was. A
/// node shared in the store is visited once per place it is read from, with
/// no memo table. Calls `map` once per occurrence of a variable of the outer
/// scope, and adds to the store one node per node that changes, through
/// [`map_children`].
///
/// # Called by
///
/// `lus_decide::closed::scopes_written`, `lus_elab::holes::moved_onto`.
pub fn rename<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    map: &mut dyn FnMut(Ix) -> Result<Ix, CoreError>,
) -> Result<TermId, CoreError> {
    rename_at(cx, term, 0, map, 0)
}

/// The same for a term under `inside` binders of its own: a variable below
/// `inside` names one of them and stays.
fn rename_at<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    inside: u32,
    map: &mut dyn FnMut(Ix) -> Result<Ix, CoreError>,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    if !cx.store().names_var_past(term, inside) {
        return Ok(term);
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
            let mut one = |cx: &mut Cx<'r>, child: Child| {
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
