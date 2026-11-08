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
//! A meta reads the levels of the scope it was made in. One made in the
//! scope the term was written in reads levels the move does not change, so
//! it stays; one made under a binder of the term reads levels that move, so
//! it is written with the variables of its scope first, and those move as
//! every variable does (`lang.md` 2.3). The goal of a decided hole is
//! closed, so it does not move. A subterm that holds no variable of the
//! outer scope is given back as the id it was.

use crate::eval::Cx;
use crate::rebuild::map_children;
use lus_term::children::Child;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Ix, Lvl, TermId};
use lus_term::term::Term;

/// A copy of `term`, which stands under `depth` binders, that stands under
/// `by` more binders than `term` does.
///
/// # Cost
///
/// Free when `by` is 0. Otherwise one [`rename`] walk: it visits every node
/// of `term` as a tree, a node shared in the store once per place it is
/// read from, and adds one node to the store per node that changes. There
/// is no memo table. A meta made under a binder of the term adds one
/// variable for each level of its scope a solution may name.
///
/// # Called by
///
/// `lus_elab::loops::value_first`, `lus_elab::matching::hypotheses_at`,
/// `lus_elab::memory::Write::here`, `lus_elab::cases::rebind`,
/// `crate::strict::captured_in`.
pub fn weaken<'r>(cx: &mut Cx<'r>, term: TermId, depth: Lvl, by: u32) -> Result<TermId, CoreError> {
    if by == 0 {
        return Ok(term);
    }
    let mut map = |Ix(ix): Ix| ix.checked_add(by).map(Ix).ok_or(CoreError::TooDeep);
    let walk = Walk {
        depth,
        keeps: depth,
    };
    rename_at(cx, term, 0, &mut map, walk, 0)
}

/// Where a renaming stands: the depth of the term it starts from, and the
/// levels below which it moves no variable.
#[derive(Clone, Copy)]
struct Walk {
    depth: Lvl,
    keeps: Lvl,
}

/// A copy of `term`, which stands under `depth` binders, with each variable
/// of the scope it was written in renamed as `map` says, by its index as the
/// term sees it. A variable of a binder inside the term stays. A meta is
/// written with the variables of its scope first, and they are renamed as
/// every variable is (`lang.md` 2.3). It is what moving a term onto other
/// binders comes to, with nothing evaluated on the way.
///
/// # Cost
///
/// Walks the whole of `term` once as a tree: a node shared in the store is
/// visited once per place it is read from, with no memo table. Calls `map`
/// once per occurrence of a variable of the outer scope, and adds to the
/// store one node per node that changes, through [`map_children`]. A
/// subterm with nothing renamed is given back as it was, without a new node.
/// A meta adds one variable for each level of its scope a solution may name.
///
/// # Called by
///
/// `lus_decide::closed::scopes_written`, `lus_elab::holes::moved_onto`.
pub fn rename<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    depth: Lvl,
    map: &mut dyn FnMut(Ix) -> Result<Ix, CoreError>,
) -> Result<TermId, CoreError> {
    let walk = Walk {
        depth,
        keeps: Lvl(0),
    };
    rename_at(cx, term, 0, map, walk, 0)
}

/// The same for a term under `inside` binders of its own: a variable below
/// `inside` names one of them and stays.
fn rename_at<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    inside: u32,
    map: &mut dyn FnMut(Ix) -> Result<Ix, CoreError>,
    walk: Walk,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    let moved = match node {
        Term::Meta(meta) if cx.metas().depth(meta).0 <= walk.keeps.0 => return Ok(term),
        // The variables of its scope move, so they are written out first.
        Term::Meta(meta) => {
            let here = Lvl(walk.depth.0.saturating_add(inside));
            let written = crate::meta::scope_written(cx, meta, here)?;
            return rename_at(cx, written, inside, map, walk, rec.saturating_add(1));
        }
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
                rename_at(cx, child.term, under, map, walk, rec.saturating_add(1))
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
