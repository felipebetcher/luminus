//! A node of a term built again over other children: the inverse of
//! `lus_term::children::children`, which gives the children in the order
//! read here.

use crate::eval::Cx;
use lus_term::children::{Child, children};
use lus_term::error::CoreError;
use lus_term::ids::{TelescopeId, TermId};
use lus_term::store::TermStore;
use lus_term::term::{Binder, BranchData, FixData, InPlace, LetData, MatchData, Range, Term};

/// The node `node` with each term it holds replaced by what `map` gives of
/// it, read as [`children`] reads them: in the order they are written, each
/// with the binders it stands under past the node. `None` when `map` gave
/// every child back as it was, so a walk that changes nothing keeps the ids
/// it had.
///
/// # Cost
///
/// Reads the children once, calls `map` once per child in order, and then
/// builds the node again only when some child changed. The cost beyond `map`
/// is the number of children, plus one new node, and a new telescope, branch
/// list or flat list, in the store, when the node is rebuilt. A `Match`
/// copies its branch list. `map` itself usually walks the child, so the whole
/// walk is a pass over the term as a tree.
///
/// # Called by
///
/// [`crate::weaken::rename`], [`crate::zonk::zonk_at`],
/// `lus_elab::cases::rebind`.
pub fn map_children<'r>(
    cx: &mut Cx<'r>,
    node: Term,
    map: &mut dyn FnMut(&mut Cx<'r>, Child) -> Result<TermId, CoreError>,
) -> Result<Option<Term>, CoreError> {
    let mut held = children(cx.store(), cx.signature(), node)?;
    let mut changed = false;
    // Each child is replaced in place by what `map` made of it.
    for at in 0..held.len() {
        let Some(child) = held.get(at).copied() else {
            break;
        };
        let term = map(cx, child)?;
        changed |= term != child.term;
        if let Some(slot) = held.get_mut(at) {
            slot.term = term;
        }
    }
    if !changed {
        return Ok(None);
    }
    let mut parts = held.iter().map(|child| child.term);
    let rebuilt = with_children(cx.store_mut(), node, &mut parts)?;
    // A node holds as many terms after as before.
    if parts.next().is_some() {
        return Err(CoreError::Malformed);
    }
    Ok(Some(rebuilt))
}

/// The node `node` over other terms, taken from `parts` in the order
/// [`children`] gives them.
fn with_children(
    store: &mut TermStore,
    node: Term,
    parts: &mut dyn Iterator<Item = TermId>,
) -> Result<Term, CoreError> {
    let mut next = || parts.next().ok_or(CoreError::Malformed);
    Ok(match node {
        Term::Global(id, levels) => Term::Global(id, terms_with(store, levels.len(), &mut next)?),
        Term::TypeCon(id, levels) => Term::TypeCon(id, terms_with(store, levels.len(), &mut next)?),
        Term::Ctor(id, levels) => Term::Ctor(id, terms_with(store, levels.len(), &mut next)?),
        Term::Var(_)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::Integer(..)
        | Term::Str(_)
        | Term::Decided(_) => node,
        Term::MetaIn(meta, args) => Term::MetaIn(meta, terms_with(store, args.len(), &mut next)?),
        Term::Pi(telescope, _, class) => {
            let telescope = telescope_with(store, telescope, &mut next)?;
            Term::Pi(telescope, next()?, class)
        }
        Term::Lam(telescope, _) => {
            let telescope = telescope_with(store, telescope, &mut next)?;
            Term::Lam(telescope, next()?)
        }
        Term::App(_, args) => {
            let fun = next()?;
            let args = terms_with(store, args.len(), &mut next)?;
            Term::App(fun, args)
        }
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            let made = LetData {
                ty: next()?,
                value: next()?,
                body: next()?,
                ..data
            };
            Term::Let(store.add_let(made))
        }
        Term::TupleTy(telescope, class) => {
            Term::TupleTy(telescope_with(store, telescope, &mut next)?, class)
        }
        Term::Tuple(_, fields) => {
            let ty = next()?;
            Term::Tuple(ty, terms_with(store, fields.len(), &mut next)?)
        }
        Term::Proj(_, field, name) => Term::Proj(next()?, field, name),
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            let scrutinee = next()?;
            let motive = next()?;
            let written: Vec<BranchData> = store.branches(data.branches).to_vec();
            let mut branches = Vec::with_capacity(written.len());
            for branch in &written {
                let hypotheses = telescope_with(store, branch.hypotheses, &mut next)?;
                branches.push(BranchData {
                    hypotheses,
                    body: next()?,
                    ..*branch
                });
            }
            let default = match data.default {
                Some(_) => Some(next()?),
                None => None,
            };
            let place = match data.place {
                Some(_) => Some(InPlace {
                    at: next()?,
                    access: next()?,
                }),
                None => None,
            };
            let of = match data.of {
                Some(_) => Some(next()?),
                None => None,
            };
            let respects = match data.respects {
                Some(_) => Some(next()?),
                None => None,
            };
            let invert = match data.invert {
                Some(invert) => Some(terms_with(store, invert.len, &mut next)?),
                None => None,
            };
            let branches = store.add_branches(&branches);
            Term::Match(store.add_match(MatchData {
                scrutinee,
                motive,
                branches,
                default,
                place,
                of,
                respects,
                invert,
                ..data
            }))
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            let telescope = telescope_with(store, data.telescope, &mut next)?;
            let made = FixData {
                telescope,
                result: next()?,
                body: next()?,
                ..data
            };
            Term::Fix(store.add_fix(made))
        }
        Term::Const(..) => Term::Const(next()?, next()?),
        Term::Array(..) => Term::Array(next()?, next()?),
        Term::List(_, items) => {
            let elem = next()?;
            Term::List(elem, terms_with(store, items.len(), &mut next)?)
        }
        Term::Repeat(..) => Term::Repeat(next()?, next()?, next()?),
        Term::Cast(parts) => Term::Cast(terms_with(store, parts.len(), &mut next)?),
        Term::Ap(parts) => Term::Ap(terms_with(store, parts.len(), &mut next)?),
        Term::Form(id) => {
            let form = store.form(id).ok_or(CoreError::BadId)?;
            let count = store.form_parts(form).len();
            let made: Vec<TermId> = (0..count).map(|_| next()).collect::<Result<_, _>>()?;
            let form = store
                .form_with_parts(form, &made)
                .ok_or(CoreError::Malformed)?;
            Term::Form(store.add_form(form))
        }
    })
}

/// A telescope like `telescope` over other types and defaults, taken in
/// the order `lus_term::children::telescope_children` adds them.
fn telescope_with(
    store: &mut TermStore,
    telescope: TelescopeId,
    next: &mut dyn FnMut() -> Result<TermId, CoreError>,
) -> Result<TelescopeId, CoreError> {
    let written = store.telescope(telescope).ok_or(CoreError::BadId)?.to_vec();
    let mut binders = Vec::with_capacity(written.len());
    for binder in &written {
        let ty = next()?;
        let default = match binder.default {
            Some(_) => Some(next()?),
            None => None,
        };
        binders.push(Binder {
            ty,
            default,
            ..*binder
        });
    }
    Ok(store.add_telescope(&binders))
}

/// A range of `count` terms taken in order.
fn terms_with(
    store: &mut TermStore,
    count: u32,
    next: &mut dyn FnMut() -> Result<TermId, CoreError>,
) -> Result<Range<TermId>, CoreError> {
    let made: Vec<TermId> = (0..count).map(|_| next()).collect::<Result<_, _>>()?;
    Ok(store.add_terms(&made))
}
