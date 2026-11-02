//! Closing a binder over locals of the elaborator, and opening one.
//!
//! The elaborator names each of its locals by a `LocalId` and writes
//! `Term::Free` for it; a de Bruijn index is made only where the binder of
//! the local is closed around a term, as Lean 4 makes one in
//! `Expr.abstractRange` and `mkLambdaFVars`. So a binding put in front of a
//! statement after the statement was written is one more local, and no term
//! that names another local changes.
//!
//! A walk goes only into a node whose summary says it may name one of the
//! locals it looks for (`TermStore::may_name_locals`), and keeps the node it
//! made for each node and depth, so a node reached again is one lookup: the
//! walk is linear in the term as a graph, as Lean's cache of shared
//! subterms makes it. An unknown names the locals of its scope by no node
//! (`lang.md` 2.3), so a walk asks its scope: a local it keeps and the
//! walk closes is given the variable of the binder, by a `MetaIn`. The goal
//! of a decided hole is closed, so no walk goes into one.
//!
//! A node made apart (`TermStore::add_apart`) is written over later with
//! what the elaborator finds for that place, which names locals by name as
//! everything it writes does. The node is read where it was made too, as the
//! argument of a class check or of a request is: closing a binder over it
//! leaves it as it is, puts a copy made apart in the closed term, and notes
//! the copy with the closing. [`overwrite`] writes the node, then each copy
//! closed the same way, so the write lands in every place that holds it.

use std::sync::Arc;

use crate::children::{Child, map_children};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::Cx;
use crate::ids::{IdMap, Ix, LocalId, MetaId, Origin, TermId};
use crate::store::Closing;
use crate::term::{Binder, ScopeArg, Term};
use crate::weaken::weaken;

/// `term`, where `locals` are free, made to stand under `locals.len()`
/// binders put around it, outermost first: under `k` binders of the term,
/// `Free(locals[i])` becomes `Var(k + n - 1 - i)`. A `Meta` or `MetaIn`
/// whose unknown keeps one of them in its scope gives it the same variable
/// as a `ScopeArg`. A node made apart stays as it is: the closed term holds
/// a copy made apart, noted with the closing for what overwrites the node
/// later. A subterm whose summary names none of `locals` is given back as
/// it is.
///
/// # Cost
///
/// One walk of the nodes of `term` whose summary may name one of `locals`,
/// each node once for each number of binders it is reached under, with one
/// lookup in a hash map for each: a subterm that names none costs one read
/// of its summary. Each node that changes adds one node to the store, as
/// [`map_children`] does. An unknown met costs one question of its scope
/// for each local closed, or one walk of the locals it keeps, whichever is
/// shorter. A node made apart adds its copy and one closing noted in the
/// store.
///
/// # Invariants
///
/// A local named twice in `locals` is the innermost of the two, as a binder
/// hides another of the same local.
///
/// # Called by
///
/// `lus_elab::ctx::Ctx::close_over`, [`abstract_telescope`], [`overwrite`].
pub fn abstract_locals<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    locals: &[LocalId],
) -> Result<TermId, CoreError> {
    if locals.is_empty() {
        return Ok(term);
    }
    Closer::new(Arc::from(locals)).term(cx, term, 0, 0)
}

/// The binders of a telescope over `locals`, binder `i`'s type and default
/// abstracted over `locals[..i]`: binder `i` binds `locals[i]`.
///
/// # Cost
///
/// One [`abstract_locals`] for the type and one for the default of each
/// binder, with a memo of its own each.
///
/// # Invariants
///
/// There is one binder for each local, or the answer is `Malformed`.
///
/// # Called by
///
/// `lus_elab::ctx::Ctx::close_telescope`.
pub fn abstract_telescope<'r>(
    cx: &mut Cx<'r>,
    binders: &[Binder],
    locals: &[LocalId],
) -> Result<Vec<Binder>, CoreError> {
    if binders.len() != locals.len() {
        return Err(CoreError::Malformed);
    }
    let mut closed = Vec::with_capacity(binders.len());
    for (at, binder) in binders.iter().enumerate() {
        let before = locals.get(..at).ok_or(CoreError::Malformed)?;
        let ty = abstract_locals(cx, binder.ty, before)?;
        let default = match binder.default {
            Some(default) => Some(abstract_locals(cx, default, before)?),
            None => None,
        };
        closed.push(Binder {
            ty,
            default,
            ..*binder
        });
    }
    Ok(closed)
}

/// `term` with each `Free` that `args` names replaced by its term, moved
/// under the binders of `term` it stands under. A `Meta` or `MetaIn` whose
/// unknown keeps one of those locals in its scope is given the local's term
/// as a `ScopeArg`.
///
/// # Cost
///
/// One walk as [`abstract_locals`] makes, over the nodes that may name one of
/// the locals of `args`, and one [`weaken`] of the term of a local for each
/// number of binders it is put under, kept for the next use.
///
/// # Invariants
///
/// A node made apart is copied as any node is: what is written over it
/// later does not reach the copy, so the caller substitutes in a term none
/// of whose nodes made apart is still to be written. A local named twice in
/// `args` takes the last term.
///
/// # Called by
///
/// `crate::zonk::zonk_at`.
pub fn substitute_locals<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    args: &[ScopeArg],
) -> Result<TermId, CoreError> {
    let Some(least) = args.iter().map(|arg| arg.local).min() else {
        return Ok(term);
    };
    let mut walk = Substitute {
        args: args.iter().map(|arg| (arg.local, arg.term)).collect(),
        least,
        memo: IdMap::default(),
        moved: IdMap::default(),
    };
    walk.term(cx, term, 0, 0)
}

/// The opposite of [`abstract_locals`]: the `n` outermost binders of the
/// scope of `term` opened as `locals`, `n` the number of `locals`. Under `k`
/// binders of the term, `Var(k + n - 1 - i)` becomes `Free(locals[i])`, and
/// an index past the `n` binders comes down by `n`.
///
/// # Cost
///
/// One walk of the nodes of `term` whose summary names an index past the
/// binders of the term above them, each node once for each number of
/// binders it is reached under, with one lookup in a hash map for each.
/// Each node that changes adds one node to the store.
///
/// # Invariants
///
/// An unknown names no index, so it stays. A node made apart is copied as
/// any node is: what is written over it later does not reach the copy, so
/// the caller opens a term none of whose nodes made apart is still to be
/// written.
pub fn instantiate_locals<'r>(
    cx: &mut Cx<'r>,
    term: TermId,
    locals: &[LocalId],
) -> Result<TermId, CoreError> {
    if locals.is_empty() {
        return Ok(term);
    }
    let mut walk = Open {
        locals,
        memo: IdMap::default(),
    };
    walk.term(cx, term, 0, 0)
}

/// Overwrites a node made apart with the node of `term`, and each copy a
/// closing made of it with `term` closed the same way: what the elaborator
/// writes there later names locals by `Free`, as everything else does.
/// False when the store may not write a node (`TermStore::overwrite`).
///
/// # Cost
///
/// One `TermStore::overwrite` of the node, and for each closing noted of it
/// one [`abstract_locals`] walk of `term` and the overwrite of its copy, with
/// the closings of that copy in turn.
///
/// # Called by
///
/// `lus_elab::ctx::Ctx::overwrite`.
pub fn overwrite<'r>(
    cx: &mut Cx<'r>,
    node: TermId,
    term: TermId,
    origin: Origin,
) -> Result<bool, CoreError> {
    let content = cx.store().term(term).ok_or(CoreError::BadId)?;
    if !cx.store_mut().overwrite(node, content, origin) {
        return Ok(false);
    }
    for closing in cx.store().closings_of(node) {
        let written = Closer::new(closing.locals).term(cx, term, closing.depth, 0)?;
        if !overwrite(cx, closing.copy, written, origin)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The variable that names, under `inside` binders of the term, the binder
/// at place `at` of `count` binders put around it, the outermost at 0.
fn binder_var(inside: u32, count: usize, at: usize) -> Result<Ix, CoreError> {
    let past = count
        .checked_sub(at)
        .and_then(|left| left.checked_sub(1))
        .and_then(|past| u32::try_from(past).ok())
        .ok_or(CoreError::Malformed)?;
    inside.checked_add(past).map(Ix).ok_or(CoreError::TooDeep)
}

/// The walk of [`abstract_locals`].
struct Closer {
    /// The locals closed, outermost first.
    locals: Arc<[LocalId]>,
    /// The place of each local in `locals`, the innermost of two.
    places: IdMap<LocalId, usize>,
    /// The least number among `locals`: a node whose summary names none
    /// from it on is passed over.
    least: LocalId,
    /// The node made of each node reached under each number of binders.
    memo: IdMap<(TermId, u32), TermId>,
}

impl Closer {
    fn new(locals: Arc<[LocalId]>) -> Closer {
        let places = locals
            .iter()
            .enumerate()
            .map(|(at, &local)| (local, at))
            .collect();
        let least = locals.iter().copied().min().unwrap_or(LocalId(u32::MAX));
        Closer {
            locals,
            places,
            least,
            memo: IdMap::default(),
        }
    }

    /// `term` closed, where it stands under `inside` binders of the term the
    /// walk began at.
    fn term<'r>(
        &mut self,
        cx: &mut Cx<'r>,
        term: TermId,
        inside: u32,
        rec: u32,
    ) -> Result<TermId, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if !cx.store().may_name_locals(term, self.least) {
            return Ok(term);
        }
        if let Some(&made) = self.memo.get(&(term, inside)) {
            return Ok(made);
        }
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        let origin = cx.store().origin(term).ok_or(CoreError::BadId)?;
        if cx.store().is_apart(term) {
            // A copy stands in the closed term, and the node where it was
            // made: a later write reaches both through the closing.
            let closed = self.node(cx, node, origin, inside, rec)?.unwrap_or(node);
            let copy = cx.store_mut().add_apart(closed, origin);
            let closing = Closing {
                depth: inside,
                locals: Arc::clone(&self.locals),
                copy,
            };
            cx.store_mut().note_closing(term, closing);
            self.memo.insert((term, inside), copy);
            return Ok(copy);
        }
        let made = match self.node(cx, node, origin, inside, rec)? {
            Some(made) => cx.store_mut().add(made, origin),
            None => term,
        };
        self.memo.insert((term, inside), made);
        Ok(made)
    }

    /// The node `node` closed, or `None` when it stays as it is.
    fn node<'r>(
        &mut self,
        cx: &mut Cx<'r>,
        node: Term,
        origin: Origin,
        inside: u32,
        rec: u32,
    ) -> Result<Option<Term>, CoreError> {
        let next = rec.saturating_add(1);
        match node {
            Term::Free(local) => {
                let Some(&at) = self.places.get(&local) else {
                    return Ok(None);
                };
                let var = binder_var(inside, self.locals.len(), at)?;
                Ok(Some(Term::Var(var)))
            }
            Term::Meta(meta) => {
                let added = self.kept(cx, meta, &[], origin, inside)?;
                if added.is_empty() {
                    return Ok(None);
                }
                let args = cx.store_mut().add_scope_args(&added);
                Ok(Some(Term::MetaIn(meta, args)))
            }
            Term::MetaIn(meta, given) => {
                let given = cx.store().scope_args(given).to_vec();
                let mut changed = false;
                let mut args = Vec::with_capacity(given.len());
                for arg in given {
                    let term = self.term(cx, arg.term, inside, next)?;
                    changed |= term != arg.term;
                    args.push(ScopeArg { term, ..arg });
                }
                let added = self.kept(cx, meta, &args, origin, inside)?;
                if !changed && added.is_empty() {
                    return Ok(None);
                }
                args.extend(added);
                let args = cx.store_mut().add_scope_args(&args);
                Ok(Some(Term::MetaIn(meta, args)))
            }
            // Its goal and what it read are closed.
            Term::Decided(_) => Ok(None),
            _ => {
                let mut one = |cx: &mut Cx<'r>, child: Child| {
                    let under = inside.saturating_add(child.binders);
                    self.term(cx, child.term, under, next)
                };
                map_children(cx, node, &mut one)
            }
        }
    }

    /// The variable of each local closed that the unknown `meta` keeps in
    /// its scope and `given` gives no term to, outermost first.
    fn kept<'r>(
        &self,
        cx: &mut Cx<'r>,
        meta: MetaId,
        given: &[ScopeArg],
        origin: Origin,
        inside: u32,
    ) -> Result<Vec<ScopeArg>, CoreError> {
        let metas = cx.metas();
        let kept = metas.kept_locals(meta);
        // The shorter of the two lists is walked: an unknown made deep in a
        // definition keeps many locals, and a binder closes few.
        let mut places: Vec<usize> = if kept.len() < self.locals.len() {
            kept.iter()
                .filter_map(|local| self.places.get(local).copied())
                .collect()
        } else {
            self.locals
                .iter()
                .enumerate()
                .filter(|&(at, local)| {
                    self.places.get(local) == Some(&at) && metas.keeps(meta, *local)
                })
                .map(|(at, _)| at)
                .collect()
        };
        places.sort_unstable();
        places.dedup();
        let mut args = Vec::with_capacity(places.len());
        for at in places {
            let local = *self.locals.get(at).ok_or(CoreError::Malformed)?;
            if given.iter().any(|arg| arg.local == local) {
                continue;
            }
            let var = binder_var(inside, self.locals.len(), at)?;
            let term = cx.store_mut().add(Term::Var(var), origin);
            args.push(ScopeArg { local, term });
        }
        Ok(args)
    }
}

/// The walk of [`substitute_locals`].
struct Substitute {
    /// The term of each local replaced, as it stands where the walk began.
    args: IdMap<LocalId, TermId>,
    /// The least number among the locals replaced.
    least: LocalId,
    /// The node made of each node reached under each number of binders.
    memo: IdMap<(TermId, u32), TermId>,
    /// The term of each local moved under each number of binders.
    moved: IdMap<(LocalId, u32), TermId>,
}

impl Substitute {
    fn term<'r>(
        &mut self,
        cx: &mut Cx<'r>,
        term: TermId,
        inside: u32,
        rec: u32,
    ) -> Result<TermId, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if !cx.store().may_name_locals(term, self.least) {
            return Ok(term);
        }
        if let Some(&made) = self.memo.get(&(term, inside)) {
            return Ok(made);
        }
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        let made = match node {
            Term::Free(local) => self.moved(cx, local, inside)?.unwrap_or(term),
            _ => match self.node(cx, node, inside, rec)? {
                Some(made) => {
                    let origin = cx.store().origin(term).ok_or(CoreError::BadId)?;
                    cx.store_mut().add(made, origin)
                }
                None => term,
            },
        };
        self.memo.insert((term, inside), made);
        Ok(made)
    }

    /// The term of `local` under `inside` binders, or `None` when it is not
    /// replaced.
    fn moved<'r>(
        &mut self,
        cx: &mut Cx<'r>,
        local: LocalId,
        inside: u32,
    ) -> Result<Option<TermId>, CoreError> {
        let Some(&term) = self.args.get(&local) else {
            return Ok(None);
        };
        if let Some(&moved) = self.moved.get(&(local, inside)) {
            return Ok(Some(moved));
        }
        let moved = weaken(cx, term, inside)?;
        self.moved.insert((local, inside), moved);
        Ok(Some(moved))
    }

    fn node<'r>(
        &mut self,
        cx: &mut Cx<'r>,
        node: Term,
        inside: u32,
        rec: u32,
    ) -> Result<Option<Term>, CoreError> {
        let next = rec.saturating_add(1);
        match node {
            Term::Meta(meta) => {
                let added = self.kept(cx, meta, &[], inside)?;
                if added.is_empty() {
                    return Ok(None);
                }
                let args = cx.store_mut().add_scope_args(&added);
                Ok(Some(Term::MetaIn(meta, args)))
            }
            Term::MetaIn(meta, given) => {
                let given = cx.store().scope_args(given).to_vec();
                let mut changed = false;
                let mut args = Vec::with_capacity(given.len());
                for arg in given {
                    let term = self.term(cx, arg.term, inside, next)?;
                    changed |= term != arg.term;
                    args.push(ScopeArg { term, ..arg });
                }
                let added = self.kept(cx, meta, &args, inside)?;
                if !changed && added.is_empty() {
                    return Ok(None);
                }
                args.extend(added);
                let args = cx.store_mut().add_scope_args(&args);
                Ok(Some(Term::MetaIn(meta, args)))
            }
            Term::Decided(_) => Ok(None),
            _ => {
                let mut one = |cx: &mut Cx<'r>, child: Child| {
                    let under = inside.saturating_add(child.binders);
                    self.term(cx, child.term, under, next)
                };
                map_children(cx, node, &mut one)
            }
        }
    }

    /// The term of each local replaced that the unknown `meta` keeps and
    /// `given` gives no term to, in the order of the locals' numbers.
    fn kept<'r>(
        &mut self,
        cx: &mut Cx<'r>,
        meta: MetaId,
        given: &[ScopeArg],
        inside: u32,
    ) -> Result<Vec<ScopeArg>, CoreError> {
        let mut locals: Vec<LocalId> = self
            .args
            .keys()
            .copied()
            .filter(|local| cx.metas().keeps(meta, *local))
            .filter(|local| given.iter().all(|arg| arg.local != *local))
            .collect();
        // A hash map gives its keys in no order a reader can rely on.
        locals.sort_unstable();
        let mut args = Vec::with_capacity(locals.len());
        for local in locals {
            if let Some(term) = self.moved(cx, local, inside)? {
                args.push(ScopeArg { local, term });
            }
        }
        Ok(args)
    }
}

/// The walk of [`instantiate_locals`].
struct Open<'a> {
    /// The locals the binders are opened as, outermost first.
    locals: &'a [LocalId],
    /// The node made of each node reached under each number of binders.
    memo: IdMap<(TermId, u32), TermId>,
}

impl Open<'_> {
    fn term<'r>(
        &mut self,
        cx: &mut Cx<'r>,
        term: TermId,
        inside: u32,
        rec: u32,
    ) -> Result<TermId, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if !cx.store().names_var_past(term, inside) {
            return Ok(term);
        }
        if let Some(&made) = self.memo.get(&(term, inside)) {
            return Ok(made);
        }
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        let changed = match node {
            Term::Var(Ix(ix)) if ix < inside => None,
            Term::Var(Ix(ix)) => {
                let past = ix.saturating_sub(inside) as usize;
                let count = self.locals.len();
                match count.checked_sub(past).and_then(|left| left.checked_sub(1)) {
                    Some(at) => {
                        let local = *self.locals.get(at).ok_or(CoreError::Malformed)?;
                        Some(Term::Free(local))
                    }
                    // A variable of the scope past the binders opened.
                    None => {
                        let count = u32::try_from(count).map_err(|_| CoreError::TooDeep)?;
                        Some(Term::Var(Ix(ix.saturating_sub(count))))
                    }
                }
            }
            Term::Decided(_) => None,
            _ => {
                let next = rec.saturating_add(1);
                let mut one = |cx: &mut Cx<'r>, child: Child| {
                    let under = inside.saturating_add(child.binders);
                    self.term(cx, child.term, under, next)
                };
                map_children(cx, node, &mut one)?
            }
        };
        let made = match changed {
            Some(made) => {
                let origin = cx.store().origin(term).ok_or(CoreError::BadId)?;
                cx.store_mut().add(made, origin)
            }
            None => term,
        };
        self.memo.insert((term, inside), made);
        Ok(made)
    }
}
