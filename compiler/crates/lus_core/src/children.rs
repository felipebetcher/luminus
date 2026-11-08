//! The terms one node of a term holds, each with the binders it stands
//! under past the node. A walk that does something of its own at a few
//! forms keeps its arms for those and reads the rest here, so the scopes of
//! `term.rs` are written once.

use crate::count;
use crate::error::CoreError;
use crate::eval::Cx;
use crate::ids::{TelescopeId, TermId};
use crate::signature::Signature;
use crate::store::{TermStore, Terms};
use crate::term::{Binder, BranchData, FixData, InPlace, LetData, MatchData, Range, Term};

/// One term a node holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Child {
    /// The term.
    pub term: TermId,
    /// How many binders past the node it stands under.
    pub binders: u32,
    /// True for the default of a binder. Conversion does not read a default,
    /// so a walk that asks what a type is passes it over.
    pub default: bool,
}

impl Child {
    /// A term under no binder of the node, and no default.
    fn here(term: TermId) -> Child {
        Child::under(term, 0)
    }

    /// A term under `binders` binders of the node, and no default.
    fn under(term: TermId, binders: u32) -> Child {
        Child {
            term,
            binders,
            default: false,
        }
    }
}

/// The terms the node `node` holds, in the order they are written, as the
/// binders of the core stand (`term.rs`): the type and the default of a
/// telescope's binder `i` under `i` binders, what follows the telescope
/// under all of them, a `Let` body under one, a motive under one, a
/// branch's hypotheses under its fields and its body under both, a `Fix`
/// body under its binders and the function itself.
///
/// A `Var` holds nothing: a walk reads the variable itself. A decided hole
/// holds nothing either: its goal is closed, and the hypotheses it read
/// stand under the binders of the goal, not under the node's scope, so a
/// walk that looks inside one does it in its own arm.
///
/// # Cost
///
/// Reads the one node, never its children's own children: [`each_child`] adds
/// each child once, so the cost is the number of terms the node holds, with
/// the telescope of a `Pi`, `Lam`, tuple type, `Fix` or branch read once. No
/// allocation up to [`IN_PLACE`] children, one vector copy past it.
///
/// # Called by
///
/// [`map_children`], `lus_elab::constant::holds`,
/// `crate::check::recursion::Walk::finds_in`,
/// `crate::check::positivity::Run::names_of`, `crate::strict::roots`.
pub fn children<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    node: Term,
) -> Result<Children, CoreError> {
    let mut out = Children::default();
    each_child(store, signature, node, &mut |child| out.push(child))?;
    Ok(out)
}

/// How many children a node keeps in place before it needs an allocation.
/// Most nodes hold fewer, and a walk asks for them at every node.
const IN_PLACE: usize = 8;

/// The children of one node, in the order [`children`] gives them. They are
/// read as a slice.
///
/// # Invariants
///
/// `few[..count]` holds the children while `more` is empty. Once there are more
/// than [`IN_PLACE`] of them, `more` holds all of them, in order, and `few` is
/// not read again. The slice the type derefs to is whichever of the two is in
/// use.
#[derive(Clone, Debug)]
pub struct Children {
    /// The first ones, while there are no more than [`IN_PLACE`].
    few: [Child; IN_PLACE],
    /// How many of `few` are children.
    len: usize,
    /// All of them, once there are more than [`IN_PLACE`].
    more: Vec<Child>,
}

impl Children {
    fn push(&mut self, child: Child) {
        if !self.more.is_empty() {
            self.more.push(child);
        } else if let Some(slot) = self.few.get_mut(self.len) {
            *slot = child;
            self.len = self.len.saturating_add(1);
        } else {
            self.more = self.few.to_vec();
            self.more.push(child);
        }
    }
}

impl Default for Children {
    fn default() -> Children {
        Children {
            few: [Child::here(TermId::new(0)); IN_PLACE],
            len: 0,
            more: Vec::new(),
        }
    }
}

impl std::ops::Deref for Children {
    type Target = [Child];

    fn deref(&self) -> &[Child] {
        match self.more.is_empty() {
            true => self.few.get(..self.len).unwrap_or_default(),
            false => &self.more,
        }
    }
}

impl std::ops::DerefMut for Children {
    fn deref_mut(&mut self) -> &mut [Child] {
        match self.more.is_empty() {
            true => self.few.get_mut(..self.len).unwrap_or_default(),
            false => &mut self.more,
        }
    }
}

impl<'a> IntoIterator for &'a Children {
    type Item = &'a Child;
    type IntoIter = std::slice::Iter<'a, Child>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl IntoIterator for Children {
    type Item = Child;
    type IntoIter = ChildrenIter;

    fn into_iter(self) -> ChildrenIter {
        ChildrenIter {
            children: self,
            at: 0,
        }
    }
}

/// The children of one node, taken by value.
pub struct ChildrenIter {
    children: Children,
    at: usize,
}

impl Iterator for ChildrenIter {
    type Item = Child;

    fn next(&mut self) -> Option<Child> {
        let child = self.children.get(self.at).copied();
        self.at = self.at.saturating_add(1);
        child
    }
}

/// The same, added to the end of `out`, for a walk that keeps one list.
///
/// # Cost
///
/// One [`each_child`]: the number of terms the node holds, pushed onto `out`.
/// Never walks below the node.
///
/// # Called by
///
/// `crate::check::closed::mentions`, `crate::strict::Parts::of_term`.
pub fn push_children<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    node: Term,
    out: &mut Vec<Child>,
) -> Result<(), CoreError> {
    each_child(store, signature, node, &mut |child| out.push(child))
}

/// The same, each given to `visit` in turn, for a walk that keeps no list.
///
/// # Cost
///
/// Visits the terms the node holds once each, calling `out` once per child. A
/// telescope is read once, a `Match` once per branch, a `Form` through
/// `flat_parts`. Does not recurse into a child, and allocates nothing of its
/// own.
///
/// # Mirrors
///
/// `lus_kernel::ending::parts_into` checks this again: the terms a node holds
/// and the binders each stands under (`lang.md` 2.6).
///
/// # Called by
///
/// [`children`], [`push_children`], `crate::quote::metas_of_term`,
/// `crate::zonk::unsolved_in_term`.
pub fn each_child<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    node: Term,
    out: &mut dyn FnMut(Child),
) -> Result<(), CoreError> {
    let terms = |out: &mut dyn FnMut(Child), range| {
        for &part in store.terms(range) {
            out(Child::here(part));
        }
    };
    match node {
        Term::Var(_)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::Integer(..)
        | Term::Str(_)
        | Term::Decided(_) => {}
        // The sorts of an instance, one for each own level (`lang.md` 1.4).
        Term::Global(_, levels) | Term::TypeCon(_, levels) | Term::Ctor(_, levels) => {
            terms(out, levels)
        }
        Term::MetaIn(_, args) => terms(out, args),
        Term::Pi(telescope, result, _) | Term::Lam(telescope, result) => {
            let count = telescope_children(store, telescope, 0, out)?;
            out(Child::under(result, count));
        }
        Term::App(fun, args) => {
            out(Child::here(fun));
            terms(out, args);
        }
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            out(Child::here(data.ty));
            out(Child::here(data.value));
            out(Child::under(data.body, 1));
        }
        Term::TupleTy(telescope, _) => {
            telescope_children(store, telescope, 0, out)?;
        }
        Term::Tuple(ty, fields) => {
            out(Child::here(ty));
            terms(out, fields);
        }
        Term::Proj(base, _, _) => out(Child::here(base)),
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            out(Child::here(data.scrutinee));
            out(Child::under(data.motive, 1));
            for branch in store.branches(data.branches) {
                let fields = branch_fields(store, signature, branch)?;
                let known = telescope_children(store, branch.hypotheses, fields, out)?;
                out(Child::under(branch.body, fields.saturating_add(known)));
            }
            if let Some(default) = data.default {
                out(Child::here(default));
            }
            if let Some(place) = data.place {
                out(Child::here(place.at));
                out(Child::here(place.access));
            }
            if let Some(of) = data.of {
                out(Child::here(of));
            }
            if let Some(respects) = data.respects {
                out(Child::here(respects));
            }
            if let Some(invert) = data.invert {
                terms(out, invert);
            }
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            let count = telescope_children(store, data.telescope, 0, out)?;
            out(Child::under(data.result, count));
            out(Child::under(data.body, count.saturating_add(1)));
        }
        Term::Array(..) | Term::List(..) | Term::Repeat(..) | Term::Const(..) | Term::Form(_) => {
            let parts = store.flat_parts(node).ok_or(CoreError::BadId)?;
            for part in parts {
                out(Child::here(part));
            }
        }
        Term::Cast(parts) | Term::Ap(parts) => terms(out, parts),
    }
    Ok(())
}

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
/// the order [`telescope_children`] adds them.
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

/// The parts of the node `node` that run where it runs, in the order they
/// are written, each with whether it is held: a field of a value that is
/// built, a constructor's or a tuple's, which a bare name of a definition
/// stands in as a value and does not call (`lang.md` 2.15 and 4.7).
///
/// What a node computes when it runs is read, and not the types it is
/// written with, the motive of a `match`, the hypotheses of a branch or the
/// parameters of a constructor, which are erased. The arguments of any
/// other call are all read, since which of them are erased is not written
/// on the term. A function value runs its body where it is called, and the
/// value form of a `constant` is what runs (`lang.md` 2.15). A form of memory
/// gives its parts that stand in code.
///
/// # Cost
///
/// Reads the node once and returns a new vector of its running parts, one
/// entry per part. A call of a constructor reads its type's parameter
/// telescope once. Does not walk below the node.
///
/// # Called by
///
/// [`crate::check::ends::runtime_may_not_end_at`],
/// [`crate::check::action::running_parts_under`].
pub fn running_parts<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    node: Term,
) -> Result<Vec<(TermId, bool)>, CoreError> {
    let terms = |range, held: bool| store.terms(range).iter().map(move |&part| (part, held));
    Ok(match node {
        Term::Var(_)
        | Term::Global(..)
        | Term::TypeCon(_, ..)
        | Term::Ctor(_, ..)
        | Term::Meta(_)
        | Term::MetaIn(..)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::Integer(..)
        | Term::Str(_)
        | Term::Decided(_)
        | Term::Ap(_)
        | Term::Pi(..)
        | Term::TupleTy(..)
        | Term::Array(..) => Vec::new(),
        Term::List(_, items) => terms(items, false).collect(),
        Term::Repeat(_, item, _) => vec![(item, false)],
        Term::Const(_, value) => vec![(value, false)],
        // A cast is its value: nothing of the two types or the proof runs
        // (`lang.md` 1.5).
        Term::Cast(parts) => {
            let value = *store.terms(parts).get(3).ok_or(CoreError::BadId)?;
            vec![(value, false)]
        }
        Term::Lam(_, body) => vec![(body, false)],
        Term::App(fun, args) => {
            let mut parts = vec![(fun, false)];
            match store.term(fun).ok_or(CoreError::BadId)? {
                Term::Ctor(id, ..) => {
                    let ctor = signature.ctor(id).ok_or(CoreError::BadId)?;
                    let decl = signature.type_con(ctor.type_con).ok_or(CoreError::BadId)?;
                    let params = store
                        .telescope(decl.own_params)
                        .ok_or(CoreError::BadId)?
                        .len();
                    parts.extend(terms(args, true).skip(params));
                }
                _ => parts.extend(terms(args, false)),
            }
            parts
        }
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            vec![(data.value, false), (data.body, false)]
        }
        Term::Tuple(_, fields) => terms(fields, true).collect(),
        Term::Proj(base, _, _) => vec![(base, false)],
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            // A `match` on an address reads the tag at the address, and its
            // scrutinee, the value in the cell, is erased (`lang.md` 2.6).
            let mut parts = match data.place {
                Some(place) => vec![(place.at, false)],
                None => vec![(data.scrutinee, false)],
            };
            parts.extend(
                store
                    .branches(data.branches)
                    .iter()
                    .map(|branch| (branch.body, false)),
            );
            parts.extend(data.default.map(|body| (body, false)));
            parts
        }
        Term::Fix(id) => vec![(store.fix_data(id).ok_or(CoreError::BadId)?.body, false)],
        Term::Form(id) => {
            let form = store.form(id).ok_or(CoreError::BadId)?;
            store
                .form_code_parts(form)
                .into_iter()
                .map(|part| (part, false))
                .collect()
        }
    })
}

/// How many variables a branch binds: the fields its constructor declares,
/// or, for the branch of a tuple, the names the pattern wrote. A constructor
/// the signature does not hold is `BadId`: read under the wrong number of
/// binders, the body would name the wrong variables.
///
/// # Cost
///
/// Constant: one constructor lookup in the signature and the length of its
/// field telescope, or the length of the names the pattern wrote.
///
/// # Mirrors
///
/// `lus_kernel::ending::branch_fields` checks this again: how many variables a
/// branch binds (`lang.md` 2.6).
///
/// # Called by
///
/// [`each_child`], [`crate::check::action::running_parts_under`],
/// `lus_elab::matching::abstract_match`, `crate::quote::quote_match`,
/// `crate::conv::Conversion::match_bodies`.
pub fn branch_fields<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    branch: &BranchData,
) -> Result<u32, CoreError> {
    match branch.ctor {
        Some(ctor) => signature
            .ctor(ctor)
            .map(|decl| store.telescope_len(decl.own_fields))
            .ok_or(CoreError::BadId),
        None => Ok(count(store.names(branch.names).len())),
    }
}

/// Adds the types and the defaults of a telescope that stands under `under`
/// binders past a node: binder `i`'s under `under + i`. Gives how many
/// binders it has.
fn telescope_children<S: Terms + ?Sized>(
    store: &S,
    telescope: TelescopeId,
    under: u32,
    out: &mut dyn FnMut(Child),
) -> Result<u32, CoreError> {
    let binders = store.telescope(telescope).ok_or(CoreError::BadId)?;
    let mut at = under;
    for binder in binders {
        out(Child::under(binder.ty, at));
        if let Some(default) = binder.default {
            out(Child {
                term: default,
                binders: at,
                default: true,
            });
        }
        at = at.saturating_add(1);
    }
    Ok(at.saturating_sub(under))
}
