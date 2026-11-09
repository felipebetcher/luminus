//! The terms one node of a term holds, each with the binders it stands
//! under past the node. A walk that does something of its own at a few
//! forms keeps its arms for those and reads the rest here, so the scopes of
//! `term.rs` are written once.

use crate::count;
use crate::error::CoreError;

use crate::ids::{TelescopeId, TermId};
use crate::signature::Signature;
use crate::store::Terms;
use crate::term::{BranchData, Term};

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
/// `lus_core::rebuild::map_children`, `lus_elab::constant::holds`,
/// `lus_core::check::recursion::Walk::finds_in`,
/// `lus_core::check::positivity::Run::names_of`, `lus_core::strict::roots`.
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
/// `lus_core::check::closed::mentions`, `lus_core::strict::Parts::of_term`.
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
/// [`children`], [`push_children`], `lus_core::quote::metas_of_term`,
/// `lus_core::zonk::unsolved_in_term`.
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

/// The children of the node `node` that stand in no type position, each
/// with the binders it stands under: what a mention in the node means as a
/// term (`lang.md` 2.5). A type position is read off the node alone: the
/// type of a binder, the result type of a function, the motive of a
/// `match` and the hypotheses of its branches, the two types of a `cast`
/// and the family of an `ap`. A function type or a tuple type is all type
/// positions. A default of a binder is a term and is given.
///
/// # Cost
///
/// As [`each_child`]: the terms the node holds, read once, and none below.
///
/// # Called by
///
/// `lus_kernel::typing::captured_paths`, the capture of a lambda.
pub fn term_children<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    node: Term,
    out: &mut dyn FnMut(Child),
) -> Result<(), CoreError> {
    // The defaults of a telescope, each under the binders before it, and
    // the number of binders.
    let defaults = |out: &mut dyn FnMut(Child), telescope| -> Result<u32, CoreError> {
        let binders = store.telescope(telescope).ok_or(CoreError::BadId)?;
        let mut at = 0u32;
        for binder in binders {
            if let Some(default) = binder.default.given() {
                out(Child {
                    term: default,
                    binders: at,
                    default: true,
                });
            }
            at = at.saturating_add(1);
        }
        Ok(at)
    };
    match node {
        Term::Pi(..) | Term::TupleTy(..) => Ok(()),
        Term::Lam(telescope, body) => {
            let count = defaults(out, telescope)?;
            out(Child::under(body, count));
            Ok(())
        }
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            out(Child::here(data.value));
            out(Child::under(data.body, 1));
            Ok(())
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            let count = defaults(out, data.telescope)?;
            out(Child::under(data.body, count.saturating_add(1)));
            Ok(())
        }
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            out(Child::here(data.scrutinee));
            for branch in store.branches(data.branches) {
                let fields = branch_fields(store, signature, branch)?;
                let known = store.telescope_len(branch.hypotheses);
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
                for &part in store.terms(invert) {
                    out(Child::here(part));
                }
            }
            Ok(())
        }
        // `cast(A, B, e, x)` and `ap(F, a, b, e)`: the types and the family
        // are type positions.
        Term::Cast(parts) | Term::Ap(parts) => {
            let skip = match node {
                Term::Cast(_) => 2,
                _ => 1,
            };
            for &part in store.terms(parts).iter().skip(skip) {
                out(Child::here(part));
            }
            Ok(())
        }
        _ => each_child(store, signature, node, out),
    }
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
/// `lus_core::check::ends::runtime_may_not_end_at`,
/// `lus_core::check::action::running_parts_under`.
pub fn running_parts<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    node: Term,
) -> Result<Vec<(TermId, bool)>, CoreError> {
    let terms = |range, held: bool| store.terms(range).iter().map(move |&part| (part, held));
    Ok(match node {
        Term::Var(_)
        | Term::Global(..)
        | Term::TypeCon(..)
        | Term::Ctor(..)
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
/// [`each_child`], `lus_core::check::action::running_parts_under`,
/// `lus_elab::matching::abstract_match`, `lus_core::quote::quote_match`,
/// `lus_core::conv::Conversion::match_bodies`.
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
        if let Some(default) = binder.default.given() {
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

/// The terms a function gives back, as the body of a global is written: under
/// the binders of the function, the body of each `let` and each branch of a
/// `match`, its catch-all included (`lang.md` 2.8). A body that is no
/// function gives nothing back this way.
///
/// # Cost
///
/// One walk down the result positions of the body: linear in the `let`s and
/// branches on the way, each read once.
///
/// # Called by
///
/// `lus_kernel::ending`, `lus_kernel::typing::check_global`,
/// `lus_core::check::ends`.
pub fn result_leaves<S: Terms + ?Sized>(store: &S, body: TermId) -> Vec<TermId> {
    let start = match store.term(body) {
        Some(Term::Lam(_, inner)) => inner,
        Some(Term::Fix(id)) => match store.fix_data(id) {
            Some(data) => data.body,
            None => return Vec::new(),
        },
        _ => return Vec::new(),
    };
    let mut leaves = Vec::new();
    let mut seen: crate::ids::IdSet<TermId> = crate::ids::IdSet::default();
    let mut todo = vec![start];
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        match store.term(at) {
            Some(Term::Let(id)) => match store.let_data(id) {
                Some(data) => todo.push(data.body),
                None => leaves.push(at),
            },
            Some(Term::Match(id)) => match store.match_data(id) {
                Some(data) => {
                    todo.extend(
                        store
                            .branches(data.branches)
                            .iter()
                            .map(|branch| branch.body),
                    );
                    todo.extend(data.default);
                }
                None => leaves.push(at),
            },
            _ => leaves.push(at),
        }
    }
    leaves
}

/// The call and the field of a projection off a call of a global, as the
/// elaborator writes one: the base of a projection is always a path, so
/// `make(x).size` is `{ _ = make(x); _.size }`, a binding of the call whose
/// body projects one field of the bound name and uses it no other way.
/// `None` for any other term.
///
/// # Called by
///
/// `lus_kernel::ending`, `lus_kernel::typing`, `lus_core::check::ends`.
pub fn projected_call<S: Terms + ?Sized>(store: &S, term: TermId) -> Option<(TermId, u32)> {
    let Term::Let(id) = store.term(term)? else {
        return None;
    };
    projected_let(store, &store.let_data(id)?)
}

/// The same for the data of a `let`.
pub fn projected_let<S: Terms + ?Sized>(
    store: &S,
    data: &crate::term::LetData,
) -> Option<(TermId, u32)> {
    let Term::App(head, _) = store.term(data.value)? else {
        return None;
    };
    if !matches!(store.term(head)?, Term::Global(..)) {
        return None;
    }
    let Term::Proj(base, field, _) = store.term(data.body)? else {
        return None;
    };
    matches!(store.term(base)?, Term::Var(crate::ids::Ix(0))).then_some((data.value, field))
}
