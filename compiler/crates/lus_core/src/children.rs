//! The terms one node of a term holds, each with the binders it stands
//! under past the node. A walk that does something of its own at a few
//! forms keeps its arms for those and reads the rest here, so the scopes of
//! `term.rs` are written once.

use crate::error::CoreError;
use crate::ids::{TelescopeId, TermId};
use crate::signature::Signature;
use crate::store::TermStore;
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
pub fn children(
    store: &TermStore,
    signature: &Signature,
    node: Term,
) -> Result<Vec<Child>, CoreError> {
    let mut out = Vec::new();
    push_children(store, signature, node, &mut out)?;
    Ok(out)
}

/// The same, added to the end of `out`, for a walk that keeps one list.
pub fn push_children(
    store: &TermStore,
    signature: &Signature,
    node: Term,
    out: &mut Vec<Child>,
) -> Result<(), CoreError> {
    let terms = |out: &mut Vec<Child>, range| {
        out.extend(store.terms(range).iter().map(|&part| Child::here(part)));
    };
    match node {
        Term::Var(_)
        | Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::Integer(..)
        | Term::Str(_)
        | Term::Decided(_) => {}
        Term::Pi(telescope, result, _) | Term::Lam(telescope, result) => {
            let count = telescope_children(store, telescope, 0, out)?;
            out.push(Child::under(result, count));
        }
        Term::App(fun, args) => {
            out.push(Child::here(fun));
            terms(out, args);
        }
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            out.push(Child::here(data.ty));
            out.push(Child::here(data.value));
            out.push(Child::under(data.body, 1));
        }
        Term::TupleTy(telescope, _) => {
            telescope_children(store, telescope, 0, out)?;
        }
        Term::Tuple(ty, fields) => {
            out.push(Child::here(ty));
            terms(out, fields);
        }
        Term::Proj(base, _, _) => out.push(Child::here(base)),
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            out.push(Child::here(data.scrutinee));
            out.push(Child::under(data.motive, 1));
            for branch in store.branches(data.branches) {
                let fields = branch_fields(store, signature, branch)?;
                let known = telescope_children(store, branch.hypotheses, fields, out)?;
                out.push(Child::under(branch.body, fields.saturating_add(known)));
            }
            if let Some(default) = data.default {
                out.push(Child::here(default));
            }
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            let count = telescope_children(store, data.telescope, 0, out)?;
            out.push(Child::under(data.result, count));
            out.push(Child::under(data.body, count.saturating_add(1)));
        }
        Term::Array(..) | Term::List(..) | Term::Repeat(..) | Term::Const(..) | Term::Form(_) => {
            let parts = store.flat_parts(node).ok_or(CoreError::BadId)?;
            out.extend(parts.into_iter().map(Child::here));
        }
    }
    Ok(())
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
/// value form of a `const` is what runs (`lang.md` 2.15). A form of memory
/// gives its parts that stand in code.
pub fn running_parts(
    store: &TermStore,
    signature: &Signature,
    node: Term,
) -> Result<Vec<(TermId, bool)>, CoreError> {
    let terms = |range, held: bool| store.terms(range).iter().map(move |&part| (part, held));
    Ok(match node {
        Term::Var(_)
        | Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::Integer(..)
        | Term::Str(_)
        | Term::Decided(_)
        | Term::Pi(..)
        | Term::TupleTy(..)
        | Term::Array(..) => Vec::new(),
        Term::List(_, items) => terms(items, false).collect(),
        Term::Repeat(_, item, _) => vec![(item, false)],
        Term::Const(_, value) => vec![(value, false)],
        Term::Lam(_, body) => vec![(body, false)],
        Term::App(fun, args) => {
            let mut parts = vec![(fun, false)];
            match store.term(fun).ok_or(CoreError::BadId)? {
                Term::Ctor(id) => {
                    let ctor = signature.ctor(id).ok_or(CoreError::BadId)?;
                    let decl = signature.type_con(ctor.type_con).ok_or(CoreError::BadId)?;
                    let params = store.telescope(decl.params).ok_or(CoreError::BadId)?.len();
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
            let mut parts = vec![(data.scrutinee, false)];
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
pub fn branch_fields(
    store: &TermStore,
    signature: &Signature,
    branch: &BranchData,
) -> Result<u32, CoreError> {
    match branch.ctor {
        Some(ctor) => signature
            .ctor(ctor)
            .map(|decl| store.telescope_len(decl.fields))
            .ok_or(CoreError::BadId),
        None => Ok(u32::try_from(store.names(branch.names).len()).unwrap_or(u32::MAX)),
    }
}

/// Adds the types and the defaults of a telescope that stands under `under`
/// binders past a node: binder `i`'s under `under + i`. Gives how many
/// binders it has.
fn telescope_children(
    store: &TermStore,
    telescope: TelescopeId,
    under: u32,
    out: &mut Vec<Child>,
) -> Result<u32, CoreError> {
    let binders = store.telescope(telescope).ok_or(CoreError::BadId)?;
    let mut at = under;
    for binder in binders {
        out.push(Child::under(binder.ty, at));
        if let Some(default) = binder.default {
            out.push(Child {
                term: default,
                binders: at,
                default: true,
            });
        }
        at = at.saturating_add(1);
    }
    Ok(at.saturating_sub(under))
}
