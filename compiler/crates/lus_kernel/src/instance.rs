//! A definition at levels of its own (`lang.md` 1.4). It is checked as any
//! definition is, at its own levels, which is what makes its use sound. What
//! this adds is that it is the definition it copies but for levels: the same
//! node at every place, where a sort stands at the level the copy renames its
//! level to, the definition is the copy, and a copy of another definition
//! stands at its levels renamed. Levels are erased, so the program runs the
//! definition it copies, and what was proved of the copy is proved of that
//! code. Conversion reads a copy and its definition as one term once those
//! levels are equal, so the renaming has to be exactly the one the copy says.

use std::collections::BTreeSet;

use lus_core::children::each_child;
use lus_core::ids::{GlobalId, LevelId, Origin, TermId};
use lus_core::signature::Signature;
use lus_core::store::Terms;
use lus_core::term::Term;

use crate::{Kernel, Refusal, Why};

/// Accepts `id` when it is no copy, or when it is the definition it copies
/// with its own levels renamed as the copy says: each sort at the renamed
/// level, each mention of the definition a mention of the copy, and each
/// mention of another definition at its levels renamed.
///
/// # Cost
///
/// Nothing for a global that is no copy. For a copy, one walk of its type
/// and its body beside those of the definition it copies, each pair of
/// nodes once, with a pass over the levels of each pair of mentions.
pub fn check<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    let signature = kernel.signature;
    let Some(instance) = signature.instance(id) else {
        return Ok(());
    };
    let refuse = |origin| Refusal {
        origin,
        global: id,
        why: Why::Copy,
    };
    let (Some(copy), Some(base)) = (signature.global(id), signature.global(instance.base)) else {
        return Err(refuse(Origin::CHECKER));
    };
    let at = kernel.store.origin(copy.ty).unwrap_or(Origin::CHECKER);
    if signature.instance(instance.base).is_some()
        || (copy.kind, copy.unfold) != (base.kind, base.unfold)
        || copy.body().is_some() != base.body().is_some()
    {
        return Err(refuse(at));
    }
    let renaming = Renaming {
        base: instance.base,
        copy: id,
        levels: &instance.levels,
    };
    let mut pairs = vec![(base.ty, copy.ty)];
    pairs.extend(base.body().zip(copy.body()));
    let mut seen = BTreeSet::new();
    // A node the copy shares with the definition is one term with itself.
    while let Some((from, to)) = pairs.pop() {
        if from == to || !seen.insert((from, to)) {
            continue;
        }
        let at = kernel.store.origin(to).unwrap_or(at);
        if !same_but_levels(kernel, &renaming, from, to, &mut pairs) {
            return Err(refuse(at));
        }
    }
    Ok(())
}

/// What a copy renames: the definition it copies, to itself, and each own
/// level of that definition, to its level.
struct Renaming<'a> {
    base: GlobalId,
    copy: GlobalId,
    levels: &'a [(LevelId, LevelId)],
}

/// The level `level` stands at under `levels`, the own levels of a
/// definition each with the level a copy renames it to: itself where it is
/// no own level.
fn stands_at(levels: &[(LevelId, LevelId)], level: LevelId) -> LevelId {
    levels
        .iter()
        .find(|&&(from, _)| from == level)
        .map_or(level, |&(_, to)| to)
}

/// The own levels of a copy, or of the definition, under which `id` is
/// read: none for what is no copy, which stands at its own levels.
fn levels_of(signature: &Signature, id: GlobalId) -> &[(LevelId, LevelId)] {
    signature
        .instance(id)
        .map_or(&[], |instance| instance.levels.as_slice())
}

/// When `left` and `right` are mentions of one definition, the definition
/// itself or copies of it, the pairs of levels they stand at that differ:
/// for each own level of the definition, the level each renames it to.
/// Equal there, the two are one term (`lang.md` 1.4). `None` when they
/// mention two definitions.
///
/// # Cost
///
/// A lookup of each among the copies, and a pass over the own levels of the
/// definition for each of its levels.
pub(crate) fn one_definition(
    signature: &Signature,
    left: GlobalId,
    right: GlobalId,
) -> Option<Vec<(LevelId, LevelId)>> {
    if left == right {
        return Some(Vec::new());
    }
    if signature.base_of(left) != signature.base_of(right) {
        return None;
    }
    let (mine, theirs) = (levels_of(signature, left), levels_of(signature, right));
    let own: BTreeSet<LevelId> = mine.iter().chain(theirs).map(|&(from, _)| from).collect();
    Some(
        own.into_iter()
            .map(|level| (stands_at(mine, level), stands_at(theirs, level)))
            .filter(|(one, other)| one != other)
            .collect(),
    )
}

/// Whether the mention `to` of the copy is the mention `from` of the
/// definition, renamed: the definition itself is the copy, and any other
/// mention is of the same definition, each of its own levels at the level
/// `from` stands at, renamed.
fn mention_renamed(
    signature: &Signature,
    renaming: &Renaming<'_>,
    from: GlobalId,
    to: GlobalId,
) -> bool {
    if from == renaming.base {
        return to == renaming.copy;
    }
    if signature.base_of(from) != signature.base_of(to) {
        return false;
    }
    let (mine, theirs) = (levels_of(signature, from), levels_of(signature, to));
    mine.iter().chain(theirs).all(|&(level, _)| {
        stands_at(renaming.levels, stands_at(mine, level)) == stands_at(theirs, level)
    })
}

/// Whether the nodes `from` and `to` are one but for the renaming, once
/// their children are; the pairs of children go on `pairs`.
fn same_but_levels<S: Terms>(
    kernel: &Kernel<'_, S>,
    renaming: &Renaming<'_>,
    from: TermId,
    to: TermId,
    pairs: &mut Vec<(TermId, TermId)>,
) -> bool {
    let store = kernel.store;
    let signature = kernel.signature;
    let (Some(a), Some(b)) = (store.term(from), store.term(to)) else {
        return false;
    };
    let telescopes = |x, y| match (store.telescope(x), store.telescope(y)) {
        (Some(xs), Some(ys)) => {
            xs.len() == ys.len()
                && xs.iter().zip(ys).all(|(x, y)| {
                    (x.written, x.implicit, x.role, x.key, x.default.is_some())
                        == (y.written, y.implicit, y.role, y.key, y.default.is_some())
                })
        }
        _ => false,
    };
    let shape = match (a, b) {
        (Term::Sort(level, x), Term::Sort(renamed, y)) => {
            return x == y && stands_at(renaming.levels, level) == renamed;
        }
        (Term::Global(x), Term::Global(y)) => {
            return mention_renamed(signature, renaming, x, y);
        }
        (Term::Pi(x, _, p), Term::Pi(y, _, q)) => p == q && telescopes(x, y),
        (Term::Lam(x, _), Term::Lam(y, _)) => telescopes(x, y),
        (Term::TupleTy(x, p), Term::TupleTy(y, q)) => p == q && telescopes(x, y),
        (Term::Proj(_, x, _), Term::Proj(_, y, _)) => x == y,
        (Term::App(..), Term::App(..))
        | (Term::Tuple(..), Term::Tuple(..))
        | (Term::Let(_), Term::Let(_))
        | (Term::Match(_), Term::Match(_))
        | (Term::Fix(_), Term::Fix(_))
        | (Term::Array(..), Term::Array(..))
        | (Term::List(..), Term::List(..))
        | (Term::Repeat(..), Term::Repeat(..))
        | (Term::Const(..), Term::Const(..))
        | (Term::Form(_), Term::Form(_))
        | (Term::Cast(_), Term::Cast(_))
        | (Term::Ap(_), Term::Ap(_))
        | (Term::MetaIn(..), Term::MetaIn(..)) => true,
        // A leaf with nothing a copy renames is the same leaf.
        _ => return a == b,
    };
    let mut left = Vec::new();
    let mut right = Vec::new();
    let read = each_child(store, signature, a, &mut |child| left.push(child.term))
        .and_then(|()| each_child(store, signature, b, &mut |child| right.push(child.term)));
    if !shape || read.is_err() || left.len() != right.len() {
        return false;
    }
    pairs.extend(left.into_iter().zip(right));
    true
}
