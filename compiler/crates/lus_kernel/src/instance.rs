//! A definition at levels of its own (`lang.md` 1.4). It is checked as any
//! definition is, at its own levels, which is what makes its use sound. What
//! this adds is that it is the definition it copies but for levels: the same
//! node at every place, where a sort may stand at another level and a
//! mention of a definition may be a mention of a copy of it. Levels are
//! erased, so the program runs the definition it copies, and what was proved
//! of the copy is proved of that code.

use std::collections::BTreeSet;

use lus_core::children::each_child;
use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::store::Terms;
use lus_core::term::Term;

use crate::{Kernel, Refusal, Why};

/// Accepts `id` when it is no copy, or when it is the definition it copies
/// but for the levels of its sorts and the copies it mentions.
///
/// # Cost
///
/// Nothing for a global that is no copy. For a copy, one walk of its type
/// and its body beside those of the definition it copies, each pair of
/// nodes once.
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
        || copy.body.is_some() != base.body.is_some()
    {
        return Err(refuse(at));
    }
    let mut pairs = vec![(base.ty, copy.ty)];
    pairs.extend(base.body.zip(copy.body));
    let mut seen = BTreeSet::new();
    while let Some((from, to)) = pairs.pop() {
        if from == to || !seen.insert((from, to)) {
            continue;
        }
        let at = kernel.store.origin(to).unwrap_or(at);
        if !same_but_levels(kernel, from, to, &mut pairs) {
            return Err(refuse(at));
        }
    }
    Ok(())
}

/// Whether the nodes `from` and `to` are one but for the level of a sort and
/// a copy in place of a definition, once their children are; the pairs of
/// children go on `pairs`.
fn same_but_levels<S: Terms>(
    kernel: &Kernel<'_, S>,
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
        (Term::Sort(_, x), Term::Sort(_, y)) => return x == y,
        (Term::Global(x), Term::Global(y)) => {
            return signature.base_of(x) == signature.base_of(y);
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
