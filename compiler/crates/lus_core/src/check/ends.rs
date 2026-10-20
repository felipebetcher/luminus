//! What may not end. A definition may not end when its body
//! has an `Opaque` `Fix` in it, or mentions a global that may not end
//! (`lang.md` 2.8). A mention is enough: a call is not needed, because
//! `apply(spin)` hands `spin` to someone who calls it.
//!
//! This pass raises nothing. LUS5003 is raised by usage, which calls
//! [`term_may_not_end`] on every erased position and on the value of a `Let`;
//! erasure reads the table. Both are other passes.
//!
//! Nothing here evaluates: it reads the terms as they are written. That is
//! what the rule says, and it is why a mention under a binder, inside a type
//! or in an argument no caller ever passes counts like any other.

use std::collections::HashSet;

use crate::children::{children, running_parts};
use crate::error::{CoreError, MAX_DEPTH};
use crate::ids::{GlobalId, IdHash, Origin, TermId};
use crate::signature::Signature;
use crate::store::TermStore;
use crate::term::{Term, Unfold};

use super::{CheckInfo, close_over_group};

/// Fills `may_not_end` for one group of globals: a strongly connected
/// component of "the body of `a` mentions `b`", in definition order. The
/// groups are run callees first, so a mention outside the group is read from
/// the table as it stands.
pub fn fill_may_not_end(
    store: &TermStore,
    signature: &Signature,
    group: &[GlobalId],
    info: &mut CheckInfo,
) -> Result<(), CoreError> {
    // The members with a body. An `extern` and an `axiom` have none, and
    // neither has a forward declaration whose definition has not come yet:
    // nothing is there to hold a loop or a mention, so the least table says
    // no.
    let mut bodies = Vec::with_capacity(group.len());
    for &id in group {
        let decl = signature.global(id).ok_or(CoreError::BadId)?;
        bodies.extend(decl.body.map(|body| (id, body)));
        // The table is the least one, so a member of the group starts at no
        // and only the walk below can raise it.
        set(info, id, false);
    }
    close_over_group(
        info,
        bodies.len(),
        |info, at| {
            bodies
                .get(at)
                .is_none_or(|&(id, _)| global_may_not_end(info, id))
        },
        |info, at| {
            let Some(&(id, body)) = bodies.get(at) else {
                return Ok(false);
            };
            let raised = term_may_not_end(store, signature, info, body)?.is_some();
            if raised {
                set(info, id, true);
            }
            Ok(raised)
        },
    )
}

/// Whether the global may not end, as the table has it. A global the table
/// does not reach yet is a no: a pass grows the table to the ids it has seen.
pub fn global_may_not_end(info: &CheckInfo, id: GlobalId) -> bool {
    info.may_not_end
        .get(id.index() as usize)
        .copied()
        .unwrap_or(false)
}

/// Where the first `Opaque` `Fix` of the term stands, or the first mention of
/// a global that may not end, in the order the term is written. This is what
/// LUS5003 points back at.
pub fn term_may_not_end(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    term: TermId,
) -> Result<Option<Origin>, CoreError> {
    term_may_not_end_at(store, signature, info, term, 0)
}

/// The same, counting from a depth a caller already reached. A walk that goes
/// past `MAX_DEPTH` gives `CoreError::TooDeep`, and it keeps its own list,
/// so it never grows the stack.
///
/// The order is the order of the source: a node before what is under it, and
/// the parts of a node as they are written (`children`). The default of a
/// binder is not read: it stands at a call that leaves the binder out, and
/// is read there.
pub fn term_may_not_end_at(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    term: TermId,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    // The walk keeps its own list, in the order the term is written, and
    // reads a node it shares with another part once: what it finds there
    // does not depend on where it is met, and a node met again found
    // nothing the first time.
    let mut seen: HashSet<TermId, IdHash> = HashSet::default();
    let mut todo = vec![(term, rec)];
    while let Some((at, depth)) = todo.pop() {
        if depth >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if !seen.insert(at) {
            continue;
        }
        let node = store.term(at).ok_or(CoreError::BadId)?;
        if may_not_end_here(store, info, node)? {
            return Ok(Some(origin_of(store, at)?));
        }
        let next = depth.saturating_add(1);
        // A mention in the type of a hypothesis counts as one in any other
        // type (`lang.md` 2.6, 2.8). A decided hole holds its goal, which is
        // a type and never runs.
        let parts = children(store, signature, node)?;
        todo.extend(
            parts
                .iter()
                .rev()
                .filter(|child| !child.default)
                .map(|child| (child.term, next)),
        );
    }
    Ok(None)
}

/// The first thing that may not end in a runtime position of a value
/// (`children::running_parts`): what the value computes when it runs. A
/// binding whose value may not end this way is never erased away (`lang.md`
/// 2.8); a loop in an erased position is LUS5003 and nothing else.
pub fn runtime_may_not_end_at(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    term: TermId,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    // As above, each shared node once, in the order the term is written.
    let mut seen: HashSet<TermId, IdHash> = HashSet::default();
    let mut todo = vec![(term, rec)];
    while let Some((at, depth)) = todo.pop() {
        if depth >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if !seen.insert(at) {
            continue;
        }
        let node = store.term(at).ok_or(CoreError::BadId)?;
        if may_not_end_here(store, info, node)? {
            return Ok(Some(origin_of(store, at)?));
        }
        let next = depth.saturating_add(1);
        let parts = running_parts(store, signature, node)?;
        todo.extend(parts.iter().rev().map(|(part, _)| (*part, next)));
    }
    Ok(None)
}

/// Whether the node itself may not end: a mention of a global that may not
/// end, or an `unbounded` loop, the only thing that drops the guarantee
/// (`lang.md` 2.14). Either stands where it is written, so it comes before
/// anything inside it.
fn may_not_end_here(store: &TermStore, info: &CheckInfo, node: Term) -> Result<bool, CoreError> {
    Ok(match node {
        Term::Global(id) => global_may_not_end(info, id),
        Term::Fix(id) => store.fix_data(id).ok_or(CoreError::BadId)?.unfold == Unfold::Opaque,
        _ => false,
    })
}

/// Where a node stands. A node the store does not hold is a fault of the
/// compiler.
fn origin_of(store: &TermStore, term: TermId) -> Result<Origin, CoreError> {
    store.origin(term).ok_or(CoreError::BadId)
}

/// Writes the answer for one global, growing the table to it.
fn set(info: &mut CheckInfo, id: GlobalId, answer: bool) {
    let position = id.index() as usize;
    if info.may_not_end.len() <= position {
        info.may_not_end.resize(position.saturating_add(1), false);
    }
    if let Some(slot) = info.may_not_end.get_mut(position) {
        *slot = answer;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_table_answers_no_past_its_end() {
        let info = CheckInfo::default();
        assert!(!global_may_not_end(&info, GlobalId::new(0)));
        assert!(!global_may_not_end(&info, GlobalId::new(7)));
    }

    #[test]
    fn writing_one_answer_grows_the_table() {
        let mut info = CheckInfo::default();
        set(&mut info, GlobalId::new(2), true);
        assert_eq!(info.may_not_end, vec![false, false, true]);
        set(&mut info, GlobalId::new(0), true);
        assert_eq!(info.may_not_end, vec![true, false, true]);
        set(&mut info, GlobalId::new(2), false);
        assert_eq!(info.may_not_end, vec![true, false, false]);
    }
}
