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

use crate::children::children;
use crate::error::{CoreError, MAX_DEPTH};
use crate::ids::{GlobalId, Origin, TermId};
use crate::signature::Signature;
use crate::store::TermStore;
use crate::term::{Term, Unfold};

use super::CheckInfo;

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
    let mut bodies = Vec::with_capacity(group.len());
    for &id in group {
        // An `extern` and an `axiom` have no body, and neither has
        // a forward declaration whose definition has not come yet. Nothing is
        // there to hold a loop or a mention, so the least table says no.
        let decl = signature.global(id).ok_or(CoreError::BadId)?;
        bodies.push(decl.body);
        // The table is the least one, so a member of the group starts at no
        // and only the walk below can raise it.
        set(info, id, false);
    }
    // The answer for one member depends on the others, so the group is walked
    // again until nothing is raised. Each iteration raises at least one
    // member, so there are at most as many iterations as there are members.
    loop {
        let mut raised = false;
        for (position, &id) in group.iter().enumerate() {
            if global_may_not_end(info, id) {
                continue;
            }
            let Some(body) = bodies.get(position).copied().flatten() else {
                continue;
            };
            if term_may_not_end(store, signature, info, body)?.is_some() {
                set(info, id, true);
                raised = true;
            }
        }
        if !raised {
            return Ok(());
        }
    }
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
/// past `MAX_DEPTH` gives `CoreError::TooDeep` and never a deep stack.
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
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let node = store.term(term).ok_or(CoreError::BadId)?;
    match node {
        Term::Global(id) if global_may_not_end(info, id) => {
            return Ok(Some(origin_of(store, term)?));
        }
        // An `unbounded` loop is the only thing that drops the guarantee
        // (`lang.md` 2.14), and it stands where it is written, so it comes
        // before anything inside it.
        Term::Fix(id) if store.fix_data(id).ok_or(CoreError::BadId)?.unfold == Unfold::Opaque => {
            return Ok(Some(origin_of(store, term)?));
        }
        _ => {}
    }
    // A mention in the type of a hypothesis counts as one in any other type
    // (`lang.md` 2.6, 2.8). A decided hole holds its goal, which is a type
    // and never runs.
    for child in children(store, signature, node)? {
        if child.default {
            continue;
        }
        if let Some(origin) = term_may_not_end_at(store, signature, info, child.term, next)? {
            return Ok(Some(origin));
        }
    }
    Ok(None)
}

/// The first thing that may not end in a runtime position of a value: what
/// the value computes when it runs, and not the types it is written with,
/// the motive of a `match`, or the parameters of a constructor, which are
/// erased. A binding whose value may not end this way is never erased away
/// (`lang.md` 2.8); a loop in an erased position is LUS5003 and nothing else.
/// The arguments of a call are all read, since which of them are erased is
/// not written on the term.
pub fn runtime_may_not_end_at(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    term: TermId,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let node = store.term(term).ok_or(CoreError::BadId)?;
    match node {
        Term::List(_, items) => {
            for part in store.terms(items) {
                if let Some(origin) = runtime_may_not_end_at(store, signature, info, *part, next)? {
                    return Ok(Some(origin));
                }
            }
            Ok(None)
        }
        Term::Repeat(_, item, _) => runtime_may_not_end_at(store, signature, info, item, next),
        // What runs is the value form; the term written is computed by the
        // checker (`lang.md` 2.15).
        Term::Const(_, value) => runtime_may_not_end_at(store, signature, info, value, next),
        Term::Form(id) => {
            let form = store.form(id).ok_or(CoreError::BadId)?;
            for part in store.form_code_parts(form) {
                if let Some(origin) = runtime_may_not_end_at(store, signature, info, part, next)? {
                    return Ok(Some(origin));
                }
            }
            Ok(None)
        }
        Term::Global(id) => {
            if global_may_not_end(info, id) {
                Ok(Some(origin_of(store, term)?))
            } else {
                Ok(None)
            }
        }
        Term::Var(_)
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
        | Term::Array(..) => Ok(None),
        Term::Lam(_, body) => runtime_may_not_end_at(store, signature, info, body, next),
        Term::App(fun, args) => {
            if let Some(origin) = runtime_may_not_end_at(store, signature, info, fun, next)? {
                return Ok(Some(origin));
            }
            let skip = match store.term(fun).ok_or(CoreError::BadId)? {
                Term::Ctor(id) => {
                    let ctor = signature.ctor(id).ok_or(CoreError::BadId)?;
                    let decl = signature.type_con(ctor.type_con).ok_or(CoreError::BadId)?;
                    store.telescope(decl.params).ok_or(CoreError::BadId)?.len()
                }
                _ => 0,
            };
            for part in store.terms(args).iter().skip(skip) {
                if let Some(origin) = runtime_may_not_end_at(store, signature, info, *part, next)? {
                    return Ok(Some(origin));
                }
            }
            Ok(None)
        }
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            for part in [data.value, data.body] {
                if let Some(origin) = runtime_may_not_end_at(store, signature, info, part, next)? {
                    return Ok(Some(origin));
                }
            }
            Ok(None)
        }
        Term::Tuple(_, fields) => {
            for part in store.terms(fields) {
                if let Some(origin) = runtime_may_not_end_at(store, signature, info, *part, next)? {
                    return Ok(Some(origin));
                }
            }
            Ok(None)
        }
        Term::Proj(base, _, _) => runtime_may_not_end_at(store, signature, info, base, next),
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            if let Some(origin) =
                runtime_may_not_end_at(store, signature, info, data.scrutinee, next)?
            {
                return Ok(Some(origin));
            }
            let branches = store.branches(data.branches);
            if count(branches.len()) != data.branches.len() {
                return Err(CoreError::BadId);
            }
            // The hypotheses of a branch are erased (`lang.md` 2.6): only the
            // body runs.
            for branch in branches {
                if let Some(origin) =
                    runtime_may_not_end_at(store, signature, info, branch.body, next)?
                {
                    return Ok(Some(origin));
                }
            }
            match data.default {
                Some(body) => runtime_may_not_end_at(store, signature, info, body, next),
                None => Ok(None),
            }
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            if data.unfold == Unfold::Opaque {
                return Ok(Some(origin_of(store, term)?));
            }
            runtime_may_not_end_at(store, signature, info, data.body, next)
        }
    }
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

/// A length as a `u32`. A run never makes more nodes than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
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
