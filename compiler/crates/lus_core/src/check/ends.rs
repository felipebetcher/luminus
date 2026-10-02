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

use crate::error::{CoreError, MAX_DEPTH};
use crate::ids::{GlobalId, Origin, PlaceId, TelescopeId, TermId};
use crate::signature::Signature;
use crate::store::TermStore;
use crate::term::{Place, Range, Term, Unfold};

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
            if term_may_not_end(store, info, body)?.is_some() {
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
    info: &CheckInfo,
    term: TermId,
) -> Result<Option<Origin>, CoreError> {
    term_may_not_end_at(store, info, term, 0)
}

/// The same, counting from a depth a caller already reached. A walk that goes
/// past `MAX_DEPTH` gives `CoreError::TooDeep` and never a deep stack.
///
/// The order is the order of the source: a node before what is under it, and
/// the parts of a node as they are written. `Pi` and `Lam` take their binders
/// and then what is under them; `App` the callee and then its arguments;
/// `Let` its type, its value and then its body; `Tuple` its type term and then
/// its fields; `Match` its scrutinee, its motive, its branches in order and
/// then its catch-all; `Fix` its binders, its result type and then its body;
/// a memory term its type, then the indices of its place, then the value it
/// writes; `Const` the term written and then its value form.
pub fn term_may_not_end_at(
    store: &TermStore,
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
        Term::Array(elem, len) => in_parts(store, info, &[elem, len], next),
        Term::Ref(ty, place) | Term::Mut(ty, place) => {
            if let Some(origin) = term_may_not_end_at(store, info, ty, next)? {
                return Ok(Some(origin));
            }
            in_place(store, info, place, next)
        }
        Term::Lend(_, place) | Term::Read(place) | Term::Val(place) | Term::Place(place) => {
            in_place(store, info, place, next)
        }
        Term::Write(place, value) => {
            if let Some(origin) = in_place(store, info, place, next)? {
                return Ok(Some(origin));
            }
            term_may_not_end_at(store, info, value, next)
        }
        Term::List(elem, items) => {
            if let Some(origin) = term_may_not_end_at(store, info, elem, next)? {
                return Ok(Some(origin));
            }
            in_terms(store, info, items, next)
        }
        Term::Repeat(elem, item, count) => in_parts(store, info, &[elem, item, count], next),
        Term::Const(written, value) => in_parts(store, info, &[written, value], next),
        Term::Form(id) => {
            let form = store.form(id).ok_or(CoreError::BadId)?;
            in_parts(store, info, &store.form_parts(form), next)
        }
        Term::Global(id) => {
            if global_may_not_end(info, id) {
                Ok(Some(origin_of(store, term)?))
            } else {
                Ok(None)
            }
        }
        // None of these holds a term that runs. A decided hole holds its
        // goal, which is a type and never runs.
        Term::Var(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Integer(..)
        | Term::Str(_)
        | Term::Decided(_) => Ok(None),
        Term::Pi(telescope, result, _) => {
            if let Some(origin) = in_telescope(store, info, telescope, next)? {
                return Ok(Some(origin));
            }
            term_may_not_end_at(store, info, result, next)
        }
        Term::Lam(telescope, body) => {
            if let Some(origin) = in_telescope(store, info, telescope, next)? {
                return Ok(Some(origin));
            }
            term_may_not_end_at(store, info, body, next)
        }
        Term::App(fun, args) => {
            if let Some(origin) = term_may_not_end_at(store, info, fun, next)? {
                return Ok(Some(origin));
            }
            in_terms(store, info, args, next)
        }
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            for part in [data.ty, data.value, data.body] {
                if let Some(origin) = term_may_not_end_at(store, info, part, next)? {
                    return Ok(Some(origin));
                }
            }
            Ok(None)
        }
        Term::TupleTy(telescope, _) => in_telescope(store, info, telescope, next),
        Term::Tuple(ty, fields) => {
            if let Some(origin) = term_may_not_end_at(store, info, ty, next)? {
                return Ok(Some(origin));
            }
            in_terms(store, info, fields, next)
        }
        Term::Proj(base, _, _) => term_may_not_end_at(store, info, base, next),
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            for part in [data.scrutinee, data.motive] {
                if let Some(origin) = term_may_not_end_at(store, info, part, next)? {
                    return Ok(Some(origin));
                }
            }
            let branches = store.branches(data.branches);
            if count(branches.len()) != data.branches.len() {
                return Err(CoreError::BadId);
            }
            for branch in branches {
                // A mention in the type of a hypothesis counts as one in any
                // other type (`lang.md` 2.6, 2.8).
                if let Some(origin) = in_telescope(store, info, branch.hypotheses, next)? {
                    return Ok(Some(origin));
                }
                if let Some(origin) = term_may_not_end_at(store, info, branch.body, next)? {
                    return Ok(Some(origin));
                }
            }
            match data.default {
                Some(body) => term_may_not_end_at(store, info, body, next),
                None => Ok(None),
            }
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            // An `unbounded` loop is the only thing that drops the guarantee
            // (`lang.md` 2.14), and it stands where it is written, so it comes
            // before anything inside it.
            if data.unfold == Unfold::Opaque {
                return Ok(Some(origin_of(store, term)?));
            }
            if let Some(origin) = in_telescope(store, info, data.telescope, next)? {
                return Ok(Some(origin));
            }
            for part in [data.result, data.body] {
                if let Some(origin) = term_may_not_end_at(store, info, part, next)? {
                    return Ok(Some(origin));
                }
            }
            Ok(None)
        }
    }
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
        // A read, a write and a lend run the indices of their place, and a
        // write runs its value too. The content of a cell is erased.
        Term::Lend(_, place) | Term::Read(place) => {
            runtime_in_place(store, signature, info, place, next)
        }
        Term::Write(place, value) => {
            if let Some(origin) = runtime_in_place(store, signature, info, place, next)? {
                return Ok(Some(origin));
            }
            runtime_may_not_end_at(store, signature, info, value, next)
        }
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
        | Term::U64(_)
        | Term::Integer(..)
        | Term::Str(_)
        | Term::Decided(_)
        | Term::Pi(..)
        | Term::TupleTy(..)
        | Term::Array(..)
        | Term::Ref(..)
        | Term::Mut(..)
        | Term::Val(_)
        | Term::Place(_) => Ok(None),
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

/// The first one in the types of the binders of a telescope, in order.
fn in_telescope(
    store: &TermStore,
    info: &CheckInfo,
    telescope: TelescopeId,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    let binders = store.telescope(telescope).ok_or(CoreError::BadId)?;
    for binder in binders {
        if let Some(origin) = term_may_not_end_at(store, info, binder.ty, rec)? {
            return Ok(Some(origin));
        }
    }
    Ok(None)
}

/// The first one in a run of terms, in order.
fn in_terms(
    store: &TermStore,
    info: &CheckInfo,
    terms: Range<TermId>,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    let written = store.terms(terms);
    // A range the store does not hold gives an empty slice, which would walk
    // past every term of it in silence.
    if count(written.len()) != terms.len() {
        return Err(CoreError::BadId);
    }
    for &term in written {
        if let Some(origin) = term_may_not_end_at(store, info, term, rec)? {
            return Ok(Some(origin));
        }
    }
    Ok(None)
}

/// The first one in a list of terms, in order.
fn in_parts(
    store: &TermStore,
    info: &CheckInfo,
    parts: &[TermId],
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    for &part in parts {
        if let Some(origin) = term_may_not_end_at(store, info, part, rec)? {
            return Ok(Some(origin));
        }
    }
    Ok(None)
}

/// The first one in the indices of a place, from its head outwards
/// (`lang.md` 2.10). A variable is no term that runs.
fn in_place(
    store: &TermStore,
    info: &CheckInfo,
    id: PlaceId,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    match store.place(id).ok_or(CoreError::BadId)? {
        Place::Cell(_) | Place::Abstract(_) | Place::Static => Ok(None),
        Place::Term(term) => term_may_not_end_at(store, info, term, next),
        Place::Val(inner) | Place::Proj(inner, ..) => in_place(store, info, inner, next),
        Place::Index(inner, index) => {
            if let Some(origin) = in_place(store, info, inner, next)? {
                return Ok(Some(origin));
            }
            term_may_not_end_at(store, info, index, next)
        }
    }
}

/// The same, for what runs: the index of a cell of an array is computed where
/// the place is read, written or lent.
fn runtime_in_place(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    id: PlaceId,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    match store.place(id).ok_or(CoreError::BadId)? {
        Place::Cell(_) | Place::Abstract(_) | Place::Static => Ok(None),
        Place::Term(term) => runtime_may_not_end_at(store, signature, info, term, next),
        Place::Val(inner) | Place::Proj(inner, ..) => {
            runtime_in_place(store, signature, info, inner, next)
        }
        Place::Index(inner, index) => {
            if let Some(origin) = runtime_in_place(store, signature, info, inner, next)? {
                return Ok(Some(origin));
            }
            runtime_may_not_end_at(store, signature, info, index, next)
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
