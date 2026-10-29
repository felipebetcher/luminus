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
//!
//! A name given as a field of a constructor or a tuple is held there and
//! runs nothing, as an instance of a trait holds the names of its functions.
//! So a record may hold a definition that may not end and end itself. Such a
//! record may stand as an argument of a type former, and be the base of a
//! projection of a field that ends; a projection of the field that may not end
//! is a mention of that definition, and so is the record anywhere else, where
//! what takes it may project it (`lang.md` 2.8).

use crate::children::{children, running_parts};
use crate::error::{CoreError, MAX_DEPTH};
use crate::ids::{GlobalId, Origin, TermId};
use crate::signature::Signature;
use crate::store::TermStore;
use crate::term::{Term, Unfold};

use super::{CheckInfo, close_over_group};

/// Fills `may_not_end` for one group of globals: a strongly connected
/// component of "the body of `a` mentions `b`", in definition order. The
/// groups are run callees first, so a mention outside the group is read from
/// the table as it stands.
///
/// # Cost
///
/// Hands the members with a body to [`close_over_group`], which runs rounds
/// until a round raises nothing. A round calls [`term_may_not_end`] once on
/// the body of each member not yet marked, so it walks those bodies whole.
/// A member that is marked is skipped. Each round but the last marks at
/// least one member, so the walks are at most the size of the bodies of the
/// group times the number of its members; a group of one is walked once, and
/// once more to see nothing changed.
///
/// # Invariants
///
/// The table only grows during the call: a member starts at no and only the
/// walk raises it to yes, which is what lets [`close_over_group`] end.
///
/// # Mirrors
///
/// `lus_kernel::ending::check_ending` checks this again: the table of what may
/// not end, least closed under mention (`lang.md` 2.8).
///
/// # Called by
///
/// `lus_elab::passes::one_group`.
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
///
/// # Cost
///
/// Constant: one lookup in the table.
///
/// # Called by
///
/// [`fill_may_not_end`], [`crate::check::erased::check_group`],
/// `crate::check::usage::Walk::no_address`.
pub fn global_may_not_end(info: &CheckInfo, id: GlobalId) -> bool {
    info.may_not_end
        .get(id.index() as usize)
        .copied()
        .unwrap_or(false)
}

/// Where the first `Opaque` `Fix` of the term stands, or the first mention of
/// a global that may not end, in the order the term is written. This is what
/// LUS5003 points back at.
///
/// # Cost
///
/// One call of [`term_may_not_end_at`] from depth 0: walks the term once,
/// stopping at the first hit. Usage calls it on every erased position and on
/// the value of a `Let`, so a term with erased positions nested in one
/// another is walked once for each position that holds it.
///
/// # Mirrors
///
/// `lus_kernel::typing::may_not_end` checks this again: a term holds an
/// unbounded loop or mentions a definition that may not end (`lang.md` 2.8).
///
/// # Called by
///
/// [`fill_may_not_end`].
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
///
/// # Cost
///
/// Walks the term once in written order, reading each node with [`children`]
/// and stopping at the first hit. Nothing is memoized: a shared subterm is
/// walked once for every path that reaches it. Recursion is bounded by
/// `MAX_DEPTH`. Each global met is also asked [`holds_may_not_end`], each
/// projection [`held_field`], and each call's head [`forms_a_type`]: each
/// of those follows bodies of globals, at most `MAX_HELD` deep.
///
/// # Invariants
///
/// Never evaluates and never writes to the store or the table.
///
/// # Mirrors
///
/// `lus_kernel::ending::mention_in` checks this again: a mention of what may
/// not end in a position that has to end (`lang.md` 2.8).
/// `lus_kernel::ending::loop_in` checks this again: an unbounded loop in a
/// position that has to end (`lang.md` 2.8).
/// `lus_kernel::ending::projection_in` checks this again: a projection of a
/// field that may not end, where it has to end (`lang.md` 2.8).
///
/// # Called by
///
/// [`term_may_not_end`], `crate::check::usage::Walk::position_at`.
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
    if may_not_end_here(store, info, node)? {
        return Ok(Some(origin_of(store, term)?));
    }
    match node {
        // A field that is the name of a definition is held, and runs nothing.
        Term::App(head, args) if matches!(store.term(head), Some(Term::Ctor(_))) => {
            for &arg in store.terms(args) {
                if matches!(store.term(arg), Some(Term::Global(_))) {
                    continue;
                }
                if let Some(origin) = term_may_not_end_at(store, signature, info, arg, next)? {
                    return Ok(Some(origin));
                }
            }
            return Ok(None);
        }
        Term::Tuple(ty, fields) => {
            if let Some(origin) = term_may_not_end_at(store, signature, info, ty, next)? {
                return Ok(Some(origin));
            }
            for &field in store.terms(fields) {
                if matches!(store.term(field), Some(Term::Global(_))) {
                    continue;
                }
                if let Some(origin) = term_may_not_end_at(store, signature, info, field, next)? {
                    return Ok(Some(origin));
                }
            }
            return Ok(None);
        }
        // A type former reads of a record its identity: a record that holds
        // a definition that may not end is no mention of it there.
        Term::App(head, args) if forms_a_type(store, signature, head) => {
            for &arg in store.terms(args) {
                if let Some(Term::Global(id)) = store.term(arg)
                    && holds_may_not_end(store, signature, info, id)
                {
                    continue;
                }
                if let Some(origin) = term_may_not_end_at(store, signature, info, arg, next)? {
                    return Ok(Some(origin));
                }
            }
            return Ok(None);
        }
        // A projection off a record whose fields are known reads one field:
        // the field that may not end is a mention of it, and any other reads
        // nothing of the rest.
        Term::Proj(base, field, _) => {
            if let Some(held) = held_field(store, signature, base, field) {
                if let Some(Term::Global(id)) = store.term(held)
                    && (global_may_not_end(info, id)
                        || holds_may_not_end(store, signature, info, id))
                {
                    return Ok(Some(origin_of(store, term)?));
                }
                return Ok(None);
            }
        }
        // Anywhere else what takes the record may project it.
        Term::Global(id) if holds_may_not_end(store, signature, info, id) => {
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

/// The first thing that may not end in a runtime position of a value
/// (`children::running_parts`): what the value computes when it runs. A
/// binding whose value may not end this way is never erased away (`lang.md`
/// 2.8); a loop in an erased position is LUS5003 and nothing else.
///
/// # Cost
///
/// Walks only the running parts of the term, once, reading each node with
/// [`running_parts`], which allocates a vector per node; stops at the first
/// hit. Types, motives and erased parameters are skipped. Nothing is
/// memoized. Recursion is bounded by `MAX_DEPTH`.
///
/// # Called by
///
/// `crate::check::usage::Walk::binding`, `crate::check::usage::Walk::ends`.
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
    if may_not_end_here(store, info, node)? {
        return Ok(Some(origin_of(store, term)?));
    }
    for (part, _) in running_parts(store, signature, node)? {
        if let Some(origin) = runtime_may_not_end_at(store, signature, info, part, next)? {
            return Ok(Some(origin));
        }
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

/// The term held at the field `field` of `base`, where `base` is, through
/// the bodies of globals, a constructor applied in full or a tuple. The
/// arguments of a constructor are the parameters of its type, then its fields.
///
/// # Cost
///
/// Follows the bodies of the globals `base` names, at most `MAX_HELD` of
/// them, then reads one argument: constant per step.
///
/// # Invariants
///
/// Never evaluates: it reads terms as they are written.
///
/// # Mirrors
///
/// `lus_kernel::ending::held_field`, the field a projection of a record
/// reads (`lang.md` 2.8).
///
/// # Called by
///
/// [`term_may_not_end_at`].
pub fn held_field(
    store: &TermStore,
    signature: &Signature,
    base: TermId,
    field: u32,
) -> Option<TermId> {
    let mut at = base;
    for _ in 0..MAX_HELD {
        match store.term(at)? {
            Term::Global(id) => at = signature.global(id)?.body?,
            Term::App(head, args) => {
                let Some(Term::Ctor(ctor)) = store.term(head) else {
                    return None;
                };
                let decl = signature.ctor(ctor)?;
                let owner = signature.type_con(decl.type_con)?;
                let params = store.telescope_len(owner.params) as usize;
                let fields = store.telescope_len(decl.fields) as usize;
                let args = store.terms(args);
                if args.len() != params.saturating_add(fields) {
                    return None;
                }
                return args.get(params.saturating_add(field as usize)).copied();
            }
            Term::Tuple(_, fields) => return store.terms(fields).get(field as usize).copied(),
            _ => return None,
        }
    }
    None
}

/// Whether the global is, through the bodies of globals, a constructor or a
/// tuple that holds in a field the name of a definition that may not end, or
/// of another such record.
///
/// # Cost
///
/// Follows the bodies of globals to the record, then reads each field once,
/// and each field that is a record again, at most `MAX_HELD` deep. Nothing
/// is kept: every caller pays it for every global it asks about.
///
/// # Invariants
///
/// Reads the table of what may not end as it stands, and writes nothing.
///
/// # Mirrors
///
/// `lus_kernel::ending::holds_endless`, a record that holds what may not end
/// (`lang.md` 2.8).
///
/// # Called by
///
/// [`term_may_not_end_at`], `crate::check::usage::Walk::app`.
pub fn holds_may_not_end(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    id: GlobalId,
) -> bool {
    holds_at(store, signature, info, id, 0)
}

fn holds_at(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    id: GlobalId,
    rec: u32,
) -> bool {
    if rec >= MAX_HELD {
        return false;
    }
    let Some(mut at) = signature.global(id).and_then(|decl| decl.body) else {
        return false;
    };
    for _ in 0..MAX_HELD {
        let fields: &[TermId] = match store.term(at) {
            Some(Term::Global(other)) => match signature.global(other).and_then(|decl| decl.body) {
                Some(body) => {
                    at = body;
                    continue;
                }
                None => return false,
            },
            Some(Term::App(head, args)) if matches!(store.term(head), Some(Term::Ctor(_))) => {
                store.terms(args)
            }
            Some(Term::Tuple(_, fields)) => store.terms(fields),
            _ => return false,
        };
        return fields.iter().any(|&field| match store.term(field) {
            Some(Term::Global(held)) => {
                global_may_not_end(info, held)
                    || holds_at(store, signature, info, held, rec.saturating_add(1))
            }
            _ => false,
        });
    }
    false
}

/// Whether the head of a call is a type former: a `type`, or a global whose
/// declared type ends in a sort.
///
/// # Cost
///
/// Walks the `Pi`s of the declared type of a global head, at most
/// `MAX_HELD` of them.
///
/// # Mirrors
///
/// `lus_kernel::ending::forms_a_type`, the heads whose arguments are read
/// for their identity (`lang.md` 2.8).
///
/// # Called by
///
/// [`term_may_not_end_at`].
pub fn forms_a_type(store: &TermStore, signature: &Signature, head: TermId) -> bool {
    match store.term(head) {
        Some(Term::TypeCon(_)) => true,
        Some(Term::Global(id)) => {
            let Some(mut at) = signature.global(id).map(|decl| decl.ty) else {
                return false;
            };
            for _ in 0..MAX_HELD {
                match store.term(at) {
                    Some(Term::Sort(..)) => return true,
                    Some(Term::Pi(_, body, _)) => at = body,
                    _ => return false,
                }
            }
            false
        }
        _ => false,
    }
}

/// How far a record is read through the globals that name it, and through
/// the records it holds.
const MAX_HELD: u32 = 64;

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
