//! What may not end. A definition may not end when its body
//! has an `Opaque` `Fix` in it, or mentions a global that may not end
//! (`lang.md` 2.8). A mention is enough: a call is not needed, because
//! `apply(spin)` hands `spin` to someone who calls it.
//!
//! This pass raises nothing. LUS5003 is raised by usage, which calls
//! [`erased_may_not_end_at`] on every erased position that holds a node
//! [`erased_walk_stops_at`] says yes of, and on the value of a `Let`; erasure
//! reads the table. Both are other passes.
//!
//! Nothing here evaluates but [`fill_code_only`], which reads the declared
//! type of each field of a constructor once: the walks read the terms as they
//! are written. That is what the rule says, and it is why a mention under a
//! binder, inside a type or in an argument no caller ever passes counts like
//! any other.
//!
//! A name given as a field of a constructor or a tuple is held there and
//! runs nothing, as an instance of a trait holds the names of its functions.
//! So a record may hold a definition that may not end and end itself. Such a
//! record may stand as an argument of a type former, and be the base of a
//! projection of a field that ends; a projection of the field that may not end
//! is a mention of that definition, and so is the record anywhere else, where
//! what takes it may project it (`lang.md` 2.8). A field of a constructor
//! declared of a function type that takes or gives a value used once is
//! called only where code runs (rule 6 of `lang.md` 1.3), so in an erased
//! position a record is read as if that field held nothing. The table still
//! counts it: what mentions the record may run it where code runs.

use std::collections::BTreeSet;

use crate::children::{children, running_parts};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at};
use crate::ids::{CtorId, GlobalId, IdSet, Lvl, Origin, TelescopeId, TermId, TypeConId};
use crate::signature::Signature;
use crate::store::TermStore;
use crate::term::{PiClass, Term, Unfold, Written};
use crate::value::{Env, Value};

use super::erased::runs_by_type;
use super::function_type::{Reading, Step};
use super::{CheckInfo, close_over_group};

/// Which fields of a record a walk counts, where a field holds a definition
/// that may not end.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fields {
    /// Every field: what mentions the record may run any of them where code
    /// runs, so the table counts each.
    All,
    /// The fields code that has to end may call: in an erased position, and
    /// in a `constant`, a field only code that runs calls holds nothing.
    Ending,
}

/// Fills `may_not_end` for one group of globals: a strongly connected
/// component of "the body of `a` mentions `b`", in definition order. The
/// groups are run callees first, so a mention outside the group is read from
/// the table as it stands.
///
/// A member that runs, by its type, counts every field of a record it
/// mentions: it may run any. One that is erased or tracked by its type runs
/// nothing, so it counts only the fields code that has to end may call, as
/// an erased position does ([`erased_may_not_end_at`]).
///
/// # Cost
///
/// Reads the type of each member with a body once, for its kind. Hands the
/// members with a body to [`close_over_group`], which runs rounds until a
/// round raises nothing. A round walks the body of each member not yet
/// marked whole, as [`term_may_not_end`] does.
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
pub fn fill_may_not_end<'r>(
    cx: &Cx<'r>,
    group: &[GlobalId],
    info: &mut CheckInfo,
) -> Result<(), CoreError> {
    let (store, signature) = (cx.store(), cx.signature());
    // The members with a body. An `external` and an `axiom` have none, and
    // neither has a forward declaration whose definition has not come yet:
    // nothing is there to hold a loop or a mention, so the least table says
    // no.
    let mut bodies = Vec::with_capacity(group.len());
    for &id in group {
        let decl = signature.global(id).ok_or(CoreError::BadId)?;
        let (ty, body) = (decl.ty, decl.body());
        if let Some(body) = body {
            let fields = match runs_by_type(cx, ty)? {
                true => Fields::All,
                false => Fields::Ending,
            };
            bodies.push((id, body, fields));
        }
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
                .is_none_or(|&(id, _, _)| global_may_not_end(info, id))
        },
        |info, at| {
            let Some(&(id, body, fields)) = bodies.get(at) else {
                return Ok(false);
            };
            let raised = walk(store, signature, info, body, 0, fields, true)?.is_some();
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
/// The tests of this pass.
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
/// and stopping at the first hit. Each distinct term is walked once, however
/// many paths reach it: linear in the distinct terms. Recursion is bounded by
/// `MAX_DEPTH`. Each global met is also asked [`holds_may_not_end`], each
/// projection [`held_field`], and each call's head [`forms_a_type`]: each
/// of those follows bodies of globals, at most `MAX_HELD` deep.
///
/// # Invariants
///
/// Never evaluates and never writes to the store or the table.
///
/// A record that holds what may not end counts in any field: what mentions it
/// may run the field where code runs, so it counts for the table.
///
/// # Mirrors
///
/// `lus_kernel::ending::check_ending` checks this again: the reasons a body
/// gives its entry of the table (`lang.md` 2.8).
///
/// # Called by
///
/// [`term_may_not_end`].
pub fn term_may_not_end_at(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    term: TermId,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    walk(store, signature, info, term, rec, Fields::All, true)
}

/// The same walk for a term in an erased position or in a `constant`, where
/// a record stands whose fields that may not end are all called only where
/// code runs (`lang.md` 2.8): what takes it there never runs them.
///
/// # Cost
///
/// That of [`term_may_not_end_at`], with one read of the table of fields
/// called only where code runs for each field of a record it asks about.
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
/// `crate::check::usage::Walk::position_at`.
pub fn erased_may_not_end_at(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    term: TermId,
    rec: u32,
) -> Result<Option<Origin>, CoreError> {
    walk(store, signature, info, term, rec, Fields::Ending, false)
}

/// Whether the walk of [`erased_may_not_end_at`] may stop at this node: a
/// global that may not end or holds one, an `Opaque` `Fix`, or a projection
/// off a record whose fields are known. A term none of whose nodes is one,
/// reached through its children and the goal and hypotheses of each decided
/// hole, is walked to no hit, whatever binders it stands under.
///
/// # Cost
///
/// Constant for most nodes. A global reads the table, and the record its body
/// is when it is one, as [`holds_may_not_end`] does; a projection follows
/// the bodies of the globals its base names, as [`held_field`] does.
///
/// # Called by
///
/// `crate::check::usage::Walk::inside`.
pub(crate) fn erased_walk_stops_at(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    node: Term,
) -> Result<bool, CoreError> {
    if may_not_end_here(store, info, node)? {
        return Ok(true);
    }
    Ok(match node {
        Term::Global(id, ..) => holds_at(store, signature, info, id, Fields::Ending),
        Term::Proj(base, field, _) => held_field(store, signature, base, field).is_some(),
        _ => false,
    })
}

/// The walk of [`term_may_not_end_at`] and [`erased_may_not_end_at`].
/// `held` says that the node is the value of a definition of the top level,
/// or a field of a record that is: a constructor or a tuple there holds the
/// names in its fields, and the name of the definition stands for it
/// (`lang.md` 2.8). Anywhere else what takes a record written there may
/// project it, so a name in its fields is a mention.
fn walk(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    term: TermId,
    rec: u32,
    fields: Fields,
    held: bool,
) -> Result<Option<Origin>, CoreError> {
    walk_in(
        store,
        signature,
        info,
        term,
        rec,
        fields,
        held,
        &mut IdSet::default(),
    )
}

/// [`walk`], with the terms already walked, each with whether it was held. A
/// hit ends the whole walk, so a term met again as it was was walked to no
/// hit, and is not walked twice: a term shared along many paths, as the
/// hypotheses each decided hole repeats from the ones before it, costs once.
#[allow(clippy::too_many_arguments)]
fn walk_in(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    term: TermId,
    rec: u32,
    fields: Fields,
    held: bool,
    seen: &mut IdSet<(TermId, bool)>,
) -> Result<Option<Origin>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    if !seen.insert((term, held)) {
        return Ok(None);
    }
    let next = rec.saturating_add(1);
    let node = store.term(term).ok_or(CoreError::BadId)?;
    if may_not_end_here(store, info, node)? {
        return Ok(Some(origin_of(store, term)?));
    }
    let holds = |id| holds_at(store, signature, info, id, fields);
    let record = |part: TermId| is_record(store, part);
    match node {
        Term::App(head, args) if matches!(store.term(head), Some(Term::Ctor(_, ..))) => {
            let ctor = match store.term(head) {
                Some(Term::Ctor(ctor, ..)) => Some(ctor),
                _ => None,
            };
            let params = params_of(store, signature, ctor);
            for (place, &arg) in store.terms(args).iter().enumerate() {
                // A name held where the record is held runs nothing, and
                // neither does one in a field only code that runs calls. A
                // parameter of the type is read for its identity, as a type
                // former reads its arguments.
                if let Some(Term::Global(id, ..)) = store.term(arg)
                    && (held
                        || skipped(info, fields, ctor, place, params)
                        || (place < params && holds(id)))
                {
                    continue;
                }
                let inner = held && record(arg);
                if let Some(origin) =
                    walk_in(store, signature, info, arg, next, fields, inner, seen)?
                {
                    return Ok(Some(origin));
                }
            }
            return Ok(None);
        }
        Term::Tuple(ty, items) => {
            if let Some(origin) = walk_in(store, signature, info, ty, next, fields, false, seen)? {
                return Ok(Some(origin));
            }
            for &item in store.terms(items) {
                if held && matches!(store.term(item), Some(Term::Global(..))) {
                    continue;
                }
                let inner = held && record(item);
                if let Some(origin) =
                    walk_in(store, signature, info, item, next, fields, inner, seen)?
                {
                    return Ok(Some(origin));
                }
            }
            return Ok(None);
        }
        // A type former reads of a record its identity: a record that holds
        // a definition that may not end is no mention of it there.
        Term::App(head, args) if forms_a_type(store, signature, head) => {
            for &arg in store.terms(args) {
                if let Some(Term::Global(id, ..)) = store.term(arg)
                    && holds(id)
                {
                    continue;
                }
                if let Some(origin) =
                    walk_in(store, signature, info, arg, next, fields, false, seen)?
                {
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
                let endless = match store.term(held) {
                    Some(Term::Global(id, ..)) => global_may_not_end(info, id) || holds(id),
                    // A record written in the field is held there, and what
                    // takes it may project it.
                    _ => {
                        is_record(store, held)
                            && record_holds(store, signature, info, held, BTreeSet::new(), fields)
                    }
                };
                if endless {
                    return Ok(Some(origin_of(store, term)?));
                }
                return Ok(None);
            }
        }
        // Anywhere else what takes the record may project it.
        Term::Global(id, ..) if holds(id) => {
            return Ok(Some(origin_of(store, term)?));
        }
        // A decided hole mentions what its goal and the hypotheses it holds
        // mention (`lang.md` 3.1), as any type the body holds.
        Term::Decided(id) => {
            let data = store.decided(id).ok_or(CoreError::BadId)?;
            let parts =
                std::iter::once(data.goal).chain(store.terms(data.hypotheses).iter().copied());
            for part in parts {
                if let Some(origin) =
                    walk_in(store, signature, info, part, next, fields, false, seen)?
                {
                    return Ok(Some(origin));
                }
            }
            return Ok(None);
        }
        _ => {}
    }
    // A mention in the type of a hypothesis counts as one in any other type
    // (`lang.md` 2.6, 2.8).
    for child in children(store, signature, node)? {
        if child.default {
            continue;
        }
        if let Some(origin) = walk_in(
            store, signature, info, child.term, next, fields, false, seen,
        )? {
            return Ok(Some(origin));
        }
    }
    Ok(None)
}

/// Whether the term is a record written in place: a constructor applied, or
/// a tuple.
fn is_record(store: &TermStore, term: TermId) -> bool {
    match store.term(term) {
        Some(Term::App(head, _)) => matches!(store.term(head), Some(Term::Ctor(_, ..))),
        Some(Term::Tuple(..)) => true,
        _ => false,
    }
}

/// How many parameters of its type a constructor is applied to before its
/// fields; none for a tuple.
fn params_of(store: &TermStore, signature: &Signature, ctor: Option<CtorId>) -> usize {
    ctor.and_then(|ctor| signature.ctor(ctor))
        .and_then(|decl| signature.type_con(decl.type_con))
        .map_or(0, |owner| store.telescope_len(owner.own_params) as usize)
}

/// Whether the argument at `place` of a constructor applied to `params`
/// parameters is a field the walk leaves out: where code has to end, one only
/// code that runs calls.
fn skipped(
    info: &CheckInfo,
    fields: Fields,
    ctor: Option<CtorId>,
    place: usize,
    params: usize,
) -> bool {
    fields == Fields::Ending
        && ctor.is_some_and(|ctor| {
            place
                .checked_sub(params)
                .is_some_and(|field| code_only(info, ctor, field))
        })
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
        Term::Global(id, ..) => global_may_not_end(info, id),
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
            Term::Global(id, ..) => at = signature.global(id)?.body()?,
            Term::App(head, args) => {
                let Some(Term::Ctor(ctor, ..)) = store.term(head) else {
                    return None;
                };
                let decl = signature.ctor(ctor)?;
                let owner = signature.type_con(decl.type_con)?;
                let params = store.telescope_len(owner.own_params) as usize;
                let fields = store.telescope_len(decl.own_fields) as usize;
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
/// another such record, named or written in the field.
///
/// # Cost
///
/// Linear in the records it reaches and their fields: each global and each
/// record written in place is read once, through a set of those read, so a
/// record shared by many fields, or reached again through a cycle of
/// globals, costs one read. It reaches no record more than `MAX_HELD` fields
/// deep. Nothing is kept from one call to the next: every caller pays it
/// for every global it asks about.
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
/// `crate::check::usage::Walk::app`.
pub fn holds_may_not_end(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    id: GlobalId,
) -> bool {
    holds_at(store, signature, info, id, Fields::All)
}

fn holds_at(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    id: GlobalId,
    counted: Fields,
) -> bool {
    record_of(store, signature, id).is_some_and(|record| {
        record_holds(
            store,
            signature,
            info,
            record,
            BTreeSet::from([id]),
            counted,
        )
    })
}

/// Whether the record `record`, a constructor applied or a tuple, holds in a
/// field the name of a definition that may not end, or another such record,
/// named or written there. `seen_globals` are the globals already read.
fn record_holds(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    record: TermId,
    mut seen_globals: BTreeSet<GlobalId>,
    counted: Fields,
) -> bool {
    // Each global and each record written in place is read once, so a record
    // that two fields share, or one that holds itself through others, costs
    // one read. The depth of a record is how many fields lead to it.
    let mut seen_records = BTreeSet::new();
    let mut stack: Vec<(TermId, u32)> = vec![(record, 0)];
    while let Some((at, depth)) = stack.pop() {
        if depth >= MAX_HELD || !seen_records.insert(at) {
            continue;
        }
        let (held, ctor): (&[TermId], _) = match store.term(at) {
            Some(Term::App(head, args)) => match store.term(head) {
                Some(Term::Ctor(ctor, ..)) => (store.terms(args), Some(ctor)),
                _ => continue,
            },
            Some(Term::Tuple(_, fields)) => (store.terms(fields), None),
            _ => continue,
        };
        let params = params_of(store, signature, ctor);
        let deeper = depth.saturating_add(1);
        for (place, &term) in held.iter().enumerate() {
            if skipped(info, counted, ctor, place, params) {
                continue;
            }
            match store.term(term) {
                Some(Term::Global(other, ..)) => {
                    if global_may_not_end(info, other) {
                        return true;
                    }
                    if seen_globals.insert(other)
                        && let Some(record) = record_of(store, signature, other)
                    {
                        stack.push((record, deeper));
                    }
                }
                // A record written in a field is held there as a named one
                // is (`lang.md` 2.8).
                _ if is_record(store, term) => stack.push((term, deeper)),
                _ => {}
            }
        }
    }
    false
}

/// The record a global is, through the bodies of the globals it is an alias
/// of: a constructor applied or a tuple.
fn record_of(store: &TermStore, signature: &Signature, id: GlobalId) -> Option<TermId> {
    let mut id = id;
    for _ in 0..MAX_HELD {
        // A function is no record, and that is all a function's body is
        // read for here.
        if signature.body_is_function(store, id)? {
            return None;
        }
        let at = signature.global(id)?.body()?;
        match store.term(at)? {
            Term::Global(other, ..) => id = other,
            _ if is_record(store, at) => return Some(at),
            _ => return None,
        }
    }
    None
}

/// Whether the field at `field` of the constructor is called only where code
/// runs, as the table has it. A constructor or a field the table does not
/// reach is a no.
fn code_only(info: &CheckInfo, ctor: CtorId, field: usize) -> bool {
    info.code_only
        .get(ctor.index() as usize)
        .and_then(|fields| fields.get(field))
        .copied()
        .unwrap_or(false)
}

/// Fills [`CheckInfo::code_only`] for the constructors of the type formers of
/// one group: a field is called only where code runs when its declared type,
/// under the parameters of its type and the fields before it, is a function
/// type that runs and takes or gives a value used once (rule 6 of `lang.md`
/// 1.3). The type as declared is the one any code that holds a value of the
/// type reads the field at, whatever the parameters are: a field of type `T`
/// at a parameter `T` is no such field, though a record at
/// `T = function (t: Tok) -> ...` holds a function that takes a token.
///
/// # Cost
///
/// For each constructor, one evaluation of the type of each parameter and
/// each field, and one [`first_call_counts`] of each field, which opens the
/// binders of its first `Pi` until the first used once.
///
/// # Mirrors
///
/// `lus_kernel::ending::check_code_only` checks each entry that says yes
/// (`lang.md` 2.8, rule 6 of 1.3).
///
/// # Called by
///
/// `lus_elab::passes::types_of`.
pub fn fill_code_only<'r>(
    cx: &Cx<'r>,
    group: &[TypeConId],
    info: &mut CheckInfo,
) -> Result<(), CoreError> {
    for &id in group {
        let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let (params, ctors) = (decl.own_params, decl.ctors.clone());
        let mut types = Vec::new();
        let env = open_types(cx, params, Env::empty(), &mut types)?;
        for ctor in ctors {
            let fields = cx
                .signature()
                .ctor(ctor)
                .ok_or(CoreError::BadId)?
                .own_fields;
            let mut inner = types.clone();
            open_types(cx, fields, env, &mut inner)?;
            let lookup = |level: Lvl| inner.get(level.0 as usize).cloned();
            let mut answers = Vec::with_capacity(inner.len().saturating_sub(types.len()));
            for (place, ty) in inner.iter().enumerate().skip(types.len()) {
                let depth = Lvl(u32::try_from(place).map_err(|_| CoreError::TooDeep)?);
                let answer = first_call_counts(cx, depth, &lookup, *ty)?;
                answers.push(answer);
            }
            let at = ctor.index() as usize;
            if info.code_only.len() <= at {
                info.code_only.resize(at.saturating_add(1), Vec::new());
            }
            if let Some(slot) = info.code_only.get_mut(at) {
                *slot = answers;
            }
        }
    }
    Ok(())
}

/// Whether a call through a value of the type `ty`, which stands under
/// `depth` variables typed by `outer`, runs and takes or gives a value used
/// once: the type is a function type that runs, and a binder of its first
/// `Pi` or what that `Pi` gives is used once. What a call gives that is a
/// function is a value like any other, and calls of it are other calls
/// (rule 6 of `lang.md` 1.3).
///
/// # Cost
///
/// One [`Reading::next`] of the first `Pi`, one force of its result, and one
/// `used_once` of each binder until the first used once, then of the result.
fn first_call_counts<'r>(
    cx: &Cx<'r>,
    depth: Lvl,
    outer: &dyn Fn(Lvl) -> Option<Value<'r>>,
    ty: Value<'r>,
) -> Result<bool, CoreError> {
    let mut reading = Reading::new(depth, outer, ty);
    let Step::Function {
        binders,
        open,
        class: PiClass::Computed,
        ..
    } = reading.next(cx)?
    else {
        return Ok(false);
    };
    // A function whose result is a type is erased whatever its binders are
    // (`lang.md` 1.2).
    if matches!(reading.result(cx)?, Value::Sort(..)) {
        return Ok(false);
    }
    for (binder, open) in binders.iter().zip(open) {
        if reading.used_once(cx, binder.written, &open.ty)?.is_some() {
            return Ok(true);
        }
        reading.enter(open.ty);
    }
    let result = reading.result(cx)?;
    if matches!(result, Value::Pi(..)) {
        return Ok(false);
    }
    Ok(reading.used_once(cx, Written::None, &result)?.is_some())
}

/// The types of the binders of a telescope pushed onto `types`, each
/// evaluated under the ones before it as fresh variables, the first at the
/// level `types` holds; and the environment after them.
fn open_types<'r>(
    cx: &Cx<'r>,
    telescope: TelescopeId,
    mut env: Env<'r>,
    types: &mut Vec<Value<'r>>,
) -> Result<Env<'r>, CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    for binder in binders {
        types.push(eval_at(cx, &env, binder.ty, 0)?);
        env = env.push(cx.region(), Value::var(env.level()));
    }
    Ok(env)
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
        Some(Term::TypeCon(_, ..)) => true,
        Some(Term::Global(id, ..)) => {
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
