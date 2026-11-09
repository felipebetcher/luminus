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

use crate::eval::{Cx, eval_at};
use crate::value::{Env, Value};
use lus_term::children::{children, running_parts};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, IdSet, Lvl, Origin, TelescopeId, TermId, TypeConId};
use lus_term::signature::Signature;
use lus_term::store::TermStore;
use lus_term::term::{PiClass, Term, Unfold, Written};

use super::close_over_group;
use super::erased::runs_by_type;
use super::function_type::{Reading, Step};
use lus_term::check::{CheckInfo, HOLDS_ALL, HOLDS_ENDING};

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

/// Fills `may_not_end` and `holds_endless` for one group of globals: a
/// strongly connected component of "the body of `a` mentions `b`", in
/// definition order. The groups are run callees first, so a mention outside
/// the group is read from the tables as they stand. The two tables are
/// filled together: whether a body mentions what may not end reads whether
/// the records it names hold some, and a record holds what may not end when
/// a field names a definition that may not end.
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
/// round raises nothing. A round reads the record of each member not yet
/// settled, as [`body_holds`] does, and walks its body, as
/// [`term_may_not_end`] does, while it is not marked. A member marked and
/// holding all it can is skipped. Each round but the last raises at least
/// one entry, and a member has three, so the walks are at most the size of
/// the bodies of the group times three times the number of its members; a
/// group of one is walked at most three times, and once more to see nothing
/// changed.
///
/// # Invariants
///
/// The tables only grow during the call: a member starts at no and only the
/// rounds raise it to yes, which is what lets [`close_over_group`] end. The
/// entries are the least ones closed under the rule, and no depth bounds
/// how far a record is read: each entry reads the entries of the globals
/// its body names.
///
/// # Mirrors
///
/// `lus_kernel::ending::check_ending` checks this again: the table of what may
/// not end, least closed under mention, and the table of the records that
/// hold what may not end (`lang.md` 2.8).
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
            // A definition written `ghost` runs nothing, whatever its type
            // (`lang.md` 1.2).
            let runs = !signature.is_ghost(id) && runs_by_type(cx, ty)?;
            let fields = match runs {
                true => Fields::All,
                false => Fields::Ending,
            };
            bodies.push((id, body, fields));
        }
        // The tables are the least ones, so a member of the group starts at
        // no and only the rounds below can raise it.
        set(info, id, false);
        set_holds(info, id, 0);
        let ranks = &mut info.of_global_mut(id).ranks;
        (ranks.may_not_end, ranks.holds_all, ranks.holds_ending) = (0, 0, 0);
    }
    // What each member gives back, held as the value of a definition is.
    let results: Vec<IdSet<TermId>> = bodies
        .iter()
        .map(|&(_, body, _)| {
            lus_term::children::result_leaves(store, body)
                .into_iter()
                .collect()
        })
        .collect();
    let none = IdSet::default();
    // Each entry that turns to yes takes the next rank, so what it rests on
    // in the group was set before it (`compiler.md` 3.4).
    let mut next: u32 = 1;
    let mut rank = || {
        let this = next;
        next = next.saturating_add(1);
        this
    };
    close_over_group(
        info,
        bodies.len(),
        |info, at| {
            bodies.get(at).is_none_or(|&(id, _, _)| {
                global_may_not_end(info, id) && holds_bits(info, id) == HOLDS_ALL | HOLDS_ENDING
            })
        },
        |info, at| {
            let Some(&(id, body, fields)) = bodies.get(at) else {
                return Ok(false);
            };
            let (was, now) = (holds_bits(info, id), body_holds(store, signature, info, id));
            let mut raised = now & !was != 0;
            if raised {
                set_holds(info, id, was | now);
                let ranks = &mut info.of_global_mut(id).ranks;
                if now & !was & HOLDS_ALL != 0 {
                    ranks.holds_all = rank();
                }
                if now & !was & HOLDS_ENDING != 0 {
                    ranks.holds_ending = rank();
                }
            }
            if !global_may_not_end(info, id)
                && walk(
                    store,
                    signature,
                    info,
                    results.get(at).unwrap_or(&none),
                    body,
                    0,
                    fields,
                    true,
                )?
                .is_some()
            {
                set(info, id, true);
                info.of_global_mut(id).ranks.may_not_end = rank();
                raised = true;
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
/// `MAX_DEPTH`. Each global met is also asked [`holds_may_not_end`], one
/// read of the table; each projection [`held_field`], which follows the
/// globals its base is an alias of; and each call's head [`forms_a_type`],
/// which reads the `Pi`s of a declared type.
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
    walk(
        store,
        signature,
        info,
        &IdSet::default(),
        term,
        rec,
        Fields::All,
        true,
    )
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
    walk(
        store,
        signature,
        info,
        &IdSet::default(),
        term,
        rec,
        Fields::Ending,
        false,
    )
}

/// Whether the walk of [`erased_may_not_end_at`] may stop at this node: a
/// global that may not end or holds one, an `Opaque` `Fix`, or a projection
/// off a record whose fields are known. A term none of whose nodes is one,
/// reached through its children and the goal and hypotheses of each decided
/// hole, is walked to no hit, whatever binders it stands under.
///
/// # Cost
///
/// Constant for most nodes. A global reads the tables; a projection follows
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
        Term::Global(id, ..) => holds_at(info, id, Fields::Ending),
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
#[allow(clippy::too_many_arguments)]
fn walk(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    results: &IdSet<TermId>,
    term: TermId,
    rec: u32,
    fields: Fields,
    held: bool,
) -> Result<Option<Origin>, CoreError> {
    walk_in(
        store,
        signature,
        info,
        results,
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
    results: &IdSet<TermId>,
    term: TermId,
    rec: u32,
    fields: Fields,
    held: bool,
    seen: &mut IdSet<(TermId, bool)>,
) -> Result<Option<Origin>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    // What a function gives back is held as the value of a definition is
    // (`lang.md` 2.8).
    let given_back = results.contains(&term);
    let held = held || (given_back && is_record(store, term));
    if !seen.insert((term, held)) {
        return Ok(None);
    }
    let next = rec.saturating_add(1);
    let node = store.term(term).ok_or(CoreError::BadId)?;
    // A projection off a call of a global, `{ _ = make(x); _.size }`, reads
    // the field of what the call gives back, as one off a record whose
    // fields are known does (`lang.md` 2.8).
    if let Some((call, field)) = lus_term::children::projected_call(store, term)
        && let Some(held) = held_fields(store, signature, call, field)
        && let Some(Term::App(head, args)) = store.term(call)
        && let Some(Term::Global(id, ..)) = store.term(head)
    {
        if global_may_not_end(info, id) {
            return Ok(Some(origin_of(store, term)?));
        }
        let holds = |id| holds_at(info, id, fields);
        for held in held {
            let endless = match store.term(held) {
                Some(Term::Global(other, ..)) => global_may_not_end(info, other) || holds(other),
                _ => is_record(store, held) && record_holds(store, signature, info, held, fields),
            };
            if endless {
                return Ok(Some(origin_of(store, term)?));
            }
        }
        for &arg in store.terms(args) {
            if let Some(origin) = walk_in(
                store, signature, info, results, arg, next, fields, false, seen,
            )? {
                return Ok(Some(origin));
            }
        }
        return Ok(None);
    }
    // A call of a global the function gives back gives back what that
    // global's result holds, which the table reads: the name is a mention of
    // what may not end only by its own entry.
    if given_back
        && let Term::App(head, args) = node
        && let Some(Term::Global(id, ..)) = store.term(head)
    {
        if global_may_not_end(info, id) {
            return Ok(Some(origin_of(store, term)?));
        }
        for &arg in store.terms(args) {
            if let Some(origin) = walk_in(
                store, signature, info, results, arg, next, fields, false, seen,
            )? {
                return Ok(Some(origin));
            }
        }
        return Ok(None);
    }
    if may_not_end_here(store, info, node)? {
        return Ok(Some(origin_of(store, term)?));
    }
    let holds = |id| holds_at(info, id, fields);
    let record = |part: TermId| is_record(store, part);
    match node {
        Term::App(head, args) if matches!(store.term(head), Some(Term::Ctor(..))) => {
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
                if let Some(origin) = walk_in(
                    store, signature, info, results, arg, next, fields, inner, seen,
                )? {
                    return Ok(Some(origin));
                }
            }
            return Ok(None);
        }
        Term::Tuple(ty, items) => {
            if let Some(origin) = walk_in(
                store, signature, info, results, ty, next, fields, false, seen,
            )? {
                return Ok(Some(origin));
            }
            for &item in store.terms(items) {
                if held && matches!(store.term(item), Some(Term::Global(..))) {
                    continue;
                }
                let inner = held && record(item);
                if let Some(origin) = walk_in(
                    store, signature, info, results, item, next, fields, inner, seen,
                )? {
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
                if let Some(origin) = walk_in(
                    store, signature, info, results, arg, next, fields, false, seen,
                )? {
                    return Ok(Some(origin));
                }
            }
            return Ok(None);
        }
        // A projection off a record whose fields are known reads one field:
        // the field that may not end is a mention of it, and any other reads
        // nothing of the rest.
        Term::Proj(base, field, _) => {
            if let Some(held) = held_fields(store, signature, base, field) {
                for held in held {
                    let endless = match store.term(held) {
                        Some(Term::Global(id, ..)) => global_may_not_end(info, id) || holds(id),
                        // A record written in the field is held there, and
                        // what takes it may project it.
                        _ => {
                            is_record(store, held)
                                && record_holds(store, signature, info, held, fields)
                        }
                    };
                    if endless {
                        return Ok(Some(origin_of(store, term)?));
                    }
                }
                // A call is given its arguments, and its callee has to end.
                if let Some(Term::App(head, args)) = store.term(base) {
                    if let Some(Term::Global(id, ..)) = store.term(head)
                        && global_may_not_end(info, id)
                    {
                        return Ok(Some(origin_of(store, term)?));
                    }
                    for &arg in store.terms(args) {
                        if let Some(origin) = walk_in(
                            store, signature, info, results, arg, next, fields, false, seen,
                        )? {
                            return Ok(Some(origin));
                        }
                    }
                }
                return Ok(None);
            }
        }
        // Anywhere else what takes the record may project it. A name that
        // is the value of a definition is held: the definition is an alias
        // of it, and holds what it holds (`lang.md` 2.8, 2.9).
        Term::Global(id, ..) if !held && holds(id) => {
            return Ok(Some(origin_of(store, term)?));
        }
        // A decided hole mentions what its goal and the hypotheses it holds
        // mention (`lang.md` 3.1), as any type the body holds.
        Term::Decided(id) => {
            let data = store.decided(id).ok_or(CoreError::BadId)?;
            let parts =
                std::iter::once(data.goal).chain(store.terms(data.hypotheses).iter().copied());
            for part in parts {
                if let Some(origin) = walk_in(
                    store, signature, info, results, part, next, fields, false, seen,
                )? {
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
            store, signature, info, results, child.term, next, fields, false, seen,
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
        Some(Term::App(head, _)) => matches!(store.term(head), Some(Term::Ctor(..))),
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
/// Follows the bodies of the globals `base` is an alias of, each once, then
/// reads one argument: constant per step. A chain of aliases that comes back
/// to a global it followed names no record.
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
    let mut followed = BTreeSet::new();
    loop {
        match store.term(at)? {
            Term::Global(id, ..) if followed.insert(id) => at = signature.global(id)?.body()?,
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
}

/// What a projection of the field `field` off `base` reads, when the fields
/// of `base` are known: the one term [`held_field`] finds, or, for a call of
/// a global function every result of which is a record written in place,
/// the field of each (`lang.md` 2.8). `None` for any other base.
///
/// # Mirrors
///
/// `lus_kernel::ending::held_fields`.
pub fn held_fields(
    store: &TermStore,
    signature: &Signature,
    base: TermId,
    field: u32,
) -> Option<Vec<TermId>> {
    if let Some(held) = held_field(store, signature, base, field) {
        return Some(vec![held]);
    }
    let Term::App(head, _) = store.term(base)? else {
        return None;
    };
    let Term::Global(id, ..) = store.term(head)? else {
        return None;
    };
    let body = signature.global(id)?.body()?;
    let leaves = lus_term::children::result_leaves(store, body);
    if leaves.is_empty() {
        return None;
    }
    leaves
        .into_iter()
        .map(|leaf| held_field(store, signature, leaf, field))
        .collect()
}

/// Whether the global is, through the bodies of globals, a constructor or a
/// tuple that holds in a field the name of a definition that may not end, or
/// another such record, named or written in the field.
///
/// # Cost
///
/// Constant: one read of [`CheckInfo::holds_endless`], which
/// [`fill_may_not_end`] filled for every global before this is asked.
///
/// # Invariants
///
/// Reads the table as it stands, and writes nothing.
///
/// # Mirrors
///
/// `lus_kernel::ending::holds_endless`, a record that holds what may not end
/// (`lang.md` 2.8).
///
/// # Called by
///
/// `crate::check::usage::Walk::app`.
pub fn holds_may_not_end(info: &CheckInfo, id: GlobalId) -> bool {
    holds_at(info, id, Fields::All)
}

/// The entry of the global in [`CheckInfo::holds_endless`], for the fields
/// `counted`.
fn holds_at(info: &CheckInfo, id: GlobalId, counted: Fields) -> bool {
    let bit = match counted {
        Fields::All => HOLDS_ALL,
        Fields::Ending => HOLDS_ENDING,
    };
    holds_bits(info, id) & bit != 0
}

/// The bits of the global in [`CheckInfo::holds_endless`]; none past its
/// end.
fn holds_bits(info: &CheckInfo, id: GlobalId) -> u8 {
    info.holds_endless
        .get(id.index() as usize)
        .copied()
        .unwrap_or(0)
}

/// The bits the body of the global gives its entry of
/// [`CheckInfo::holds_endless`], reading the tables as they stand: an alias
/// of another global holds what that one holds, and a record written there
/// holds what [`record_holds`] finds in it, for each way of counting its
/// fields. A function is no record, and neither is any other body.
///
/// # Cost
///
/// That of [`record_holds`] twice, on the record the body writes: linear in
/// its fields and in the records written in them.
fn body_holds(store: &TermStore, signature: &Signature, info: &CheckInfo, id: GlobalId) -> u8 {
    let Some(body) = signature.global(id).and_then(|decl| decl.body()) else {
        return 0;
    };
    // What the definition holds: its value, or what it gives back when it is
    // a function (`lang.md` 2.8).
    let leaves = match signature.body_is_function(store, id) {
        Some(false) => vec![body],
        Some(true) => lus_term::children::result_leaves(store, body),
        None => return 0,
    };
    let mut bits = 0;
    for leaf in leaves {
        bits |= match store.term(leaf) {
            Some(Term::Global(other, ..)) => holds_bits(info, other),
            // A call of a global gives back what its result holds.
            Some(Term::App(head, _)) if !is_record(store, leaf) => match store.term(head) {
                Some(Term::Global(other, ..)) => holds_bits(info, other),
                _ => 0,
            },
            _ if is_record(store, leaf) => {
                [(Fields::All, HOLDS_ALL), (Fields::Ending, HOLDS_ENDING)]
                    .into_iter()
                    .filter(|&(counted, _)| record_holds(store, signature, info, leaf, counted))
                    .fold(0, |bits, (_, bit)| bits | bit)
            }
            _ => 0,
        };
    }
    bits
}

/// Whether the record `record`, a constructor applied or a tuple, holds in a
/// field the name of a definition that may not end, or of a record that
/// holds one as the table has it, or holds such a record written there.
fn record_holds(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    record: TermId,
    counted: Fields,
) -> bool {
    // Each record written in place is read once, so a record that two fields
    // share costs one read. A record written in place is finite, so the walk
    // ends; a named record is read off the table.
    let mut seen_records = BTreeSet::new();
    let mut stack: Vec<TermId> = vec![record];
    while let Some(at) = stack.pop() {
        if !seen_records.insert(at) {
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
        for (place, &term) in held.iter().enumerate() {
            if skipped(info, counted, ctor, place, params) {
                continue;
            }
            match store.term(term) {
                Some(Term::Global(other, ..)) => {
                    if global_may_not_end(info, other) || holds_at(info, other, counted) {
                        return true;
                    }
                }
                // A record written in a field is held there as a named one
                // is (`lang.md` 2.8).
                _ if is_record(store, term) => stack.push(term),
                _ => {}
            }
        }
    }
    false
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
/// Walks the `Pi`s of the declared type of a global head, once each.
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
        Some(Term::TypeCon(..)) => true,
        Some(Term::Global(id, ..)) => {
            let Some(mut at) = signature.global(id).map(|decl| decl.ty) else {
                return false;
            };
            loop {
                match store.term(at) {
                    Some(Term::Sort(..)) => return true,
                    Some(Term::Pi(_, body, _)) => at = body,
                    _ => return false,
                }
            }
        }
        _ => false,
    }
}

/// Where a node stands. A node the store does not hold is a fault of the
/// compiler.
fn origin_of(store: &TermStore, term: TermId) -> Result<Origin, CoreError> {
    store.origin(term).ok_or(CoreError::BadId)
}

/// Writes the bits of [`CheckInfo::holds_endless`] for one global, growing
/// the table to it.
fn set_holds(info: &mut CheckInfo, id: GlobalId, bits: u8) {
    let position = id.index() as usize;
    if info.holds_endless.len() <= position {
        info.holds_endless.resize(position.saturating_add(1), 0);
    }
    if let Some(slot) = info.holds_endless.get_mut(position) {
        *slot = bits;
    }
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
