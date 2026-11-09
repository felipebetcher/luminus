//! What a generic body holds in the program, and the calls that erase it
//! (`lang.md` 5, LUS6008).
//!
//! A generic body is checked at the class its sorts give: a `T: Type` counts
//! as `linear` there (`lang.md` 1.3), so the body may read a value of a type
//! that names `T`. At an instance that gives `T` a type of class `ghost`, that
//! value is erased, and the read has nothing to read. Two reads need what
//! the instance erases: a value handed to an extern at a binder its
//! signature holds in the program, since C is handed bytes whatever the
//! instance; and a `match` of more than one arm, which reads a tag.
//!
//! **The table.** For each definition that runs, the pass writes the sets of
//! its `Type` binders that, all given types of class `ghost`, erase such a
//! read: `Pair(T, U)` is erased only when both are, so its set is `{T, U}`.
//! A set is found by asking the class of the type read with those binders
//! read as `ghost Type`: the class is computed after substitution (`lang.md`
//! 1.3 rule 2), so the answer is the one the instance gets. Only the binders
//! the type names are tried, the smallest sets first, and a set that holds a
//! smaller one found is not kept.
//!
//! **Through calls.** A call of a definition gives each binder of a set of
//! its callee a type: the set is erased when each of those types is. Each
//! type is read the same way, as a set of the caller's binders, so the
//! callee's set becomes the caller's sets: every way to take one set for
//! each binder of the callee's set, joined. A call whose types erase the set
//! with no binder of the caller left is refused there, at the call (LUS6008),
//! naming the callee, the argument, the binder and where the read stands.
//! The members of a cycle of forward declarations are read again until no
//! table changes. The kernel checks that the sets cover every read
//! (`lus_kernel::instances`); a set more only refuses more calls, so the
//! table carries no rank.
//!
//! **What is not a set.** A `Type` binder declared with a class that rules
//! out `ghost`, `T: linear Type`, is never given such a type, and one declared
//! `ghost` erases what it types at every instance alike, which the counting
//! of the body checks already. A key is chosen at compile time too, so a
//! `match` whose type names a key may take one arm at an instance where the
//! generic body sees two: such a `match` gives no set, and the backend's own
//! check is the last word there.

use std::collections::BTreeSet;

use super::action::{
    erased_part, in_program_arguments, path_type, running_parts_under, typed_under,
};
use super::{CheckCode, CheckError, Datum};
use crate::class::{Class4, Locals, class_of};
use crate::eval::{Cx, eval_at, force_at, open_telescope};
use crate::quote::{QuoteMode, quote};
use crate::strict::variables_named;
use crate::value::{Env, Value};
use lus_term::check::{CheckInfo, Held, Kind};
use lus_term::children::each_child;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{GlobalId, Lvl, Origin, TermId};
use lus_term::signature::GlobalKind;
use lus_term::term::{SortClass, Term};

/// How many binders a type may name for each of their sets to be tried. A
/// type that names more is read as one set of all of them.
const MOST_TRIED: usize = 8;

/// How many times the members of one cycle are read again before the table
/// is taken as it stands.
const MOST_ROUNDS: usize = 64;

/// Writes the sets of each member of a group into `info.held`, and gives
/// the calls the sets of their callees refuse, by member.
///
/// # Cost
///
/// One walk of the body of each member that runs, again for each round of
/// a cycle. At each extern call, `match` of two arms or more and call of a
/// definition with sets, one quote of each type read and one class of it
/// for each set tried.
///
/// # Called by
///
/// `lus_elab::passes::passes_of`, after the actions of the group are known.
pub fn fill_held<'r>(
    cx: &mut Cx<'r>,
    info: &mut CheckInfo,
    group: &[GlobalId],
) -> Result<Vec<(GlobalId, Vec<CheckError>)>, CoreError> {
    let members: Vec<GlobalId> = group
        .iter()
        .copied()
        .filter(|id| {
            cx.signature()
                .global(*id)
                .is_some_and(|decl| decl.kind == GlobalKind::Def && decl.body().is_some())
                && matches!(info.erased.get(id.index() as usize), Some(Kind::Runs))
        })
        .collect();
    // Only a cycle is read again: a member that names no member is read once.
    let mut cycle = false;
    for member in &members {
        let body = cx.signature().global(*member).and_then(|decl| decl.body());
        if let Some(body) = body
            && names_any(cx, body, &|id| members.contains(&id))?
        {
            cycle = true;
        }
    }
    let rounds = if cycle { MOST_ROUNDS } else { 1 };
    let mut errors = Vec::new();
    for round in 0..rounds {
        let last = round + 1 == rounds;
        let mut changed = false;
        errors.clear();
        for member in &members {
            let (sets, refused) = read_member(cx, info, *member)?;
            let at = member.index() as usize;
            if info.held.len() <= at {
                info.held.resize(at + 1, Vec::new());
            }
            if info.held.get(at) != Some(&sets) {
                changed = true;
                if let Some(slot) = info.held.get_mut(at) {
                    *slot = sets;
                }
            }
            if !refused.is_empty() {
                errors.push((*member, refused));
            }
        }
        if !changed || last {
            break;
        }
    }
    Ok(errors)
}

/// The sets of one definition and the calls it makes that are refused.
fn read_member<'r>(
    cx: &mut Cx<'r>,
    info: &CheckInfo,
    member: GlobalId,
) -> Result<(Vec<Held>, Vec<CheckError>), CoreError> {
    let decl = *cx.signature().global(member).ok_or(CoreError::BadId)?;
    let Some(body) = decl.body() else {
        return Ok((Vec::new(), Vec::new()));
    };
    let binders = match cx.store().term(body) {
        Some(Term::Lam(telescope, _)) => {
            cx.store().telescope(telescope).unwrap_or_default().to_vec()
        }
        _ => return Ok((Vec::new(), Vec::new())),
    };
    // The binders that may be given a type of class `ghost`, each with the
    // type it has then; the keys.
    let mut ghosts: Vec<Option<Value<'r>>> = Vec::with_capacity(binders.len());
    let mut keys = BTreeSet::new();
    let mut env = Env::empty();
    for (place, binder) in binders.iter().enumerate() {
        let level = Lvl(u32::try_from(place).map_err(|_| CoreError::TooDeep)?);
        let ty = eval_at(cx, &env, binder.ty, 0)?;
        ghosts.push(ghost_sort(cx, &ty, level)?);
        if binder.key {
            keys.insert(level.0);
        }
        env = env.push_typed(cx.region(), Value::var(level), ty);
    }
    let with_sets = |id: GlobalId| {
        info.held
            .get(id.index() as usize)
            .is_some_and(|sets| !sets.is_empty())
    };
    if ghosts.iter().all(Option::is_none) && !names_any(cx, body, &with_sets)? {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut walk = Walk {
        info,
        ghosts,
        keys,
        sets: Vec::new(),
        refused: Vec::new(),
    };
    walk.term(cx, &Env::empty(), body, 0)?;
    Ok((minimal(walk.sets), walk.refused))
}

/// Whether a body names one of these globals: a definition with sets, or a
/// member of its own group.
fn names_any<'r>(
    cx: &Cx<'r>,
    body: TermId,
    named: &dyn Fn(GlobalId) -> bool,
) -> Result<bool, CoreError> {
    let mut todo = vec![body];
    let mut seen = BTreeSet::new();
    while let Some(term) = todo.pop() {
        if !seen.insert(term) {
            continue;
        }
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        if let Term::Global(id, ..) = node
            && named(id)
        {
            return Ok(true);
        }
        each_child(cx.store(), cx.signature(), node, &mut |child| {
            todo.push(child.term);
        })?;
    }
    Ok(false)
}

/// The type a binder of type `ty` has when the instance gives it a type of
/// class `ghost`: `ghost Type` for a bare `Type`, and a family that gives
/// `ghost Type` for a family that gives `Type`. `None` for any other binder.
fn ghost_sort<'r>(
    cx: &mut Cx<'r>,
    ty: &Value<'r>,
    level: Lvl,
) -> Result<Option<Value<'r>>, CoreError> {
    match force_at(cx, *ty, 0)? {
        Value::Sort(at, SortClass::Any) => Ok(Some(Value::Sort(at, SortClass::Zero))),
        Value::Pi(..) => {
            // A family is rare: its type is written again with `ghost Type`
            // at its end.
            let term = quote(cx, level, ty, QuoteMode::Folded)?;
            let Some(ghost) = ghost_ending(cx, term, 0)? else {
                return Ok(None);
            };
            let env = Env::empty().extend(cx.region(), (0..level.0).map(|at| Value::var(Lvl(at))));
            Ok(Some(eval_at(cx, &env, ghost, 0)?))
        }
        _ => Ok(None),
    }
}

/// A function type that ends in bare `Type`, written again to end in `ghost
/// Type`, or `None` when it ends in anything else.
fn ghost_ending<'r>(cx: &mut Cx<'r>, term: TermId, rec: u32) -> Result<Option<TermId>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let origin = cx.store().origin(term).unwrap_or(Origin::CHECKER);
    match cx.store().term(term).ok_or(CoreError::BadId)? {
        Term::Sort(level, SortClass::Any) => Ok(Some(
            cx.store_mut()
                .add(Term::Sort(level, SortClass::Zero), origin),
        )),
        Term::Pi(telescope, result, class) => match ghost_ending(cx, result, rec + 1)? {
            Some(result) => Ok(Some(
                cx.store_mut()
                    .add(Term::Pi(telescope, result, class), origin),
            )),
            None => Ok(None),
        },
        _ => Ok(None),
    }
}

/// The walk over one body.
struct Walk<'i, 'r> {
    info: &'i CheckInfo,
    /// For each binder of the definition, the type it has when it is given a
    /// type of class `ghost`, or `None` when it is never given one.
    ghosts: Vec<Option<Value<'r>>>,
    /// The levels of the keys of the definition.
    keys: BTreeSet<u32>,
    sets: Vec<Held>,
    refused: Vec<CheckError>,
}

impl<'r> Walk<'_, 'r> {
    fn term(
        &mut self,
        cx: &mut Cx<'r>,
        env: &Env<'r>,
        term: TermId,
        rec: u32,
    ) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        let origin = cx.store().origin(term).unwrap_or(Origin::CHECKER);
        match node {
            Term::App(head, args) => {
                if let Some(Term::Global(id, ..)) = cx.store().term(head) {
                    let args = cx.store().terms(args).to_vec();
                    self.call(cx, env, id, &args, origin, next)?;
                }
            }
            Term::Match(id) => {
                let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
                let arms =
                    cx.store().branches(data.branches).len() + usize::from(data.default.is_some());
                if arms >= 2 {
                    let value = force_at(cx, eval_at(cx, env, data.scrutinee, next)?, next)?;
                    if let Some(ty) = path_type(cx, env, &value, next)? {
                        let found = self.sets_of(cx, env, &ty, true)?;
                        self.keep(found, origin, true);
                    }
                }
            }
            _ => {}
        }
        for (at, (part, held, binders)) in running_parts_under(cx.store(), cx.signature(), node)?
            .into_iter()
            .enumerate()
        {
            if held && matches!(cx.store().term(part), Some(Term::Global(..))) {
                continue;
            }
            if erased_part(cx, node, at)? {
                continue;
            }
            let inner = typed_under(cx, env, node, at, binders, next)?;
            self.term(cx, &inner, part, next)?;
        }
        Ok(())
    }

    /// A call of a global: an extern reads each argument its signature holds
    /// in the program, and a definition with sets gives them to the caller.
    fn call(
        &mut self,
        cx: &mut Cx<'r>,
        env: &Env<'r>,
        callee: GlobalId,
        args: &[TermId],
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let decl = *cx.signature().global(callee).ok_or(CoreError::BadId)?;
        match decl.kind {
            GlobalKind::Extern => {
                let in_program = in_program_arguments(cx, callee)?;
                if !in_program.iter().any(|kept| *kept) {
                    return Ok(());
                }
                let Value::Pi(closure, _) =
                    force_at(cx, eval_at(cx, &Env::empty(), decl.ty, rec)?, rec)?
                else {
                    return Ok(());
                };
                if cx.store().telescope_len(closure.telescope) as usize != args.len() {
                    return Ok(());
                }
                let values = args
                    .iter()
                    .map(|arg| eval_at(cx, env, *arg, rec))
                    .collect::<Result<Vec<_>, _>>()?;
                let opened = open_telescope(cx, &closure, &values, rec)?;
                for ((binder, kept), arg) in opened.iter().zip(&in_program).zip(args) {
                    if !kept {
                        continue;
                    }
                    let at = cx.store().origin(*arg).unwrap_or(origin);
                    let found = self.sets_of(cx, env, &binder.ty, false)?;
                    self.keep(found, at, false);
                }
            }
            GlobalKind::Def => {
                let sets = self
                    .info
                    .held
                    .get(callee.index() as usize)
                    .cloned()
                    .unwrap_or_default();
                for set in sets {
                    self.through(cx, env, callee, args, &set, origin, rec)?;
                }
            }
        }
        Ok(())
    }

    /// One set of a callee, given the arguments of a call: the sets of the
    /// caller it becomes, or the call refused.
    #[allow(clippy::too_many_arguments)]
    fn through(
        &mut self,
        cx: &mut Cx<'r>,
        env: &Env<'r>,
        callee: GlobalId,
        args: &[TermId],
        set: &Held,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let mut joined: Vec<BTreeSet<u32>> = vec![BTreeSet::new()];
        for place in &set.binders {
            let Some(arg) = args.get(*place as usize) else {
                return Ok(());
            };
            let value = eval_at(cx, env, *arg, rec)?;
            let found = self.sets_of(cx, env, &value, false)?;
            let mut next = Vec::new();
            for one in &joined {
                for other in &found {
                    next.push(one.union(other).copied().collect());
                }
            }
            joined = minimal_sets(next);
            if joined.is_empty() {
                return Ok(());
            }
        }
        if joined.iter().any(BTreeSet::is_empty) {
            let first = set.binders.first().copied().unwrap_or(0);
            let arg = args.get(first as usize).copied();
            let mut error = CheckError::new(origin, CheckCode::ErasedAtInstance)
                .with("definition", Datum::Global(callee));
            if let Some(arg) = arg {
                error = error.with("argument", Datum::Term(arg));
            }
            if let Some(name) = binder_name(cx, callee, first) {
                error = error.with("binder", Datum::Name(name));
            }
            let what = if set.matched { "the match" } else { "the read" };
            self.refused.push(error.at(set.origin, what));
            return Ok(());
        }
        self.keep(joined, set.origin, set.matched);
        Ok(())
    }

    /// The sets of the definition's binders that erase a value of type `ty`,
    /// read under `env`. A type that names a key gives none for a `match`
    /// (see the module's header). A type erased whatever the binders gives
    /// the empty set.
    fn sets_of(
        &self,
        cx: &mut Cx<'r>,
        env: &Env<'r>,
        ty: &Value<'r>,
        matched: bool,
    ) -> Result<Vec<BTreeSet<u32>>, CoreError> {
        let depth = env.level();
        let term = quote(cx, depth, ty, QuoteMode::Folded)?;
        // The variables named, by their index under `depth`, as levels.
        let named: BTreeSet<u32> = variables_named(cx, term, depth)?
            .into_iter()
            .filter_map(|ix| depth.0.checked_sub(ix.saturating_add(1)))
            .collect();
        if matched && named.iter().any(|level| self.keys.contains(level)) {
            return Ok(Vec::new());
        }
        let free: Vec<u32> = named
            .into_iter()
            .filter(|level| {
                self.ghosts
                    .get(*level as usize)
                    .is_some_and(Option::is_some)
            })
            .collect();
        let erased = |cx: &Cx<'r>, set: &BTreeSet<u32>| -> Result<bool, CoreError> {
            let lookup = |at: Lvl| match self.ghosts.get(at.0 as usize) {
                Some(Some(ghost)) if set.contains(&at.0) => Some(*ghost),
                _ => env.type_at(at).cloned(),
            };
            Ok(class_of(cx, Locals::Lookup(depth, &lookup), ty)? == Class4::Zero)
        };
        let all: BTreeSet<u32> = free.iter().copied().collect();
        if !erased(cx, &all)? {
            return Ok(Vec::new());
        }
        if free.len() > MOST_TRIED {
            return Ok(vec![all]);
        }
        // Every set of the binders the type names, the smallest first.
        let mut tried: Vec<BTreeSet<u32>> = (0u32..(1u32 << free.len()))
            .map(|bits| {
                free.iter()
                    .enumerate()
                    .filter(|(place, _)| bits & (1 << place) != 0)
                    .map(|(_, level)| *level)
                    .collect()
            })
            .collect();
        tried.sort_by_key(BTreeSet::len);
        let mut found: Vec<BTreeSet<u32>> = Vec::new();
        for set in tried {
            if found.iter().any(|smaller| smaller.is_subset(&set)) {
                continue;
            }
            if erased(cx, &set)? {
                found.push(set);
            }
        }
        Ok(found)
    }

    /// Keeps the sets found at one read. The empty set is a value erased
    /// whatever the instance, which the counting of the body refuses
    /// already, so it is no set.
    fn keep(&mut self, found: Vec<BTreeSet<u32>>, origin: Origin, matched: bool) {
        for set in found {
            if set.is_empty() {
                continue;
            }
            self.sets.push(Held {
                binders: set.into_iter().collect(),
                origin,
                matched,
            });
        }
    }
}

/// The name of the binder at `place` of a global's signature.
fn binder_name(cx: &Cx<'_>, global: GlobalId, place: u32) -> Option<lus_term::ids::Name> {
    let decl = cx.signature().global(global)?;
    let Some(Term::Pi(telescope, ..)) = cx.store().term(decl.ty) else {
        return None;
    };
    cx.store()
        .telescope(telescope)?
        .get(place as usize)
        .map(|binder| binder.name)
}

/// The sets with no smaller one among them, each once.
fn minimal_sets(mut sets: Vec<BTreeSet<u32>>) -> Vec<BTreeSet<u32>> {
    sets.sort_by_key(BTreeSet::len);
    let mut kept: Vec<BTreeSet<u32>> = Vec::new();
    for set in sets {
        if !kept.iter().any(|smaller| smaller.is_subset(&set)) {
            kept.push(set);
        }
    }
    kept
}

/// The sets of a definition with no smaller one among them, each once, the
/// first read kept for each, in a fixed order.
fn minimal(mut sets: Vec<Held>) -> Vec<Held> {
    sets.sort_by(|a, b| {
        a.binders
            .len()
            .cmp(&b.binders.len())
            .then(a.binders.cmp(&b.binders))
    });
    let mut kept: Vec<Held> = Vec::new();
    for set in sets {
        let within = |smaller: &Held| {
            smaller
                .binders
                .iter()
                .all(|place| set.binders.contains(place))
        };
        if !kept.iter().any(within) {
            kept.push(set);
        }
    }
    kept
}
