//! Recursion (`lang.md` 2.8): a recursive call passes a piece of a
//! parameter, a self name is never a value, and the name of a `loop` is
//! called in tail position only. A `loop` in tail position of another loop's
//! body has its own tail positions counted as tail positions of that body, so
//! a call of the outer loop from there is a jump (`lang.md` 2.14).
//!
//! [`unproved`] gives what the elaborator gives a fuel it makes: each
//! recursion that is not structural and not `unbounded` (`lang.md` 2.14).
//!
//! [`check_globals`] takes one cycle of forward declarations and
//! [`check_term`] a term that no global holds. Every `Fix` inside is a pass of
//! its own, and the walk of the definition around it still looks for the outer
//! name in its body. The declared type of each global of the cycle, and every
//! default of a binder, is walked for its `Fix`es too: the checker reads and
//! unfolds them as it does a body. [`fix_unproved`] reads one `Fix` alone.
//!
//! The pass reads terms, and replays each `match` the way typing does, so that
//! a variable a branch made equal to a piece counts as one: in `acc_below` the
//! branch `le_refl` says that `m` is the predecessor that the `succ` branch
//! bound, and the call goes down on it (`lang.md` 2.6 and 2.8). A term the
//! replay cannot type teaches nothing, and the walk goes on with what the term
//! alone says, which only ever refuses more.
//!
//! What an error shows, by key: `call` is the call, `occurrence` the term
//! where the name stands instead of being called, `name` the self name, and
//! `argument` the argument that is not a piece. LUS5002 points at what runs
//! after a call that is not in tail position as a related place.

use std::collections::BTreeSet;

use super::typing::{Entered, Locals, enter_branch_at, type_of_at};
use super::{CheckCode, CheckError, Datum};
use crate::children::{branch_fields, children};
use crate::count;
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, SavedDefs, eval_at};
use crate::ids::{FixId, GlobalId, Ix, Lvl, Name, Origin, TelescopeId, TermId};
use crate::level::LevelGraph;
use crate::term::{BranchData, FixKind, MatchData, Term, Unfold};
use crate::value::{Elim, Head, Value};

/// How many ways of giving one parameter to each function of a cycle the pass
/// tries before it gives up. One function never comes near it; a long cycle of
/// functions of many parameters could, and the pass stops instead of running
/// for ever.
const MAX_CHOICES: u32 = 100_000;

/// Checks one cycle of definitions: every call inside the cycle is structural,
/// and no name of the cycle is used as a value. Every `Fix` in the bodies is
/// checked too, each as a pass of its own.
///
/// # Cost
///
/// One [`run_globals`]: [`check_group`] on the cycle and on the declared type
/// of each member, then [`check_fixes`] on every `Fix` met. Each walk reads
/// the body of a member whole, once per run of [`TRIED`] parameters, and a
/// `Fix` is walked again as a group of its own, so a `Fix` nested `k` deep is
/// read `k + 1` times. The choice of the parameter that decreases is a search
/// of at most `MAX_CHOICES` steps. A `match` replays each of its branches
/// through the typing of the branch, clones the ranks of the scope per branch
/// and refines them in time quadratic in the scope.
///
/// # Mirrors
///
/// `lus_kernel::ending::check_ending` checks this again: every call in a cycle
/// passes a piece of a parameter, a self name is never a value (`lang.md` 2.8).
/// `lus_kernel::ending::check_declared` checks this again: the loops in a
/// declared type obey the rules of recursion (`lang.md` 2.8).
///
/// # Called by
///
/// `lus_elab::passes::group_passes`.
pub fn check_globals(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    cycle: &[GlobalId],
) -> Result<Vec<CheckError>, CoreError> {
    let mut found = Found::default();
    run_globals(cx, levels, cycle, &mut found)?;
    Ok(found.errors)
}

/// What the structural check of a cycle could not prove, with nothing
/// reported: each definition of the cycle and each `Fix` in their bodies
/// whose calls pass no piece of one parameter (`lang.md` 2.8). An
/// `unbounded` loop owes nothing and is never listed. The elaborator reads
/// this to give each of them a fuel it makes (`lang.md` 2.14).
///
/// # Cost
///
/// The same pass as [`check_globals`], the whole of it, with the errors
/// thrown away: the cost is that of [`check_globals`] on the cycle. The
/// elaborator calls it once for each attempt at a definition.
///
/// # Called by
///
/// `lus_elab::top::unproved`.
pub fn unproved(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    cycle: &[GlobalId],
) -> Result<Vec<Unproved>, CoreError> {
    let mut found = Found::default();
    run_globals(cx, levels, cycle, &mut found)?;
    Ok(found.unproved)
}

/// [`unproved`], and for each local function or `loop` the pass accepted,
/// the parameter it found decreasing. A fuel the elaborator gave before the
/// check asked for one is the last parameter of its `Fix` (`lang.md` 2.14),
/// so this says whether the check would have taken another parameter.
///
/// # Cost
///
/// As [`unproved`].
///
/// # Called by
///
/// `lus_elab::top::unproved`.
pub fn unproved_and_chosen(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    cycle: &[GlobalId],
) -> Result<(Vec<Unproved>, Vec<Chosen>), CoreError> {
    let mut found = Found::default();
    run_globals(cx, levels, cycle, &mut found)?;
    Ok((found.unproved, found.chosen))
}

/// The parameter the pass found decreasing in one local function or `loop`
/// it accepted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Chosen {
    /// The term that holds the `Fix`.
    pub term: TermId,
    /// The position of the parameter in its binders, or nothing when the
    /// `Fix` never calls itself or says `unbounded`.
    pub param: Option<u32>,
    /// How many binders the `Fix` has.
    pub arity: u32,
}

/// One recursion the structural check could not prove.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unproved {
    /// A definition of the cycle, which calls itself by its name.
    Global(GlobalId),
    /// A local function or a `loop`, by the term that holds its `Fix`.
    Fix(TermId),
}

/// What one run of the pass found: the errors it reports, and the
/// recursions it could not prove.
#[derive(Default)]
struct Found {
    errors: Vec<CheckError>,
    unproved: Vec<Unproved>,
    chosen: Vec<Chosen>,
}

/// The pass over one cycle, and over every `Fix` in the bodies and in the
/// declared types.
///
/// A declared type is a term the checker reads and may unfold, so a `loop` or
/// a local function written in it owes its end as one in a body does
/// (`lang.md` 2.8): an `extern`, a forward declaration and `name: T = ...`
/// all write one. A type stands under no binder and has no self name.
fn run_globals(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    cycle: &[GlobalId],
    found: &mut Found,
) -> Result<(), CoreError> {
    let group = globals_group(cx, cycle)?;
    let mut fixes = check_group(cx, levels, &group, true, found)?;
    for &id in cycle {
        let ty = cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
        let group = term_group(ty);
        fixes.extend(check_group(cx, levels, &group, true, found)?);
    }
    check_fixes(cx, levels, fixes, found)
}

/// Checks a term that no global holds: every `Fix` in it is a pass of its own.
/// A term has no self name, so nothing else is looked at here.
///
/// # Cost
///
/// One walk of the term with [`check_group`], reading it whole, and one
/// [`check_fixes`] for the `Fix`es found, each of them walked again as a pass
/// of its own. Nothing is replayed that holds no `Fix`: the walk looks for
/// one first with `finds_in`, which reads the term once.
pub fn check_term(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    term: TermId,
) -> Result<Vec<CheckError>, CoreError> {
    let group = term_group(term);
    let mut found = Found::default();
    let fixes = check_group(cx, levels, &group, true, &mut found)?;
    check_fixes(cx, levels, fixes, &mut found)?;
    Ok(found.errors)
}

/// True when the local function or `loop` that `term` holds does not pass a
/// piece of one parameter at every call of its name (`lang.md` 2.8) and does
/// not say `unbounded`. It is read alone, with nothing of the scope around it:
/// a variable of that scope is no piece of anything, and no `match` around it
/// teaches anything, so this only ever refuses more than a check of the
/// definition that holds it. A term that is no `Fix` is never refused.
///
/// # Cost
///
/// One [`check_group`] of the one `Fix`: its body is walked once for each
/// run of [`TRIED`] parameters, with the replay of every `match` in it that
/// holds a call of its name. It first types the name of the `Fix` with
/// [`type_of_at`] and evaluates the type of each binder. It does not gather the
/// `Fix`es inside, so they are not read. `lus_elab::top::made_unproved` calls
/// it once for each `loop` or local function an attempt made, so an attempt
/// with `n` of them reads each body once and the nested ones more than once.
///
/// # Called by
///
/// `lus_elab::top::made_unproved`.
pub fn fix_unproved(cx: &mut Cx, levels: &mut LevelGraph, term: TermId) -> Result<bool, CoreError> {
    let Some(Term::Fix(id)) = cx.store().term(term) else {
        return Ok(false);
    };
    let inner = Inner {
        id,
        term,
        outer: None,
        defs: cx.save_defs(),
    };
    let group = fix_group(cx, levels, &inner)?;
    let mut found = Found::default();
    let _ = check_group(cx, levels, &group, false, &mut found)?;
    Ok(!found.unproved.is_empty())
}

/// The group of a term that no name calls: one member with no parameter and
/// no self name, which only gathers the `Fix`es in it.
fn term_group(term: TermId) -> Group {
    Group {
        globals: Vec::new(),
        term: None,
        kind: FixKind::Function,
        opaque: false,
        members: vec![Member {
            // No name of this member is ever read: it has none to be called by.
            name: Name(0),
            arity: 0,
            root: term,
            scope: 0,
            locals: Some(Locals::new()),
            self_level: None,
            params: Vec::new(),
        }],
    }
}

// ---- the group being checked ------------------------------------------------

/// One function of the group: a global of the cycle, or the `Fix` itself.
struct Member {
    /// Its name, for an error.
    name: Name,
    /// How many arguments a full call of it carries.
    arity: u32,
    /// The term the walk starts at.
    root: TermId,
    /// How many binders are in scope there.
    scope: u32,
    /// Those binders with their types, which is what the replay of a `match`
    /// reads. Nothing when the pass could not type them, and the walk then
    /// reads no refinement at all.
    locals: Option<Locals>,
    /// The level of the self name, when the name is a variable and not a
    /// global.
    self_level: Option<Lvl>,
    /// The level of each parameter that may be the one that decreases, in
    /// order. Argument `i` of a call stands at `params[i]`.
    params: Vec<Lvl>,
}

/// What one run of the pass is about: a cycle of globals, or one `Fix`.
struct Group {
    /// The globals of the cycle, in the order of `members`. Empty for a `Fix`.
    globals: Vec<GlobalId>,
    /// The term that holds the `Fix`, for a group of one `Fix`.
    term: Option<TermId>,
    /// Which statement made the `Fix`. A cycle of globals counts as a
    /// `Function`: its errors are LUS5001 (`lang.md` 2.8).
    kind: FixKind,
    /// True for an `unbounded` loop, which owes no structural recursion.
    opaque: bool,
    /// The functions of the group, in the order the caller gave them.
    members: Vec<Member>,
}

/// The group of one cycle of forward declarations. A global with no body
/// (an `extern`, an `axiom`, a declaration whose definition has not come) is
/// no member of it.
fn globals_group(cx: &Cx, cycle: &[GlobalId]) -> Result<Group, CoreError> {
    let mut globals = Vec::new();
    let mut members = Vec::new();
    for &id in cycle {
        let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
        let (name, ty) = (decl.name, decl.ty);
        let Some(body) = decl.body else {
            continue;
        };
        let arity = arity_of(cx, ty);
        let params = parameters(cx, body, arity)?;
        globals.push(id);
        members.push(Member {
            name,
            arity,
            root: body,
            // The body of a global stands under no binder.
            scope: 0,
            locals: Some(Locals::new()),
            self_level: None,
            params,
        });
    }
    Ok(Group {
        globals,
        term: None,
        kind: FixKind::Function,
        opaque: false,
        members,
    })
}

/// How many arguments a call of a global carries: the binders of the function
/// type it was declared with.
fn arity_of(cx: &Cx, ty: TermId) -> u32 {
    match cx.store().term(ty) {
        Some(Term::Pi(telescope, _, _)) => cx.store().telescope_len(telescope),
        _ => 0,
    }
}

/// The parameters of a global: the binders of the lambdas and local functions
/// its body opens with, up to the arity of its type. They are what a call of
/// it passes its arguments to.
fn parameters(cx: &Cx, body: TermId, arity: u32) -> Result<Vec<Lvl>, CoreError> {
    let mut levels: Vec<Lvl> = Vec::new();
    let mut term = body;
    let mut depth = 0u32;
    for _ in 0..MAX_DEPTH {
        if levels.len() as u64 >= u64::from(arity) {
            break;
        }
        // A `Fix` puts its own name in scope after its binders (`lang.md` 2.5),
        // and
        // that name is no parameter.
        let (binders, itself, inner) = match cx.store().term(term).ok_or(CoreError::BadId)? {
            Term::Lam(telescope, inner) => (cx.store().telescope_len(telescope), 0, inner),
            Term::Fix(id) => {
                let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                (cx.store().telescope_len(data.telescope), 1, data.body)
            }
            _ => break,
        };
        for step in 0..binders {
            levels.push(Lvl(depth.saturating_add(step)));
        }
        depth = depth.saturating_add(binders).saturating_add(itself);
        term = inner;
    }
    levels.truncate(arity as usize);
    Ok(levels)
}

/// One `Fix` the walk met, with the scope it stands in.
struct Inner {
    /// Which `Fix` it is.
    id: FixId,
    /// The node that holds it, whose type is the type of its name.
    term: TermId,
    /// The binders in scope where it stands, or nothing when the walk around
    /// it could not type them.
    outer: Option<Locals>,
    /// What the branches around it made equal. The types in `outer` were
    /// evaluated under these and mean what they mean under these, so the check
    /// of the `Fix` puts them back in force before it reads them.
    defs: SavedDefs,
}

/// The group of one `Fix`: its own binders and its name come into the scope
/// it stands in, which is where its body is walked.
fn fix_group(cx: &mut Cx, levels: &mut LevelGraph, inner: &Inner) -> Result<Group, CoreError> {
    let data = cx.store().fix_data(inner.id).ok_or(CoreError::BadId)?;
    let arity = cx.store().telescope_len(data.telescope);
    let locals = fix_locals(cx, levels, inner, data.telescope);
    // With no scope to stand on, the body is numbered from its own binders:
    // a variable of the definition around it then points past the scope and
    // is a piece of nothing, which is what it was before.
    let base = match &locals {
        Some(_) => inner.outer.as_ref().map_or(0, |outer| count(outer.len())),
        None => 0,
    };
    let member = Member {
        name: data.name,
        arity,
        root: data.body,
        // The body stands under the binders and then the function itself.
        scope: base.saturating_add(arity).saturating_add(1),
        locals,
        self_level: Some(Lvl(base.saturating_add(arity))),
        params: (0..arity)
            .map(|step| Lvl(base.saturating_add(step)))
            .collect(),
    };
    Ok(Group {
        globals: Vec::new(),
        term: Some(inner.term),
        kind: data.kind,
        opaque: data.unfold == Unfold::Opaque,
        members: vec![member],
    })
}

/// The scope the body of a `Fix` stands in: what stands around it, its own
/// binders, and then its name, whose type is the function type the `Fix`
/// writes. Nothing when any of that does not evaluate.
fn fix_locals(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    inner: &Inner,
    telescope: TelescopeId,
) -> Option<Locals> {
    let outer = inner.outer.clone()?;
    let name_type = type_of_at(cx, levels, &mut outer.clone(), inner.term, 0).ok()?;
    let mut locals = outer;
    open_telescope_into(cx, &mut locals, telescope)?;
    locals.push_bound(name_type);
    Some(locals)
}

/// Brings every binder of a telescope into scope, each under the ones before
/// it. Nothing when a type does not evaluate.
fn open_telescope_into(cx: &Cx, locals: &mut Locals, telescope: TelescopeId) -> Option<()> {
    let binders = cx.store().telescope(telescope)?.to_vec();
    for binder in binders {
        let env = locals.env().clone();
        let ty = eval_at(cx, &env, binder.ty, 0).ok()?;
        locals.push_bound(ty);
    }
    Some(())
}

/// Checks one `Fix`. The `Fix`es inside it were gathered already by the walk
/// of the definition around it, so this one gathers nothing.
fn check_fix(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    inner: Inner,
    found: &mut Found,
) -> Result<(), CoreError> {
    let group = fix_group(cx, levels, &inner)?;
    let _ = check_group(cx, levels, &group, false, found)?;
    Ok(())
}

/// Checks each local function where it was met: the branches around it made
/// their equations, and the types the walk kept of the scope there were
/// evaluated under them.
fn check_fixes(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    fixes: Vec<Inner>,
    found: &mut Found,
) -> Result<(), CoreError> {
    // One `Fix` may be met twice: a function's parameters stand in its type
    // and in the `Lam` of its body, with the same defaults. It is checked
    // once, where it was met first.
    let mut seen: BTreeSet<FixId> = BTreeSet::new();
    for mut fix in fixes {
        if !seen.insert(fix.id) {
            continue;
        }
        let saved = std::mem::take(&mut fix.defs);
        let outside = cx.swap_defs(saved);
        let checked = check_fix(cx, levels, fix, found);
        cx.swap_defs(outside);
        checked?;
    }
    Ok(())
}

/// Walks the body of every member, then asks whether one parameter for each
/// makes every call structural. Gives the `Fix`es the walk met when it
/// gathers them.
fn check_group(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    group: &Group,
    gather: bool,
    found: &mut Found,
) -> Result<Vec<Inner>, CoreError> {
    let mut fixes = Vec::new();
    // For each member, the calls of one walk for each run of at most
    // `TRIED` of its parameters: each argument says of which of them it is a
    // piece. A member with no parameter has one walk that tries none.
    let mut walks: Vec<Vec<Vec<Call>>> = Vec::new();
    for (at, member) in group.members.iter().enumerate() {
        let mut runs: Vec<&[Lvl]> = member.params.chunks(TRIED).collect();
        if runs.is_empty() {
            runs.push(&[]);
        }
        let mut made = Vec::new();
        // The first walk reports and gathers; the others would say the same
        // thing again.
        for (run, tried) in runs.into_iter().enumerate() {
            let first = run == 0;
            let mut walk = Walk::new(cx, levels, group, at, first, first && gather, tried)?;
            walk.run()?;
            let (errors, inner, calls) = walk.take();
            found.errors.extend(errors);
            fixes.extend(inner);
            made.push(calls);
        }
        walks.push(made);
    }
    // An `unbounded` loop is the one recursion the core takes on trust
    // (`lang.md` 2.14), so no parameter has to decrease in it.
    let mut choice = Vec::new();
    let refused = match group.opaque {
        true => None,
        false => structural(group, &walks, &mut choice),
    };
    if let Some(error) = refused {
        found.errors.push(error);
        match group.term {
            Some(term) => found.unproved.push(Unproved::Fix(term)),
            None => found
                .unproved
                .extend(group.globals.iter().map(|id| Unproved::Global(*id))),
        }
    } else if let (Some(term), [member]) = (group.term, group.members.as_slice()) {
        // One member with parameters has one choice for each, in order.
        let param = match member.params.is_empty() {
            true => None,
            false => choice.first().and_then(|at| u32::try_from(*at).ok()),
        };
        found.chosen.push(Chosen {
            term,
            param,
            arity: member.arity,
        });
    }
    Ok(fixes)
}

// ---- the choice of the parameter that decreases ------------------------------

/// How many parameters one walk tries at once: one bit of a [`Rank`] for
/// each.
const TRIED: usize = 64;

/// One call of a name of the group.
#[derive(Clone)]
struct Call {
    /// Which member of the group is called.
    callee: usize,
    /// The call itself.
    term: TermId,
    /// Where it stands.
    origin: Origin,
    /// How many binders it stands under.
    depth: u32,
    /// Each argument, and the parameters the walk tried that it is a piece
    /// of, one bit for each.
    args: Vec<(TermId, u64)>,
}

/// One parameter a member may recurse on: the calls of the walk that tried
/// it, and its bit there. A member with no parameter has one choice, with
/// no bit, under which no call passes.
#[derive(Clone, Copy)]
struct Choice<'a> {
    calls: &'a [Call],
    bit: Option<u32>,
}

/// Whether the argument at `position` is a piece of the parameter `bit`
/// says.
fn passes(call: &Call, position: usize, bit: Option<u32>) -> bool {
    let Some(bit) = bit else {
        return false;
    };
    call.args
        .get(position)
        .is_some_and(|&(_, pieces)| pieces >> bit & 1 == 1)
}

/// The error when no parameter of the group works, and nothing when one does.
/// `walks` holds the calls of each member's walks, as [`check_group`] made
/// them; the first walk of each says whether the group recurses at all.
/// `choice` ends as the choice that works, one entry for each member, and
/// empty where the group does not recurse or none works.
fn structural(
    group: &Group,
    walks: &[Vec<Vec<Call>>],
    choice: &mut Vec<usize>,
) -> Option<CheckError> {
    let first = |made: &Vec<Vec<Call>>| made.first().is_none_or(|calls| calls.is_empty());
    if walks.iter().all(first) {
        return None;
    }
    // For each member, the calls it makes under each parameter it could
    // recurse on, in the order of its parameters.
    let mut tables: Vec<Vec<Choice>> = Vec::new();
    for (member, made) in group.members.iter().zip(walks) {
        let mut under = Vec::new();
        if member.params.is_empty() {
            under.extend(made.first().map(|calls| Choice {
                calls: calls.as_slice(),
                bit: None,
            }));
        }
        for (calls, tried) in made.iter().zip(member.params.chunks(TRIED)) {
            for bit in 0..tried.len() {
                under.push(Choice {
                    calls: calls.as_slice(),
                    bit: u32::try_from(bit).ok(),
                });
            }
        }
        tables.push(under);
    }
    let mut budget = MAX_CHOICES;
    if search(&tables, choice, 0, &mut budget) {
        return None;
    }
    choice.clear();
    // The last choice the order would have tried: the last parameter of every
    // member (`lang.md` 2.8).
    let last: Vec<usize> = tables
        .iter()
        .map(|under| under.len().saturating_sub(1))
        .collect();
    first_failure(group, &tables, &last)
}

/// True when a parameter for each member from `at` on makes every call pass.
/// The choices are tried in order, the parameters of the first member first,
/// and a choice is dropped as soon as two members that have one disagree.
fn search(tables: &[Vec<Choice>], choice: &mut Vec<usize>, at: usize, budget: &mut u32) -> bool {
    let Some(under) = tables.get(at) else {
        return true;
    };
    for taken in 0..under.len() {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        choice.truncate(at);
        choice.push(taken);
        if fits(tables, choice, at) && search(tables, choice, at.saturating_add(1), budget) {
            return true;
        }
    }
    choice.truncate(at);
    false
}

/// Every call between the members chosen so far passes, `at` being the one
/// just chosen.
fn fits(tables: &[Vec<Choice>], choice: &[usize], at: usize) -> bool {
    let taken = |member: usize| choice.get(member).copied();
    for (from, under) in tables.iter().enumerate().take(at.saturating_add(1)) {
        let Some(at_from) = taken(from) else {
            return false;
        };
        let Some(made) = under.get(at_from) else {
            return false;
        };
        for call in made.calls {
            let Some(at_callee) = taken(call.callee) else {
                // The callee is not chosen yet: its calls are looked at when
                // it is.
                continue;
            };
            if !passes(call, at_callee, made.bit) {
                return false;
            }
        }
    }
    true
}

/// The first call that fails under `choice`, as LUS5001. Nothing when that
/// choice happens to work, which only the budget of `search` leaves open.
fn first_failure(group: &Group, tables: &[Vec<Choice>], choice: &[usize]) -> Option<CheckError> {
    for (from, under) in tables.iter().enumerate() {
        let made = choice.get(from).and_then(|&taken| under.get(taken))?;
        for call in made.calls {
            let position = choice.get(call.callee).copied().unwrap_or(0);
            if passes(call, position, made.bit) {
                continue;
            }
            let mut error = CheckError::new(call.origin, CheckCode::NotStructural)
                .with("call", Datum::Term(call.term))
                .under(call.depth);
            if let Some(member) = group.members.get(call.callee) {
                error = error.with("name", Datum::Name(member.name));
            }
            if let Some(&(argument, _)) = call.args.get(position) {
                error = error.with("argument", Datum::Term(argument));
            }
            // No measure is inferred across a cycle of two or more
            // functions, so the note says how each writes its fuel
            // (`lang.md` 2.14).
            if group.members.len() > 1 {
                return Some(error.note(
                    "a cycle of forward declarations writes its fuel: `fuel: Acc(Lt, m) = wf_nat()` on each function, and `fuel = fuel.below(_)` at each call inside the cycle",
                ));
            }
            return Some(error.note("write a `fuel` or a `loop`"));
        }
    }
    None
}

// ---- the walk ----------------------------------------------------------------

/// What a term is worth for each parameter the walk tries (`lang.md` 2.8),
/// one bit for each: in `same` when it is the parameter itself, or a path on
/// it, and in `piece` when it is a piece of it: what a pattern bound while
/// taking the parameter or a piece of it apart, or such a piece applied. A
/// bit in neither is neither. The bits do not meet, so one walk answers for
/// every parameter it tries as a walk for each one alone would.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Rank {
    same: u64,
    piece: u64,
}

impl Rank {
    /// Neither a parameter nor a piece of one.
    const PLAIN: Rank = Rank { same: 0, piece: 0 };

    /// What taking it apart, or reading a field of it, gives: a piece of
    /// each parameter it is or is a piece of.
    fn taken_apart(self) -> Rank {
        Rank {
            same: 0,
            piece: self.same | self.piece,
        }
    }

    /// What applying it gives: a piece of function type applied is a piece,
    /// and a parameter itself applied is not.
    fn applied(self) -> Rank {
        Rank {
            same: 0,
            piece: self.piece,
        }
    }

    /// This, with what `other` says for each parameter this says nothing
    /// of.
    fn or_where_plain(self, other: Rank) -> Rank {
        let free = !(self.same | self.piece);
        Rank {
            same: self.same | (other.same & free),
            piece: self.piece | (other.piece & free),
        }
    }
}

/// What a branch found when it was entered, so that leaving it puts the scope
/// back as it was.
struct Outside {
    /// What every variable was worth before the branch taught anything.
    ranks: Vec<Rank>,
    /// How many binders the scope held, when the walk keeps one.
    locals: Option<usize>,
    /// How many local definitions were in force.
    defs: u32,
}

/// Where a term stands in a `loop`: in tail position, or after the term whose
/// origin this carries.
#[derive(Clone, Copy)]
enum Tail {
    /// The value of the term is the value of the body.
    Yes,
    /// Something runs once the term is done: the term at this origin.
    No(Origin),
}

/// One walk over the body of one member.
struct Walk<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    group: &'a Group,
    /// Which member's body is walked.
    at: usize,
    /// The term to start at.
    root: TermId,
    /// How many binders are in scope there.
    scope: u32,
    /// Those binders with their types. Nothing once the walk has met something
    /// it cannot type, and it then reads no refinement.
    locals: Option<Locals>,
    /// The level of the self name inside the body, when it is a variable.
    self_level: Option<Lvl>,
    /// True in the pass that reports what it finds. The passes that try a
    /// parameter would say the same thing again.
    report: bool,
    /// True in the pass that gathers the `Fix`es of the definition.
    gather: bool,
    /// The parameters being tried, at most [`TRIED`]: the one at place `i`
    /// is bit `i` of a [`Rank`].
    tried: &'a [Lvl],
    /// The rank of every variable in scope, the outermost first.
    ranks: Vec<Rank>,
    /// How many lambdas the walk stands inside. A lambda body is never a tail
    /// position, and inside one `self` still names the loop around it
    /// (`lang.md` 2.5 and 2.14).
    lambdas: u32,
    /// What the walk found, in the order it found it.
    errors: Vec<CheckError>,
    calls: Vec<Call>,
    fixes: Vec<Inner>,
}

impl<'a> Walk<'a> {
    /// A walk over the body of member `at`.
    fn new(
        cx: &'a mut Cx,
        levels: &'a mut LevelGraph,
        group: &'a Group,
        at: usize,
        report: bool,
        gather: bool,
        tried: &'a [Lvl],
    ) -> Result<Walk<'a>, CoreError> {
        let member = group.members.get(at).ok_or(CoreError::BadId)?;
        Ok(Walk {
            cx,
            levels,
            group,
            at,
            root: member.root,
            scope: member.scope,
            locals: member.locals.clone(),
            self_level: member.self_level,
            report,
            gather,
            tried,
            ranks: Vec::new(),
            lambdas: 0,
            errors: Vec::new(),
            calls: Vec::new(),
            fixes: Vec::new(),
        })
    }

    /// What the walk found, once it is done.
    fn take(self) -> (Vec<CheckError>, Vec<Inner>, Vec<Call>) {
        (self.errors, self.fixes, self.calls)
    }

    /// Walks the whole body, which is the first tail position of a loop
    /// (`lang.md` 2.14).
    fn run(&mut self) -> Result<(), CoreError> {
        self.ranks.clear();
        for level in 0..self.scope {
            self.push_binder(Lvl(level));
        }
        if !self.finds_in(vec![(self.root, self.scope)], 0)? {
            return Ok(());
        }
        self.term(self.root, Tail::Yes, 0)
    }

    /// Whether the walk has anything to find in these terms, each with the
    /// number of binders it stands under, read from the depth the walk
    /// stands at: a name of the group, or a `Fix` it gathers. Every error of the pass and every call it records is at a
    /// name of the group, and the scope and what a branch teaches are read
    /// only to rank the arguments of those calls and to give a gathered
    /// `Fix` the scope it stands in (`lang.md` 2.8). So a part that holds
    /// neither is not walked, and no branch in it is replayed. A term nested
    /// deeper than the walk goes is refused here as the walk refuses it.
    fn finds_in(&self, roots: Vec<(TermId, u32)>, from: u32) -> Result<bool, CoreError> {
        let mut todo: Vec<(TermId, u32, u32)> = roots
            .into_iter()
            .map(|(term, depth)| (term, depth, from))
            .collect();
        while let Some((term, depth, nested)) = todo.pop() {
            if nested >= MAX_DEPTH {
                return Err(CoreError::TooDeep);
            }
            let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
            let found = match node {
                Term::Var(ix) => {
                    self.self_level.is_some() && Lvl::of_index(Lvl(depth), ix) == self.self_level
                }
                Term::Global(global) => self.group.globals.contains(&global),
                Term::Fix(_) => self.gather,
                _ => false,
            };
            if found {
                return Ok(true);
            }
            let inner = nested.saturating_add(1);
            for child in children(self.cx.store(), self.cx.signature(), node)? {
                todo.push((child.term, depth.saturating_add(child.binders), inner));
            }
        }
        Ok(false)
    }

    /// Whether the walk has anything to find in one branch: in the types of
    /// its hypotheses or in its body, under its fields and hypotheses.
    fn finds_in_branch(&self, branch: &BranchData, from: u32) -> Result<bool, CoreError> {
        let store = self.cx.store();
        let fields = branch_fields(store, self.cx.signature(), branch)?;
        let base = count(self.ranks.len()).saturating_add(fields);
        let hypotheses = store.telescope(branch.hypotheses).ok_or(CoreError::BadId)?;
        let mut roots: Vec<(TermId, u32)> = (0u32..)
            .zip(hypotheses)
            .map(|(at, binder)| (binder.ty, base.saturating_add(at)))
            .collect();
        roots.push((branch.body, base.saturating_add(count(hypotheses.len()))));
        self.finds_in(roots, from)
    }

    // ---- the scope ---------------------------------------------------------

    /// How many binders are in scope.
    fn depth(&self) -> Lvl {
        Lvl(count(self.ranks.len()))
    }

    /// What a binder at this level is worth: one of the parameters the walk
    /// tries, or nothing.
    fn rank_of_binder(&self, level: Lvl) -> Rank {
        let same = self
            .tried
            .iter()
            .take(TRIED)
            .enumerate()
            .filter(|(_, tried)| **tried == level)
            .fold(0u64, |bits, (bit, _)| bits | 1u64 << bit);
        Rank { same, piece: 0 }
    }

    /// Brings in a binder that the scope already holds, which is what the body
    /// of a member starts under.
    fn push_binder(&mut self, level: Lvl) {
        let rank = self.rank_of_binder(level);
        self.ranks.push(rank);
    }

    /// Brings in a binder of a known rank: what a `Let` binds, or a field a
    /// branch binds.
    fn push(&mut self, rank: Rank) {
        self.ranks.push(rank);
    }

    /// Brings in a variable the walk opened itself, with the type the replay
    /// of a `match` needs. A type that does not evaluate ends the replay for
    /// the rest of this walk.
    fn push_typed(&mut self, rank: Rank, ty: TermId, rec: u32) {
        self.ranks.push(rank);
        let Some(mut locals) = self.locals.take() else {
            return;
        };
        let env = locals.env().clone();
        if let Ok(value) = eval_at(self.cx, &env, ty, rec) {
            locals.push_bound(value);
            self.locals = Some(locals);
        }
    }

    /// The same for a value the walk already has, which is the name of a local
    /// function or the binder of a motive.
    fn push_value(&mut self, rank: Rank, ty: Option<Value>) {
        self.ranks.push(rank);
        let (Some(mut locals), Some(ty)) = (self.locals.take(), ty) else {
            return;
        };
        locals.push_bound(ty);
        self.locals = Some(locals);
    }

    /// Brings in a binding, which is transparent: what it stands for is in
    /// scope with it (`lang.md` 2.2).
    fn push_binding(&mut self, rank: Rank, (ty, value): (TermId, TermId), rec: u32) {
        self.ranks.push(rank);
        let Some(mut locals) = self.locals.take() else {
            return;
        };
        let env = locals.env().clone();
        let (Ok(ty), Ok(value)) = (
            eval_at(self.cx, &env, ty, rec),
            eval_at(self.cx, &env, value, rec),
        ) else {
            return;
        };
        locals.push_defined(ty, value);
        self.locals = Some(locals);
    }

    /// Leaves every binder past `len`.
    fn truncate(&mut self, len: usize) {
        self.ranks.truncate(len);
        if let Some(locals) = self.locals.as_mut() {
            locals.truncate(len);
        }
    }

    /// The type of a term where the walk stands, or nothing when the walk
    /// cannot find one.
    fn type_of(&mut self, term: TermId, rec: u32) -> Option<Value> {
        // On its own copy of the scope: a question that fails leaves nothing
        // behind, and the walk goes on where it was.
        let mut scratch = self.locals.clone()?;
        type_of_at(self.cx, self.levels, &mut scratch, term, rec).ok()
    }

    /// The rank of a variable. One that points past the scope is a variable of
    /// the definition around this one, which is no piece of anything here.
    fn rank(&self, ix: Ix) -> Rank {
        let Some(level) = Lvl::of_index(self.depth(), ix) else {
            return Rank::PLAIN;
        };
        self.ranks
            .get(level.0 as usize)
            .copied()
            .unwrap_or(Rank::PLAIN)
    }

    // ---- what is a piece ---------------------------------------------------

    /// What a term is worth: the parameter, a piece of it, or neither.
    fn classify(&self, id: TermId, depth: u32) -> Result<Rank, CoreError> {
        if depth >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = depth.saturating_add(1);
        let rank = match self.cx.store().term(id).ok_or(CoreError::BadId)? {
            Term::Var(ix) => self.rank(ix),
            // A field of the parameter, or of a piece of it, is a piece.
            Term::Proj(base, _, _) => self.classify(base, next)?.taken_apart(),
            // A piece of function type applied is a piece (`lang.md` 2.8); the
            // parameter itself applied is not.
            Term::App(fun, _) => self.classify(fun, next)?.applied(),
            _ => Rank::PLAIN,
        };
        Ok(rank)
    }

    // ---- the self name -----------------------------------------------------

    /// Which member a term is the name of, when it is one.
    fn callee(&self, id: TermId) -> Result<Option<usize>, CoreError> {
        let which = match self.cx.store().term(id).ok_or(CoreError::BadId)? {
            Term::Var(ix) => self.var_self(ix),
            Term::Global(global) => self.group.globals.iter().position(|&other| other == global),
            _ => None,
        };
        Ok(which)
    }

    /// The member a variable is the name of: the `Fix` whose body this is.
    fn var_self(&self, ix: Ix) -> Option<usize> {
        let level = Lvl::of_index(self.depth(), ix)?;
        if self.self_level == Some(level) {
            Some(self.at)
        } else {
            None
        }
    }

    /// The code an error of this group carries: LUS5002 for a loop, LUS5001
    /// for a function and a global (`lang.md` 2.8).
    fn code(&self) -> CheckCode {
        match self.group.kind {
            FixKind::Loop => CheckCode::NotInTailPosition,
            FixKind::Function => CheckCode::NotStructural,
        }
    }

    /// The note that says the name is no value here.
    fn not_a_value_note(&self) -> &'static str {
        match self.group.kind {
            FixKind::Loop => "the name of a loop is not a value inside it",
            FixKind::Function => "the name of a function is not a value inside it",
        }
    }

    /// The name of a member, for an error.
    fn name_of(&self, member: usize) -> Option<Name> {
        self.group.members.get(member).map(|one| one.name)
    }

    /// An occurrence of the self name that is not the head of a call.
    fn not_a_value(&mut self, origin: Origin, member: usize, id: TermId) {
        if !self.report {
            return;
        }
        let mut error = CheckError::new(origin, self.code())
            .with("occurrence", Datum::Term(id))
            .under(self.depth().0);
        if let Some(name) = self.name_of(member) {
            error = error.with("name", Datum::Name(name));
        }
        let note = self.not_a_value_note();
        self.errors.push(error.note(note));
    }

    /// A call of the self name that does not carry every argument, which
    /// leaves the name a value too.
    fn short_call(&mut self, origin: Origin, member: usize, id: TermId) {
        if !self.report {
            return;
        }
        let mut error = CheckError::new(origin, self.code())
            .with("call", Datum::Term(id))
            .under(self.depth().0);
        if let Some(name) = self.name_of(member) {
            error = error.with("name", Datum::Name(name));
        }
        let note = self.not_a_value_note();
        self.errors.push(error.note(note));
    }

    /// The self name standing on its own. A `loop` with no state and no
    /// measure is the `Fix` itself, so its name alone is that loop called with
    /// no argument (`lang.md` 2.14); every other bare name is a value.
    fn self_name(&mut self, id: TermId, origin: Origin, member: usize, tail: Tail) {
        let arity = self.group.members.get(member).map_or(0, |one| one.arity);
        if self.group.kind == FixKind::Loop && arity == 0 {
            self.full_call(id, origin, member, tail, Vec::new());
            return;
        }
        self.not_a_value(origin, member, id);
    }

    /// A call of the self name that carries every argument: in a loop it owes
    /// tail position, and everywhere it is a call the choice of parameter is
    /// weighed against.
    fn full_call(
        &mut self,
        id: TermId,
        origin: Origin,
        member: usize,
        tail: Tail,
        args: Vec<(TermId, u64)>,
    ) {
        if self.group.kind == FixKind::Loop
            && let Tail::No(after) = tail
        {
            self.late_call(origin, member, id, after);
        }
        self.calls.push(Call {
            callee: member,
            term: id,
            origin,
            depth: self.depth().0,
            args,
        });
    }

    /// A call of a loop that is not in tail position, with what runs after it.
    fn late_call(&mut self, origin: Origin, member: usize, id: TermId, after: Origin) {
        if !self.report {
            return;
        }
        let mut error = CheckError::new(origin, CheckCode::NotInTailPosition)
            .with("call", Datum::Term(id))
            .under(self.depth().0);
        if let Some(name) = self.name_of(member) {
            error = error.with("name", Datum::Name(name));
        }
        if self.lambdas > 0 {
            error = error.note(
                "inside a lambda `self` is the loop, and a lambda body is never a tail \
                 position: put a label on the enclosing `function` and call it by that name",
            );
        }
        self.errors.push(error.at(after, "what runs after it"));
    }

    // ---- the terms ---------------------------------------------------------

    fn term(&mut self, id: TermId, tail: Tail, depth: u32) -> Result<(), CoreError> {
        if depth >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }

        let term = self.cx.store().term(id).ok_or(CoreError::BadId)?;
        let origin = self.cx.store().origin(id).unwrap_or_default();
        let next = depth.saturating_add(1);
        // Every position but the tail positions listed in `lang.md` 2.14 has the term itself
        // running once what stands there is done.
        let after = Tail::No(origin);
        match term {
            Term::Var(ix) => {
                if let Some(member) = self.var_self(ix) {
                    self.self_name(id, origin, member, tail);
                }
            }
            Term::Global(global) => {
                if let Some(member) = self.group.globals.iter().position(|&o| o == global) {
                    self.not_a_value(origin, member, id);
                }
            }
            Term::App(fun, args) => self.app(id, origin, fun, args, tail, next)?,
            Term::Let(let_id) => {
                let data = self.cx.store().let_data(let_id).ok_or(CoreError::BadId)?;
                let mark = self.ranks.len();
                self.term(data.ty, after, next)?;
                self.term(data.value, after, next)?;
                // A binding is transparent, so what the value is worth the
                // name is worth (`lang.md` 2.8).
                let rank = self.classify(data.value, next)?;
                self.push_binding(rank, (data.ty, data.value), next);
                self.term(data.body, tail, next)?;
                self.truncate(mark);
            }
            Term::Match(match_id) => self.match_on(match_id, after, tail, next)?,
            Term::Lam(telescope, body) => {
                let mark = self.ranks.len();
                self.telescope(telescope, next)?;
                // The body of a lambda is never in tail position.
                self.lambdas = self.lambdas.saturating_add(1);
                let walked = self.term(body, after, next);
                self.lambdas = self.lambdas.saturating_sub(1);
                walked?;
                self.truncate(mark);
            }
            Term::Pi(telescope, result, _) => {
                let mark = self.ranks.len();
                self.telescope(telescope, next)?;
                self.term(result, after, next)?;
                self.truncate(mark);
            }
            Term::TupleTy(telescope, _) => {
                let mark = self.ranks.len();
                self.telescope(telescope, next)?;
                self.truncate(mark);
            }
            Term::Fix(fix_id) => {
                if self.gather {
                    self.fixes.push(Inner {
                        id: fix_id,
                        term: id,
                        outer: self.locals.clone(),
                        defs: self.cx.save_defs(),
                    });
                }
                // The name of the local function is a value of the function
                // type the `Fix` writes, which typing finds from here.
                let name_type = self.type_of(id, next);
                let data = self.cx.store().fix_data(fix_id).ok_or(CoreError::BadId)?;
                let mark = self.ranks.len();
                self.telescope(data.telescope, next)?;
                self.term(data.result, after, next)?;
                // The body stands under the binders and then the function.
                self.push_value(Rank::PLAIN, name_type);
                // The body of an inner function is never in tail position. A
                // `loop` in tail position is the one exception: its body's
                // tail positions are tail positions of the body around it, so
                // a call there of an outer loop's label is a jump
                // (`lang.md` 2.14).
                let body_tail = match (data.kind, tail) {
                    (FixKind::Loop, Tail::Yes) => Tail::Yes,
                    _ => after,
                };
                self.term(data.body, body_tail, next)?;
                self.truncate(mark);
            }
            // Every other node binds nothing, and none of its parts is in
            // tail position: the node itself runs once they are done. A
            // decided hole holds a goal and no call, so there is no
            // recursion to find in it.
            // A field is read on its own, as the last thing the walk does,
            // so that a long chain of fields costs no stack.
            Term::Proj(base, _, _) => self.term(base, after, next)?,
            other => {
                for child in children(self.cx.store(), self.cx.signature(), other)? {
                    self.term(child.term, after, next)?;
                }
            }
        }
        Ok(())
    }

    /// The types of a telescope, each under the binders before it. The binders
    /// stay in scope: the caller truncates.
    fn telescope(&mut self, id: TelescopeId, depth: u32) -> Result<(), CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(id)
            .ok_or(CoreError::BadId)?
            .to_vec();
        for binder in binders {
            let origin = self.cx.store().origin(binder.ty).unwrap_or_default();
            self.term(binder.ty, Tail::No(origin), depth)?;
            // A default stands where a call leaves the argument out, under the
            // binders before this one as the type does, and a recursion in it
            // owes its end as one in a body does (`lang.md` 2.3 and 2.8).
            if let Some(default) = binder.default {
                let origin = self.cx.store().origin(default).unwrap_or_default();
                self.term(default, Tail::No(origin), depth)?;
            }
            let level = self.depth();
            let rank = self.rank_of_binder(level);
            self.push_typed(rank, binder.ty, depth);
        }
        Ok(())
    }

    /// A call. The head is the only place a self name may stand.
    fn app(
        &mut self,
        id: TermId,
        origin: Origin,
        fun: TermId,
        args: crate::term::Range<TermId>,
        tail: Tail,
        depth: u32,
    ) -> Result<(), CoreError> {
        // A hole is a goal closed over the locals it and its hypotheses
        // mention, applied to them (`lang.md` section 3): what stands in the
        // arguments is what the elaborator handed it and not something the
        // source wrote, so no name in there is an occurrence and no call
        // in there is a recursive call.
        if matches!(
            self.cx.store().term(fun),
            Some(Term::Decided(_) | Term::Meta(_))
        ) {
            return Ok(());
        }
        let args = self.cx.store().terms(args).to_vec();
        match self.callee(fun)? {
            Some(member) => {
                let arity = self.group.members.get(member).map_or(0, |one| one.arity);
                if args.len() as u64 != u64::from(arity) {
                    self.short_call(origin, member, id);
                } else {
                    let mut recorded = Vec::with_capacity(args.len());
                    for &arg in &args {
                        let rank = self.classify(arg, depth)?;
                        recorded.push((arg, rank.piece));
                    }
                    self.full_call(id, origin, member, tail, recorded);
                }
            }
            // A `loop` is its `Fix` applied to the start values where it is
            // written, so when the call is in tail position the loop is too
            // (`lang.md` 2.14).
            None => {
                let head = match (self.cx.store().term(fun), tail) {
                    (Some(Term::Fix(fix)), Tail::Yes)
                        if self
                            .cx
                            .store()
                            .fix_data(fix)
                            .is_some_and(|data| data.kind == FixKind::Loop) =>
                    {
                        Tail::Yes
                    }
                    _ => Tail::No(origin),
                };
                self.term(fun, head, depth)?;
            }
        }
        // An argument is never in tail position, and a self name in one is an
        // occurrence that is no call.
        for arg in args {
            self.term(arg, Tail::No(origin), depth)?;
        }
        Ok(())
    }

    /// A `match`. Its branches are in tail position when it is.
    fn match_on(
        &mut self,
        id: crate::ids::MatchId,
        after: Tail,
        tail: Tail,
        depth: u32,
    ) -> Result<(), CoreError> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        self.term(data.scrutinee, after, depth)?;
        let mark = self.ranks.len();
        // The motive stands under one binder: the scrutinee.
        let subject = self.type_of(data.scrutinee, depth);
        self.push_value(Rank::PLAIN, subject);
        self.term(data.motive, after, depth)?;
        self.truncate(mark);
        // Taking the parameter, or a piece of it, apart gives pieces
        // (`lang.md` 2.6 and 2.8).
        let field = self.classify(data.scrutinee, depth)?.taken_apart();
        for branch in self.cx.store().branches(data.branches).to_vec() {
            if !self.finds_in_branch(&branch, depth)? {
                continue;
            }
            let outside = self.enter(&data, &branch, field, depth)?;
            self.term(branch.body, tail, depth)?;
            self.leave(outside);
        }
        // The catch-all binds nothing: the elaborator wrote its name as a
        // `Let` of the scrutinee inside the body (`lang.md` 2.6).
        if let Some(default) = data.default {
            self.term(default, tail, depth)?;
        }
        Ok(())
    }

    /// Goes into one branch: its fields come into scope as pieces of what the
    /// `match` took apart, and what the branch teaches is read, so that a
    /// variable the branch made equal to a piece is a piece too
    /// (`lang.md` 2.6 and 2.8).
    fn enter(
        &mut self,
        data: &MatchData,
        branch: &BranchData,
        field: Rank,
        depth: u32,
    ) -> Result<Outside, CoreError> {
        let outside = Outside {
            ranks: self.ranks.clone(),
            locals: self.locals.as_ref().map(Locals::len),
            defs: self.cx.def_count(),
        };
        let replayed = self.replay(data, branch, depth);
        let fields = match &replayed {
            Some(entered) => count(entered.fields.len()),
            None => branch_fields(self.cx.store(), self.cx.signature(), branch)?,
        };
        for _ in 0..fields {
            self.push(field);
        }
        // The hypotheses stand after the fields (`lang.md` 2.6). They are
        // erased proofs, no piece of anything, and each type stands under the
        // fields and the hypotheses before it. The replay already put every
        // hypothesis in its scope, which is deeper than any one of those
        // types, so the types are read with no scope, as a walk that could not
        // replay reads them.
        let hypotheses = self
            .cx
            .store()
            .telescope(branch.hypotheses)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let held = self.locals.take();
        for binder in &hypotheses {
            let origin = self.cx.store().origin(binder.ty).unwrap_or_default();
            if let Err(error) = self.term(binder.ty, Tail::No(origin), depth) {
                self.locals = held;
                return Err(error);
            }
            self.push(Rank::PLAIN);
        }
        self.locals = held;
        if replayed.is_some() {
            self.refine();
        }
        Ok(outside)
    }

    /// Replays one branch the way typing does, and gives what it brought into
    /// scope. Nothing when the walk has no scope to replay in, or when the
    /// branch does not type: the walk then reads no refinement and pushes the
    /// fields itself.
    ///
    /// A branch that does not type takes the scope with it. The fields of the
    /// branch go on the ranks whether the replay worked or not, and a scope
    /// that did not get them counts one variable where the ranks count
    /// another; the refinement reads both by level, so from there it would
    /// answer about the wrong variable. Nothing is what this walk knows of the
    /// scope after that.
    fn replay(&mut self, data: &MatchData, branch: &BranchData, depth: u32) -> Option<Entered> {
        let mut locals = self.locals.take()?;
        let entered =
            enter_branch_at(self.cx, self.levels, &mut locals, *data, *branch, depth).ok()?;
        self.locals = Some(locals);
        Some(entered)
    }

    /// Reads what the branch taught. A definition is an equation, so a
    /// variable the branch made equal to a piece is a piece, and so is the
    /// one on the other side of the equation: `le_refl` says that `m` and the
    /// predecessor `n1` are the same number, whichever of the two the replay
    /// wrote down (`lang.md` 2.6). One equation may name what another made a
    /// piece, so this repeats until nothing changes.
    fn refine(&mut self) {
        for _ in 0..self.ranks.len() {
            let mut changed = false;
            for place in 0..self.ranks.len() {
                let Some(value) = self.cx.def(Lvl(count(place))).cloned() else {
                    continue;
                };
                let here = self.ranks.get(place).copied().unwrap_or(Rank::PLAIN);
                let there = self.rank_of_value(&value);
                changed |= self.set_rank(place, there);
                // The value is the whole of another variable, so what one of
                // them is worth the other is worth.
                if let Value::Rigid(Head::Var(other), spine) = &value
                    && spine.is_empty()
                {
                    changed |= self.set_rank(other.0 as usize, here);
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// Gives a variable the rank `rank` gives it for each parameter it had
    /// none for. True when that changed something, which is what says the
    /// walk has to look again.
    fn set_rank(&mut self, place: usize, rank: Rank) -> bool {
        match self.ranks.get_mut(place) {
            Some(slot) => {
                let grown = slot.or_where_plain(rank);
                let changed = grown != *slot;
                *slot = grown;
                changed
            }
            None => false,
        }
    }

    /// What a value is worth, by the same rules as [`Walk::classify`] reads a
    /// term. Only a variable, with fields taken of it and calls made on it,
    /// can be a piece.
    fn rank_of_value(&self, value: &Value) -> Rank {
        let Value::Rigid(Head::Var(level), spine) = value else {
            return Rank::PLAIN;
        };
        let mut rank = self
            .ranks
            .get(level.0 as usize)
            .copied()
            .unwrap_or(Rank::PLAIN);
        for elim in spine {
            rank = match elim {
                // A field of the parameter, or of a piece of it, is a piece.
                Elim::Proj(_, _) => rank.taken_apart(),
                // A piece of function type applied is a piece; the parameter
                // itself applied is not.
                Elim::App(_) => rank.applied(),
                Elim::Match(..) | Elim::Scope(_) => Rank::PLAIN,
            };
        }
        rank
    }

    /// Leaves a branch: the scope, what it taught and the ranks it changed are
    /// the ones the `match` stands in again.
    fn leave(&mut self, outside: Outside) {
        self.ranks = outside.ranks;
        self.cx.truncate_defs(outside.defs);
        if let (Some(locals), Some(len)) = (self.locals.as_mut(), outside.locals) {
            locals.truncate(len);
        }
    }
}
