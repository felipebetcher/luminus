//! Phases 4 and 5: the passes over the core, run over what the elaborator
//! built.
//!
//! The passes live in `lus_core` and answer with data. Only this file knows
//! spans and names, so it is where a `CheckError` becomes a `Diagnostic`.
//!
//! The work is done one module at a time, in the order the modules resolved
//! in, so that a definition is checked after everything it mentions. Inside a
//! module the definitions are grouped: a group is a cycle of forward
//! declarations, found as a strongly connected component of "the body of `a`
//! mentions `b`", and a definition that is in no cycle is a group of one. The
//! groups run callees first, which is the order the table of what may not end
//! needs (`lang.md` 2.8): a mention outside the group is read from the table
//! as it stands.
//!
//! Types are grouped apart. The body of the global a `type` defines is the
//! type former and nothing else, so the mentions between two types stand in
//! the fields of their constructors and not in those bodies. Positivity
//! reads the fields, so its groups are built from them (`lang.md` 2.4).
//!
//! A definition that failed in phase 2 has had its one error already
//! (`lang.md` section 8), so nothing here is reported for it.

use std::collections::{BTreeMap, BTreeSet};

use lus_core::check::action::fill_actions;
use lus_core::check::ends::{fill_code_only, fill_may_not_end};
use lus_core::check::{CheckCode, CheckError, Datum, erased, held, nosize, positivity, recursion};
use lus_core::components::components;
use lus_core::eval::Cx;
use lus_core::level::LevelGraph;
use lus_core::value::Value;
use lus_diag::codes::{self, Code};
use lus_diag::diagnostic::{Data, Diagnostic, sort};
use lus_diag::span::Loc;
use lus_kernel::{Blame, Refusal};
use lus_term::children::children;
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, IdSet, Lvl, Mark, Name, Origin, TelescopeId, TermId, TypeConId};
use lus_term::signature::GlobalKind;
use lus_term::term::{BranchData, Term};

use crate::ctx::Ctx;
use crate::error::core_error;
use crate::items::ItemRef;
use crate::top::{Declared, Elaboration};

/// Runs every pass over the core on what the elaborator built, then the
/// kernel over the whole run, and gives the errors in the order a run
/// reports them. Of the kernel only the refusals of rules are kept, the
/// errors of the program it alone checks: a library a test builds need not
/// be one the backend lays out, and whether the kernel accepts what the
/// checker wrote is the command's to say. What the passes inferred stays in
/// the run, where the dump reads it.
pub fn run<'r>(run: &mut Elaboration<'_, 'r>) -> Vec<Diagnostic> {
    let findings = finish(run, Passed::default());
    let clean = run.ctx().session().diagnostics().is_empty()
        && run.diagnostics().is_empty()
        && findings.is_empty();
    let refusals = match clean {
        true => crate::kernel::check(run)
            .err()
            .unwrap_or_default()
            .into_iter()
            .filter(|refusal| matches!(refusal.why.blame(), Blame::Rule(_)))
            .collect(),
        false => crate::kernel::check_with_errors(run, &findings.items()),
    };
    let name = |global: GlobalId| {
        let ctx = run.ctx();
        ctx.cx()
            .signature()
            .global(global)
            .map_or_else(|| "_".to_string(), |decl| ctx.text_of(decl.name))
    };
    let names: Vec<String> = (0..run.ctx().cx().signature().global_count())
        .map(|at| name(GlobalId::new(at)))
        .collect();
    let global_name = |global: GlobalId| {
        names
            .get(global.index() as usize)
            .cloned()
            .unwrap_or_else(|| "_".to_string())
    };
    report(run, findings, refusals, &global_name)
}

/// What the passes refused over a run, not reported yet: the kernel's
/// refusals join it, and one definition reports one error of either.
#[derive(Debug)]
pub struct Findings {
    found: Vec<Found>,
}

impl Findings {
    /// Whether the passes found nothing, warnings included.
    pub fn is_empty(&self) -> bool {
        self.found.is_empty()
    }

    /// Whether the passes found an error: a warning fails nothing
    /// (`lang.md` section 8).
    pub fn fails(&self) -> bool {
        self.found.iter().any(|one| !one.is_warning())
    }

    /// The definitions the passes refused with an error.
    ///
    /// # Cost
    ///
    /// Linear in what was found.
    pub fn items(&self) -> BTreeSet<ItemRef> {
        self.found
            .iter()
            .filter(|one| !one.is_warning())
            .filter_map(|one| one.item)
            .collect()
    }
}

impl Found {
    /// Whether this is a warning: a mark missing, a spelling (`lang.md` 1.2).
    fn is_warning(&self) -> bool {
        matches!(&self.what, Refused::Check(error) if error.code == CheckCode::MarkMissing)
    }
}

/// What the passes found in the parts of the run they ran over so far.
#[derive(Default)]
pub struct Passed {
    /// Where the run stood at the last call: the modules it had left and
    /// the globals it held. A run made again from the start stands before.
    at: (usize, u32),
    /// Every global and every type former below these was passed.
    globals: u32,
    type_cons: u32,
    /// What the passes refused. It is reported when the run ends, since
    /// only then is it known which definitions failed.
    found: Vec<Found>,
}

/// Runs the passes over what `part`, a module so far, holds that they have
/// not run over, as soon as the elaborator leaves a statement or the
/// module, and gives that piece. A part is passed once it is closed: the
/// module is `whole`, or no definition in it waits for the body a forward
/// declaration promised. Then nothing in it mentions what is not final,
/// and a cycle of definitions stays inside it, so its passes read what
/// they would read at the end of the run. The one thing that moves is the
/// count of unfoldings, since elaboration in between empties the shared
/// values of the globals the passes would reuse. A run made again from the
/// start is passed again from its first statement.
///
/// What the passes constrain between universe levels is taken back: the
/// elaborator judges its levels before the passes, and only the kernel
/// judges them after, on a graph of its own (`lang.md` 1.4).
pub fn part<'r>(
    run: &mut Elaboration<'_, 'r>,
    passed: &mut Passed,
    part: &Declared,
    whole: bool,
) -> Option<Declared> {
    let at = (run.declared().len(), part.globals.1);
    if at < passed.at {
        *passed = Passed::default();
    }
    passed.at = at;
    if !whole && waits(run, part) {
        return None;
    }
    crate::cache::passes_per_part(run.ctx_mut(), true);
    let made = piece(run, passed, part);
    crate::cache::passes_per_part(run.ctx_mut(), false);
    made
}

/// Runs the passes over the modules left, and gives what they refused, to be
/// reported with the kernel's refusals by [`report`].
pub fn finish<'r>(run: &mut Elaboration<'_, 'r>, passed: Passed) -> Findings {
    let mut passed = passed;
    let declared: Vec<Declared> = run.declared().to_vec();
    for module in &declared {
        let _ = piece(run, &mut passed, module);
    }
    Findings {
        found: passed.found,
    }
}

/// Every error the passes and the kernel found, in the order a run reports
/// them, one for each definition (`lang.md` section 8). A refusal of a rule
/// the kernel alone checks is the writer's error under that rule's code; a
/// refusal of what the checker wrote is LUS7001, and a limit LUS9002
/// (`crate::kernel`). `global_name` names a global in LUS7001.
///
/// # Cost
///
/// Places each refusal, then as [`reported`].
pub fn report<'r>(
    run: &mut Elaboration<'_, 'r>,
    findings: Findings,
    refusals: Vec<Refusal>,
    global_name: &dyn Fn(GlobalId) -> String,
) -> Vec<Diagnostic> {
    let mut found = findings.found;
    for refusal in refusals {
        let ctx = run.ctx();
        let whose = crate::kernel::item_of(run, refusal.global);
        let (item, at) = match refusal.origin.is_checker() {
            true => (whose, crate::kernel::definition_loc(run, refusal.global)),
            false => placed(ctx, refusal.origin, whose, ctx.loc(refusal.origin)),
        };
        let what = match refusal.why.blame() {
            Blame::Rule(code) => {
                let error = match refusal.error {
                    Some(error) => *error,
                    None => CheckError::new(refusal.origin, code),
                };
                let error = why_erased(run, error);
                Refused::Check(endless(run, refusal.global, error))
            }
            Blame::Checker | Blame::Limit => {
                Refused::Kernel(Box::new(crate::kernel::fault(run, global_name, &refusal)))
            }
        };
        found.push(Found { item, at, what });
    }
    reported(run, found)
}

/// Whether a definition of `part` waits for its body: a forward declaration
/// whose definition comes later.
fn waits<'r>(run: &Elaboration<'_, 'r>, part: &Declared) -> bool {
    let signature = run.ctx().cx().signature();
    (part.globals.0..part.globals.1).any(|at| {
        signature
            .global(GlobalId::new(at))
            .is_some_and(|decl| decl.kind == GlobalKind::Def && decl.lacks_body())
    })
}

/// The passes over what `part` holds below its ends and above what was
/// passed, and that piece, or `None` when it holds nothing new.
fn piece<'r>(
    run: &mut Elaboration<'_, 'r>,
    passed: &mut Passed,
    part: &Declared,
) -> Option<Declared> {
    let piece = Declared {
        module: part.module,
        globals: (passed.globals.max(part.globals.0), part.globals.1),
        type_cons: (passed.type_cons.max(part.type_cons.0), part.type_cons.1),
    };
    if piece.globals.0 >= piece.globals.1 && piece.type_cons.0 >= piece.type_cons.1 {
        return None;
    }
    let levels = run.ctx().levels().mark();
    types_of(run, &piece, &mut passed.found);
    globals_of(run, &piece, &mut passed.found);
    run.ctx_mut().levels_mut().rewind(levels);
    run.ctx().free_work();
    passed.globals = piece.globals.1;
    passed.type_cons = piece.type_cons.1;
    Some(piece)
}

/// One thing a pass refused, with the definition it belongs to and the place
/// it stands at.
#[derive(Debug)]
struct Found {
    /// The definition, when there is one. One definition reports one error,
    /// so this is the key that picks it.
    item: Option<ItemRef>,
    /// Where it stands.
    at: Loc,
    /// What was refused.
    what: Refused,
}

/// LUS4002 also names why the definition it uses is erased (`lang.md`
/// section 8): its type, or the declaration of a size it handles. Any other
/// error is as it was.
fn why_erased<'r>(run: &mut Elaboration<'_, 'r>, error: CheckError) -> CheckError {
    if error.code != CheckCode::ErasedDefinitionAtRuntime {
        return error;
    }
    let Some(id) = error.data.iter().find_map(|(_, datum)| match datum {
        Datum::Global(id) => Some(*id),
        _ => None,
    }) else {
        return error;
    };
    let no_size = |cx: &mut Cx<'r>,
                   levels: &mut LevelGraph,
                   depth: Lvl,
                   value: &Value<'r>,
                   known: &[Value<'r>]| {
        nosize::no_size(cx, levels, depth, value, &[], known).map(|answer| answer.reason().cloned())
    };
    let (ctx, info) = run.checking();
    let (cx, levels) = ctx.core_mut();
    let mark = levels.mark();
    let cause = erased::why_erased(cx, levels, info, id, &no_size);
    levels.rewind(mark);
    match cause {
        Ok(Some((at, what))) => error.at(at, what),
        _ => error,
    }
}

/// The error of the kernel in the body of a definition that runs only
/// because it may not end, with the note that says so: a reader of its type
/// does not see why its body is code (`lang.md` 2.8).
fn endless<'r>(run: &Elaboration<'_, 'r>, global: GlobalId, error: CheckError) -> CheckError {
    let ctx = run.ctx();
    match erased::runs_endless(ctx.cx(), run.check_info(), global) {
        Ok(true) => error.note(erased::RUNS_ENDLESS),
        _ => error,
    }
}

/// What a pass or the kernel gave back: an error of the program, or a fault
/// of the compiler.
#[derive(Debug)]
enum Refused {
    /// An error of `lang.md` section 8, phases 4 and 5.
    Check(CheckError),
    /// The core found its own data wrong while a pass read it. It is a defect
    /// of the compiler, reported at the definition and never a crash.
    Fault(CoreError),
    /// The kernel refused what the checker wrote, or reached a limit: LUS7001
    /// or LUS9002, made already.
    Kernel(Box<Diagnostic>),
}

/// Where one error of a pass stands and which definition it belongs to.
///
/// A pass that had no node to point at gives the origin of the checker, which
/// names no place and no definition: such an error stands at the definition
/// the group is about.
fn placed<'r>(
    ctx: &Ctx<'_, 'r>,
    origin: Origin,
    whose: Option<ItemRef>,
    at: Loc,
) -> (Option<ItemRef>, Loc) {
    if origin.is_checker() {
        return (whose, at);
    }
    let item = ctx
        .definition_of_origin(origin)
        .map(|found| found.item)
        .or(whose);
    (item, ctx.loc(origin))
}

// ---- the groups of one module ------------------------------------------------

/// Positivity over the type formers one module declared (`lang.md` 2.4),
/// then the fields of their constructors that only code that runs calls
/// (`lang.md` 2.8).
///
/// The groups come callees first, so a former that another one mentions is
/// checked before it: the rule for a parameter of a former outside the group
/// reads what an earlier group settled.
fn types_of<'r>(run: &mut Elaboration<'_, 'r>, module: &Declared, found: &mut Vec<Found>) {
    let ids: Vec<TypeConId> = (module.type_cons.0..module.type_cons.1)
        .map(TypeConId::new)
        .collect();
    if ids.is_empty() {
        return;
    }
    // A type former taken from an entry, whose passes read what they read
    // then, gets what they found then: the passes go over the others only.
    // One may read what the passes found of one declared after it, so each
    // round tries again what the one before could not take.
    let mut left: BTreeSet<TypeConId> = ids.iter().copied().collect();
    loop {
        let before = left.len();
        left.retain(|id| {
            // The passes of a former whose terms hold a loop give the kernel
            // what that loop decreases on, which no entry keeps.
            if holds_a_fix(run.ctx(), *id) {
                return true;
            }
            let (ctx, closed, info) = run.passing();
            !crate::cache::take_passed_type(ctx, closed, info, *id)
        });
        if left.is_empty() {
            return;
        }
        if left.len() == before {
            break;
        }
    }
    let edges = type_edges(run.ctx(), &ids, module.globals);
    for group in components(ids.len(), &edges) {
        let group: Vec<TypeConId> = group
            .iter()
            .filter_map(|at| ids.get(*at).copied())
            .collect();
        if !group.iter().any(|id| left.contains(id)) {
            continue;
        }
        let at = type_loc(run.ctx(), group.first().copied());
        run.ctx().limit_work();
        // What a type former passed alone reads is kept for its entry.
        let noted = match group.as_slice() {
            [one] => crate::cache::type_passes_begin(run.ctx(), *one),
            _ => None,
        };
        // Then which fields of each constructor only code that runs calls: a
        // record that holds what may not end there stands in an erased
        // position (`lang.md` 2.8).
        let outcome = {
            let (ctx, info) = run.checking();
            positivity::check(ctx.cx(), &group, info)
                .and_then(|errors| fill_code_only(ctx.cx(), &group, info).map(|()| errors))
                .and_then(|mut errors| {
                    // The loops a declaration writes end as those of a body
                    // do (`lang.md` 2.8).
                    let (cx, levels) = ctx.core_mut();
                    for id in &group {
                        errors.extend(recursion::check_former(cx, levels, info, *id)?);
                    }
                    Ok(errors)
                })
        };
        if let (Some(noted), [one]) = (noted, group.as_slice()) {
            let clean = matches!(&outcome, Ok(errors) if errors.is_empty());
            let (ctx, closed, info) = run.passing();
            crate::cache::type_passes_end(ctx, closed, info, *one, noted, clean);
        }
        match outcome {
            Ok(errors) => push(run, errors, None, at, found),
            Err(error) => found.push(Found {
                item: None,
                at,
                what: Refused::Fault(error),
            }),
        }
    }
}

/// Recursion, what may not end, and usage with erasure, over the globals one
/// module declared (`lang.md` 2.8, 1.1 and 1.2).
///
/// # Mirrors
///
/// `lus_kernel::ending::Cycles::of` checks this again: the globals split into
/// cycles of mutual mention (`lang.md` 2.8).
fn globals_of<'r>(run: &mut Elaboration<'_, 'r>, module: &Declared, found: &mut Vec<Found>) {
    let ids: Vec<GlobalId> = (module.globals.0..module.globals.1)
        .map(GlobalId::new)
        .collect();
    if ids.is_empty() {
        return;
    }
    // A piece an earlier run went over from the same sources has the
    // groups it found then.
    let groups = match crate::cache::passes_groups(run.ctx_mut(), module) {
        Some(groups) => groups,
        None => {
            let edges = global_edges(run.ctx(), &ids);
            components(ids.len(), &edges)
                .iter()
                .map(|group| {
                    group
                        .iter()
                        .filter_map(|at| ids.get(*at).copied())
                        .collect()
                })
                .collect()
        }
    };
    for group in &groups {
        one_group(run, group, found);
    }
    crate::cache::passes_piece_done(run.ctx_mut());
    // The passes went over every global and type former of the piece, so
    // the entries of the statements that made them hold all they keep.
    run.keep_passed((module.globals.1, module.type_cons.1));
}

/// The passes of one group, in the order they need each other: what a
/// recursive call is allowed to be, then the table of what may not end and
/// the table of actions, then the count of the uses, which reads both.
fn one_group<'r>(run: &mut Elaboration<'_, 'r>, group: &[GlobalId], found: &mut Vec<Found>) {
    // Bodies an earlier run made, each taken with what the passes found of
    // its group: that is written in place of passing them again.
    let taken: Option<Vec<crate::cache::Taken>> = group
        .iter()
        .map(|global| crate::cache::passes_taken(run.ctx_mut(), *global))
        .collect();
    if let Some(taken) = taken
        && {
            let (ctx, closed) = run.ctx_and_closed();
            crate::cache::passes_recorded(ctx, group, &taken)
                || taken
                    .iter()
                    .all(|taken| crate::cache::passes_hold(ctx, closed, taken, group))
        }
        && {
            let (ctx, info) = run.checking();
            group
                .iter()
                .zip(&taken)
                .all(|(global, taken)| crate::cache::apply_passes(ctx, info, *global, taken))
        }
    {
        crate::cache::passes_group_done(run.ctx_mut(), group, Some(&taken));
        return;
    }
    crate::cache::passes_group_done(run.ctx_mut(), group, None);
    let noted = crate::cache::passes_begin(run.ctx(), group);
    let before = found.len();
    passes_of(run, group, found);
    if let Some(noted) = noted {
        let (ctx, closed) = run.ctx_and_closed();
        crate::cache::passes_end(ctx, closed, group, noted, found.len() == before);
    }
}

/// The passes over one group of globals, a cycle of forward declarations
/// or one definition.
fn passes_of<'r>(run: &mut Elaboration<'_, 'r>, group: &[GlobalId], found: &mut Vec<Found>) {
    let member = group.first().and_then(|id| run.ctx().item_of_global(*id));
    let at = item_loc(run.ctx(), member);
    // Each group is counted apart, as each definition was.
    run.ctx().limit_work();
    let recursive = {
        let (ctx, info) = run.checking();
        let (cx, levels) = ctx.core_mut();
        recursion::check_globals(cx, levels, info, group)
    };
    match recursive {
        Ok(errors) => push(run, errors, member, at, found),
        Err(error) => found.push(Found {
            item: member,
            at,
            what: Refused::Fault(error),
        }),
    }
    // What the optimizer may be told of the binders of each function
    // (`lang.md` 5).
    {
        let (ctx, info) = run.checking();
        let cx = ctx.cx();
        crate::alias::fill_alias(cx.store(), cx.signature(), info, group);
    }
    // The table of the parameters a definition that calls itself and gives
    // a type uses positively, which positivity reads at its calls
    // (`lang.md` 2.4).
    {
        let calls_itself = group.len() > 1
            || global_edges(run.ctx(), group)
                .first()
                .is_some_and(|edges| !edges.is_empty());
        let (ctx, info) = run.checking();
        if let Err(error) = positivity::fill_polarity(ctx.cx(), info, group, calls_itself) {
            found.push(Found {
                item: member,
                at,
                what: Refused::Fault(error),
            });
        }
    }
    {
        let (ctx, info) = run.checking();
        let cx = ctx.cx();
        let filled = fill_may_not_end(cx, group, info);
        if let Err(error) = filled {
            found.push(Found {
                item: member,
                at,
                what: Refused::Fault(error),
            });
        }
    }
    // Which members of the group are actions (rule 6 of `lang.md` 1.3). A
    // cycle is asked as a whole: one member is an action by what another
    // runs.
    {
        let (ctx, info) = run.checking();
        if let Err(error) = fill_actions(ctx.cx_mut(), info, group) {
            found.push(Found {
                item: member,
                at,
                what: Refused::Fault(error),
            });
        }
    }
    // Whether a type holds nothing at runtime is the judgment of `lang.md`
    // 3.3, asked with no cycle of type formers assumed: the formers of the
    // run are all declared by now.
    let no_size = |cx: &mut Cx<'r>,
                   levels: &mut LevelGraph,
                   depth: Lvl,
                   value: &Value<'r>,
                   known: &[Value<'r>]| {
        nosize::no_size(cx, levels, depth, value, &[], known).map(|answer| answer.reason().cloned())
    };
    let counted = {
        let (ctx, info) = run.checking();
        let (cx, levels) = ctx.core_mut();
        erased::check_group(cx, levels, info, group, &no_size)
    };
    match counted {
        Ok(errors) => {
            for (id, errors) in errors {
                let whose = run.ctx().item_of_global(id);
                let here = item_loc(run.ctx(), whose);
                push(run, errors, whose, here, found);
            }
        }
        Err(error) => found.push(Found {
            item: member,
            at,
            what: Refused::Fault(error),
        }),
    }
    // What each member reads or matches on that an instance erases, by
    // its `Type` binders, and the calls that erase it (`lang.md` 5,
    // LUS6008). The kinds of the group are known by now.
    let held = {
        let (ctx, info) = run.checking();
        held::fill_held(ctx.cx_mut(), info, group)
    };
    match held {
        Ok(errors) => {
            for (id, errors) in errors {
                let whose = run.ctx().item_of_global(id);
                let here = item_loc(run.ctx(), whose);
                push(run, errors, whose, here, found);
            }
        }
        Err(error) => found.push(Found {
            item: member,
            at,
            what: Refused::Fault(error),
        }),
    }
}

/// Files the errors of one pass under the definitions they belong to.
/// `whose` and `at` are the definition of the group and its name, which an
/// error that points at no node of its own takes.
fn push<'r>(
    run: &Elaboration<'_, 'r>,
    errors: Vec<CheckError>,
    whose: Option<ItemRef>,
    at: Loc,
    found: &mut Vec<Found>,
) {
    for error in errors {
        let (item, here) = placed(run.ctx(), error.origin, whose, at);
        found.push(Found {
            item,
            at: here,
            what: Refused::Check(error),
        });
    }
}

/// Where a definition writes its name, which is where an error with no place
/// of its own points (`lang.md` section 8).
fn item_loc<'r>(ctx: &Ctx<'_, 'r>, item: Option<ItemRef>) -> Loc {
    let Some(item) = item else {
        return ctx.definition_loc();
    };
    let session = ctx.session();
    let span = session
        .items(item.module)
        .get(item.index as usize)
        .map(|found| found.name.span);
    let file = session.module(item.module).map(|found| found.file);
    match (file, span) {
        (Some(file), Some(span)) => Loc::new(file, span),
        _ => ctx.definition_loc(),
    }
}

/// Where an error of a group of type formers points when it has no place of
/// its own: the first field of the first of them, which is written inside the
/// `type` that declares it.
fn type_loc<'r>(ctx: &Ctx<'_, 'r>, id: Option<TypeConId>) -> Loc {
    let first = id
        .map(|id| field_types(ctx, id))
        .unwrap_or_default()
        .first()
        .copied();
    match first.and_then(|ty| ctx.cx().store().origin(ty)) {
        Some(origin) if !origin.is_checker() => ctx.loc(origin),
        _ => ctx.definition_loc(),
    }
}

// ---- what mentions what ------------------------------------------------------

/// For each global of the module, the globals of the module its body mentions.
pub(crate) fn global_edges<'r>(ctx: &Ctx<'_, 'r>, ids: &[GlobalId]) -> Vec<Vec<usize>> {
    let places: BTreeMap<u32, usize> = ids
        .iter()
        .enumerate()
        .map(|(at, id)| (id.index(), at))
        .collect();
    ids.iter()
        .map(|id| {
            let body = ctx
                .cx()
                .signature()
                .global(*id)
                .and_then(|decl| decl.body());
            let mut out = BTreeSet::new();
            if let Some(body) = body {
                for term in nodes(ctx.cx(), body) {
                    if let Term::Global(other, ..) = term
                        && let Some(at) = places.get(&other.index())
                    {
                        out.insert(*at);
                    }
                }
            }
            out.into_iter().collect()
        })
        .collect()
}

/// For each type former of the module, the type formers of the module that a
/// field of one of its constructors mentions.
///
/// A mention may stand behind a name: a forward declaration `Odd: Type;` is a
/// global with no body while the fields of the other type are elaborated, and
/// only later does that global become the type former. So the walk follows
/// the body of every global of the module it meets, `globals`; a global of
/// another module comes from one this module imports, which cannot name a
/// type former of this one.
fn type_edges<'r>(ctx: &Ctx<'_, 'r>, ids: &[TypeConId], globals: (u32, u32)) -> Vec<Vec<usize>> {
    let places: BTreeMap<u32, usize> = ids
        .iter()
        .enumerate()
        .map(|(at, id)| (id.index(), at))
        .collect();
    ids.iter()
        .map(|id| {
            let mut out = BTreeSet::new();
            for ty in field_types(ctx, *id) {
                for other in type_cons_in(ctx, ty, globals) {
                    if let Some(at) = places.get(&other.index()) {
                        out.insert(*at);
                    }
                }
            }
            out.into_iter().collect()
        })
        .collect()
}

/// The declared type of every field of every constructor of a type former.
fn field_types<'r>(ctx: &Ctx<'_, 'r>, id: TypeConId) -> Vec<TermId> {
    let signature = ctx.cx().signature();
    let Some(decl) = signature.type_con(id) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for ctor in decl.ctors.clone() {
        let Some(ctor) = signature.ctor(ctor) else {
            continue;
        };
        let Some(fields) = ctx.cx().store().telescope(ctor.own_fields) else {
            continue;
        };
        out.extend(fields.iter().map(|binder| binder.ty));
    }
    out
}

/// Every type former a term mentions, through the body of any name it meets
/// among `globals`.
fn type_cons_in<'r>(ctx: &Ctx<'_, 'r>, term: TermId, globals: (u32, u32)) -> BTreeSet<TypeConId> {
    let mut out = BTreeSet::new();
    let mut seen: IdSet<u32> = IdSet::default();
    let mut todo = vec![term];
    while let Some(root) = todo.pop() {
        for node in nodes(ctx.cx(), root) {
            match node {
                Term::TypeCon(id, ..) => {
                    out.insert(id);
                }
                Term::Global(id, ..) => {
                    if !(globals.0..globals.1).contains(&id.index()) || !seen.insert(id.index()) {
                        continue;
                    }
                    if let Some(body) = ctx.cx().signature().global(id).and_then(|decl| decl.body())
                    {
                        todo.push(body);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

/// Whether a term the type former `id` declares holds a local function or a
/// loop: in the type or the default of a binder, or in an index of the
/// result of a constructor.
fn holds_a_fix<'r>(ctx: &Ctx<'_, 'r>, id: TypeConId) -> bool {
    let cx = ctx.cx();
    let (store, signature) = (cx.store(), cx.signature());
    let Some(decl) = signature.type_con(id) else {
        return false;
    };
    let mut roots: Vec<TermId> = Vec::new();
    let mut telescopes = vec![decl.own_params, decl.own_indices];
    for ctor in decl.ctors.iter().filter_map(|ctor| signature.ctor(*ctor)) {
        telescopes.push(ctor.own_fields);
        roots.extend(store.terms(ctor.own_result_indices).iter().copied());
    }
    for telescope in telescopes {
        for binder in store.telescope(telescope).unwrap_or_default() {
            roots.push(binder.ty);
            roots.extend(binder.default.given());
        }
    }
    roots.into_iter().any(|root| {
        nodes(cx, root)
            .iter()
            .any(|term| matches!(term, Term::Fix(_)))
    })
}

/// Every node of a term, each one once. A term is a graph: one subterm stands
/// under many parents, so the walk remembers what it has read. The goal of a
/// decided hole is read too; the default of a binder is not.
fn nodes<'r>(cx: &Cx<'r>, root: TermId) -> Vec<Term> {
    let store = cx.store();
    let mut seen: IdSet<u32> = IdSet::default();
    let mut todo = vec![root];
    let mut out = Vec::new();
    while let Some(id) = todo.pop() {
        if !seen.insert(id.index()) {
            continue;
        }
        let Some(term) = store.term(id) else {
            continue;
        };
        if let Term::Decided(decided) = term
            && let Some(data) = store.decided(decided)
        {
            todo.push(data.goal);
        }
        let parts = children(store, cx.signature(), term).unwrap_or_default();
        todo.extend(
            parts
                .iter()
                .filter(|child| !child.default)
                .map(|child| child.term),
        );
        out.push(term);
    }
    out
}

// ---- from data to a diagnostic -----------------------------------------------

/// One error for each definition, the first in source order, as diagnostics in
/// the order a run reports them (`lang.md` section 8).
fn reported<'r>(run: &mut Elaboration<'_, 'r>, found: Vec<Found>) -> Vec<Diagnostic> {
    let mut kept: Vec<Found> = Vec::new();
    let mut first: BTreeMap<ItemRef, usize> = BTreeMap::new();
    for one in found {
        // A definition that already failed has had its one error.
        if one.item.is_some_and(|item| run.failed(item)) {
            continue;
        }
        // A warning is beside the one error of its definition, not in
        // place of it.
        let Some(item) = one.item.filter(|_| !one.is_warning()) else {
            kept.push(one);
            continue;
        };
        match first.get(&item).copied() {
            Some(at) => {
                let worse = kept
                    .get(at)
                    .is_some_and(|there| before(run.ctx(), &one, there));
                if worse && let Some(slot) = kept.get_mut(at) {
                    *slot = one;
                }
            }
            None => {
                first.insert(item, kept.len());
                kept.push(one);
            }
        }
    }
    // The parts of an async function are made from its plain function, so
    // an error of the plain function is the cause of the same error in a
    // part: the cause is said once (`lang.md` section 8).
    let plains: Vec<ItemRef> = kept
        .iter()
        .filter_map(|one| one.item)
        .filter(|item| crate::machine::is_plain(run.ctx(), *item))
        .collect();
    kept.retain(|one| {
        !one.item.is_some_and(|item| {
            !plains.contains(&item)
                && plains
                    .iter()
                    .any(|plain| crate::machine::same_machine(run.ctx(), item, *plain))
        })
    });
    // A warning with no edit is not reported (`lang.md` 8).
    let mut diags: Vec<Diagnostic> = kept
        .into_iter()
        .map(|one| match one.what {
            Refused::Check(error) => diagnostic(run.ctx_mut(), &error, one.at),
            Refused::Fault(error) => core_error(&error, one.at),
            Refused::Kernel(made) => *made,
        })
        .filter(|made| made.is_error() || !made.edits.is_empty())
        .collect();
    sort(&mut diags, &run.ctx().session().file_order());
    diags
}

/// Whether `one` comes before `other`, two errors of one definition, in
/// the order the checker meets them (`lang.md` section 8). Each pass reads
/// the whole definition, so the errors of two passes go by where they
/// stand, and then by code, so that the same source gives the same bytes.
/// The usage pass meets a value used no time where its scope ends, past
/// the last place the source wrote in it, and its other errors where they
/// stand.
fn before<'r>(ctx: &Ctx<'_, 'r>, one: &Found, other: &Found) -> bool {
    match (usage_met(ctx, one), usage_met(ctx, other)) {
        (Some(first), Some(second)) => first < second,
        _ => order(one) < order(other),
    }
}

/// Where they stand, and then the code.
fn order(one: &Found) -> (u32, u32, u16) {
    let code = match &one.what {
        Refused::Check(error) => error.code.number(),
        Refused::Fault(_) => codes::INTERNAL_ERROR.0,
        Refused::Kernel(made) => made.code.0,
    };
    (one.at.span.start, one.at.span.end, code)
}

/// Where the usage pass met an error of its own, then where it stands.
fn usage_met<'r>(ctx: &Ctx<'_, 'r>, one: &Found) -> Option<(u32, u32, u32)> {
    let Refused::Check(error) = &one.what else {
        return None;
    };
    if error.code != CheckCode::Usage {
        return None;
    }
    let span = one.at.span;
    let met = match error.scope {
        Some(scope) => furthest(ctx, scope, one.at).max(span.end),
        None => span.start,
    };
    Some((met, span.start, span.end))
}

/// Where the last place the source wrote in `term` ends, in the file of
/// `at`, or `ghost` when it wrote none there. A node that stands in two places
/// is read once.
fn furthest<'r>(ctx: &Ctx<'_, 'r>, term: TermId, at: Loc) -> u32 {
    let store = ctx.cx().store();
    let signature = ctx.cx().signature();
    let mut seen: IdSet<TermId> = IdSet::default();
    let mut stack = vec![term];
    let mut end = 0;
    while let Some(next) = stack.pop() {
        if !seen.insert(next) {
            continue;
        }
        if let Some(origin) = store.origin(next)
            && !origin.is_checker()
        {
            let loc = ctx.loc(origin);
            if loc.file == at.file {
                end = end.max(loc.span.end);
            }
        }
        let Some(node) = store.term(next) else {
            continue;
        };
        let Ok(children) = lus_term::children::children(store, signature, node) else {
            continue;
        };
        stack.extend(children.iter().map(|child| child.term));
    }
    end
}

/// One error of a pass as a reader sees it: its place, its message, what its
/// row of `lang.md` section 8 says it shows, and every other place it points
/// at.
fn diagnostic<'r>(ctx: &mut Ctx<'_, 'r>, error: &CheckError, loc: Loc) -> Diagnostic {
    let names = names_around(ctx, error);
    let mut made = Diagnostic::new(code_of(error.code), loc, message(ctx, error, &names));
    // A future used no time is a call of an async function that ran
    // nothing: the error says what to do with it (`lang.md` 2.5).
    let future = error.data.iter().any(|(key, _)| *key == "future");
    for (key, datum) in &error.data {
        if *key == "future" {
            continue;
        }
        let text = match (key, datum) {
            (&"call" | &"occurrence", Datum::Term(term)) => {
                as_written(ctx, *term).unwrap_or_else(|| shown(ctx, datum, &names))
            }
            _ => shown(ctx, datum, &names),
        };
        made = made.with_data(key, Data::Str(text));
    }
    for (origin, what) in &error.related {
        // A related place with no node of its own points where the error does.
        let at = match origin.is_checker() {
            true => loc,
            false => ctx.loc(*origin),
        };
        made = made.with_note(at, (*what).to_string());
    }
    for note in &error.notes {
        made = made.with_note(loc, (*note).to_string());
    }
    // A mark missing is one of two spellings, a warning: `ghost function`
    // whose result erases it already loses the `ghost`, and a binder of a
    // `ghost function` used once takes one, as it is held anyway (`lang.md`
    // 1.2).
    if error.code == CheckCode::MarkMissing {
        made = made.as_warning();
        let source = ctx.session().sources.text(loc.file);
        let at = loc.span.start as usize;
        let binder = error.data.iter().any(|(key, _)| *key == "binder");
        if binder {
            let here = lus_diag::span::Span::empty(loc.span.start);
            made = made.with_edit(Loc::new(loc.file, here), "ghost ");
        } else if source
            .get(at..)
            .is_some_and(|text| text.starts_with("ghost function"))
        {
            let word = lus_diag::span::Span::new(loc.span.start, loc.span.start.saturating_add(6));
            made = made.with_edit(Loc::new(loc.file, word), "");
        }
    }
    if future {
        made = made
            .with_data(
                "why",
                Data::str(
                    "calling an async function runs nothing; the work starts where the future is awaited or given to a driver",
                ),
            )
            .with_data("fix", Data::str("`x = fut.await;`, or `driver.spawn(fut, ...)`"));
    }
    made
}

/// A term as the source writes it, with every run of blanks read as one
/// space and no comment: a call or a name the elaborator made from the text
/// at its place. Nothing when the checker made it and it has no place.
///
/// A recursion the checker gave a fuel takes one argument more at each call,
/// and the fuel is no part of the program (`lang.md` 2.8 and 2.14): a call
/// printed from its term would show it, and the text never does.
fn as_written<'r>(ctx: &Ctx<'_, 'r>, term: TermId) -> Option<String> {
    let origin = ctx.cx().store().origin(term)?;
    if origin.is_checker() {
        return None;
    }
    let loc = ctx.loc(origin);
    let text = ctx.session().sources.text(loc.file);
    let slice = text.get(loc.span.start as usize..loc.span.end as usize)?;
    // A comment inside a call written on many lines is no part of it.
    let words: Vec<&str> = slice
        .lines()
        .flat_map(|line| line.split("//").next().unwrap_or("").split_whitespace())
        .collect();
    if words.is_empty() {
        return None;
    }
    Some(words.join(" "))
}

/// The code of `lus_diag` for a row of the table the passes use.
fn code_of(code: CheckCode) -> Code {
    match code {
        CheckCode::MarkMissing | CheckCode::ChosenOnNoDefinition => codes::PREFIX_DOES_NOT_FIT,
        CheckCode::Usage => codes::USAGE_DOES_NOT_MATCH,
        CheckCode::ErasedDefinitionAtRuntime => codes::ERASED_DEFINITION_USED_AT_RUNTIME,
        CheckCode::RuntimeMatchOnErased => codes::RUNTIME_MATCH_ON_ERASED_VALUE,
        CheckCode::CapturesARuntimeVariable => codes::CAPTURES_A_RUNTIME_VARIABLE,
        CheckCode::CellNotFull => codes::CELL_NOT_FULL,
        CheckCode::CellCannotDie => codes::CELL_CANNOT_DIE,
        CheckCode::ActionNotInCode => codes::ACTION_WHERE_NOTHING_IS_COUNTED,
        CheckCode::OpenedOutsideItsModule => codes::OPENED_OUTSIDE_ITS_MODULE,
        CheckCode::MoreThanOneInstruction => {
            codes::MORE_THAN_ONE_INSTRUCTION_UNDER_AN_ATOMIC_INVARIANT
        }
        CheckCode::CapturesAFact => codes::CAPTURES_A_FACT_NOT_OBJECTIVE,
        CheckCode::NotOfSequentialInvariant => codes::NOT_AN_INSTRUCTION_OF_A_SEQUENTIAL_INVARIANT,
        CheckCode::OrderNotAdmitted => codes::ORDER_NOT_ADMITTED,
        // The elaborator refuses these itself, before the passes run, and
        // the core reads the same forms: a pass that refuses one found the
        // elaborator and the core apart, a defect of the compiler.
        CheckCode::NoPlace | CheckCode::ContentDiffers | CheckCode::AccessNotWhole => {
            codes::INTERNAL_ERROR
        }
        CheckCode::NotStructural => codes::RECURSION_NOT_STRUCTURAL,
        CheckCode::NotInTailPosition => codes::LOOP_NAME_NOT_IN_TAIL_POSITION,
        CheckCode::MayNotEndInErasedPosition => codes::MAY_NOT_END_IN_ERASED_POSITION,
        CheckCode::NotStrictlyPositive => codes::TYPE_NOT_STRICTLY_POSITIVE,
        CheckCode::HandlesAValueWithASize => codes::ZERO_FUNCTION_HANDLES_A_VALUE_WITH_A_SIZE,
        CheckCode::GrowsAlongACycle => codes::INSTANCE_GROWS_ALONG_A_CYCLE,
        CheckCode::ErasedAtInstance => codes::ERASED_AT_AN_INSTANCE,
    }
}

/// The one line an error says, after the title of its row. The title of
/// LUS4001 writes `name` for the path, so that error says which path it is
/// about and what did not fit. LUS6001 says which binder has a size and why.
/// LUS4021 says what is called, and LUS2018 of a pass which binder of a
/// `ghost function` is used once. The other rows say the whole of it already, so
/// their data and their notes are all there is to add.
fn message<'r>(ctx: &Ctx<'_, 'r>, error: &CheckError, names: &[Name]) -> String {
    let value = |key: &str| {
        error
            .data
            .iter()
            .find(|(found, _)| *found == key)
            .map(|(_, datum)| shown_plainly(ctx, datum, names))
    };
    if error.code == CheckCode::HandlesAValueWithASize {
        let why = value("reason").unwrap_or_default();
        return match value("parameter") {
            Some(name) => format!("the parameter `{name}` has a size: {why}"),
            None => format!("the result has a size: {why}"),
        };
    }
    // The binder given and the one it grows from, each with its definition
    // (`lang.md` 2.15); the related places are the calls that bring it back.
    if error.code == CheckCode::GrowsAlongACycle {
        let (binder, callee) = (value("binder"), value("callee"));
        let (from, caller) = (value("from"), value("caller"));
        let (binder, callee) = (binder.unwrap_or_default(), callee.unwrap_or_default());
        if value("kept").is_some() {
            return format!(
                "this call gives `{binder}` another value than its own: the function the checker makes of the body of `{callee}`, to infer its measure, passes each key and each type on unchanged"
            );
        }
        let (from, caller) = (from.unwrap_or_default(), caller.unwrap_or_default());
        return if (&binder, &callee) == (&from, &caller) {
            format!(
                "this call gives `{binder}` of `{callee}` an argument that grows from `{binder}` itself: each turn would ask for a new instance"
            )
        } else {
            format!(
                "this call gives `{binder}` of `{callee}` an argument that grows from `{from}` of `{caller}`, and the calls of the cycle give `{binder}` of `{callee}` back to `{from}` of `{caller}`: each turn would ask for a new instance"
            )
        };
    }
    // The callee, the type of class `ghost` the call gives and the binder it
    // gives it to; the related place is the read (`lang.md` 5).
    if error.code == CheckCode::ErasedAtInstance {
        let callee = value("definition").unwrap_or_default();
        let binder = value("binder").unwrap_or_else(|| "_".to_string());
        let used = match error.related.first() {
            Some((_, "the match")) => "matches on",
            _ => "reads",
        };
        return format!(
            "this call of `{callee}` erases what it {used}: give `{binder}` the class `free` or `linear`, or match on a type with a tag"
        );
    }
    // The call is named by what it calls, and the note says where it stands
    // (rule 6 of `lang.md` 1.3).
    if error.code == CheckCode::ActionNotInCode {
        if let Some(key) = value("key") {
            return format!(
                "the key `{key}` is given an action that its type does not show: a call through `{key}` is a term in the body"
            );
        }
        if let Some(binder) = value("binder") {
            return format!(
                "what is given to `{binder}` holds an action, or a function value that is not known, and the type of the callee calls through `{binder}`"
            );
        }
        return match value("definition") {
            Some(name) => format!("a call of `{name}`, which is no term"),
            None => "a call through a function value that is not known".to_string(),
        };
    }
    // The fact is of the thread that holds it, and a function value is the
    // same for every thread (`lang.md` 2.5).
    if error.code == CheckCode::CapturesAFact {
        let name = value("variable").unwrap_or_default();
        let field = match value("field") {
            Some(path) => format!(", in the field `{path}`"),
            None => String::new(),
        };
        return match (value("objective").as_deref(), value("part")) {
            (Some("no"), Some(part)) => format!(
                "`{name}` is a fact of the thread that holds it: its type holds `{part}`{field}: the lambda takes it as a binder, and its caller gives it"
            ),
            (Some("no"), None) => format!(
                "`{name}` is a fact of the thread that holds it: the lambda takes it as a binder, and its caller gives it"
            ),
            (_, Some(part)) => format!(
                "nothing says that `{part}`{field}, in the type of `{name}`, is objective: the lambda takes `{name}` as a binder, or a fact `Objective` of that type is in scope"
            ),
            (_, None) => format!(
                "nothing says that the type of `{name}` is objective: the lambda takes it as a binder, or a fact `Objective` of its type is in scope"
            ),
        };
    }
    // The title says the rule, and the message what broke it (`lang.md`
    // 4.8).
    if matches!(
        error.code,
        CheckCode::MoreThanOneInstruction | CheckCode::NotOfSequentialInvariant
    ) {
        return value("statement").unwrap_or_default();
    }
    // An order is named with what its instruction admits, as the
    // elaborator's own LUS4026 names it (`lang.md` 4.10).
    if error.code == CheckCode::OrderNotAdmitted {
        let (instruction, key) = (value("instruction"), value("key"));
        let (admitted, order) = (value("admitted").unwrap_or_default(), value("order"));
        let admitted = match admitted.rsplit_once(", ") {
            Some((rest, last)) => format!("{rest} or {last}"),
            None => admitted,
        };
        return format!(
            "`{}` takes `{}` at {admitted}, and this call gives `{}`",
            instruction.unwrap_or_default(),
            key.unwrap_or_default(),
            order.unwrap_or_default()
        );
    }
    // A cell of static memory does not end, so what it holds at the `}` of
    // `main` stays there: a value used once would be dropped (`lang.md`
    // 4.2), as one in the cell of a local would at its `}`.
    if error.code == CheckCode::CellCannotDie {
        let cell = value("cell").unwrap_or_default();
        return format!(
            "`{cell}` holds a value used once at the `}}` of `main`: a cell of static memory ends `main` empty, or holding a value of class `free`"
        );
    }
    // A prefix that does not fit says why, as the elaborator's own do.
    if error.code == CheckCode::ChosenOnNoDefinition {
        return value("reason").unwrap_or_default();
    }
    if error.code == CheckCode::MarkMissing {
        return match (value("binder"), value("class")) {
            (Some(name), Some(class)) => {
                format!("`{name}` is of class `{class}` in a `ghost function`")
            }
            _ => "this function is erased with no `ghost`".to_string(),
        };
    }
    if error.code != CheckCode::Usage {
        return String::new();
    }
    let Some(path) = value("path") else {
        return String::new();
    };
    // A token that no name reaches is written as the call that gave it. It
    // has no binder a reader could look at, so the message says what it is
    // and where it has to go (`lang.md` 2.7).
    let nameless = error.data.iter().any(|(key, datum)| {
        *key == "path" && matches!(datum, Datum::Path(name, _) if !is_written_name(ctx, *name))
    }) && error
        .data
        .iter()
        .any(|(key, datum)| *key == "mark" && matches!(datum, Datum::Mark(Mark::Tracked)));
    if error.data.iter().any(|(key, _)| *key == "future") {
        return format!("`{path}` is a future that was never awaited or spawned");
    }
    match (value("count"), value("mark")) {
        (Some(count), Some(_)) if nameless => format!(
            "`{path}` is a token that has no name, and it is used {count}: a token is used once, by a call that finds it or in the result of the function"
        ),
        (Some(count), Some(mark)) => {
            format!("`{path}` is used {count}, and its binder says `{mark}`")
        }
        _ => format!("`{path}`"),
    }
}

/// Whether a name is one a program writes: an identifier. A binding the
/// checker made is written as the text of what it holds, a call or a path,
/// which is none.
fn is_written_name<'r>(ctx: &Ctx<'_, 'r>, name: Name) -> bool {
    let text = ctx.text_of(name);
    text != "_"
        && !text.is_empty()
        && text
            .chars()
            .all(|found| found.is_alphanumeric() || found == '_')
}

/// One thing an error shows, as text. A term is written under the names of
/// the binders it stands under, so that a reader sees the names the source
/// wrote and not `#0`.
fn shown<'r>(ctx: &mut Ctx<'_, 'r>, datum: &Datum, names: &[Name]) -> String {
    match datum {
        Datum::Term(term) => ctx.print_with(*term, names, Ctx::message()),
        other => shown_plainly(ctx, other, names),
    }
}

/// The binders in scope where an error stands, outermost first.
///
/// A pass hands over a term of the middle of a definition, whose variables are
/// indices into that scope. Only the elaborator knows the names, so the walk
/// is here: it goes down the body of the definition the error belongs to,
/// carrying the names it opens, until it reaches a term that the error shows.
/// Nothing when the error shows no term, or when the term is not found, and
/// the term then prints its variables by number.
///
/// The term is looked for by the identity of its node, and one node may
/// stand in two places under other binders. The terms one error holds are
/// nested in one another, so they stand under one scope, and the error says
/// how deep it is when the pass knows: the place at that depth is taken,
/// and else the first place in the order of the walk.
fn names_around<'r>(ctx: &Ctx<'_, 'r>, error: &CheckError) -> Vec<Name> {
    let terms: Vec<TermId> = error
        .data
        .iter()
        .filter_map(|(_, datum)| match datum {
            Datum::Term(term) | Datum::Local(term, _) => Some(*term),
            _ => None,
        })
        .collect();
    if terms.is_empty() {
        return Vec::new();
    }
    let wanted = Wanted {
        terms: &terms,
        under: error.under,
    };
    // An error that stands at the name of a declaration has no node of its
    // own, and the places it points at say which definition it is about.
    let origins = std::iter::once(error.origin).chain(error.related.iter().map(|(at, _)| *at));
    let Some(global) = origins
        .filter_map(|origin| ctx.definition_of_origin(origin))
        .find_map(|found| found.global.or_else(|| ctx.global_of_item(found.item)))
    else {
        return Vec::new();
    };
    let Some(decl) = ctx.cx().signature().global(global).copied() else {
        return Vec::new();
    };
    // A term of the declared type stands under the binders before it, as a
    // parameter of an `axiom` does, and the type is walked for it the same
    // way as the body.
    let mut found = Place::default();
    for root in [decl.body(), Some(decl.ty)].into_iter().flatten() {
        let mut scope = Vec::new();
        if in_scope(ctx, root, &wanted, &mut scope, &mut found, 0) {
            return found.exact;
        }
    }
    found.first.unwrap_or_default()
}

/// The terms an error shows, and how many binders they stand under when
/// the pass knows.
struct Wanted<'a> {
    terms: &'a [TermId],
    under: Option<u32>,
}

/// The scope of the place a term an error shows was found at: the place at
/// the depth the error gives, and the first place met at any depth.
#[derive(Default)]
struct Place {
    exact: Vec<Name>,
    first: Option<Vec<Name>>,
}

/// Walks a term for one of `wanted`, carrying the names of the binders it
/// stands under. True once one is found, with `found` holding that scope.
fn in_scope<'r>(
    ctx: &Ctx<'_, 'r>,
    term: TermId,
    wanted: &Wanted<'_>,
    scope: &mut Vec<Name>,
    found: &mut Place,
    depth: u32,
) -> bool {
    if depth >= lus_term::error::MAX_DEPTH {
        return false;
    }
    if wanted.terms.contains(&term) {
        if wanted
            .under
            .is_none_or(|depth| depth as usize == scope.len())
        {
            found.exact.clone_from(scope);
            return true;
        }
        if found.first.is_none() {
            found.first = Some(scope.clone());
        }
    }
    let next = depth.saturating_add(1);
    let store = ctx.cx().store();
    let Some(node) = store.term(term) else {
        return false;
    };
    let mut under = |scope: &mut Vec<Name>, parts: &[TermId], added: &[Name]| {
        let mark = scope.len();
        scope.extend_from_slice(added);
        let hit = parts
            .iter()
            .any(|part| in_scope(ctx, *part, wanted, scope, found, next));
        scope.truncate(mark);
        hit
    };
    match node {
        Term::Pi(telescope, body, _) | Term::Lam(telescope, body) => {
            telescope_scope(ctx, telescope, Some(body), wanted, scope, found, next)
        }
        // The second part of a tuple type is the name it gives itself, not a
        // body: its binders are the whole of it (`lang.md` 2.13).
        Term::TupleTy(telescope, _) => {
            telescope_scope(ctx, telescope, None, wanted, scope, found, next)
        }
        Term::Let(id) => match store.let_data(id) {
            Some(data) => {
                under(scope, &[data.ty, data.value], &[])
                    || under(scope, &[data.body], &[data.name])
            }
            None => false,
        },
        Term::Match(id) => match_scope(ctx, id, wanted, scope, found, next),
        Term::Fix(id) => match store.fix_data(id) {
            Some(data) => {
                let names = binder_names(ctx, data.telescope);
                let mut inner = names.clone();
                // The body stands under the binders and then the name itself
                // (`lang.md` 2.5).
                inner.push(data.name);
                under(scope, &[data.result], &names) || under(scope, &[data.body], &inner)
            }
            None => false,
        },
        // Every other node binds nothing, so its parts stand under the scope
        // of the node: the general walk of the core gives them, the elements
        // of an array or a list and the parts of a `constant` or a form among
        // them.
        other => match lus_term::children::children(store, ctx.cx().signature(), other) {
            Ok(children) => {
                let parts: Vec<TermId> = children.iter().map(|child| child.term).collect();
                under(scope, &parts, &[])
            }
            Err(_) => false,
        },
    }
}

/// The binders of a telescope and then what stands under them, which is what
/// a `Pi` and a `Lam` are. A tuple type has the binders and nothing else.
fn telescope_scope<'r>(
    ctx: &Ctx<'_, 'r>,
    telescope: TelescopeId,
    body: Option<TermId>,
    wanted: &Wanted<'_>,
    scope: &mut Vec<Name>,
    found: &mut Place,
    depth: u32,
) -> bool {
    let mark = scope.len();
    let binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .map(<[_]>::to_vec)
        .unwrap_or_default();
    let mut hit = false;
    for binder in &binders {
        hit = hit || in_scope(ctx, binder.ty, wanted, scope, found, depth);
        scope.push(binder.name);
    }
    if let Some(body) = body {
        hit = hit || in_scope(ctx, body, wanted, scope, found, depth);
    }
    scope.truncate(mark);
    hit
}

/// The parts of a `match`: the scrutinee and the motive, and each branch under
/// the fields it binds and then its hypotheses.
fn match_scope<'r>(
    ctx: &Ctx<'_, 'r>,
    id: lus_term::ids::MatchId,
    wanted: &Wanted<'_>,
    scope: &mut Vec<Name>,
    found: &mut Place,
    depth: u32,
) -> bool {
    let Some(data) = ctx.cx().store().match_data(id) else {
        return false;
    };
    if in_scope(ctx, data.scrutinee, wanted, scope, found, depth) {
        return true;
    }
    let mark = scope.len();
    scope.push(data.motive_name);
    let mut hit = in_scope(ctx, data.motive, wanted, scope, found, depth);
    scope.truncate(mark);
    for branch in ctx.cx().store().branches(data.branches).to_vec() {
        if hit {
            break;
        }
        scope.extend(field_names(ctx, &branch));
        // The hypotheses stand under the fields, and the body under both
        // (`lang.md` 2.6).
        hit = telescope_scope(
            ctx,
            branch.hypotheses,
            Some(branch.body),
            wanted,
            scope,
            found,
            depth,
        );
        scope.truncate(mark);
    }
    // The catch-all stands under no binder (`lang.md` 2.6).
    match data.default {
        Some(body) if !hit => in_scope(ctx, body, wanted, scope, found, depth),
        _ => hit,
    }
}

/// The names of the binders of a telescope, in order.
fn binder_names<'r>(ctx: &Ctx<'_, 'r>, telescope: TelescopeId) -> Vec<Name> {
    ctx.cx()
        .store()
        .telescope(telescope)
        .map(|binders| binders.iter().map(|binder| binder.name).collect())
        .unwrap_or_default()
}

/// The names a branch binds: what its pattern wrote, and the declared name of
/// every field it left out (`lang.md` 2.6).
fn field_names<'r>(ctx: &Ctx<'_, 'r>, branch: &BranchData) -> Vec<Name> {
    let store = ctx.cx().store();
    let written = store.names(branch.names).to_vec();
    let Some(ctor) = branch.ctor else {
        return written;
    };
    let Some(decl) = ctx.cx().signature().ctor(ctor) else {
        return written;
    };
    let declared = binder_names(ctx, decl.own_fields);
    declared
        .iter()
        .enumerate()
        .map(|(at, name)| written.get(at).copied().unwrap_or(*name))
        .collect()
}

/// The same for everything but a term, which needs the printer. A local is
/// named by `names`, the names in scope where the error stands.
fn shown_plainly<'r>(ctx: &Ctx<'_, 'r>, datum: &Datum, names: &[Name]) -> String {
    match datum {
        Datum::Text(words) => (*words).to_string(),
        Datum::Count(count) => count.to_string(),
        Datum::Mark(mark) => mark_text(*mark).to_string(),
        Datum::Name(name) => ctx.text_of(*name),
        Datum::Path(name, fields) => {
            let mut out = ctx.text_of(*name);
            for field in fields {
                out.push('.');
                out.push_str(&ctx.text_of(*field));
            }
            out
        }
        Datum::Global(id) => global_text(ctx, *id),
        Datum::TypeCon(id) => match ctx.cx().signature().type_con(*id) {
            Some(decl) => ctx.text_of(decl.name),
            None => String::new(),
        },
        Datum::Term(_) => String::new(),
        Datum::Local(_, level) => names
            .get(*level as usize)
            .map(|name| ctx.text_of(*name))
            .unwrap_or_default(),
        Datum::Size(reason) => {
            crate::holes::why_it_has_a_size(ctx.cx(), &|name| ctx.text_of(name), reason)
        }
    }
}

/// A mark as an error writes it. The erased one is written `ghost`: the source
/// writes it by leaving it out (`lang.md` 1.1), and a message that said
/// nothing there would read as a mark that is missing.
fn mark_text(mark: Mark) -> &'static str {
    match mark {
        Mark::Erased => "ghost",
        Mark::One => "linear",
        Mark::Many => "free",
        Mark::Tracked => "tracked",
    }
}

/// The name of a definition.
fn global_text<'r>(ctx: &Ctx<'_, 'r>, id: GlobalId) -> String {
    match ctx.cx().signature().global(id) {
        Some(decl) => ctx.text_of(decl.name),
        None => String::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A refusal the elaborator gives before the passes is a defect of the
    /// compiler when a pass gives it: LUS9003, never a panic.
    #[test]
    fn a_refusal_the_elaborator_gives_first_is_a_defect_in_a_pass() {
        for code in [
            CheckCode::NoPlace,
            CheckCode::ContentDiffers,
            CheckCode::AccessNotWhole,
        ] {
            assert_eq!(code_of(code), codes::INTERNAL_ERROR);
        }
    }
}
