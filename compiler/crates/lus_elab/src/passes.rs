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
use lus_core::check::{
    CheckCode, CheckError, CheckInfo, Datum, erased, nosize, positivity, recursion,
};
use lus_core::children::{Child, push_children};
use lus_core::components::components;
use lus_core::error::CoreError;
use lus_core::eval::Cx;
use lus_core::ids::{GlobalId, Lvl, Mark, Name, Origin, TelescopeId, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::meta::MetaStore;
use lus_core::print::PrintOptions;
use lus_core::region::Region;
use lus_core::signature::{GlobalKind, Signature};
use lus_core::store::{StoreAdded, TermStore};
use lus_core::term::{BranchData, Term};
use lus_core::value::Value;
use lus_diag::codes::{self, Code};
use lus_diag::diagnostic::{Data, Diagnostic, sort};
use lus_diag::span::Loc;

use crate::ctx::{Ctx, WORK_OF_A_DEFINITION};
use crate::error::core_error;
use crate::items::ItemRef;
use crate::top::{Declared, Elaboration};

/// Runs every pass over the core on what the elaborator built, and gives the
/// errors in the order a run reports them. What the passes inferred stays in
/// the run, where the dump reads it.
pub fn run(run: &mut Elaboration) -> Vec<Diagnostic> {
    finish(run, Passed::default())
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
    /// True once the table of actions refused to fill for a piece handed
    /// over ([`hand`]): what the passes beside found is not taken then.
    faulted: bool,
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
pub fn part(
    run: &mut Elaboration,
    passed: &mut Passed,
    part: &Declared,
    whole: bool,
) -> Option<Declared> {
    if !closed(run, passed, part, whole) {
        return None;
    }
    piece(run, passed, part)
}

/// Whether `part` is closed, after `passed` forgot what a run made again
/// from the start passed.
fn closed(run: &Elaboration, passed: &mut Passed, part: &Declared, whole: bool) -> bool {
    let at = (run.declared().len(), part.globals.1);
    if at < passed.at {
        *passed = Passed::default();
    }
    passed.at = at;
    whole || !waits(run, part)
}

/// A closed piece handed to the passes that run beside the elaborator
/// ([`Beside`]), with what they read of the run besides the terms.
pub struct Handed {
    /// The piece.
    pub piece: Declared,
    /// The signature before the actions of the piece were filled.
    signature: Signature,
    /// How many universe levels the run held.
    levels: u32,
    /// The groups of the globals of the piece, callees first, each with
    /// whether each member is an action once its group was filled.
    groups: Vec<(Vec<GlobalId>, Vec<bool>)>,
}

/// What [`part`] does for a run whose passes run beside the elaborator. The
/// elaborator reads back one thing the passes write before the run ends:
/// the table of actions, since evaluation never unfolds a call of an
/// action (rule 6 of `lang.md` 1.3). So each group of the piece has it
/// filled here as a whole, callees first, as [`one_group`] fills it, and
/// the rest is handed over: the other tables are read after the run, and
/// what the passes refuse is reported at its end. Only here can a refusal
/// be placed, so a run where the passes beside refuse anything runs them
/// again here at the end ([`finish_beside`]).
pub fn hand(
    run: &mut Elaboration,
    passed: &mut Passed,
    part: &Declared,
    whole: bool,
) -> Option<Handed> {
    if !closed(run, passed, part, whole) {
        return None;
    }
    let piece = unpassed(passed, part)?;
    let signature = run.ctx().cx().signature().clone();
    let levels = run.ctx().levels().level_count();
    let ids: Vec<GlobalId> = (piece.globals.0..piece.globals.1)
        .map(GlobalId::new)
        .collect();
    let groups = global_groups(run.ctx().cx(), &ids);
    let mut filled = Vec::with_capacity(groups.len());
    for group in groups {
        run.ctx().limit_work();
        if fill_actions(run.ctx_mut().cx_mut(), &group).is_err() {
            passed.faulted = true;
        }
        let signature = run.ctx().cx().signature();
        let actions = group.iter().map(|id| signature.is_action(*id)).collect();
        filled.push((group, actions));
    }
    run.ctx().free_work();
    passed.globals = piece.globals.1;
    passed.type_cons = piece.type_cons.1;
    Some(Handed {
        piece,
        signature,
        levels,
        groups: filled,
    })
}

/// Ends the passes of a run whose pieces were handed over ([`hand`]).
/// `beside` is what the passes beside gave over every piece handed, when
/// they refused nothing: the run takes those tables, and the pieces left
/// are passed here. Otherwise every pass runs again here from the start,
/// which is the one place a refusal can be placed: the errors are those of
/// [`run`].
pub fn finish_beside(
    elaboration: &mut Elaboration,
    passed: Passed,
    beside: Option<CheckInfo>,
) -> Vec<Diagnostic> {
    match beside {
        Some(info) if !passed.faulted => {
            *elaboration.checking().1 = info;
            finish(elaboration, passed)
        }
        _ => {
            *elaboration.checking().1 = CheckInfo::default();
            run(elaboration)
        }
    }
}

/// Runs the passes over the modules left, and gives every error they found
/// in the order a run reports them.
pub fn finish(run: &mut Elaboration, passed: Passed) -> Vec<Diagnostic> {
    let mut passed = passed;
    let declared: Vec<Declared> = run.declared().to_vec();
    for module in &declared {
        let _ = piece(run, &mut passed, module);
    }
    reported(run, passed.found)
}

/// Whether a definition of `part` waits for its body: a forward declaration
/// whose definition comes later.
fn waits(run: &Elaboration, part: &Declared) -> bool {
    let signature = run.ctx().cx().signature();
    (part.globals.0..part.globals.1).any(|at| {
        signature
            .global(GlobalId::new(at))
            .is_some_and(|decl| decl.kind == GlobalKind::Def && decl.body.is_none())
    })
}

/// What `part` holds below its ends and above what was passed, or `None`
/// when it holds nothing new.
fn unpassed(passed: &Passed, part: &Declared) -> Option<Declared> {
    let piece = Declared {
        module: part.module,
        globals: (passed.globals.max(part.globals.0), part.globals.1),
        type_cons: (passed.type_cons.max(part.type_cons.0), part.type_cons.1),
    };
    let empty = piece.globals.0 >= piece.globals.1 && piece.type_cons.0 >= piece.type_cons.1;
    (!empty).then_some(piece)
}

/// The passes over what `part` holds below its ends and above what was
/// passed, and that piece, or `None` when it holds nothing new.
fn piece(run: &mut Elaboration, passed: &mut Passed, part: &Declared) -> Option<Declared> {
    let piece = unpassed(passed, part)?;
    let levels = run.ctx().levels().mark();
    types_of(run, &piece, &mut passed.found);
    globals_of(run, &piece, &mut passed.found);
    run.ctx_mut().levels_mut().rewind(levels);
    run.ctx().free_work();
    passed.globals = piece.globals.1;
    passed.type_cons = piece.type_cons.1;
    Some(piece)
}

// ---- the passes beside the elaborator ----------------------------------------

/// The passes over the core, run on a thread beside the elaborator, on a
/// whole copy of its store that each piece brings up to date
/// ([`TermStore::added_since`]). They run each piece as [`piece`] would,
/// over the same terms under the same ids, with the signature as it stood
/// before the actions of the piece were filled, and fill the same tables.
/// What they cannot do is place a refusal, which needs the run: so they
/// only say whether they refused anything, and stop at the first piece
/// they did.
///
/// The copy holds no unknown: the core of a finished definition holds
/// none. What the passes add to the copy is taken back after each piece,
/// so the next piece lands under the ids it has in the run.
pub struct Beside {
    store: TermStore,
    info: CheckInfo,
    clean: bool,
}

impl Default for Beside {
    fn default() -> Self {
        Beside {
            store: TermStore::default(),
            info: CheckInfo::default(),
            clean: true,
        }
    }
}

impl Beside {
    /// The passes of one piece, after the terms the run added since the
    /// piece before. False once the passes refused anything, or the copy
    /// could not catch up: what they found is then not taken. The values
    /// of one piece are made in a region of their own, dropped with it.
    ///
    /// # Called by
    ///
    /// `lus_cli::pipeline`, on the thread of the passes.
    pub fn piece(&mut self, added: StoreAdded, handed: Handed) -> bool {
        if !self.clean {
            return false;
        }
        let Handed {
            piece,
            signature,
            levels,
            groups,
        } = handed;
        if !self.store.catch_up(added) {
            self.clean = false;
            return false;
        }
        let mark = self.store.mark();
        let held = self.store.let_and_fix_counts();
        let region = Region::new();
        let store = std::mem::take(&mut self.store);
        let mut cx = Cx::new(&region, store, signature, MetaStore::default());
        let mut levels = LevelGraph::with_levels(levels);
        let clean = self.types(&cx, &piece) && self.globals(&mut cx, &groups, &mut levels);
        let (mut store, _, _) = cx.into_parts();
        store.rewind(mark);
        self.store = store;
        // A table keyed by a node the passes made would name another node
        // once the run makes it.
        let named = self.info.let_marks.len() <= held.0 && self.info.loop_marks.len() <= held.1;
        self.clean = clean && named;
        self.clean
    }

    /// The store as the run left it at the last piece.
    pub fn store_mut(&mut self) -> &mut TermStore {
        &mut self.store
    }

    /// The tables the passes filled so far.
    pub fn info(&self) -> &CheckInfo {
        &self.info
    }

    /// The tables, when the passes refused nothing.
    pub fn finish(self) -> Option<CheckInfo> {
        self.clean.then_some(self.info)
    }

    /// The groups of type formers, as [`types_of`] runs them.
    fn types(&mut self, cx: &Cx<'_>, piece: &Declared) -> bool {
        let ids: Vec<TypeConId> = (piece.type_cons.0..piece.type_cons.1)
            .map(TypeConId::new)
            .collect();
        for group in type_groups(cx, &ids) {
            cx.set_work(WORK_OF_A_DEFINITION);
            match type_passes(cx, &mut self.info, &group) {
                Ok(errors) if errors.is_empty() => {}
                _ => return false,
            }
        }
        true
    }

    /// The groups of globals, as [`one_group`] runs them, each with the
    /// actions the run filled for it, which the passes here fill again and
    /// compare.
    fn globals(
        &mut self,
        cx: &mut Cx<'_>,
        groups: &[(Vec<GlobalId>, Vec<bool>)],
        levels: &mut LevelGraph,
    ) -> bool {
        for (group, actions) in groups {
            cx.set_work(WORK_OF_A_DEFINITION);
            let outcome = group_passes(cx, levels, &mut self.info, group);
            let signature = cx.signature();
            let same = group
                .iter()
                .zip(actions)
                .all(|(id, action)| signature.is_action(*id) == *action);
            if !same || !outcome.clean() {
                return false;
            }
        }
        true
    }
}

/// What the passes of one group of globals gave, pass by pass.
struct Outcome {
    recursive: Result<Vec<CheckError>, CoreError>,
    ends: Result<(), CoreError>,
    actions: Result<(), CoreError>,
    counted: Result<Vec<(GlobalId, Vec<CheckError>)>, CoreError>,
}

impl Outcome {
    /// Whether no pass refused anything.
    fn clean(&self) -> bool {
        matches!(&self.recursive, Ok(errors) if errors.is_empty())
            && self.ends.is_ok()
            && self.actions.is_ok()
            && matches!(&self.counted, Ok(errors) if errors.iter().all(|(_, errors)| errors.is_empty()))
    }
}

/// The passes of one group, in the order they need each other: what a
/// recursive call is allowed to be, then the table of what may not end and
/// the table of actions, then the count of the uses, which reads both.
fn group_passes<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    group: &[GlobalId],
) -> Outcome {
    let recursive = recursion::check_globals(cx, levels, group);
    let ends = fill_may_not_end(cx, group, info);
    // Which members of the group are actions (rule 6 of `lang.md` 1.3). A
    // cycle is asked as a whole: one member is an action by what another
    // runs.
    let actions = fill_actions(cx, group);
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
    let counted = erased::check_group(cx, levels, info, group, &no_size);
    Outcome {
        recursive,
        ends,
        actions,
        counted,
    }
}

/// Positivity over a group of type formers (`lang.md` 2.4), then the fields
/// of their constructors that only code that runs calls: a record that
/// holds what may not end there stands in an erased position (`lang.md`
/// 2.8).
fn type_passes(
    cx: &Cx,
    info: &mut CheckInfo,
    group: &[TypeConId],
) -> Result<Vec<CheckError>, CoreError> {
    positivity::check(cx, group, info)
        .and_then(|errors| fill_code_only(cx, group, info).map(|()| errors))
}

/// One thing a pass refused, with the definition it belongs to and the place
/// it stands at.
struct Found {
    /// The definition, when there is one. One definition reports one error,
    /// so this is the key that picks it.
    item: Option<ItemRef>,
    /// Where it stands.
    at: Loc,
    /// What was refused.
    what: Refused,
}

/// What a pass gave back: an error of the program, or a fault of the compiler.
enum Refused {
    /// An error of `lang.md` section 8, phases 4 and 5.
    Check(CheckError),
    /// The core found its own data wrong while a pass read it. It is a defect
    /// of the compiler, reported at the definition and never a crash.
    Fault(CoreError),
}

/// Where one error of a pass stands and which definition it belongs to.
///
/// A pass that had no node to point at gives the origin of the checker, which
/// names no place and no definition: such an error stands at the definition
/// the group is about.
fn placed(ctx: &Ctx, origin: Origin, whose: Option<ItemRef>, at: Loc) -> (Option<ItemRef>, Loc) {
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
fn types_of(run: &mut Elaboration, module: &Declared, found: &mut Vec<Found>) {
    let ids: Vec<TypeConId> = (module.type_cons.0..module.type_cons.1)
        .map(TypeConId::new)
        .collect();
    for group in type_groups(run.ctx().cx(), &ids) {
        let at = type_loc(run.ctx(), group.first().copied());
        run.ctx().limit_work();
        let outcome = {
            let (ctx, info) = run.checking();
            type_passes(ctx.cx(), info, &group)
        };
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

/// The groups of type formers among `ids`, callees first: each is a cycle of
/// mention through the fields of their constructors, or one former.
fn type_groups(cx: &Cx, ids: &[TypeConId]) -> Vec<Vec<TypeConId>> {
    if ids.is_empty() {
        return Vec::new();
    }
    let edges = type_edges(cx, ids);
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

/// The groups of globals among `ids`, callees first: each is a cycle of
/// mention through their bodies, or one global.
///
/// # Mirrors
///
/// `lus_kernel::ending::Cycles::of` checks this again: the globals split into
/// cycles of mutual mention (`lang.md` 2.8).
fn global_groups(cx: &Cx, ids: &[GlobalId]) -> Vec<Vec<GlobalId>> {
    if ids.is_empty() {
        return Vec::new();
    }
    let edges = global_edges(cx, ids);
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

/// Recursion, what may not end, and usage with erasure, over the globals one
/// module declared (`lang.md` 2.8, 1.1 and 1.2).
fn globals_of(run: &mut Elaboration, module: &Declared, found: &mut Vec<Found>) {
    let ids: Vec<GlobalId> = (module.globals.0..module.globals.1)
        .map(GlobalId::new)
        .collect();
    for group in global_groups(run.ctx().cx(), &ids) {
        one_group(run, &group, found);
    }
}

/// The passes of one group ([`group_passes`]), with what each refused filed
/// under the definition it belongs to.
fn one_group(run: &mut Elaboration, group: &[GlobalId], found: &mut Vec<Found>) {
    let member = group.first().and_then(|id| run.ctx().item_of_global(*id));
    let at = item_loc(run.ctx(), member);
    // Each group is counted apart, as each definition was.
    run.ctx().limit_work();
    let outcome = {
        let (ctx, info) = run.checking();
        let (cx, levels) = ctx.core_mut();
        group_passes(cx, levels, info, group)
    };
    let fault = |error| Found {
        item: member,
        at,
        what: Refused::Fault(error),
    };
    match outcome.recursive {
        Ok(errors) => push(run, errors, member, at, found),
        Err(error) => found.push(fault(error)),
    }
    if let Err(error) = outcome.ends {
        found.push(fault(error));
    }
    if let Err(error) = outcome.actions {
        found.push(fault(error));
    }
    match outcome.counted {
        Ok(errors) => {
            for (id, errors) in errors {
                let whose = run.ctx().item_of_global(id);
                let here = item_loc(run.ctx(), whose);
                push(run, errors, whose, here, found);
            }
        }
        Err(error) => found.push(fault(error)),
    }
}

/// Files the errors of one pass under the definitions they belong to.
/// `whose` and `at` are the definition of the group and its name, which an
/// error that points at no node of its own takes.
fn push(
    run: &Elaboration,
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
fn item_loc(ctx: &Ctx, item: Option<ItemRef>) -> Loc {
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
fn type_loc(ctx: &Ctx, id: Option<TypeConId>) -> Loc {
    let first = id
        .map(|id| field_types(ctx.cx(), id))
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
fn global_edges(cx: &Cx, ids: &[GlobalId]) -> Vec<Vec<usize>> {
    let places: BTreeMap<u32, usize> = ids
        .iter()
        .enumerate()
        .map(|(at, id)| (id.index(), at))
        .collect();
    let mut walk = Walk::new();
    ids.iter()
        .map(|id| {
            let body = cx.signature().global(*id).and_then(|decl| decl.body);
            let mut out = BTreeSet::new();
            if let Some(body) = body {
                walk.again();
                walk.nodes(cx, body, &mut |term| {
                    if let Term::Global(other) = term
                        && let Some(at) = places.get(&other.index())
                    {
                        out.insert(*at);
                    }
                });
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
/// the body of every global it meets.
fn type_edges(cx: &Cx, ids: &[TypeConId]) -> Vec<Vec<usize>> {
    let places: BTreeMap<u32, usize> = ids
        .iter()
        .enumerate()
        .map(|(at, id)| (id.index(), at))
        .collect();
    ids.iter()
        .map(|id| {
            let mut out = BTreeSet::new();
            for ty in field_types(cx, *id) {
                for other in type_cons_in(cx, ty) {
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
fn field_types(cx: &Cx, id: TypeConId) -> Vec<TermId> {
    let signature = cx.signature();
    let Some(decl) = signature.type_con(id) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for ctor in decl.ctors.clone() {
        let Some(ctor) = signature.ctor(ctor) else {
            continue;
        };
        let Some(fields) = cx.store().telescope(ctor.fields) else {
            continue;
        };
        out.extend(fields.iter().map(|binder| binder.ty));
    }
    out
}

/// Every type former a term mentions, through the body of any name it meets.
fn type_cons_in(cx: &Cx, term: TermId) -> BTreeSet<TypeConId> {
    let mut out = BTreeSet::new();
    let mut seen: BTreeSet<u32> = BTreeSet::new();
    let mut todo = vec![term];
    let mut walk = Walk::new();
    while let Some(root) = todo.pop() {
        walk.nodes(cx, root, &mut |node| match node {
            Term::TypeCon(id) => {
                out.insert(id);
            }
            Term::Global(id) => {
                if seen.insert(id.index())
                    && let Some(body) = cx.signature().global(id).and_then(|decl| decl.body)
                {
                    todo.push(body);
                }
            }
            _ => {}
        });
    }
    out
}

/// A walk of the nodes of terms, each node once. A term is a graph: one
/// subterm stands under many parents, so the walk remembers what it has
/// read. The goal of a decided hole is read too; the default of a binder is
/// not.
struct Walk {
    /// For each node, the round it was read in last.
    seen: Vec<u32>,
    /// The round at hand: what was read before it counts as not read.
    round: u32,
    /// The terms to read.
    todo: Vec<TermId>,
    /// The children of the node at hand.
    parts: Vec<Child>,
}

impl Walk {
    /// A walk that has read nothing.
    fn new() -> Walk {
        Walk {
            seen: Vec::new(),
            round: 1,
            todo: Vec::new(),
            parts: Vec::new(),
        }
    }

    /// Forgets what was read.
    fn again(&mut self) {
        self.round = self.round.wrapping_add(1);
        if self.round == 0 {
            self.seen.fill(0);
            self.round = 1;
        }
    }

    /// True the first time the node is met in the round.
    fn first(&mut self, id: TermId) -> bool {
        let at = id.index() as usize;
        if self.seen.len() <= at {
            self.seen.resize(at.saturating_add(1), 0);
        }
        match self.seen.get_mut(at) {
            Some(round) if *round != self.round => {
                *round = self.round;
                true
            }
            _ => false,
        }
    }

    /// Gives `visit` every node `root` reaches that the walk has not read.
    fn nodes(&mut self, cx: &Cx, root: TermId, visit: &mut dyn FnMut(Term)) {
        let store = cx.store();
        self.todo.clear();
        self.todo.push(root);
        while let Some(id) = self.todo.pop() {
            if !self.first(id) {
                continue;
            }
            let Some(term) = store.term(id) else {
                continue;
            };
            if let Term::Decided(decided) = term
                && let Some(data) = store.decided(decided)
            {
                self.todo.push(data.goal);
            }
            self.parts.clear();
            // A node whose children cannot be read is read with none.
            if push_children(store, cx.signature(), term, &mut self.parts).is_err() {
                self.parts.clear();
            }
            self.todo.extend(
                self.parts
                    .iter()
                    .filter(|child| !child.default)
                    .map(|child| child.term),
            );
            visit(term);
        }
    }
}

// ---- from data to a diagnostic -----------------------------------------------

/// One error for each definition, the first in source order, as diagnostics in
/// the order a run reports them (`lang.md` section 8).
fn reported(run: &mut Elaboration, found: Vec<Found>) -> Vec<Diagnostic> {
    let mut kept: Vec<Found> = Vec::new();
    let mut first: BTreeMap<ItemRef, usize> = BTreeMap::new();
    for one in found {
        // A definition that already failed has had its one error.
        if one.item.is_some_and(|item| run.failed(item)) {
            continue;
        }
        let Some(item) = one.item else {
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
    let mut diags: Vec<Diagnostic> = kept
        .into_iter()
        .map(|one| match one.what {
            Refused::Check(error) => diagnostic(run.ctx_mut(), &error, one.at),
            Refused::Fault(error) => core_error(&error, one.at),
        })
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
fn before(ctx: &Ctx, one: &Found, other: &Found) -> bool {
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
    };
    (one.at.span.start, one.at.span.end, code)
}

/// Where the usage pass met an error of its own, then where it stands.
fn usage_met(ctx: &Ctx, one: &Found) -> Option<(u32, u32, u32)> {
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
/// `at`, or `0` when it wrote none there. A node that stands in two places
/// is read once.
fn furthest(ctx: &Ctx, term: TermId, at: Loc) -> u32 {
    let store = ctx.cx().store();
    let signature = ctx.cx().signature();
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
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
        let Ok(children) = lus_core::children::children(store, signature, node) else {
            continue;
        };
        stack.extend(children.iter().map(|child| child.term));
    }
    end
}

/// One error of a pass as a reader sees it: its place, its message, what its
/// row of `lang.md` section 8 says it shows, and every other place it points
/// at.
fn diagnostic(ctx: &mut Ctx, error: &CheckError, loc: Loc) -> Diagnostic {
    let mut made = Diagnostic::new(code_of(error.code), loc, message(ctx, error));
    let names = names_around(ctx, error);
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
fn as_written(ctx: &Ctx, term: TermId) -> Option<String> {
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
    }
}

/// The one line an error says, after the title of its row. The title of
/// LUS4001 writes `name` for the path, so that error says which path it is
/// about and what did not fit. LUS6001 says which binder has a size and why.
/// LUS4021 says what is called, and LUS2018 of a pass which binder of a
/// `0 function` is used once. The other rows say the whole of it already, so
/// their data and their notes are all there is to add.
fn message(ctx: &Ctx, error: &CheckError) -> String {
    let value = |key: &str| {
        error
            .data
            .iter()
            .find(|(found, _)| *found == key)
            .map(|(_, datum)| shown_plainly(ctx, datum))
    };
    if error.code == CheckCode::HandlesAValueWithASize {
        let why = value("reason").unwrap_or_default();
        return match value("parameter") {
            Some(name) => format!("the parameter `{name}` has a size: {why}"),
            None => format!("the result has a size: {why}"),
        };
    }
    // The call is named by what it calls, and the note says where it stands
    // (rule 6 of `lang.md` 1.3).
    if error.code == CheckCode::ActionNotInCode {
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
            "`{cell}` holds a value used once at the `}}` of `main`: a cell of static memory ends `main` empty, or holding a value of class `*`"
        );
    }
    // A prefix that does not fit says why, as the elaborator's own do.
    if error.code == CheckCode::ChosenOnNoDefinition {
        return value("reason").unwrap_or_default();
    }
    if error.code == CheckCode::MarkMissing {
        return match (value("binder"), value("class")) {
            (Some(name), Some(class)) => {
                format!("`{name}` is of class `{class}` in a `0 function`")
            }
            _ => "this function is erased with no `0`".to_string(),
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
fn is_written_name(ctx: &Ctx, name: Name) -> bool {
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
fn shown(ctx: &mut Ctx, datum: &Datum, names: &[Name]) -> String {
    match datum {
        Datum::Term(term) => ctx.print_with(*term, names, PrintOptions::default()),
        other => shown_plainly(ctx, other),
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
fn names_around(ctx: &Ctx, error: &CheckError) -> Vec<Name> {
    let terms: Vec<TermId> = error
        .data
        .iter()
        .filter_map(|(_, datum)| match datum {
            Datum::Term(term) => Some(*term),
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
    for root in [decl.body, Some(decl.ty)].into_iter().flatten() {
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
fn in_scope(
    ctx: &Ctx,
    term: TermId,
    wanted: &Wanted<'_>,
    scope: &mut Vec<Name>,
    found: &mut Place,
    depth: u32,
) -> bool {
    if depth >= lus_core::error::MAX_DEPTH {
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
        // of an array or a list and the parts of a `const` or a form among
        // them.
        other => match lus_core::children::children(store, ctx.cx().signature(), other) {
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
fn telescope_scope(
    ctx: &Ctx,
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
fn match_scope(
    ctx: &Ctx,
    id: lus_core::ids::MatchId,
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
fn binder_names(ctx: &Ctx, telescope: TelescopeId) -> Vec<Name> {
    ctx.cx()
        .store()
        .telescope(telescope)
        .map(|binders| binders.iter().map(|binder| binder.name).collect())
        .unwrap_or_default()
}

/// The names a branch binds: what its pattern wrote, and the declared name of
/// every field it left out (`lang.md` 2.6).
fn field_names(ctx: &Ctx, branch: &BranchData) -> Vec<Name> {
    let store = ctx.cx().store();
    let written = store.names(branch.names).to_vec();
    let Some(ctor) = branch.ctor else {
        return written;
    };
    let Some(decl) = ctx.cx().signature().ctor(ctor) else {
        return written;
    };
    let declared = binder_names(ctx, decl.fields);
    declared
        .iter()
        .enumerate()
        .map(|(at, name)| written.get(at).copied().unwrap_or(*name))
        .collect()
}

/// The same for everything but a term, which needs the printer.
fn shown_plainly(ctx: &Ctx, datum: &Datum) -> String {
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
        Datum::Size(reason) => {
            crate::holes::why_it_has_a_size(ctx.cx(), &|name| ctx.text_of(name), reason)
        }
    }
}

/// A mark as an error writes it. The erased one is written `0`: the source
/// writes it by leaving it out (`lang.md` 1.1), and a message that said
/// nothing there would read as a mark that is missing.
fn mark_text(mark: Mark) -> &'static str {
    match mark {
        Mark::Erased => "0",
        Mark::One => "1",
        Mark::Many => "*",
        Mark::Tracked => "tracked",
    }
}

/// The name of a definition.
fn global_text(ctx: &Ctx, id: GlobalId) -> String {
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
