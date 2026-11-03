//! Holes decided by their problem (`lang.md` section 3): a goal whose
//! problem a decision decided before, in this run or an earlier one, takes
//! what that decision made in place of being decided again.
//!
//! **The problem.** What one decision reads besides the signature: the goal
//! closed over the binders of the hole; at its site, each hypothesis with
//! its proof and its type, each definition a branch of a `match` gave a
//! binder, which binders the program has in hand, and the limits the
//! reading of the scope met; and the options of the decision, its budget,
//! its stages and whether a goal not proved is written out. Each term is
//! written with every unknown solved into one piece, and the shape of that
//! piece with the rest is the key. A problem that holds an unknown has no
//! key: what it says is not fixed yet.
//!
//! **What else it reads.** The decision runs in a read run of its own
//! (`lus_core::read_set`), so what it reads of the signature is noted: the
//! definitions it unfolds, the lemmas and the tables it asks. It runs with
//! nothing read for the holes before it ([`crate::reads::Reads`]) and with
//! the tables of the context that answer without a read forgotten, so the
//! reads it gives are all it rests on. What is left of the elaborator's
//! state it either does not read, or reads where the key holds it:
//!
//! - no definition, name or variable of the program is in force past those
//!   of the site, or the problem has no key;
//! - the unknowns are read only through the terms of the problem, written
//!   with every solution;
//! - the order of earlier decisions, the counters of the run and the names
//!   of the unknowns are read only to write an error, and an error is never
//!   kept;
//! - the work left is read where it runs out. A decision is kept only when
//!   it never came to the end of its work, with how deep into the work it
//!   went, and is taken only where the work left now is more than that:
//!   neither run meets the limit, so both compute the same, and the work it
//!   took is taken from the work left as the decision would have.
//!
//! **What is kept.** A goal proved, by a decision that made no unknown,
//! solved none, added no constraint between levels and set no hypothesis
//! aside. A goal not proved, or one that waits, is decided again: its error
//! is the one a reader sees.

use std::cell::RefCell;
use std::collections::BTreeMap;

use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval_at, force};
use lus_core::ids::{DecidedId, Lvl, MetaId, Name, Origin, TermId};
use lus_core::level::LevelGraph;
use lus_core::meta::MetaMode;
use lus_core::quote::{QuoteMode, quote};
use lus_core::read_set::{self, Read};
use lus_core::store::portable::{Export, Op, Outside, Piece};
use lus_core::value::{Env, Spine, Value};
use lus_core::zonk::zonk;
use lus_image::hash::{Hash, Hasher};

use crate::cache::TakenDecision;
use crate::ctx::{Ctx, HoleSite};
use crate::holes::{FoundHole, GoalKind, Stages};

/// The options of a decision, which its key holds with its problem.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Options {
    /// The work the search of one goal of 3.1 may do (LUS9003).
    pub(crate) budget: u64,
    /// Which stages of the decision run.
    pub(crate) stages: Stages,
    /// Whether a goal not proved is answered with its code alone. Only an
    /// error reads it, but writing an error out is work, and work is read.
    pub(crate) quiet: bool,
}

impl Options {
    /// The options of a decider made with this budget of the caller's,
    /// these stages and this way of answering a goal not proved.
    ///
    /// # Cost
    ///
    /// Constant.
    pub(crate) fn of(budget: Option<u64>, stages: Stages, quiet: bool) -> Options {
        Options {
            budget: budget.unwrap_or(lus_decide::omega::BUDGET),
            stages,
            quiet,
        }
    }
}

/// The problem of one decision, by its key, and what it names outside
/// itself in this run.
pub(crate) struct Problem {
    /// The hash of the problem's shape and of the options of the decision.
    pub(crate) key: Hash,
    /// The globals, type formers, constructors, levels, names and decided
    /// holes of the run that the problem names, in the order of its piece.
    pub(crate) outside: Vec<Outside>,
}

/// A decision made while a frame is open, to keep when it closes.
struct Made {
    key: Hash,
    outside: Vec<Outside>,
    piece: Piece,
    reads: Vec<Read>,
}

/// The decisions of earlier runs for the problems a frame expects.
struct Offered {
    key: Hash,
    outside: Vec<Outside>,
    taken: Vec<TakenDecision>,
}

/// What the decisions of the holes one call of the elaborator decides see:
/// the decisions offered for them, and the decisions made meanwhile.
#[derive(Default)]
struct Frame {
    /// Whether the run keeps decisions at all: a run with no store opens
    /// frames that take and keep nothing.
    active: bool,
    offered: Vec<Offered>,
    made: Vec<Made>,
}

thread_local! {
    static FRAMES: RefCell<Vec<Frame>> = const { RefCell::new(Vec::new()) };
}

/// Whether decisions are taken and kept now: a frame is open on this
/// thread. A decider used outside one, as a trial of a measure is, decides
/// every goal itself.
///
/// # Cost
///
/// Constant.
pub(crate) fn open() -> bool {
    FRAMES.with(|frames| frames.borrow().last().is_some_and(|frame| frame.active))
}

/// Whether the run takes and keeps decisions: it has a store that held
/// entries when the run began, and `LUS_CACHE_HOLES=off` does not ask every
/// hole to be decided afresh, as a measure of the cache of holes apart
/// does. A first check of a program keeps none: keeping a decision makes
/// deciding it dearer, and pays only when its statement is elaborated
/// again, as statements edited are.
pub(crate) fn wanted(ctx: &Ctx<'_, '_>) -> bool {
    static HOLES: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let holes =
        *HOLES.get_or_init(|| !std::env::var("LUS_CACHE_HOLES").is_ok_and(|value| value == "off"));
    holes && ctx.cache().is_some_and(|state| state.again)
}

/// Opens a frame for the holes the elaborator decides next, with what the
/// store has for each of `problems`. Each frame is closed by one
/// [`close`].
///
/// # Cost
///
/// One [`crate::cache::decision_candidates`] for each problem not asked
/// already.
pub(crate) fn open_with(ctx: &Ctx<'_, '_>, problems: Vec<Problem>) {
    let active = wanted(ctx);
    let mut offered: Vec<Offered> = Vec::new();
    for problem in problems {
        let asked = offered
            .iter()
            .any(|one| one.key == problem.key && one.outside == problem.outside);
        if asked {
            continue;
        }
        let taken = crate::cache::decision_candidates(ctx, &problem.key, &problem.outside);
        if !taken.is_empty() {
            offered.push(Offered {
                key: problem.key,
                outside: problem.outside,
                taken,
            });
        }
    }
    FRAMES.with(|frames| {
        frames.borrow_mut().push(Frame {
            active,
            offered,
            made: Vec::new(),
        });
    });
}

/// Closes the innermost frame, and keeps each decision made in it.
///
/// # Cost
///
/// One [`crate::cache::keep_decision`] for each decision made.
pub(crate) fn close(ctx: &mut Ctx<'_, '_>) {
    let Some(frame) = FRAMES.with(|frames| frames.borrow_mut().pop()) else {
        return;
    };
    for made in frame.made {
        crate::cache::keep_decision(ctx, made.key, made.outside, made.piece, made.reads);
    }
}

/// The problems of the holes of these metavariables, as
/// [`crate::holes::Decide`] will read each of them: its closed goal, and
/// the site of its `_` when that stands in the scope of the metavariable.
/// A hole that is solved, is no hole of the checker or has no key is left
/// out.
///
/// # Cost
///
/// For each metavariable, one closed type, one quote, a scan of the sites
/// from the last, and one [`problem`].
pub(crate) fn of_holes<'r>(
    cx: &mut Cx<'r>,
    sites: &[HoleSite<'r>],
    texts: &[String],
    options: Options,
    metas: &[MetaId],
) -> Vec<Problem> {
    let mut found = Vec::new();
    for meta in metas {
        if let Some(problem) = of_hole(cx, sites, texts, options, *meta) {
            found.push(problem);
        }
    }
    found
}

/// The problem of the hole of one metavariable (see [`of_holes`]).
fn of_hole<'r>(
    cx: &mut Cx<'r>,
    sites: &[HoleSite<'r>],
    texts: &[String],
    options: Options,
    meta: MetaId,
) -> Option<Problem> {
    if cx.metas().is_solved(meta) || cx.metas().mode(meta) != Some(MetaMode::Erased) {
        return None;
    }
    cx.metas().ty(meta)?;
    // As `Decide::solve` reads the goal and finds its site.
    let ty = lus_core::meta::closed_type(cx, meta).ok()?;
    let arity = match &ty {
        Value::Pi(closure, _) => cx.store().telescope_len(closure.telescope),
        _ => 0,
    };
    let closed = quote(cx, Lvl(0), &ty, QuoteMode::Folded).ok()?;
    let site = sites.iter().rev().find(|site| {
        site.meta
            .is_some_and(|made| crate::holes::resolves_to_meta(cx, made, meta))
    });
    let mine = site.filter(|site| crate::holes::same_scope(cx, site, meta, arity));
    problem(cx, texts, closed, arity, mine, options)
}

/// The metavariables the holes of these sites stand for now: each one's
/// own, or the earlier one unification solved it with. Each once.
///
/// # Cost
///
/// One force of each metavariable.
pub(crate) fn metas_of<'r>(cx: &Cx<'r>, sites: &[HoleSite<'r>]) -> Vec<MetaId> {
    let mut found: Vec<MetaId> = Vec::new();
    for site in sites {
        let Some(made) = site.meta else {
            continue;
        };
        let Ok(Value::Flex(meta, _)) = force(cx, Value::Flex(made, Spine::new())) else {
            continue;
        };
        if !found.contains(&meta) {
            found.push(meta);
        }
    }
    found
}

/// The problem of a goal `closed` over `arity` binders, read at `site`,
/// decided with `options`; `None` when it has no key.
///
/// No read of the signature is noted: writing the problem out reads its
/// terms, and the decision reads what it reads of the signature itself.
///
/// # Cost
///
/// A check of what is in force, one zonk of the goal and of the proof and
/// the type of each hypothesis, one quote of each definition of the site,
/// one export of all of them into a piece, and one BLAKE3 of the piece and
/// of the rest of the problem.
pub(crate) fn problem<'r>(
    cx: &mut Cx<'r>,
    texts: &[String],
    closed: TermId,
    arity: u32,
    site: Option<&HoleSite<'r>>,
    options: Options,
) -> Option<Problem> {
    // A definition, a name or a variable of the program in force would be
    // read too, and no key holds them. The decisions the elaborator runs
    // put the scope aside first.
    if cx.past_defs() != Lvl(0) {
        return None;
    }
    let program = cx.take_program();
    let none = program.is_empty();
    cx.give_program(program);
    if !none {
        return None;
    }
    let paused = read_set::pause();
    let made = written(cx, texts, closed, arity, site, options);
    read_set::resume(paused);
    made
}

/// The terms of a problem with every unknown solved, before they are
/// written into its piece.
struct Terms<'s> {
    goal: TermId,
    defs: Vec<(Lvl, TermId)>,
    hypotheses: Vec<(&'s str, TermId, TermId)>,
}

/// [`problem`], once what is in force is known to be nothing.
fn written<'r>(
    cx: &mut Cx<'r>,
    texts: &[String],
    closed: TermId,
    arity: u32,
    site: Option<&HoleSite<'r>>,
    options: Options,
) -> Option<Problem> {
    let depth = Lvl(arity);
    let mut terms = Terms {
        goal: zonk(cx, Lvl(0), closed).ok()?,
        defs: Vec::new(),
        hypotheses: Vec::new(),
    };
    if let Some(site) = site {
        for (level, value) in &site.defs_at {
            let term = quote(cx, depth, value, QuoteMode::Folded).ok()?;
            terms.defs.push((*level, zonk(cx, depth, term).ok()?));
        }
        for hypothesis in &site.hypotheses {
            let term = zonk(cx, depth, hypothesis.term).ok()?;
            let ty = zonk(cx, depth, hypothesis.ty).ok()?;
            terms.hypotheses.push((hypothesis.text.as_str(), term, ty));
        }
    }
    let identified = identified(cx);
    let known = |id: DecidedId| identified.contains(&id);
    let name_text = |name| text_of(texts, name);
    let mut export = Export::new(cx.store(), &name_text, &known).without_hashes();
    // A term that names an unknown left unsolved cannot be written: the
    // problem has no key.
    let goal = export.term(terms.goal).ok()?;
    let mut defs = Vec::with_capacity(terms.defs.len());
    for (level, term) in &terms.defs {
        defs.push((*level, export.term(*term).ok()?));
    }
    let mut hypotheses = Vec::with_capacity(terms.hypotheses.len());
    for (text, term, ty) in &terms.hypotheses {
        hypotheses.push((*text, export.term(*term).ok()?, export.term(*ty).ok()?));
    }
    let piece = export.finish();
    let mut hasher = Hasher::new("luminus cache 1 problem");
    hasher.hash(&piece.shape(&|name| text_of(texts, name))?);
    hasher.u64(options.budget).u8(stages_code(options.stages));
    hasher.u8(u8::from(options.quiet));
    hasher.u32(arity).u32(goal);
    match site {
        None => {
            hasher.u8(0);
        }
        Some(site) => {
            hasher.u8(1);
            hasher.u64(defs.len() as u64);
            for (level, at) in &defs {
                hasher.u32(level.0).u32(*at);
            }
            hasher.u64(hypotheses.len() as u64);
            for (text, term, ty) in &hypotheses {
                hasher.text(text).u32(*term).u32(*ty);
            }
            for held in in_hand(site, arity) {
                hasher.u8(u8::from(held));
            }
            hasher.u64(site.limits.len() as u64);
            for limit in &site.limits {
                hasher.text(limit);
            }
        }
    }
    Some(Problem {
        key: hasher.finish_hash(),
        outside: piece.outside,
    })
}

/// Whether each binder of the metavariable of a site is in hand where the
/// hole stands, as `Decide::binders_of_site` reads it: the first local
/// that binds its level says.
fn in_hand(site: &HoleSite<'_>, arity: u32) -> Vec<bool> {
    let mut first: BTreeMap<Lvl, bool> = BTreeMap::new();
    for local in site.locals.iter().filter(|local| local.kind.binds()) {
        first.entry(local.level).or_insert(local.in_hand);
    }
    (0..arity as usize)
        .map(|at| {
            site.binders
                .get(at)
                .and_then(|level| first.get(level).copied())
                .unwrap_or(false)
        })
        .collect()
}

/// The decided holes a table of the library holds by their ids: a piece
/// names them outside itself.
fn identified(cx: &Cx<'_>) -> Vec<DecidedId> {
    let equations = &cx.signature().builtins().equations();
    let mut found: Vec<DecidedId> = [equations.lt_yes, equations.lt_no, equations.eq_no]
        .into_iter()
        .flatten()
        .collect();
    found.extend(equations.misses.iter().flatten().copied());
    found
}

/// The text of a name, as the run prints it.
fn text_of(texts: &[String], name: Name) -> String {
    texts
        .get(name.0 as usize)
        .cloned()
        .unwrap_or_else(|| "_".to_string())
}

/// The number a key holds for the stages of a decision.
fn stages_code(stages: Stages) -> u8 {
    match stages {
        Stages::Both => 0,
        Stages::Alone => 1,
        Stages::Scope => 2,
    }
}

/// The number a trailer holds for the kind of a goal.
fn kind_code(kind: GoalKind) -> u8 {
    match kind {
        GoalKind::Arithmetic => 0,
        GoalKind::Equality => 1,
        GoalKind::Layout => 2,
        GoalKind::Objective => 3,
        GoalKind::Depth => 4,
        GoalKind::Parts => 5,
        GoalKind::Masks => 6,
        GoalKind::Bytes => 7,
        GoalKind::Cells => 8,
    }
}

/// The kind of a goal a trailer holds by [`kind_code`].
fn kind_of_code(code: u8) -> Option<GoalKind> {
    Some(match code {
        0 => GoalKind::Arithmetic,
        1 => GoalKind::Equality,
        2 => GoalKind::Layout,
        3 => GoalKind::Objective,
        4 => GoalKind::Depth,
        5 => GoalKind::Parts,
        6 => GoalKind::Masks,
        7 => GoalKind::Bytes,
        8 => GoalKind::Cells,
        _ => return None,
    })
}

/// What a kept decision says of itself besides its terms, written as the
/// last op of its piece: the kind of its goal, how deep into the work it
/// went, the work it took, and the place of the proof in the piece.
#[derive(Clone, Copy)]
struct Trailer {
    kind: GoalKind,
    peak: u64,
    spent: u64,
    root: u32,
}

/// The version of the bytes of a [`Trailer`].
const TRAILER: u8 = 1;

impl Trailer {
    /// The trailer as the bytes of the op that holds it.
    fn bytes(self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(22);
        bytes.push(TRAILER);
        bytes.push(kind_code(self.kind));
        bytes.extend_from_slice(&self.peak.to_le_bytes());
        bytes.extend_from_slice(&self.spent.to_le_bytes());
        bytes.extend_from_slice(&self.root.to_le_bytes());
        bytes
    }

    /// The trailer of a piece, when its last op is one.
    fn of(piece: &Piece) -> Option<Trailer> {
        let Some(Op::Str(bytes)) = piece.ops.last() else {
            return None;
        };
        let [version, kind, rest @ ..] = bytes.as_slice() else {
            return None;
        };
        if *version != TRAILER || rest.len() != 20 {
            return None;
        }
        let peak = u64::from_le_bytes(rest.get(0..8)?.try_into().ok()?);
        let spent = u64::from_le_bytes(rest.get(8..16)?.try_into().ok()?);
        let root = u32::from_le_bytes(rest.get(16..20)?.try_into().ok()?);
        Some(Trailer {
            kind: kind_of_code(*kind)?,
            peak,
            spent,
            root,
        })
    }

    /// Whether the decision computes here as it did: with no limit, or with
    /// more work left than it went into.
    fn fits(self, left: u64) -> bool {
        left == u64::MAX || left > self.peak
    }
}

/// The id in this run of what a piece made in this run names outside.
fn id_of(outside: Outside) -> u32 {
    match outside {
        Outside::Global(id) => id.index(),
        Outside::TypeCon(id) => id.index(),
        Outside::Ctor(id) => id.index(),
        Outside::Level(id) => id.index(),
        Outside::Name(name) => name.0,
        Outside::Decided(id) => id.index(),
    }
}

/// What an earlier decision of `problem` made, made a value of this run:
/// the proof the metavariable of the goal takes, and the kind of the goal.
/// The reads of that decision are noted in the run open now, and the work
/// it took is taken from the work left. `None` when no decision is kept
/// for the problem, or none fits the work left.
///
/// # Cost
///
/// A scan of the frame for the problem; for a decision found, one import
/// of its piece, one evaluation of its proof and a note of each of its
/// reads.
pub(crate) fn take<'r>(cx: &mut Cx<'r>, problem: &Problem) -> Option<(Value<'r>, GoalKind)> {
    let left = cx.work_left();
    let found = FRAMES.with(|frames| {
        let frames = frames.borrow();
        let frame = frames.last()?;
        let same = |key: &Hash, outside: &[Outside]| {
            *key == problem.key && outside == problem.outside.as_slice()
        };
        // A decision made in this frame names the run's own ids.
        let made = frame
            .made
            .iter()
            .filter(|made| same(&made.key, made.outside.as_slice()))
            .find_map(|made| {
                let trailer = Trailer::of(&made.piece).filter(|trailer| trailer.fits(left))?;
                let outside: Vec<u32> = made.piece.outside.iter().map(|one| id_of(*one)).collect();
                Some((made.piece.clone(), outside, made.reads.clone(), trailer))
            });
        if made.is_some() {
            return made;
        }
        frame
            .offered
            .iter()
            .filter(|offered| same(&offered.key, offered.outside.as_slice()))
            .flat_map(|offered| offered.taken.iter())
            .find_map(|taken| {
                let trailer = Trailer::of(&taken.piece).filter(|trailer| trailer.fits(left))?;
                Some((
                    taken.piece.clone(),
                    taken.outside.clone(),
                    taken.reads.clone(),
                    trailer,
                ))
            })
    });
    let (piece, outside, reads, trailer) = found?;
    let imported = cx.store_mut().import(&piece, &outside).ok()?;
    let proof = eval_at(cx, &Env::empty(), imported.term(trailer.root), 0).ok()?;
    read_set::note_all(&reads);
    if left != u64::MAX {
        cx.set_work(left.saturating_sub(trailer.spent));
    }
    Some((proof, trailer.kind))
}

/// The hole a report writes of a goal taken by its problem, as the decider
/// writes a goal it proved when no report asks for every hole: its kind,
/// and nothing to show.
///
/// # Cost
///
/// Constant.
pub(crate) fn taken_hole(kind: GoalKind) -> FoundHole {
    FoundHole {
        origin: Origin::CHECKER,
        kind,
        goal: String::new(),
        hypotheses: Vec::new(),
        asked_by: None,
        set_aside: Vec::new(),
        error: None,
    }
}

/// Runs the decision `run` of a goal, and, when the goal has a `problem`,
/// makes it the kind of decision a later goal of that problem may take:
/// in a read run of its own, with the tables of the context that answer
/// without a read forgotten, its work watched. A goal it proves in a way
/// that rests on nothing else is kept in the frame open now.
///
/// # Cost
///
/// That of `run`. With a problem, also one read run, one export of the
/// proof into a piece where it is kept, and what forgetting the tables
/// costs the computations after it.
pub(crate) fn deciding<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    problem: Option<Problem>,
    run: impl FnOnce(&mut Cx<'r>, &mut LevelGraph) -> Result<(Option<Value<'r>>, FoundHole), CoreError>,
) -> Result<(Option<Value<'r>>, FoundHole), CoreError> {
    let Some(problem) = problem else {
        return run(cx, levels);
    };
    let edges = levels.edge_count();
    let metas = cx.metas().count();
    let changes = cx.metas().changes();
    let start = cx.work_left();
    cx.forget_unnoted();
    let watch = cx.watch_work();
    read_set::start();
    let made = run(cx, levels);
    let reads = read_set::finish();
    let lowest = cx.watched_work(watch);
    let made = made?;
    let (decided, hole) = &made;
    // A decision that met the limit of work, made or solved an unknown,
    // added a constraint between levels, or read a hypothesis that still
    // waits rests on more than its problem.
    let alone = start != u64::MAX
        && lowest > 0
        && levels.edge_count() == edges
        && cx.metas().count() == metas
        && cx.metas().changes() == changes
        && hole.error.is_none()
        && hole.set_aside.is_empty();
    if let (Some(proof), true) = (decided, alone) {
        let trailer = Trailer {
            kind: hole.kind,
            peak: start.saturating_sub(lowest),
            spent: start.saturating_sub(cx.work_left()),
            root: 0,
        };
        if let Some(piece) = made_piece(cx, proof, trailer) {
            FRAMES.with(|frames| {
                if let Some(frame) = frames.borrow_mut().last_mut() {
                    frame.made.push(Made {
                        key: problem.key,
                        outside: problem.outside,
                        piece,
                        reads,
                    });
                }
            });
        }
    }
    Ok(made)
}

/// The piece of what a decision made: its proof, the closed value the
/// metavariable of the goal takes, with the decided hole, its evidence and
/// every term they reach, and the trailer last.
fn made_piece<'r>(cx: &mut Cx<'r>, proof: &Value<'r>, trailer: Trailer) -> Option<Piece> {
    let paused = read_set::pause();
    let term = quote(cx, Lvl(0), proof, QuoteMode::Folded);
    let identified = identified(cx);
    read_set::resume(paused);
    let term = term.ok()?;
    let known = |id: DecidedId| identified.contains(&id);
    let unnamed = |_| String::new();
    let mut export = Export::new(cx.store(), &unnamed, &known).without_hashes();
    let root = export.term(term).ok()?;
    let mut piece = export.finish();
    piece.ops.push(Op::Str(Trailer { root, ..trailer }.bytes()));
    Some(piece)
}
