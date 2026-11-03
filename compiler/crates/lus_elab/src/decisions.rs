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
//! - the order of earlier decisions, the counters of the run, the names
//!   of the unknowns and the names of the hypotheses are read only to write
//!   an error, and an error is never kept. A hypothesis is also named where
//!   it is set aside, and a decision that sets one aside is not kept; and
//!   where the scope a hole read is compared with one kept for the holes
//!   after it, which a decision to keep does not read. The names of the
//!   binders are read: they name the binders of the proof;
//! - the work left is read where it runs out. A decision is kept only when
//!   it never came to the end of its work, with how deep into the work it
//!   went, and is taken only where the work left now is more than that:
//!   neither run meets the limit, so both compute the same, and the work it
//!   took is taken from the work left as the decision would have.
//!
//! **What is kept.** A goal proved, by a decision that made no unknown,
//! solved none, made no level, added no constraint between levels and set
//! no hypothesis aside. What it read is valued as it read it, and checked
//! again before a later goal of the same problem takes it, whether in this
//! run or a later one. A goal not proved, or one that waits, is decided
//! again: its error is the one a reader sees.

use std::cell::RefCell;
use std::collections::BTreeMap;

use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval_at};
use lus_core::ids::{DecidedId, Lvl, Name, Origin, TermId};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::read_set::{self, Read};
use lus_core::store::portable::{Export, Outside, Piece};
use lus_core::value::{Env, Value};
use lus_core::zonk::zonk;
use lus_image::hash::{Hash, Hasher};

use crate::cache::values::View;
use crate::cache::{KeptDecision, MadeDecision, TakenDecision};
use crate::ctx::{Ctx, HoleSite};
use crate::holes::{FoundHole, GoalKind, Stages};
use crate::session::Session;

/// The options of a decision, which its key holds with its problem.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Options {
    /// The work the search of one goal of 3.1 may do (LUS9003).
    pub(crate) budget: u64,
    /// Which stages of the decision run.
    pub(crate) stages: Stages,
    /// Whether a goal not proved is answered with its code alone. Only an
    /// error reads it, but writing an error out is work, and work is read.
    pub(crate) quiet: bool,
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

/// A decision made while a frame is open, to keep when it closes: the key
/// of its problem and what that names, what it read in this run, and the
/// decision as the store keeps it.
struct Made {
    key: Hash,
    outside: Vec<Outside>,
    reads: Vec<Read>,
    kept: KeptDecision,
}

/// The decisions kept for one problem, as the store offered them when a
/// decision of the frame first asked.
struct Offered {
    key: Hash,
    outside: Vec<Outside>,
    taken: Vec<TakenDecision>,
}

/// What the decisions of the holes one call of the elaborator decides see:
/// the decisions offered for the problems asked so far, and the decisions
/// made meanwhile.
#[derive(Default)]
struct Frame {
    /// Whether the run keeps decisions at all: a run with no store opens
    /// frames that take and keep nothing.
    active: bool,
    offered: Vec<Offered>,
    made: Vec<Made>,
}

/// What a decider holds of the context to ask the store for the decisions
/// of a problem and to keep its own: the parts of it besides the context
/// of the core and the levels.
#[derive(Clone, Copy)]
pub(crate) struct Asking<'a> {
    state: &'a crate::cache::State,
    by_text: &'a BTreeMap<String, Name>,
    texts: &'a [String],
    session: &'a Session,
    statement: u32,
}

impl<'a> Asking<'a> {
    /// What a decider asks with, from these parts of the context; `None`
    /// when the run has no cache.
    ///
    /// # Cost
    ///
    /// Constant.
    pub(crate) fn of(
        cache: Option<&'a crate::cache::State>,
        by_text: &'a BTreeMap<String, Name>,
        texts: &'a [String],
        session: &'a Session,
        statement: u32,
    ) -> Option<Asking<'a>> {
        Some(Asking {
            state: cache?,
            by_text,
            texts,
            session,
            statement,
        })
    }

    /// The decisions kept for `problem` whose reads hold now, with the
    /// context of the core at `cx` and these levels.
    ///
    /// # Cost
    ///
    /// One [`crate::cache::decision_candidates`].
    pub(crate) fn offered<'r>(
        self,
        cx: &Cx<'r>,
        levels: &LevelGraph,
        problem: &Problem,
    ) -> Vec<TakenDecision> {
        let view = Deciding {
            asking: self,
            cx,
            levels,
        };
        crate::cache::decision_candidates(&view, &problem.key, &problem.outside)
    }

    /// A decision of `problem` as the store keeps it, each read valued as
    /// the decision read it, with the context of the core at `cx` and these
    /// levels.
    ///
    /// # Cost
    ///
    /// One [`crate::cache::record_decision`].
    fn record<'r>(
        self,
        cx: &Cx<'r>,
        levels: &LevelGraph,
        problem: &Problem,
        made: MadeDecision,
    ) -> Option<KeptDecision> {
        let view = Deciding {
            asking: self,
            cx,
            levels,
        };
        crate::cache::record_decision(&view, &problem.outside, made)
    }
}

/// The context as a decider holds it, which the answers of a record read
/// while a hole is decided.
struct Deciding<'c, 'r> {
    asking: Asking<'c>,
    cx: &'c Cx<'r>,
    levels: &'c LevelGraph,
}

impl<'c, 'r> View<'c, 'r> for Deciding<'c, 'r> {
    fn cx(&self) -> &Cx<'r> {
        self.cx
    }
    fn session(&self) -> &'c Session {
        self.asking.session
    }
    fn statement(&self) -> u32 {
        self.asking.statement
    }
    fn text_of(&self, name: Name) -> String {
        text_of(self.asking.texts, name)
    }
    fn find_name(&self, text: &str) -> Option<Name> {
        crate::cache::values::named(self.asking.by_text.get(text).copied(), text)
    }
    fn level_count(&self) -> u32 {
        self.levels.level_count()
    }
    fn cache(&self) -> Option<&crate::cache::State> {
        Some(self.asking.state)
    }
    fn whole(&self) -> Option<&Ctx<'c, 'r>> {
        None
    }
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
/// deciding it dearer, by more than a later problem of the same key in the
/// run gives back, and pays only when its statement is elaborated again,
/// as statements edited are.
fn wanted(ctx: &Ctx<'_, '_>) -> bool {
    static HOLES: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let holes =
        *HOLES.get_or_init(|| !std::env::var("LUS_CACHE_HOLES").is_ok_and(|value| value == "off"));
    holes && ctx.cache().is_some_and(|state| state.again)
}

/// Opens a frame for the holes the elaborator decides next. Each frame is
/// closed by one [`close`].
///
/// # Cost
///
/// Constant.
pub(crate) fn open_frame(ctx: &Ctx<'_, '_>) {
    let active = wanted(ctx);
    FRAMES.with(|frames| {
        frames.borrow_mut().push(Frame {
            active,
            ..Frame::default()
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
        crate::cache::keep_decision(ctx, made.key, made.kept);
    }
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
    if cx.past_defs() != Lvl(0) || cx.has_program() {
        return None;
    }
    let paused = read_set::pause();
    let made = written(cx, texts, closed, arity, site, options);
    read_set::resume(paused);
    made
}

/// The terms of a problem with every unknown solved, before they are
/// written into its piece.
struct Terms {
    goal: TermId,
    defs: Vec<(Lvl, TermId)>,
    hypotheses: Vec<(TermId, TermId)>,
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
            terms.hypotheses.push((term, ty));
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
    for (term, ty) in &terms.hypotheses {
        hypotheses.push((export.term(*term).ok()?, export.term(*ty).ok()?));
    }
    let piece = export.finish();
    let mut hasher = Hasher::new("luminus cache 1 problem");
    hasher.hash(&piece.shape(&|name| text_of(texts, name)));
    hasher.of(&options);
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
            for (term, ty) in &hypotheses {
                hasher.u32(*term).u32(*ty);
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

/// What a kept decision says of itself besides its terms: the kind of its
/// goal, how deep into the work it went, the work it took, and the place
/// of the proof in its piece.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Trailer {
    kind: GoalKind,
    peak: u64,
    spent: u64,
    root: u32,
}

lus_image::image_struct!(Trailer {
    kind,
    peak,
    spent,
    root
});

lus_image::image_enum!(GoalKind {
    0 = Arithmetic,
    1 = Equality,
    2 = Layout,
    3 = Objective,
    4 = Depth,
    5 = Parts,
    6 = Masks,
    7 = Bytes,
    8 = Cells
});

impl Trailer {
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
/// The first time the frame meets the problem, `ask` gives what the store
/// keeps for it, which the frame keeps for the goals of the same problem
/// after it; `ask` gives `None` when there is nothing to ask with.
///
/// # Cost
///
/// A scan of the frame for the problem, and one `ask` the first time; for
/// a decision found, one import of its piece, one evaluation of its proof
/// and a note of each of its reads.
pub(crate) fn take<'r>(
    cx: &mut Cx<'r>,
    problem: &Problem,
    ask: impl FnOnce(&Cx<'r>) -> Option<Vec<TakenDecision>>,
) -> Option<(Value<'r>, GoalKind)> {
    let left = cx.work_left();
    let asked = FRAMES.with(|frames| {
        frames.borrow().last().is_none_or(|frame| {
            frame
                .offered
                .iter()
                .any(|one| one.key == problem.key && one.outside == problem.outside)
        })
    });
    if !asked && let Some(taken) = ask(cx) {
        FRAMES.with(|frames| {
            if let Some(frame) = frames.borrow_mut().last_mut() {
                frame.offered.push(Offered {
                    key: problem.key,
                    outside: problem.outside.clone(),
                    taken,
                });
            }
        });
    }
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
            .filter(|made| made.kept.trailer.fits(left))
            .map(|made| {
                let piece = &made.kept.piece;
                let outside: Vec<u32> = piece.outside.iter().map(|one| id_of(*one)).collect();
                (
                    piece.clone(),
                    outside,
                    made.reads.clone(),
                    made.kept.trailer,
                )
            })
            .next();
        if made.is_some() {
            return made;
        }
        frame
            .offered
            .iter()
            .filter(|offered| same(&offered.key, offered.outside.as_slice()))
            .flat_map(|offered| offered.taken.iter())
            .find(|taken| taken.trailer.fits(left))
            .map(|taken| {
                (
                    taken.piece.clone(),
                    taken.outside.clone(),
                    taken.reads.clone(),
                    taken.trailer,
                )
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

/// Runs the decision `run` of a goal, and, when the goal has a `problem`
/// and there is `asking` to keep it with, makes it the kind of decision a
/// later goal of that problem may take: in a read run of its own, with the
/// tables of the context that answer without a read forgotten, its work
/// watched. A goal it proves in a way that rests on nothing else is kept
/// in the frame open now, with what it read valued as it read it.
///
/// # Cost
///
/// That of `run`. With a problem, also one read run, one export of the
/// proof into a piece where it is kept, one record of what it read, and
/// what forgetting the tables costs the computations after it.
pub(crate) fn deciding<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    problem: Option<Problem>,
    asking: Option<Asking<'_>>,
    run: impl FnOnce(&mut Cx<'r>, &mut LevelGraph) -> Result<(Option<Value<'r>>, FoundHole), CoreError>,
) -> Result<(Option<Value<'r>>, FoundHole), CoreError> {
    let (Some(problem), Some(asking)) = (problem, asking) else {
        return run(cx, levels);
    };
    let (level_count, edges) = (levels.level_count(), levels.edge_count());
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
    // made a level or added a constraint between levels, or read a
    // hypothesis that still waits rests on more than its problem.
    let alone = start != u64::MAX
        && lowest > 0
        && levels.level_count() == level_count
        && levels.edge_count() == edges
        && cx.metas().count() == metas
        && cx.metas().changes() == changes
        && hole.error.is_none()
        && hole.set_aside.is_empty();
    if let (Some(proof), true) = (decided, alone)
        && let Some((piece, root)) = made_piece(cx, proof)
    {
        let trailer = Trailer {
            kind: hole.kind,
            peak: start.saturating_sub(lowest),
            spent: start.saturating_sub(cx.work_left()),
            root,
        };
        let made = MadeDecision {
            piece,
            trailer,
            reads: reads.clone(),
        };
        if let Some(kept) = asking.record(cx, levels, &problem, made) {
            FRAMES.with(|frames| {
                if let Some(frame) = frames.borrow_mut().last_mut() {
                    frame.made.push(Made {
                        key: problem.key,
                        outside: problem.outside,
                        reads,
                        kept,
                    });
                }
            });
        }
    }
    Ok(made)
}

/// The piece of what a decision made: its proof, the closed value the
/// metavariable of the goal takes, with the decided hole, its evidence and
/// every term they reach; and the place of the proof in it.
fn made_piece<'r>(cx: &mut Cx<'r>, proof: &Value<'r>) -> Option<(Piece, u32)> {
    let paused = read_set::pause();
    let term = quote(cx, Lvl(0), proof, QuoteMode::Folded);
    let identified = identified(cx);
    read_set::resume(paused);
    let term = term.ok()?;
    let known = |id: DecidedId| identified.contains(&id);
    let unnamed = |_| String::new();
    let mut export = Export::new(cx.store(), &unnamed, &known).without_hashes();
    let root = export.term(term).ok()?;
    Some((export.finish(), root))
}
