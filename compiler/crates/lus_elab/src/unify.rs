//! Unification: conversion with a handler that solves metavariables, and the
//! equations that wait.
//!
//! `unify` is `convert` in `Full` mode with the handler below, so there
//! is one traversal and not two. The handler does higher-order pattern
//! unification (`lang.md` 2.3): `?m` applied to distinct variables is solved
//! with the other side, renamed under its binders (`unify::rename`). Anything
//! else waits, and a whole fixed-point pass over the waiting equations is run again after
//! every `convert` in which a meta was solved.
//!
//! A `Runtime` meta is solved only under the local definitions that were in
//! force where it was made ([`Unifier::made_runtime`]), because a value that
//! rests on what a branch taught is not the value that runs.
//!
//! The end of a definition runs a fixed-point pass, takes the pinned step of `lang.md` 2.3, asks the
//! [`HoleSolver`] about every unsolved erased meta, and then reports the first
//! error that is left. An equation that only waits is no error of its own:
//! nothing showed it false. What is reported is the meta it waits on.

mod rename;

use std::collections::BTreeMap;
use std::rc::Rc;

use lus_core::conv::{Conv, ConvAt, ConvMode, FlexHandler, Step, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, SavedDefs, Unfolding, close_body, force, force_at_with};
use lus_core::ids::{GlobalId, Lvl, MetaId, Name, Origin, TelescopeId, TermId};
use lus_core::level::LevelGraph;
use lus_core::meta::MetaMode;
use lus_core::quote::{QuoteMode, quote};
use lus_core::term::Term;
use lus_core::value::{Elim, Head, Spine, UnfoldHead, Value};

use rename::{RenameError, rename};

/// Where an equation was made: the place in the source, and the names of the
/// locals by level. The depth of the context is the number of names.
///
/// # Invariants
///
/// `names` has one entry for each local in scope, outermost first, so the depth
/// of the context is its length. It is shared, not copied, with every equation
/// made at the same scope.
#[derive(Clone, Debug)]
pub struct UnifyAt {
    /// The use that made the equation.
    pub origin: Origin,
    /// The names of the locals in scope, outermost first.
    pub names: Rc<[Name]>,
}

impl UnifyAt {
    /// How many binders the two values stand under.
    pub fn depth(&self) -> Lvl {
        Lvl(u32::try_from(self.names.len()).unwrap_or(u32::MAX))
    }
}

/// Where a comparison found two values different: the sub-values, the path
/// to them, and the binders they stand under, outermost first.
///
/// # Invariants
///
/// `left` and `right` stand under the binders of the comparison, `under`, which
/// `path` went through; they are read at the depth of the equation plus those.
#[derive(Clone, Debug)]
pub struct Found {
    /// What was found there.
    pub left: Value,
    /// What was expected there.
    pub right: Value,
    /// The steps from the top of the comparison to the place.
    pub path: Vec<Step>,
    /// The binders between the top and the place, in order.
    pub under: Vec<Name>,
}

/// An equation that cannot hold: what LUS2001 is made of.
///
/// # Invariants
///
/// `left` and `right` are the two sides as the equation was made. `found`, when
/// set, is a place inside them; `defs` are the local definitions in force where
/// the equation was made, which printing and forcing must be done under.
#[derive(Clone)]
pub struct Mismatch {
    /// Where the equation was made.
    pub at: UnifyAt,
    /// What was found.
    pub left: Value,
    /// What was expected.
    pub right: Value,
    /// The sub-values where the difference is, the path to them, and the
    /// binders they stand under, when the comparison got that far.
    pub found: Option<Found>,
    /// The local definitions the values are to be forced and printed under.
    pub defs: SavedDefs,
}

impl Mismatch {
    /// The equation between two values as it was made, with no difference
    /// found in it yet. A cast of `lang.md` 3.4 keeps one so that the value it
    /// stands at reports it when the equation of an argument does not hold.
    ///
    /// # Cost
    ///
    /// Constant time: it moves what it is given.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::equation_at`.
    pub fn between(at: UnifyAt, left: Value, right: Value, defs: SavedDefs) -> Mismatch {
        Mismatch {
            at,
            left,
            right,
            found: None,
            defs,
        }
    }
}

/// What `unify` fails with.
pub enum UnifyError {
    /// The two values are different.
    Mismatch(Box<Mismatch>),
    /// The core gave up: a term too deep, or an id nobody holds.
    Core(CoreError),
}

/// What the end of a definition fails with. Only the first is reported.
pub enum EndError {
    /// An equation that was tried again and found different: LUS2001. An
    /// equation that only waits is not one of these (`lang.md` 2.3).
    Mismatch(Box<Mismatch>),
    /// A meta nothing solved: LUS2002, with the equations that wait on it
    /// ([`Unifier::waiting_on`]).
    Unsolved(MetaId),
    /// The core gave up.
    Core(CoreError),
}

impl From<CoreError> for UnifyError {
    fn from(error: CoreError) -> Self {
        UnifyError::Core(error)
    }
}

impl From<CoreError> for EndError {
    fn from(error: CoreError) -> Self {
        EndError::Core(error)
    }
}

/// What decides a hole that unification left open (`lang.md` section 3); a
/// real proof search has the real one.
pub trait HoleSolver {
    /// Tries to solve this meta, and says whether it did.
    fn solve(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        meta: MetaId,
    ) -> Result<bool, CoreError>;
}

/// The solver that decides nothing.
pub struct NoHoles;

impl HoleSolver for NoHoles {
    fn solve(
        &mut self,
        _cx: &mut Cx,
        _levels: &mut LevelGraph,
        _meta: MetaId,
    ) -> Result<bool, CoreError> {
        Ok(false)
    }
}

/// An equation that waits for a meta to be solved.
#[derive(Clone)]
struct Postponed {
    /// What the equation is called while it waits, so that a caller that
    /// covered it another way can take it back (`lang.md` 3.4).
    mark: u32,
    /// True while a cast of `lang.md` 3.4 stands over it. A held equation is
    /// neither tried again nor reported: the cast is the answer the checker is
    /// still working out, and it either takes the equation back or lets it go
    /// again.
    held: bool,
    at: UnifyAt,
    left: Value,
    right: Value,
    defs: SavedDefs,
    /// The unsolved metas the two sides mention, oldest first. It is what
    /// [`Unifier::waiting_on`] answers with, and it is filled once, at the end
    /// of the definition, because only there is it asked for and only there is
    /// every solution in.
    metas: Vec<MetaId>,
    /// What its last try read, or `None` when it was not tried since it was
    /// made or let go.
    read: Option<Read>,
}

/// What one try of a waiting equation read of the state it ran in. The try is
/// a function of that state: tried again while none of it changed, it gives
/// the same answer, so it waits without being tried.
#[derive(Clone)]
struct Read {
    /// The metas it asked for and found with no solution.
    metas: Vec<MetaId>,
    /// How many edges the graph of levels had.
    edges: u32,
    /// How many solutions had been taken back.
    taken_back: u64,
}

impl Read {
    /// Opens the reading of one try.
    fn begin(cx: &Cx) {
        cx.metas().begin_reading();
    }

    /// Closes it, with what it read.
    fn end(cx: &Cx, levels: &LevelGraph) -> Read {
        Read {
            metas: cx.metas().end_reading(),
            edges: levels.edge_count(),
            taken_back: cx.metas().taken_back(),
        }
    }
}

impl Postponed {
    /// Whether a try could answer otherwise than the last one: something it
    /// read has changed since, or it was never tried.
    fn may_answer_otherwise(&self, cx: &Cx, levels: &LevelGraph) -> bool {
        let Some(read) = &self.read else {
            return true;
        };
        read.edges != levels.edge_count()
            || read.taken_back != cx.metas().taken_back()
            || read.metas.iter().any(|&meta| cx.metas().is_solved(meta))
    }

    /// Where its comparison stands. An equation is always tried again whole,
    /// so it is always tried in `Full` mode.
    fn conv_at(&self) -> ConvAt {
        ConvAt {
            depth: self.at.depth(),
            mode: ConvMode::Full,
            origin: self.at.origin,
        }
    }

    /// The error this equation reports, with the sub-values a comparison found
    /// when one got that far.
    fn mismatch(&self, found: Option<Found>) -> Box<Mismatch> {
        Box::new(Mismatch {
            at: self.at.clone(),
            left: self.left.clone(),
            right: self.right.clone(),
            found,
            defs: self.defs.clone(),
        })
    }
}

/// What a fixed-point pass over the waiting equations fails with. It is what `unify` and
/// the end of a definition each turn into their own error.
enum Failed {
    /// An equation that was tried again and cannot hold.
    Mismatch(Box<Mismatch>),
    /// The core gave up.
    Core(CoreError),
}

impl From<CoreError> for Failed {
    fn from(error: CoreError) -> Self {
        Failed::Core(error)
    }
}

impl From<Failed> for UnifyError {
    fn from(failed: Failed) -> Self {
        match failed {
            Failed::Mismatch(mismatch) => UnifyError::Mismatch(mismatch),
            Failed::Core(error) => UnifyError::Core(error),
        }
    }
}

impl From<Failed> for EndError {
    fn from(failed: Failed) -> Self {
        match failed {
            Failed::Mismatch(mismatch) => EndError::Mismatch(mismatch),
            Failed::Core(error) => EndError::Core(error),
        }
    }
}

/// The equations of one definition at a time.
///
/// # Invariants
///
/// `postponed` is in the order the equations were made, and a pass tries them in
/// that order. A mark names one equation, or all the parts a pinned step made of
/// one. `made` is the mark of the equation the last [`Unifier::unify`] left
/// waiting, and `None` when it left none. `reported` is set only at the end of a
/// definition, by `record_waiting`. The whole unifier is `Clone`, and a
/// [`crate::ctx::Ctx::checkpoint`] copies it with its waiting equations.
#[derive(Clone, Default)]
pub struct Unifier {
    postponed: Vec<Postponed>,
    /// The mark the next equation that waits takes.
    next_mark: u32,
    /// The mark of the equation the last [`Unifier::unify`] left waiting.
    made: Option<u32>,
    /// The number of metas there were when the definition began.
    first_meta: u32,
    /// For each `Runtime` meta the elaborator announced, the local definitions
    /// that were in force where it was made.
    runtime: BTreeMap<MetaId, SavedDefs>,
    /// The equations that wait at the end of the definition, as LUS2002
    /// lists them, each with the metas it mentions.
    reported: Vec<Postponed>,
}

impl Unifier {
    /// A unifier with nothing waiting.
    pub fn new() -> Unifier {
        Unifier::default()
    }

    /// Marks the start of a definition: the metas made from here on are its
    /// own.
    ///
    /// # Cost
    ///
    /// Empties the waiting equations, the announced metas and the reported ones:
    /// linear in what they hold.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::begin_definition`, `crate::top::item_statement`.
    pub fn begin_definition(&mut self, cx: &Cx) {
        self.first_meta = cx.metas().count();
        self.postponed.clear();
        self.runtime.clear();
        self.reported.clear();
    }

    /// Notes where a `Runtime` meta was made. The elaborator calls this for
    /// every one it makes.
    ///
    /// Such a meta is solved only under the local definitions that were in
    /// force here (`lang.md` 2.3): in the branch where `b` is `a`,
    /// `?m = succ(a)` and `?m = succ(b)` are one equation, and outside it they
    /// are two programs, so a solution found inside the branch is not the
    /// value that runs.
    ///
    /// # Cost
    ///
    /// Copies the stack of local definitions in force ([`Cx::save_defs`]), linear in
    /// their number, and keeps it with the meta.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::meta_over`.
    pub fn made_runtime(&mut self, cx: &Cx, meta: MetaId) {
        self.runtime.insert(meta, cx.save_defs());
    }

    /// Makes `left`, what was found, equal to `right`, what was expected. `Ok`
    /// means they are equal or the equation waits.
    ///
    /// # Cost
    ///
    /// One [`convert`] of the two values in `Full` mode, whose cost is the core's
    /// (it reads both as far as they differ), and a copy of the stack of local
    /// definitions for the equation. A difference is looked at once more to see
    /// whether it waits on an unknown (`waits_on_an_argument`: a force and a walk of
    /// the unknowns of each differing part).
    ///
    /// When the comparison solves a meta, one [`Unifier::settle`] pass follows: every
    /// waiting equation whose last try read something that changed (a solved meta,
    /// a new edge of the level graph, a solution taken back) is converted again, and
    /// passes go on until one solves nothing. So one solution costs a conversion for
    /// each stale waiting equation, once per pass, and a definition with `w` equations
    /// waiting and `s` solutions can do `s` times `w` conversions. An equation
    /// none of whose reads changed is kept without a try.
    ///
    /// # Called by
    ///
    /// [`crate::ctx::Ctx::unify`].
    pub fn unify(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        at: UnifyAt,
        left: &Value,
        right: &Value,
    ) -> Result<(), UnifyError> {
        let equation = Postponed {
            mark: self.fresh_mark(),
            held: false,
            at,
            left: left.clone(),
            right: right.clone(),
            defs: cx.save_defs(),
            metas: Vec::new(),
            read: None,
        };
        let mut equation = equation;
        self.made = None;
        let mut solver = Solver::new(&self.runtime);
        Read::begin(cx);
        let answer = convert(cx, levels, equation.conv_at(), left, right, &mut solver);
        let answer = answer.inspect_err(|_| {
            let _ = Read::end(cx, levels);
        })?;
        let solved = solver.solved;
        match answer {
            Conv::Equal => {
                let _ = Read::end(cx, levels);
            }
            Conv::Stuck(_) => {
                equation.read = Some(Read::end(cx, levels));
                self.made = Some(equation.mark);
                self.postponed.push(equation);
            }
            Conv::Different {
                left,
                right,
                path,
                under,
            } => {
                let found = Found {
                    left,
                    right,
                    path,
                    under,
                };
                let waits = waits_on_an_argument(cx, &equation.at, &found);
                let read = Read::end(cx, levels);
                if waits? {
                    equation.read = Some(read);
                    self.made = Some(equation.mark);
                    self.postponed.push(equation);
                } else {
                    return Err(UnifyError::Mismatch(equation.mismatch(Some(found))));
                }
            }
        }
        // A solution may be what another equation was waiting for, and the
        // fixed-point passes are run here and never inside the handler.
        if solved {
            self.round(cx, levels)?;
        }
        Ok(())
    }

    /// Ends a definition: the pinned step, the holes, then the first error
    /// among what is left.
    ///
    /// # Cost
    ///
    /// One [`Unifier::settle`] and one [`Unifier::decide`]: see their costs.
    ///
    /// # Called by
    ///
    /// `crate::top::define`, `crate::top::declare`,
    /// [`crate::ctx::Ctx::end_of_definition`].
    pub fn end_of_definition(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        holes: &mut dyn HoleSolver,
    ) -> Result<(), EndError> {
        self.settle(cx, levels)?;
        self.decide(cx, levels, holes)
    }

    /// Tries every waiting equation again, which is what an unknown solved
    /// since the last one was tried may have decided.
    ///
    /// It is the half of the end of a definition that runs before the casts of
    /// `lang.md` 3.4 that waited are settled: what it fixes is what tells such
    /// a cast whether its two types are known. The pinned step of 2.3 waits for
    /// [`Unifier::decide`] instead, because it is never gone back on and a
    /// cast still holds the equation it left behind here.
    ///
    /// # Cost
    ///
    /// A pass over the waiting equations ([`Unifier::round`]), then the pinned step.
    /// The pinned step looks for its oldest candidate by reading every waiting
    /// equation in turn (a force of both sides and a walk of their unknowns),
    /// once for each candidate it takes, and a pass follows each, so it is
    /// quadratic in the number of waiting equations.
    ///
    /// # Called by
    ///
    /// [`Unifier::end_of_definition`], `crate::ctx::Ctx::settle_equations`,
    /// `crate::holes::Decide::refute_with`, `crate::holes::Decide::refute_under`.
    pub fn settle(&mut self, cx: &mut Cx, levels: &mut LevelGraph) -> Result<(), EndError> {
        // A meta may have been solved after the last equation was tried, so
        // an equation that became true is found true here and never reported.
        self.round(cx, levels)?;
        self.pinned_steps(cx, levels)
    }

    /// Takes the pinned step of `lang.md` 2.3, decides the holes, and reports
    /// the first error among what is left.
    ///
    /// # Cost
    ///
    /// A pass and the pinned step as in [`Unifier::settle`], then one visit of every
    /// meta the definition made. For each unsolved erased one, one call of
    /// `holes.solve`, a pass over the waiting equations if it solved, and, if not, one
    /// `quote` of its type to see whether it holds unknowns; the held ones are asked
    /// again until a round decides none. So up to the number of metas times the
    /// number of waiting equations, plus what the solver costs. At the end the
    /// unknowns of every waiting equation are listed (`record_waiting`: a walk of both
    /// sides of each).
    ///
    /// # Called by
    ///
    /// [`Unifier::end_of_definition`], `crate::reads::Reads::decide`,
    /// `crate::holes::Decide::solve`, `crate::holes::Decide::search`,
    /// `crate::holes::Decide::ask`.
    pub fn decide(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        holes: &mut dyn HoleSolver,
    ) -> Result<(), EndError> {
        // A cast settled before this solved the unknown that stood for its
        // value and let go of the equation it held, so both are taken in
        // first.
        self.round(cx, levels)?;
        self.pinned_steps(cx, levels)?;
        // `holes` decides the holes here, between the pinned step and the
        // errors. `NoHoles` decides none.
        // A goal that still holds an unknown is not decided (`lang.md` 3.1,
        // "When"). The unknown may be a hole made later, as the proof of
        // the `cast` a list given to an erased array is, which the proof of
        // its length holds: such a goal is decided again once a hole after
        // it was.
        let mut held = Vec::new();
        let mut index = self.first_meta;
        while index < cx.metas().count() {
            let meta = MetaId::new(index);
            index = index.saturating_add(1);
            if cx.metas().is_solved(meta) || cx.metas().mode(meta) != Some(MetaMode::Erased) {
                continue;
            }
            if holes.solve(cx, levels, meta)? {
                self.round(cx, levels)?;
            } else if !self.holes_in_goal(cx, meta).is_empty() {
                held.push(meta);
            }
        }
        loop {
            let mut decided = false;
            for meta in std::mem::take(&mut held) {
                if cx.metas().is_solved(meta) {
                    continue;
                }
                if holes.solve(cx, levels, meta)? {
                    self.round(cx, levels)?;
                    decided = true;
                } else {
                    held.push(meta);
                }
            }
            if !decided {
                break;
            }
        }
        // An equation that still waits is not a mismatch: nothing showed it
        // false, it waits on an unknown (`lang.md` 2.3). What is reported is
        // the oldest unsolved meta, and `waiting_on` gives the equations that
        // go under it.
        self.record_waiting(cx);
        for index in self.first_meta..cx.metas().count() {
            let meta = MetaId::new(index);
            if !cx.metas().is_solved(meta) {
                return Err(EndError::Unsolved(meta));
            }
        }
        if let Some(first) = self.postponed.iter().find(|equation| !equation.held) {
            // Every meta of the definition is solved and an equation still
            // waits. A pass decides an equation once the metas it waits on
            // are solved, so this means it waits on a meta of an earlier
            // definition that nothing solved.
            return Err(EndError::Mismatch(first.mismatch(None)));
        }
        Ok(())
    }

    /// The unknowns of this definition that the type of `meta` holds and
    /// that are not solved, other than `meta` itself.
    fn holes_in_goal(&self, cx: &mut Cx, meta: MetaId) -> Vec<MetaId> {
        let Some(ty) = cx.metas().ty(meta).cloned() else {
            return Vec::new();
        };
        cx.metas().begin_reading();
        let quoted = quote(cx, Lvl(0), &ty, QuoteMode::Folded);
        let read = cx.metas().end_reading();
        if quoted.is_err() {
            return Vec::new();
        }
        read.into_iter()
            .filter(|found| *found != meta && found.index() >= self.first_meta)
            .collect()
    }

    /// How many equations wait.
    pub fn postponed(&self) -> usize {
        self.postponed.len()
    }

    /// The mark of the equation the last [`Unifier::unify`] left waiting, when it
    /// left one.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::waiting_equation`.
    pub fn made(&self) -> Option<u32> {
        self.made
    }

    /// Whether the equation of a mark still waits. One that no longer does was
    /// found true, or was taken back.
    ///
    /// # Cost
    ///
    /// A scan of the waiting equations, linear in their number.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::equation_waits`.
    pub fn waits(&self, mark: u32) -> bool {
        self.postponed.iter().any(|equation| equation.mark == mark)
    }

    /// Takes back one equation that waits.
    ///
    /// It is what a cast of `lang.md` 3.4 does once it has wrapped the value:
    /// the value has the type its place asks for by then, so the equation
    /// between the type it had and that one owes nothing. A cast is made only
    /// between two types that hold no unknown, so the equation could have
    /// solved none either.
    ///
    /// # Cost
    ///
    /// A scan of the waiting equations, linear in their number.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::forget_equation`.
    pub fn forget(&mut self, mark: u32) {
        self.postponed.retain(|equation| equation.mark != mark);
    }

    /// Holds one equation while a cast of `lang.md` 3.4 is worked out over it:
    /// it is not tried again and it is not reported until it is let go.
    ///
    /// # Cost
    ///
    /// A scan of the waiting equations, linear in their number.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::hold_equation`.
    pub fn hold(&mut self, mark: u32) {
        self.set_held(mark, true);
    }

    /// Lets a held equation go again, which is what happens when no cast could
    /// be made: the equation is the unifier's own once more.
    ///
    /// # Cost
    ///
    /// A scan of the waiting equations, linear in their number.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::release_equation`.
    pub fn release(&mut self, mark: u32) {
        self.set_held(mark, false);
    }

    fn set_held(&mut self, mark: u32, held: bool) {
        for equation in &mut self.postponed {
            if equation.mark == mark {
                equation.held = held;
                // A held equation answers otherwise than a free one, so the
                // next pass tries it again.
                equation.read = None;
            }
        }
    }

    /// The mark of the next equation that waits.
    fn fresh_mark(&mut self) -> u32 {
        let mark = self.next_mark;
        self.next_mark = self.next_mark.saturating_add(1);
        mark
    }

    /// The equations that still wait and that mention this meta, oldest
    /// first. It is what goes under LUS2002, so it is asked right after
    /// [`Unifier::end_of_definition`] answered [`EndError::Unsolved`].
    ///
    /// A meta is mentioned when it stands anywhere in either side, through
    /// the solution of another meta too. None of these is a difference, so
    /// each one has no `found`.
    ///
    /// # Cost
    ///
    /// A scan of the reported equations, each searched for the meta, and a copy of
    /// each that mentions it.
    ///
    /// # Called by
    ///
    /// `crate::error::Ctx::unsolved`.
    pub fn waiting_on(&self, meta: MetaId) -> Vec<Mismatch> {
        self.reported
            .iter()
            .filter(|equation| equation.metas.contains(&meta))
            .map(|equation| *equation.mismatch(None))
            .collect()
    }

    /// Notes, for each equation that still waits, the metas it mentions. It
    /// runs once the fixed-point passes are over, so every solution a meta got is in.
    ///
    /// A value that cannot be written out is left mentioning nothing: this
    /// only decides what an error shows under LUS2002, and the error itself
    /// is reported either way. So an empty list under LUS2002 means either
    /// that no equation waits on that meta or that one could not be written
    /// out.
    ///
    /// An equation between two instances of one `type` is one equation for
    /// each pair of arguments, since a `type` former gives two types that are
    /// the same only at the same arguments (`lang.md` 2.4). So it is reported
    /// as those, and each one that waits on the meta is listed: the two sides
    /// of an `Eq` are two equations. A declared function is not taken apart,
    /// since two calls of it may be equal at different arguments.
    fn record_waiting(&mut self, cx: &mut Cx) {
        let mut out = Vec::with_capacity(self.postponed.len());
        for equation in &self.postponed {
            let saved = cx.swap_defs(equation.defs.clone());
            let mut todo = vec![(equation.left.clone(), equation.right.clone())];
            while let Some((left, right)) = todo.pop() {
                if let Some(parts) = former_parts(cx, &left, &right) {
                    // The parts are taken from the end, so they go in reversed
                    // to come out left to right.
                    todo.extend(parts.into_iter().rev());
                    continue;
                }
                let depth = equation.at.depth();
                let mut metas = mentioned_metas(cx, depth, &left).unwrap_or_default();
                metas.extend(mentioned_metas(cx, depth, &right).unwrap_or_default());
                metas.sort();
                metas.dedup();
                out.push(Postponed {
                    left,
                    right,
                    metas,
                    ..equation.clone()
                });
            }
            let _ = cx.swap_defs(saved);
        }
        self.reported = out;
    }

    // ---- the waiting equations ---------------------------------------------

    /// Tries every waiting equation again, oldest first, until a whole pass
    /// solves nothing. Each one is tried under the local definitions that were
    /// in force where it was made.
    fn round(&mut self, cx: &mut Cx, levels: &mut LevelGraph) -> Result<(), Failed> {
        loop {
            let mut solved = false;
            let mut failure = None;
            let waiting = std::mem::take(&mut self.postponed);
            let mut kept = Vec::with_capacity(waiting.len());
            for mut equation in waiting {
                // Once one equation failed the definition is over, and the
                // rest are left as they are. An equation none of whose reads
                // changed would give the answer it gave, and waits as it is.
                if failure.is_some() || !equation.may_answer_otherwise(cx, levels) {
                    kept.push(equation);
                    continue;
                }
                let held = equation.held;
                let mut solver = Solver::new(&self.runtime);
                let saved = cx.swap_defs(equation.defs.clone());
                Read::begin(cx);
                let answer = convert(
                    cx,
                    levels,
                    equation.conv_at(),
                    &equation.left,
                    &equation.right,
                    &mut solver,
                );
                solved |= solver.solved;
                // The local definitions of the equation are still in force, so
                // that a difference is read under them, as the comparison was.
                let decided = match answer {
                    Err(error) => Err(Failed::Core(error)),
                    Ok(Conv::Equal) => Ok(false),
                    Ok(Conv::Stuck(_)) => Ok(true),
                    Ok(Conv::Different {
                        left,
                        right,
                        path,
                        under,
                    }) => {
                        let found = Found {
                            left,
                            right,
                            path,
                            under,
                        };
                        match waits_on_an_argument(cx, &equation.at, &found) {
                            Err(error) => Err(Failed::Core(error)),
                            Ok(true) => Ok(true),
                            // An equation a cast of `lang.md` 3.4 holds is
                            // never the error: the cast is the answer the
                            // checker is still working out, and it either
                            // takes the equation back or lets it go again.
                            Ok(false) if held => Ok(true),
                            // The error is this equation's own, with the values
                            // and the definitions it was made with.
                            Ok(false) => Err(Failed::Mismatch(equation.mismatch(Some(found)))),
                        }
                    }
                };
                let read = Read::end(cx, levels);
                let _ = cx.swap_defs(saved);
                match decided {
                    Ok(true) => {
                        equation.read = Some(read);
                        kept.push(equation);
                    }
                    Ok(false) => {}
                    Err(error) => failure = Some(error),
                }
            }
            self.postponed = kept;
            if let Some(failure) = failure {
                return Err(failure);
            }
            if !solved {
                return Ok(());
            }
        }
    }

    // ---- the pinned step ---------------------------------------------------

    /// The step of `lang.md` 2.3, as often as it applies: the oldest waiting
    /// equation between two calls of one global that mentions an erased meta
    /// is replaced by the equations of its arguments, left to right.
    ///
    /// It is never gone back on: what fails after it is the error. The
    /// equations of the arguments carry the place and the scope of the equation
    /// the step started from, so a failure among them still stands where the
    /// source wrote it and names the argument that differs. Reporting the
    /// equation the step started from instead would print an equation that the
    /// solutions found since have made true, which is two texts that read the
    /// same and no difference at all.
    fn pinned_steps(&mut self, cx: &mut Cx, levels: &mut LevelGraph) -> Result<(), EndError> {
        loop {
            let Some((place, parts)) = self.pinned_candidate(cx)? else {
                return Ok(());
            };
            let equation = self.postponed.remove(place);
            // The parts take the mark and the hold of the equation the step
            // started from: a cast of `lang.md` 3.4 that stands over it takes
            // them all back, or lets them all go, as one answer.
            let marks = vec![equation.mark; parts.len()];
            let held = equation.held;
            let made: Vec<Postponed> = parts
                .into_iter()
                .zip(marks)
                .map(|((left, right), mark)| Postponed {
                    mark,
                    held,
                    at: equation.at.clone(),
                    left,
                    right,
                    defs: equation.defs.clone(),
                    metas: Vec::new(),
                    read: None,
                })
                .collect();
            // They take the place the equation had, so the order of the
            // equations is still the order of the source.
            let mut after = self.postponed.split_off(place);
            self.postponed.extend(made);
            self.postponed.append(&mut after);
            match self.round(cx, levels) {
                Ok(()) => {}
                Err(Failed::Mismatch(found)) => return Err(EndError::Mismatch(found)),
                Err(Failed::Core(error)) => return Err(EndError::Core(error)),
            }
        }
    }

    /// The oldest waiting equation the step applies to, with the equations of
    /// its arguments.
    fn pinned_candidate(&self, cx: &mut Cx) -> Result<Option<(usize, Parts)>, CoreError> {
        for (place, equation) in self.postponed.iter().enumerate() {
            let saved = cx.swap_defs(equation.defs.clone());
            let found = pinned_parts(cx, equation);
            let _ = cx.swap_defs(saved);
            if let Some(parts) = found? {
                return Ok(Some((place, parts)));
            }
        }
        Ok(None)
    }
}

/// The equations the pinned step makes out of one: a pair for each pair of
/// arguments, left to right.
type Parts = Vec<(Value, Value)>;

/// The equations of the arguments of one waiting equation, when the pinned
/// step applies to it.
///
/// "Forced" here is forcing that stops at a glued call (`Unfolding::No`): it
/// sees through solved metas and defined variables, which is what leaves two
/// calls of one global as the two `Unfold` values the step is about. Forcing
/// all the way would run the two calls and there would be no call left to
/// compare.
fn pinned_parts(cx: &mut Cx, equation: &Postponed) -> Result<Option<Parts>, CoreError> {
    let depth = equation.at.depth();
    let left = force_at_with(cx, equation.left.clone(), 0, Unfolding::No)?;
    let right = force_at_with(cx, equation.right.clone(), 0, Unfolding::No)?;
    let (Some((left_head, left_spine)), Some((right_head, right_spine))) =
        (global_call(&left), global_call(&right))
    else {
        return Ok(None);
    };
    if left_head != right_head {
        return Ok(None);
    }
    let Some(parts) = spine_parts(left_spine, right_spine) else {
        return Ok(None);
    };
    // The step may choose one solution among several, which is harmless only
    // where nothing of it runs. So the equation has to have an unknown in it,
    // and every unknown it has has to be erased (`lang.md` 2.3): an equation
    // that mentions a runtime one does not take the step either.
    let mut metas = mentioned_metas(cx, depth, &left)?;
    metas.extend(mentioned_metas(cx, depth, &right)?);
    if metas.is_empty()
        || !metas
            .iter()
            .all(|&meta| cx.metas().mode(meta) == Some(MetaMode::Erased))
    {
        return Ok(None);
    }
    Ok(Some(parts))
}

/// The pairs of arguments of two instances of one `type` former, left to
/// right, or `None` when the two values are not that.
fn former_parts(cx: &mut Cx, left: &Value, right: &Value) -> Option<Parts> {
    // `Eq(a, b)` is a call of the definition whose value is the `type`, so
    // the two are forced all the way to the former.
    let left = force(cx, left.clone()).ok()?;
    let right = force(cx, right.clone()).ok()?;
    match (left, right) {
        (Value::TypeCon(left, left_args), Value::TypeCon(right, right_args))
            if left == right && left_args.len() == right_args.len() =>
        {
            Some(
                left_args
                    .iter()
                    .cloned()
                    .zip(right_args.iter().cloned())
                    .collect(),
            )
        }
        _ => None,
    }
}

/// The global a stuck or glued call is a call of, with what waits on it.
fn global_call(value: &Value) -> Option<(GlobalId, &Spine)> {
    match value {
        Value::Unfold(UnfoldHead::Global(id), spine, _) => Some((*id, spine)),
        Value::Rigid(Head::Global(id), spine) => Some((*id, spine)),
        _ => None,
    }
}

/// The arguments of two spines, pairwise, or `None` when they do not pair up.
fn spine_parts(left: &Spine, right: &Spine) -> Option<Parts> {
    if left.len() != right.len() {
        return None;
    }
    let mut parts = Vec::new();
    for (left, right) in left.iter().zip(right.iter()) {
        match (left, right) {
            (Elim::App(left), Elim::App(right)) if left.len() == right.len() => {
                parts.extend(left.iter().cloned().zip(right.iter().cloned()));
            }
            _ => return None,
        }
    }
    Some(parts)
}

/// Whether a difference the comparison found may still turn into an answer, so
/// that the equation waits instead of failing.
///
/// The sub-values stand under the binders the comparison went through, so they
/// are read at that depth.
fn waits_on_an_argument(cx: &mut Cx, at: &UnifyAt, found: &Found) -> Result<bool, CoreError> {
    let under = u32::try_from(found.under.len()).unwrap_or(u32::MAX);
    let depth = Lvl(at.depth().0.saturating_add(under));
    Ok(waits_on_its_arguments(cx, depth, &found.left)?
        || waits_on_its_arguments(cx, depth, &found.right)?)
}

/// True when this value is a call of a global with no body whose arguments hold
/// an unknown.
///
/// A global with no body is an `extern` or an `axiom`, so nothing unfolds the
/// call: what it is turns on its arguments alone. `nat(?count)` is such a call,
/// and `nat(1)` is the closed number `1` (`lang.md` 2.11), so the call against
/// `1` decides nothing until `?count` is known. Such an equation waits, as one
/// that meets a stuck `match` does (`lang.md` 2.3), and is tried again when the
/// unknown is solved. Once every unknown of the call is solved the call is what
/// it is, and a difference is a mismatch.
fn waits_on_its_arguments(cx: &mut Cx, depth: Lvl, value: &Value) -> Result<bool, CoreError> {
    let forced = force_at_with(cx, value.clone(), 0, Unfolding::No)?;
    let Value::Rigid(Head::Global(id), spine) = forced else {
        return Ok(false);
    };
    let has_body = cx
        .signature()
        .global(id)
        .is_some_and(|decl| decl.body.is_some());
    if has_body {
        return Ok(false);
    }
    let mut arguments: Vec<Value> = Vec::new();
    for elim in spine.iter() {
        if let Elim::App(args) = elim {
            arguments.extend(args.iter().cloned());
        }
    }
    for argument in arguments {
        if !mentioned_metas(cx, depth, &argument)?.is_empty() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Every unsolved meta a value mentions, in the order the metas were made and
/// each one once. It is what says whether a type is fully known, which is what
/// the casts of `lang.md` 3.4 wait for.
///
/// The answer is about the term `quote` in `Folded` mode writes, with no glued
/// call unfolded and every solved meta replaced by its solution: the equation
/// as a reader of it would see it. A meta reached only through the solution
/// of another one counts, and a solved meta does not. The term is read
/// without being written.
///
/// # Cost
///
/// One [`lus_core::quote::unsolved_metas`] of the value: a walk of the whole
/// value in `Folded` mode, with each solved meta replaced by its solution.
/// Callers that ask it of many values, or of one value at many places, walk it
/// each time.
///
/// # Called by
///
/// `crate::tokens::mentions_an_unknown`, `crate::equal_types::is_known`,
/// `crate::ctx::Ctx::decide_holes_in`, `crate::call::waits_for_tokens`,
/// `crate::call::pairs_before_requests`.
pub fn mentioned_metas(cx: &mut Cx, depth: Lvl, value: &Value) -> Result<Vec<MetaId>, CoreError> {
    lus_core::quote::unsolved_metas(cx, depth, value)
}

// ---- the handler -------------------------------------------------------------

/// The handler: higher-order pattern unification. It solves and never
/// compares, so it never calls `convert`.
struct Solver<'a> {
    /// True once this run solved a meta, which is what asks for a new pass over
    /// the waiting equations.
    solved: bool,
    /// Where each `Runtime` meta of the definition was made.
    runtime: &'a BTreeMap<MetaId, SavedDefs>,
}

impl<'a> Solver<'a> {
    /// A handler that has solved nothing yet.
    fn new(runtime: &'a BTreeMap<MetaId, SavedDefs>) -> Solver<'a> {
        Solver {
            solved: false,
            runtime,
        }
    }

    /// True when this meta may be solved where the comparison stands.
    ///
    /// An `Erased` meta always may: its solution is checked by the core where
    /// it stands and never runs. A `Runtime` one may only under the local
    /// definitions that were in force where it was made (`lang.md` 2.3), so
    /// leaving a branch is fine and entering one is not. One nobody announced
    /// may only when no definition is in force at all.
    fn may_solve(&self, cx: &Cx, meta: MetaId) -> bool {
        if cx.metas().mode(meta) != Some(MetaMode::Runtime) {
            return true;
        }
        // Nothing was taught, so no solution can rest on it. It is also the
        // common case, and answering it here costs no copy of the stack.
        if cx.def_count() == 0 {
            return true;
        }
        match self.runtime.get(&meta) {
            Some(kept) => cx.save_defs().is_prefix_of(kept),
            None => false,
        }
    }

    /// Solves `meta`, applied to the variables of `pattern`, with `value`, and
    /// says whether it did. A check that the renaming failed is a `false`, and
    /// the equation waits.
    fn solve(
        &mut self,
        cx: &mut Cx,
        at: ConvAt,
        meta: MetaId,
        pattern: &Pattern,
        value: &Value,
    ) -> Result<bool, CoreError> {
        if !self.may_solve(cx, meta) {
            return Ok(false);
        }
        // `?m(x)(y)` is `v` when `?m(x)` is the function of `y` whose body is
        // `v`: the binders of that function are the ones the type of the
        // meta gives it. A type that is no such function yet says nothing,
        // and the equation waits.
        let inner = match (pattern.called, pattern.more.is_empty()) {
            (false, _) => None,
            (true, true) => Some(cx.store_mut().add_telescope(&[])),
            (true, false) => {
                match inner_telescope(cx, meta, pattern.levels.len(), pattern.more.len())? {
                    Some(telescope) => Some(telescope),
                    None => return Ok(false),
                }
            }
        };
        let variables: Vec<Lvl> = pattern
            .levels
            .iter()
            .chain(&pattern.more)
            .copied()
            .collect();
        let body = match rename(cx, meta, at.depth, &variables, value) {
            Ok(body) => body,
            Err(RenameError::Blocked(_)) => return Ok(false),
            Err(RenameError::Core(error)) => return Err(error),
        };
        // `?m(x)()` is `v` when `?m(x)` is the function of no parameter whose
        // body is `v` (`lang.md` 2.3). The variables of the pattern are the
        // binders outside it, so the body reads them where it did.
        let body = match inner {
            Some(telescope) => cx
                .store_mut()
                .add(Term::Lam(telescope, body), Origin::CHECKER),
            None => body,
        };
        let solution = solution_value(cx, meta, pattern.levels.len(), body)?;
        cx.metas_mut().solve(meta, solution)?;
        self.solved = true;
        Ok(true)
    }
}

impl FlexHandler for Solver<'_> {
    fn flex(
        &mut self,
        cx: &mut Cx,
        at: ConvAt,
        flexible: (MetaId, &Spine),
        other: &Value,
    ) -> Result<Option<Conv>, CoreError> {
        // The speculative attempt may be thrown away, so nothing is solved and
        // nothing is recorded there.
        if at.mode == ConvMode::Rigid {
            return Ok(None);
        }
        let (meta, spine) = flexible;
        let Some(pattern) = pattern_of(cx, spine)? else {
            return Ok(None);
        };
        let mut order = vec![(meta, pattern, other.clone())];
        // Two metas that are both patterns: the one made later is solved with
        // the one made earlier, and the other way when the scope check
        // refuses.
        if let Value::Flex(other_meta, other_spine) = other
            && *other_meta != meta
            && let Some(other_pattern) = pattern_of(cx, other_spine)?
        {
            let theirs = (*other_meta, other_pattern, Value::Flex(meta, spine.clone()));
            if other_meta.index() > meta.index() {
                order.insert(0, theirs);
            } else {
                order.push(theirs);
            }
        }
        for (meta, pattern, value) in order {
            if self.solve(cx, at, meta, &pattern, &value)? {
                return Ok(Some(Conv::Equal));
            }
        }
        Ok(None)
    }
}

/// What a meta is applied to when its spine is a pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Pattern {
    /// The distinct variables of its context it is applied to.
    levels: Vec<Lvl>,
    /// True when the meta, applied to its context, is then called: it
    /// stands for a function (`lang.md` 2.3).
    called: bool,
    /// The distinct variables that call is made with, which are none of
    /// `levels`. A call with no argument is the call of a function of no
    /// parameter.
    more: Vec<Lvl>,
}

/// The pattern of a spine, or `None` when it is no pattern.
///
/// A meta is a function of its context and is applied to it at once, so its
/// spine is one call, or nothing when its context is empty. The elaborator
/// never applies a meta to an empty context, so a call with no argument is
/// the call of a function of no parameter, which the source wrote: `h()`
/// with `h` unknown. It stays a pattern, as a call with more arguments
/// would when they are distinct variables: its one solution is a function of
/// no parameter. A call with no argument and its head are two values, so
/// `?m()` is never solved as `?m`.
///
/// A meta that stands for a function may be called with variables too:
/// `?R(state)` under the binder `state`. The variables of the two calls
/// together are distinct, so the equation has one solution, the function of
/// `state` (`lang.md` 2.3).
fn pattern_of(cx: &Cx, spine: &Spine) -> Result<Option<Pattern>, CoreError> {
    let none: &[Value] = &[];
    let (args, called, then): (&[Value], bool, &[Value]) = match spine.as_slice() {
        [] => (none, false, none),
        [Elim::App(args)] if args.is_empty() => (none, true, none),
        [Elim::App(args)] => (args, false, none),
        [Elim::App(args), Elim::App(then)] if !args.is_empty() => (args, true, then),
        _ => return Ok(None),
    };
    let mut levels: Vec<Lvl> = Vec::with_capacity(args.len());
    let mut more: Vec<Lvl> = Vec::with_capacity(then.len());
    // The levels met so far, by level: a meta takes every local in scope,
    // so a search of the list for each would be quadratic in the scope.
    let mut seen: Vec<bool> = Vec::new();
    for (argument, first) in args
        .iter()
        .map(|one| (one, true))
        .chain(then.iter().map(|one| (one, false)))
    {
        let Some(level) = spine_variable(cx, argument)? else {
            return Ok(None);
        };
        let at = level.0 as usize;
        if seen.len() <= at {
            seen.resize(at + 1, false);
        }
        if seen.get(at).copied().unwrap_or(false) {
            return Ok(None);
        }
        if let Some(slot) = seen.get_mut(at) {
            *slot = true;
        }
        match first {
            true => levels.push(level),
            false => more.push(level),
        }
    }
    Ok(Some(Pattern {
        levels,
        called,
        more,
    }))
}

/// The binders of the function a meta stands for once it is applied to the
/// `binders` variables of its context, written under them: the telescope of
/// the lambda its solution is. `None` when the type of the meta is not known
/// to be a function of `count` binders there.
fn inner_telescope(
    cx: &mut Cx,
    meta: MetaId,
    binders: usize,
    count: usize,
) -> Result<Option<TelescopeId>, CoreError> {
    let ty = cx.metas().ty(meta).cloned().ok_or(CoreError::BadId)?;
    let Value::Pi(closure, _) = force(cx, ty)? else {
        return Ok(None);
    };
    if cx.store().telescope_len(closure.telescope) as usize != binders {
        return Ok(None);
    }
    let depth = Lvl(u32::try_from(binders).map_err(|_| CoreError::TooDeep)?);
    let fresh: Vec<Value> = (0..depth.0).map(|level| Value::var(Lvl(level))).collect();
    let result = close_body(cx, &closure, &fresh, 0)?;
    let result = force(cx, result)?;
    let Value::Pi(inner, _) = &result else {
        return Ok(None);
    };
    if cx.store().telescope_len(inner.telescope) as usize != count {
        return Ok(None);
    }
    let written = quote(cx, depth, &result, QuoteMode::Folded)?;
    Ok(match cx.store().term(written) {
        Some(Term::Pi(telescope, _, _)) => Some(telescope),
        _ => None,
    })
}

/// The variable one argument of a spine stands for.
///
/// It is read as it stands first, so a rigid variable with nothing on it is a
/// variable here *even when a `match` defined it*: a meta made outside a
/// branch is still solved inside it, as a function of `n`, where `n` is
/// `succ(k)`. Only something else is forced.
fn spine_variable(cx: &Cx, value: &Value) -> Result<Option<Lvl>, CoreError> {
    if let Value::Rigid(Head::Var(level), spine) = value
        && spine.is_empty()
    {
        return Ok(Some(*level));
    }
    // A value a name stands for is the variable of the name (`lang.md` 4.2).
    if let Some(level) = cx.named(value) {
        return Ok(Some(level));
    }
    match force(cx, value.clone())? {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => Ok(Some(level)),
        _ => Ok(None),
    }
}

/// The value a meta is solved with: its solution's body under one binder for
/// each variable of its spine.
///
/// The binders are the telescope of the meta's type, which is a `Pi` over the
/// context the meta was made in. A meta of an empty context takes no binder
/// at all, and its solution is the body itself: a `Lam` of no binder would be
/// a function of no parameter, which is another value than its result.
fn solution_value(
    cx: &mut Cx,
    meta: MetaId,
    binders: usize,
    body: TermId,
) -> Result<Value, CoreError> {
    if binders == 0 {
        return lus_core::eval::eval(cx, &lus_core::value::Env::empty(), body);
    }
    let ty = cx.metas().ty(meta).cloned().ok_or(CoreError::BadId)?;
    let Value::Pi(closure, _) = force(cx, ty)? else {
        // The elaborator makes a meta as a function of its context, so the
        // type of one with a spine is a `Pi` of that many binders.
        return Err(CoreError::Malformed);
    };
    if cx.store().telescope_len(closure.telescope) as usize != binders {
        return Err(CoreError::Malformed);
    }
    Ok(Value::Lam(lus_core::value::Closure { body, ..closure }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_core::eval::eval;
    use lus_core::ids::Mark;
    use lus_core::integer::IntegerType;
    use lus_core::meta::MetaMode;
    use lus_core::testing::Prelude;
    use lus_core::value::{Args, Env};

    /// `?m() = 5`, with `?m` of an empty context, solves `?m` with the
    /// function of no parameter that gives 5, and not with 5.
    #[test]
    fn a_meta_called_with_no_argument_is_solved_with_a_function() {
        let p = Prelude::new(true);
        let mut b = p.b;
        let u64_ty = b.sort();
        let fun_ty = b.pi(&[], u64_ty);
        let mut cx = b.take_cx();
        let ty = eval(&cx, &Env::empty(), fun_ty).unwrap_or(Value::Integer(IntegerType::U64, 0));
        let meta = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
        let nowhere = BTreeMap::new();
        let mut solver = Solver::new(&nowhere);
        let at = ConvAt {
            depth: Lvl(0),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let spine = Spine::one(Elim::App(Args::from(Vec::new())));
        let answer = solver.flex(
            &mut cx,
            at,
            (meta, &spine),
            &Value::Integer(IntegerType::U64, 5),
        );
        assert!(matches!(answer, Ok(Some(Conv::Equal))), "{answer:?}");
        let solution = cx.metas().lookup(meta).cloned();
        let Some(Value::Lam(closure)) = solution else {
            panic!("the solution is a function: {solution:?}");
        };
        assert_eq!(cx.store().telescope_len(closure.telescope), 0);
        let called = lus_core::eval::apply(&cx, Value::Lam(closure), Args::from(Vec::new()));
        assert!(
            matches!(called, Ok(Value::Integer(IntegerType::U64, 5))),
            "{called:?}"
        );
    }

    /// A spine with a binder but a type that is no `Pi` is a fault of the
    /// compiler and not a panic.
    #[test]
    fn a_meta_whose_type_is_no_function_is_malformed() {
        let mut p = Prelude::new(true);
        let mut cx = p.b.take_cx();
        let ty = Value::TypeCon(p.nat, Args::from(Vec::new()));
        let meta = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
        let body = cx
            .store_mut()
            .add(Term::Integer(IntegerType::U64, 1), Origin::CHECKER);
        assert_eq!(
            solution_value(&mut cx, meta, 1, body).err(),
            Some(CoreError::Malformed)
        );
    }

    /// A spine that is not one call of distinct variables is no pattern.
    #[test]
    fn a_spine_is_a_pattern_only_when_it_is_distinct_variables() {
        let mut p = Prelude::new(true);
        let nat_ty = p.nat_ty;
        let x = p.b.binder(Mark::Many, "x", nat_ty);
        let _ = x;
        let cx = p.b.take_cx();
        let variables = |levels: &[u32]| -> Spine {
            let args: Vec<Value> = levels.iter().map(|&l| Value::var(Lvl(l))).collect();
            Spine::from(vec![Elim::App(Args::from(args))])
        };
        let pattern = |levels: &[u32], called: bool| Pattern {
            levels: levels.iter().map(|&l| Lvl(l)).collect(),
            called,
            more: Vec::new(),
        };
        assert_eq!(
            pattern_of(&cx, &variables(&[0, 1])),
            Ok(Some(pattern(&[0, 1], false)))
        );
        // The same variable twice is no pattern.
        assert_eq!(pattern_of(&cx, &variables(&[0, 0])), Ok(None));
        // Nothing applied at all is the pattern of no binder.
        assert_eq!(
            pattern_of(&cx, &Spine::new()),
            Ok(Some(pattern(&[], false)))
        );
        // A call with no argument is a call, and not the meta alone.
        assert_eq!(
            pattern_of(&cx, &variables(&[])),
            Ok(Some(pattern(&[], true)))
        );
        // The same after the context.
        let mut then_called = variables(&[1, 0]);
        then_called.push(Elim::App(Args::from(Vec::new())));
        assert_eq!(
            pattern_of(&cx, &then_called),
            Ok(Some(pattern(&[1, 0], true)))
        );
        // A call with other variables after the context is the pattern of
        // a function of them.
        let mut then_applied = variables(&[1, 0]);
        then_applied.extend(variables(&[2]));
        assert_eq!(
            pattern_of(&cx, &then_applied),
            Ok(Some(Pattern {
                levels: vec![Lvl(1), Lvl(0)],
                called: true,
                more: vec![Lvl(2)],
            }))
        );
        // A variable of the context given again is no pattern.
        let mut again = variables(&[1, 0]);
        again.extend(variables(&[0]));
        assert_eq!(pattern_of(&cx, &again), Ok(None));
        // Two calls with no argument are no pattern.
        let twice = Spine::from(vec![
            Elim::App(Args::from(Vec::new())),
            Elim::App(Args::from(Vec::new())),
        ]);
        assert_eq!(pattern_of(&cx, &twice), Ok(None));
        // A projection on a meta is no pattern.
        let projected = Spine::one(Elim::Proj(0, Name(0)));
        assert_eq!(pattern_of(&cx, &projected), Ok(None));
        // An argument that is not a variable is no pattern.
        let literal = Spine::one(Elim::App(Args::from([Value::Integer(IntegerType::U64, 1)])));
        assert_eq!(pattern_of(&cx, &literal), Ok(None));
    }
}
