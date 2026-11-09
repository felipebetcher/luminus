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
//! A meta that stands for a value the source wrote, whose term is put off, is
//! solved by no comparison ([`Unifier::reserve`]). An equation that would
//! solve it waits on it, and is tried again once the value is in, so a value
//! it does not meet is its error and never a value put in place of the one
//! written.
//!
//! The end of a definition runs a fixed-point pass, takes the pinned step of `lang.md` 2.3, asks the
//! [`HoleSolver`] about every unsolved erased meta, and then reports the first
//! error that is left. An equation that only waits is no error of its own:
//! nothing showed it false. What is reported is the meta it waits on.

mod rename;

use std::collections::BTreeMap;
use std::rc::Rc;

use lus_core::conv::{Conv, ConvAt, ConvMode, FlexHandler, Step, convert_against, convert_in};
use lus_core::eval::{Cx, SavedDefs, Unfolding, force, force_at_with};
use lus_core::level::LevelGraph;
use lus_core::meta::MetaMode;
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::{Elim, Head, Spine, Value};
use lus_term::error::CoreError;
use lus_term::ids::{Lvl, MetaId, Name, Origin, TelescopeId, TermId};
use lus_term::term::Term;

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
pub struct Found<'r> {
    /// What was found there.
    pub left: Value<'r>,
    /// What was expected there.
    pub right: Value<'r>,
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
pub struct Mismatch<'r> {
    /// Where the equation was made.
    pub at: UnifyAt,
    /// What was found.
    pub left: Value<'r>,
    /// What was expected.
    pub right: Value<'r>,
    /// The sub-values where the difference is, the path to them, and the
    /// binders they stand under, when the comparison got that far.
    pub found: Option<Found<'r>>,
    /// The local definitions the values are to be forced and printed under.
    pub defs: SavedDefs<'r>,
    /// What the place the equation stands at adds to the error.
    pub notes: Vec<String>,
}

impl<'r> Mismatch<'r> {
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
    pub fn between(
        at: UnifyAt,
        left: Value<'r>,
        right: Value<'r>,
        defs: SavedDefs<'r>,
    ) -> Mismatch<'r> {
        Mismatch {
            at,
            left,
            right,
            found: None,
            defs,
            notes: Vec::new(),
        }
    }
}

/// What `unify` fails with.
pub enum UnifyError<'r> {
    /// The two values are different.
    Mismatch(Box<Mismatch<'r>>),
    /// The core gave up: a term too deep, or an id nobody holds.
    Core(CoreError),
}

/// What the end of a definition fails with. Only the first is reported.
pub enum EndError<'r> {
    /// An equation that was tried again and found different: LUS2001. An
    /// equation that only waits is not one of these (`lang.md` 2.3).
    Mismatch(Box<Mismatch<'r>>),
    /// A meta nothing solved: LUS2002, with the equations that wait on it
    /// ([`Unifier::waiting_on`]).
    Unsolved(MetaId),
    /// The core gave up.
    Core(CoreError),
}

impl<'r> From<CoreError> for UnifyError<'r> {
    fn from(error: CoreError) -> Self {
        UnifyError::Core(error)
    }
}

impl<'r> From<CoreError> for EndError<'r> {
    fn from(error: CoreError) -> Self {
        EndError::Core(error)
    }
}

/// What decides a hole that unification left open (`lang.md` section 3); a
/// real proof search has the real one.
pub trait HoleSolver<'r> {
    /// Tries to solve this meta, and says whether it did.
    fn solve(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        meta: MetaId,
    ) -> Result<bool, CoreError>;
}

/// The solver that decides nothing.
pub struct NoHoles;

impl<'r> HoleSolver<'r> for NoHoles {
    fn solve(
        &mut self,
        _cx: &mut Cx<'r>,
        _levels: &mut LevelGraph,
        _meta: MetaId,
    ) -> Result<bool, CoreError> {
        Ok(false)
    }
}

/// An equation that waits for a meta to be solved.
#[derive(Clone)]
struct Postponed<'r> {
    /// What the equation is called while it waits, so that a caller that
    /// covered it another way can take it back (`lang.md` 3.4).
    mark: u32,
    /// True while a cast of `lang.md` 3.4 stands over it. A held equation is
    /// neither tried again nor reported: the cast is the answer the checker is
    /// still working out, and it either takes the equation back or lets it go
    /// again.
    held: bool,
    /// True where the left side is the type of a term and the right side
    /// the type asked of it: a sort on the left may be at a lower level
    /// (`lang.md` 1.4). Otherwise the two are one value.
    cumulative: bool,
    at: UnifyAt,
    left: Value<'r>,
    right: Value<'r>,
    /// The type of each variable of the scope it stands in, which
    /// conversion reads (`lang.md` 1.5).
    types: Rc<Vec<Value<'r>>>,
    defs: SavedDefs<'r>,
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
    fn begin<'r>(cx: &Cx<'r>) {
        cx.metas().begin_reading();
    }

    /// Closes it, with what it read.
    fn end<'r>(cx: &Cx<'r>, levels: &LevelGraph) -> Read {
        Read {
            metas: cx.metas().end_reading(),
            edges: levels.edge_count(),
            taken_back: cx.metas().taken_back(),
        }
    }
}

impl<'r> Postponed<'r> {
    /// Whether a try could answer otherwise than the last one: something it
    /// read has changed since, or it was never tried.
    fn may_answer_otherwise(&self, cx: &Cx<'r>, levels: &LevelGraph) -> bool {
        let Some(read) = &self.read else {
            return true;
        };
        read.edges != levels.edge_count()
            || read.taken_back != cx.metas().taken_back()
            || read.metas.iter().any(|&meta| cx.metas().is_solved(meta))
    }

    /// Where its comparison stands. An equation is always tried again whole,
    /// so it is always tried in `Full` mode.
    /// One comparison of the two sides, cumulative where the equation is.
    fn convert(
        &self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        solver: &mut Solver<'_, 'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let types = Some(Rc::clone(&self.types));
        let pair = (&self.left, &self.right);
        match self.cumulative {
            true => convert_against(cx, levels, self.conv_at(), types, pair, solver),
            false => convert_in(cx, levels, self.conv_at(), types, pair, solver),
        }
    }

    fn conv_at(&self) -> ConvAt {
        ConvAt {
            depth: self.at.depth(),
            mode: ConvMode::Full,
            origin: self.at.origin,
        }
    }

    /// The error this equation reports, with the sub-values a comparison found
    /// when one got that far.
    fn mismatch(&self, found: Option<Found<'r>>) -> Box<Mismatch<'r>> {
        Box::new(Mismatch {
            at: self.at.clone(),
            left: self.left,
            right: self.right,
            found,
            defs: self.defs.clone(),
            notes: Vec::new(),
        })
    }
}

/// What a fixed-point pass over the waiting equations fails with. It is what `unify` and
/// the end of a definition each turn into their own error.
enum Failed<'r> {
    /// An equation that was tried again and cannot hold.
    Mismatch(Box<Mismatch<'r>>),
    /// The core gave up.
    Core(CoreError),
}

impl<'r> From<CoreError> for Failed<'r> {
    fn from(error: CoreError) -> Self {
        Failed::Core(error)
    }
}

impl<'r> From<Failed<'r>> for UnifyError<'r> {
    fn from(failed: Failed<'r>) -> Self {
        match failed {
            Failed::Mismatch(mismatch) => UnifyError::Mismatch(mismatch),
            Failed::Core(error) => UnifyError::Core(error),
        }
    }
}

impl<'r> From<Failed<'r>> for EndError<'r> {
    fn from(failed: Failed<'r>) -> Self {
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
///
/// A waiting equation leaves `postponed` only where conversion finds it
/// true, or where a cast of `lang.md` 3.4 that covers it was made. One a pass
/// finds false is kept in `failed`, and every pass after gives its error
/// again, so the definition ends with it whatever a caller did with the
/// error the first time.
///
/// A meta in `reserved` is solved by no comparison and decided as no hole: an
/// equation that would solve it waits on it, and is tried again once
/// [`crate::ctx::Ctx::solve_for`] takes it out of the set and solves it.
///
/// A meta in `searched` is the hole of a goal the checker decides: an
/// equation between it and another unknown solves the other one.
#[derive(Clone, Default)]
pub struct Unifier<'r> {
    postponed: Vec<Postponed<'r>>,
    /// The mark the next equation that waits takes.
    next_mark: u32,
    /// The mark of the equation the last [`Unifier::unify`] left waiting.
    made: Option<u32>,
    /// The number of metas there were when the definition began.
    first_meta: u32,
    /// For each `Runtime` meta the elaborator announced, the local definitions
    /// that were in force where it was made. It is shared with the copies a
    /// checkpoint takes, and copied only where a meta is announced while one
    /// holds it.
    runtime: Rc<BTreeMap<MetaId, SavedDefs<'r>>>,
    /// The equations that wait at the end of the definition, as LUS2002
    /// lists them, each with the metas it mentions.
    reported: Vec<Postponed<'r>>,
    /// The first waiting equation a pass found false, as its error.
    ///
    /// The error comes out of the [`Unifier::unify`] whose solution ran the
    /// pass, and that call's caller reads it as about its own two values: one
    /// that goes on from such an error, as a speculative comparison does,
    /// would otherwise lose an equation that does not hold, and the value
    /// would stand at its place with no cast (`lang.md` 3.4).
    failed: Option<Box<Mismatch<'r>>>,
    /// What some metas stand for, which changes how an equation solves
    /// them ([`MetaKind`]). It is shared with the copies a checkpoint
    /// takes, and copied only where a meta goes in or out while one holds
    /// it.
    kinds: Rc<BTreeMap<MetaId, MetaKind>>,
}

/// What a meta stands for, where an equation does not solve it as any other.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MetaKind {
    /// A value the source wrote whose term is put off: a cast of `lang.md`
    /// 3.4 that waits, or a literal whose type waits (2.11). Another
    /// equation that gave it a value would put that value where the source
    /// wrote its own, so no comparison solves it.
    Reserved,
    /// The hole of a goal the checker decides (`lang.md` 3.1): the search
    /// fills it, at its site or at the end. An unknown that only stands for
    /// an entry, as the one a call makes for each binder, takes the hole as
    /// its value, so the hole stays open for the search and is not made the
    /// copy of an unknown no search decides.
    Searched,
}

impl<'r> Unifier<'r> {
    /// A unifier with nothing waiting.
    pub fn new() -> Unifier<'r> {
        Unifier::default()
    }

    /// The unifier over another region: what it waits on and what it kept
    /// of the stack of local definitions is left behind, as
    /// [`Unifier::begin_definition`] leaves it; the count of marks stays.
    ///
    /// # Cost
    ///
    /// Constant: each part is moved or started empty.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::rebrand`.
    pub fn rebrand<'q>(self) -> Unifier<'q> {
        Unifier {
            postponed: Vec::new(),
            next_mark: self.next_mark,
            made: self.made,
            first_meta: self.first_meta,
            runtime: Rc::default(),
            reported: Vec::new(),
            failed: None,
            kinds: Rc::default(),
        }
    }

    /// Marks the start of a definition: the metas made from here on are its
    /// own.
    ///
    /// # Cost
    ///
    /// Empties the waiting equations, the announced metas, the reported ones,
    /// the reserved ones and the searched ones: linear in what they hold.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::begin_definition`, `crate::top::item_statement`.
    pub fn begin_definition(&mut self, cx: &Cx<'r>) {
        self.first_meta = cx.metas().count();
        self.postponed.clear();
        self.runtime = Rc::default();
        self.reported.clear();
        self.failed = None;
        self.kinds = Rc::default();
    }

    /// Notes where a `Runtime` meta was made. The elaborator calls this for
    /// every one it makes.
    ///
    /// Such a meta is solved only under the local definitions that were in
    /// force here (`lang.md` 2.3): in the branch where `b` is `a`,
    /// `?m = successor(a)` and `?m = successor(b)` are one equation, and outside it they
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
    /// `crate::ctx::Ctx::meta_in_scope`.
    pub fn made_runtime(&mut self, cx: &Cx<'r>, meta: MetaId) {
        Rc::make_mut(&mut self.runtime).insert(meta, cx.save_defs());
    }

    /// Makes `left`, what was found, equal to `right`, what was expected. `Ok`
    /// means they are equal or the equation waits.
    ///
    /// # Cost
    ///
    /// One [`convert`](lus_core::conv::convert) of the two values in `Full` mode, whose cost is the core's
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
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        at: UnifyAt,
        types: Rc<Vec<Value<'r>>>,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<(), UnifyError<'r>> {
        self.equation(cx, levels, (at, types), (left, right), false)
    }

    /// [`Unifier::unify`] of the type `found` of a term with the type
    /// `expected` asked of it: a type at one level is a type at every level
    /// above, so a sort in `found` may be at a lower level than the one it
    /// meets, at the top and in the result of a function type (`lang.md`
    /// 1.4).
    ///
    /// # Cost
    ///
    /// As [`Unifier::unify`].
    ///
    /// # Called by
    ///
    /// [`crate::ctx::Ctx::fit`].
    pub fn fit(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        at: UnifyAt,
        types: Rc<Vec<Value<'r>>>,
        found: &Value<'r>,
        expected: &Value<'r>,
    ) -> Result<(), UnifyError<'r>> {
        self.equation(cx, levels, (at, types), (found, expected), true)
    }

    /// One equation, made and tried, and kept where it waits.
    fn equation(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        (at, types): (UnifyAt, Rc<Vec<Value<'r>>>),
        (left, right): (&Value<'r>, &Value<'r>),
        cumulative: bool,
    ) -> Result<(), UnifyError<'r>> {
        let equation = Postponed {
            mark: self.fresh_mark(),
            held: false,
            cumulative,
            at,
            left: *left,
            right: *right,
            types,
            defs: cx.save_defs(),
            metas: Vec::new(),
            read: None,
        };
        let mut equation = equation;
        self.made = None;
        let mut solver = Solver::new(&self.runtime, &self.kinds);
        Read::begin(cx);
        let answer = equation.convert(cx, levels, &mut solver);
        let answer = answer.inspect_err(|_| {
            let _ = Read::end(cx, levels);
        })?;
        let solved = solver.solved;
        owe_levels(cx, levels, &solver.owed)?;
        match answer {
            Conv::Equal => {
                let _ = Read::end(cx, levels);
            }
            Conv::Stuck(_) => {
                equation.read = Some(Read::end(cx, levels));
                return self.wait(cx, levels, equation, solved);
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
                    return self.wait(cx, levels, equation, solved);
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

    /// Keeps an equation that waits. One between two stuck calls of one
    /// function whose unknowns are all erased first compares the two calls
    /// argument by argument, first-order (`lang.md` 2.3): where every pair of
    /// arguments is equal, solving what it meets, the equation holds by
    /// those solutions, before anything later fixes an unknown of it
    /// another way. Where a pair is not, every solution the attempt made is
    /// taken back and the equation waits as it is.
    fn wait(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        equation: Postponed<'r>,
        solved: bool,
    ) -> Result<(), UnifyError<'r>> {
        if let Some(parts) = pinned_parts(cx, &equation)?
            && self.first_order(cx, levels, &equation, &parts)?
        {
            self.made = None;
            return Ok(self.round(cx, levels)?);
        }
        self.made = Some(equation.mark);
        self.postponed.push(equation);
        if solved {
            self.round(cx, levels)?;
        }
        Ok(())
    }

    /// Whether each pair of `parts` converts, the solutions found kept. Where
    /// one does not, nothing the attempt solved or joined is kept.
    fn first_order(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        equation: &Postponed<'r>,
        parts: &[(Value<'r>, Value<'r>)],
    ) -> Result<bool, UnifyError<'r>> {
        let metas = cx.metas_mut().mark();
        let graph = levels.mark();
        let mut owed = Vec::new();
        let mut holds = true;
        for (left, right) in parts {
            let part = Postponed {
                mark: equation.mark,
                held: equation.held,
                cumulative: false,
                at: equation.at.clone(),
                left: *left,
                right: *right,
                types: Rc::clone(&equation.types),
                defs: equation.defs.clone(),
                metas: Vec::new(),
                read: None,
            };
            let mut solver = Solver::new(&self.runtime, &self.reserved, &self.searched);
            Read::begin(cx);
            let answer = part.convert(cx, levels, &mut solver);
            let _ = Read::end(cx, levels);
            match answer {
                Ok(Conv::Equal) => owed.extend(solver.owed),
                Ok(_) => {
                    holds = false;
                    break;
                }
                Err(error) => {
                    cx.metas_mut().rewind(metas);
                    levels.rewind(graph);
                    return Err(error.into());
                }
            }
        }
        if !holds {
            cx.metas_mut().rewind(metas);
            levels.rewind(graph);
            return Ok(false);
        }
        owe_levels(cx, levels, &owed)?;
        Ok(true)
    }

    /// Solves an unknown that stands in its own scope with a term written
    /// there already, as a solution found by comparison would, and tries the
    /// waiting equations again. A request answered by a term
    /// the elaborator made gives its unknown that term: reading the value
    /// back would walk every part it shares with another as often as it is
    /// shared. False, with nothing done, where the unknown is solved, stands
    /// under a spine, is read at run time, stands for a value put off, or the
    /// term names a level its scope does not keep; the caller then compares
    /// the two.
    ///
    /// # Cost
    ///
    /// One walk of the term for the variables it names, one evaluation of
    /// it where the unknown was made, then one pass over the waiting
    /// equations, as a solution by comparison costs.
    ///
    /// # Called by
    ///
    /// [`crate::ctx::Ctx::solve_written`].
    pub fn solve_written(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        unknown: &Value<'r>,
        term: TermId,
    ) -> Result<bool, UnifyError<'r>> {
        let Value::Flex(meta, spine) = unknown else {
            return Ok(false);
        };
        let meta = *meta;
        if !spine.is_empty()
            || cx.metas().lookup(meta).is_some()
            || cx.metas().has_solution(meta)
            || !Solver::new(&self.runtime, &self.kinds).may_solve(cx, meta)
        {
            return Ok(false);
        }
        let depth = cx.metas().depth(meta);
        let kept = cx.metas().kept(meta);
        let named = lus_core::strict::variables_named(cx, term, depth)?;
        let inside = named.iter().all(|ix| {
            depth
                .0
                .checked_sub(ix.saturating_add(1))
                .is_some_and(|level| kept.contains(&Lvl(level)))
        });
        if !inside {
            return Ok(false);
        }
        // The value is what the term reads where the unknown was made, as
        // a solution by comparison is.
        let env = cx.metas().scope(meta).ok_or(CoreError::BadId)?.env;
        let solution = lus_core::eval::eval(cx, &env, term)?;
        cx.metas_mut().solve(meta, solution, term)?;
        let origin = cx.metas().origin(meta).unwrap_or(Origin::CHECKER);
        owe_levels(cx, levels, &[(meta, origin)])?;
        self.round(cx, levels)?;
        Ok(true)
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
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        holes: &mut dyn HoleSolver<'r>,
    ) -> Result<(), EndError<'r>> {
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
    pub fn settle(&mut self, cx: &mut Cx<'r>, levels: &mut LevelGraph) -> Result<(), EndError<'r>> {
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
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        holes: &mut dyn HoleSolver<'r>,
    ) -> Result<(), EndError<'r>> {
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
            // A meta that stands for a value put off is no hole: the value
            // the source wrote goes in there, and one still out is reported.
            if cx.metas().is_solved(meta)
                || cx.metas().mode(meta) != Some(MetaMode::Erased)
                || self.is_reserved(meta)
            {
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
    fn holes_in_goal(&self, cx: &mut Cx<'r>, meta: MetaId) -> Vec<MetaId> {
        let Some(ty) = cx.metas().ty(meta).cloned() else {
            return Vec::new();
        };
        cx.metas().begin_reading();
        let depth = cx.metas().depth(meta);
        let quoted = quote(cx, depth, &ty, QuoteMode::Folded);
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

    /// Keeps a meta for the value the source wrote whose term is put off: no
    /// comparison solves it, and no hole is decided in its place, until
    /// [`Unifier::unreserve`].
    ///
    /// # Cost
    ///
    /// One insertion in an ordered set, and a copy of the set where a
    /// checkpoint holds it.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::fresh_put_off_meta`.
    pub fn reserve(&mut self, meta: MetaId) {
        Rc::make_mut(&mut self.kinds).insert(meta, MetaKind::Reserved);
    }

    /// Gives a reserved meta back to the comparisons: the value it stood for
    /// is in, and the next comparison solves it with that value.
    ///
    /// # Cost
    ///
    /// One removal from an ordered set, and a copy of the set where a
    /// checkpoint holds it.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::solve_for`.
    pub fn unreserve(&mut self, meta: MetaId) {
        if self.is_reserved(meta) {
            Rc::make_mut(&mut self.kinds).remove(&meta);
        }
    }

    /// Notes a meta as the hole of a goal the checker decides: an equation
    /// between it and another unknown solves the other one.
    ///
    /// # Cost
    ///
    /// One insertion in an ordered set, and a copy of the set where a
    /// checkpoint holds it.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::note_hole_site`.
    pub fn note_searched(&mut self, meta: MetaId) {
        Rc::make_mut(&mut self.kinds)
            .entry(meta)
            .or_insert(MetaKind::Searched);
    }

    /// Whether a meta stands for a value put off, which nothing but that
    /// value solves.
    ///
    /// # Cost
    ///
    /// One lookup in an ordered set.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::decide_hole_turns`.
    pub fn is_reserved(&self, meta: MetaId) -> bool {
        self.kinds.get(&meta) == Some(&MetaKind::Reserved)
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
    pub fn waiting_on(&self, meta: MetaId) -> Vec<Mismatch<'r>> {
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
    /// of an `Equal` are two equations. A declared function is not taken apart,
    /// since two calls of it may be equal at different arguments.
    fn record_waiting(&mut self, cx: &mut Cx<'r>) {
        let mut out = Vec::with_capacity(self.postponed.len());
        for equation in &self.postponed {
            let saved = cx.swap_defs(equation.defs.clone());
            let mut todo = vec![(equation.left, equation.right)];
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
                // A part is an argument of a former, compared as it is.
                out.push(Postponed {
                    left,
                    right,
                    metas,
                    cumulative: false,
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
    ///
    /// An equation found false is kept in `failed` and is the error of this
    /// pass and of every pass after it.
    fn round(&mut self, cx: &mut Cx<'r>, levels: &mut LevelGraph) -> Result<(), Failed<'r>> {
        if let Some(failed) = &self.failed {
            return Err(Failed::Mismatch(failed.clone()));
        }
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
                let mut solver = Solver::new(&self.runtime, &self.kinds);
                let saved = cx.swap_defs(equation.defs.clone());
                Read::begin(cx);
                let answer = equation.convert(cx, levels, &mut solver);
                solved |= solver.solved;
                let answer = answer.and_then(|answer| {
                    owe_levels(cx, levels, &solver.owed)?;
                    Ok(answer)
                });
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
                if let Failed::Mismatch(mismatch) = &failure {
                    self.failed = Some(mismatch.clone());
                }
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
    fn pinned_steps(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
    ) -> Result<(), EndError<'r>> {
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
                    cumulative: false,
                    at: equation.at.clone(),
                    left,
                    right,
                    types: Rc::clone(&equation.types),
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
    fn pinned_candidate(&self, cx: &mut Cx<'r>) -> Result<Option<(usize, Parts<'r>)>, CoreError> {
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
type Parts<'r> = Vec<(Value<'r>, Value<'r>)>;

/// The equations of the arguments of one waiting equation, when the pinned
/// step applies to it.
///
/// "Forced" here is forcing that stops at a glued call (`Unfolding::No`): it
/// sees through solved metas and defined variables, which is what leaves two
/// calls of one global as the two `Unfold` values the step is about. Forcing
/// all the way would run the two calls and there would be no call left to
/// compare.
fn pinned_parts<'r>(
    cx: &mut Cx<'r>,
    equation: &Postponed<'r>,
) -> Result<Option<Parts<'r>>, CoreError> {
    let depth = equation.at.depth();
    let left = force_at_with(cx, equation.left, 0, Unfolding::No)?;
    let right = force_at_with(cx, equation.right, 0, Unfolding::No)?;
    let (Some((left_head, left_spine)), Some((right_head, right_spine))) =
        (left.global_spine(), right.global_spine())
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
fn former_parts<'r>(cx: &mut Cx<'r>, left: &Value<'r>, right: &Value<'r>) -> Option<Parts<'r>> {
    // `Equal(a, b)` is a call of the definition whose value is the `type`, so
    // the two are forced all the way to the former.
    let left = force(cx, *left).ok()?;
    let right = force(cx, *right).ok()?;
    match (left, right) {
        (Value::TypeCon(left, left_args, ..), Value::TypeCon(right, right_args, ..))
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

/// The arguments of two spines, pairwise, or `None` when they do not pair up.
fn spine_parts<'r>(left: &[Elim<'r>], right: &[Elim<'r>]) -> Option<Parts<'r>> {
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
fn waits_on_an_argument<'r>(
    cx: &mut Cx<'r>,
    at: &UnifyAt,
    found: &Found<'r>,
) -> Result<bool, CoreError> {
    let under = u32::try_from(found.under.len()).unwrap_or(u32::MAX);
    let depth = Lvl(at.depth().0.saturating_add(under));
    Ok(waits_on_its_arguments(cx, depth, &found.left)?
        || waits_on_its_arguments(cx, depth, &found.right)?)
}

/// True when this value is a call of a global with no body whose arguments hold
/// an unknown.
///
/// A global with no body is an `external` or an `axiom`, so nothing unfolds the
/// call: what it is turns on its arguments alone. `natural(?count)` is such a call,
/// and `natural(1)` is the closed number `1` (`lang.md` 2.11), so the call against
/// `linear` decides nothing until `?count` is known. Such an equation waits, as one
/// that meets a stuck `match` does (`lang.md` 2.3), and is tried again when the
/// unknown is solved. Once every unknown of the call is solved the call is what
/// it is, and a difference is a mismatch.
fn waits_on_its_arguments<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    value: &Value<'r>,
) -> Result<bool, CoreError> {
    let forced = force_at_with(cx, *value, 0, Unfolding::No)?;
    let Value::Rigid(Head::Global(id, ..), spine) = forced else {
        return Ok(false);
    };
    let has_body = cx
        .signature()
        .global(id)
        .is_some_and(|decl| decl.has_body());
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
pub fn mentioned_metas<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    value: &Value<'r>,
) -> Result<Vec<MetaId>, CoreError> {
    lus_core::quote::unsolved_metas(cx, depth, value)
}

// ---- the handler -------------------------------------------------------------

/// The handler: higher-order pattern unification. It solves and never
/// compares, so it never calls `convert`.
struct Solver<'a, 'r> {
    /// True once this run solved a meta, which is what asks for a new pass over
    /// the waiting equations.
    solved: bool,
    /// Where each `Runtime` meta of the definition was made.
    runtime: &'a BTreeMap<MetaId, SavedDefs<'r>>,
    /// What some metas stand for: a value put off, which no comparison
    /// solves, or a hole the search decides, which an equation with another
    /// unknown leaves open.
    kinds: &'a BTreeMap<MetaId, MetaKind>,
    /// Each meta this run solved, with the use that solved it: what
    /// [`owe_levels`] reads once the comparison is over.
    owed: Vec<(MetaId, Origin)>,
}

impl<'a, 'r> Solver<'a, 'r> {
    /// A handler that has solved nothing yet.
    fn new(
        runtime: &'a BTreeMap<MetaId, SavedDefs<'r>>,
        kinds: &'a BTreeMap<MetaId, MetaKind>,
    ) -> Solver<'a, 'r> {
        Solver {
            solved: false,
            runtime,
            kinds,
            owed: Vec::new(),
        }
    }

    /// True when this meta may be solved where the comparison stands.
    ///
    /// A meta that stands for a value put off never may: only that value
    /// solves it, and the equation waits for it. An `Erased` meta otherwise
    /// always may: its solution is checked by the core where it stands and
    /// never runs. A `Runtime` one may only under the local definitions that
    /// were in force where it was made (`lang.md` 2.3), so leaving a branch is
    /// fine and entering one is not. One nobody announced may only when no
    /// definition is in force at all.
    fn may_solve(&self, cx: &Cx<'r>, meta: MetaId) -> bool {
        if self.kinds.get(&meta) == Some(&MetaKind::Reserved) {
            return false;
        }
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

    /// Solves `meta`, read as `pattern` says, with `value`, and says
    /// whether it did. A check that the renaming failed is a `false`, and
    /// the equation waits.
    ///
    /// The solution is written in the scope of the meta (`lang.md` 2.3).
    /// Where the meta reads its own scope and is not called, and the value
    /// passed the checks as it stands, the value itself is the solution, and
    /// no lambda is built. Otherwise the term the renaming wrote is
    /// evaluated where the meta was made.
    ///
    /// # Cost
    ///
    /// One renaming of the value ([`rename()`]), and an evaluation of what it
    /// wrote where the value could not stand as it is.
    fn solve(
        &mut self,
        cx: &mut Cx<'r>,
        at: ConvAt,
        meta: MetaId,
        pattern: &Pattern,
        value: &Value<'r>,
    ) -> Result<bool, CoreError> {
        if !self.may_solve(cx, meta) {
            return Ok(false);
        }
        let depth = cx.metas().depth(meta);
        // `?m(y)` is `v` when `?m` is the function of `y` whose body is
        // `v`: the binders of that function are the ones the type of the
        // meta gives it, written in its scope. A type that is no such
        // function yet says nothing, and the equation waits.
        let inner = match pattern.called {
            false => None,
            true => match inner_telescope(cx, meta, pattern.more.len())? {
                Some(telescope) => Some(telescope),
                None => return Ok(false),
            },
        };
        let renamed = match rename(cx, meta, at.depth, &pattern.scope, &pattern.more, value) {
            Ok(renamed) => renamed,
            Err(RenameError::Blocked(_)) => return Ok(false),
            Err(RenameError::Core(error)) => return Err(error),
        };
        // `?m()` is `v` when `?m` is the function of no parameter whose body
        // is `v` (`lang.md` 2.3). The variables of the scope are the binders
        // outside it, so the body reads them where it did.
        let term = match inner {
            Some(telescope) => cx
                .store_mut()
                .add(Term::Lam(telescope, renamed), Origin::CHECKER),
            None => renamed,
        };
        // The value is what the term reads where the meta was made: a
        // variable a `match` defined is its definition there, a call the
        // checks unfolded is unfolded, and a binding a meta that stands for
        // a term of the source names is what the binding was given.
        let env = cx.metas().scope(meta).ok_or(CoreError::BadId)?.env;
        debug_assert_eq!(env.level(), depth);
        let solution = lus_core::eval::eval(cx, &env, term)?;
        cx.metas_mut().solve(meta, solution, term)?;
        self.solved = true;
        self.owed.push((meta, at.origin));
        Ok(true)
    }
}

/// Records what each meta of `owed` owes the graph of levels: a meta whose
/// type is a `Type` is a type at that level or below (`lang.md` 1.4). A
/// comparison solves a meta with a value and never types that value, so the
/// level of its solution is read here, as the check of an argument the
/// source wrote records it.
///
/// # Cost
///
/// For each meta whose type is a `Type`, one walk of its solution through
/// its applications and its tuple and function types
/// ([`lus_core::check::written::level_of_type`]); a variable is one lookup
/// in the tree of scopes.
///
/// # Called by
///
/// [`Unifier::unify`], [`Unifier::solve_written`], `Unifier::round`.
fn owe_levels<'r>(
    cx: &Cx<'r>,
    levels: &mut LevelGraph,
    owed: &[(MetaId, Origin)],
) -> Result<(), CoreError> {
    for &(meta, origin) in owed {
        let Some(&ty) = cx.metas().ty(meta) else {
            continue;
        };
        let Value::Sort(declared, _) = force(cx, ty)? else {
            continue;
        };
        let Some(term) = cx.metas().solution_term(meta) else {
            continue;
        };
        let depth = cx.metas().depth(meta);
        // The type of a variable of the scope of the meta, which the level
        // of a variable that is a type, or of a field of one, is read off.
        let outer = |ix: u32| -> Option<Value<'r>> {
            let level = depth.0.checked_sub(ix.checked_add(1)?)?;
            cx.metas().scope_type(meta, Lvl(level))
        };
        let found = lus_core::check::written::level_of_type(cx, levels, term, origin, &outer)?;
        if let Some(found) = found {
            let found = levels.resolve(cx, found)?;
            let declared = levels.resolve(cx, declared)?;
            levels.add_le(found, declared, origin)?;
        }
    }
    Ok(())
}

impl<'r> FlexHandler<'r> for Solver<'_, 'r> {
    fn flex(
        &mut self,
        cx: &mut Cx<'r>,
        at: ConvAt,
        flexible: (MetaId, &Spine<'r>),
        other: &Value<'r>,
    ) -> Result<Option<Conv<'r>>, CoreError> {
        // The speculative attempt may be thrown away, so nothing is solved and
        // nothing is recorded there.
        if at.mode == ConvMode::Rigid {
            return Ok(None);
        }
        let (meta, spine) = flexible;
        let Some(pattern) = pattern_of(cx, meta, spine)? else {
            return Ok(None);
        };
        let mut order = vec![(meta, pattern, *other)];
        // Two metas that are both patterns: a hole the search decides is
        // left open and the other is solved with it; otherwise the one made
        // later is solved with the one made earlier. Either way the other one
        // is tried when the scope check refuses.
        if let Value::Flex(other_meta, other_spine) = other
            && *other_meta != meta
            && let Some(other_pattern) = pattern_of(cx, *other_meta, other_spine)?
        {
            let theirs = (*other_meta, other_pattern, Value::Flex(meta, *spine));
            let searched = |id: &MetaId| self.kinds.get(id) == Some(&MetaKind::Searched);
            let mine_searched = searched(&meta);
            let theirs_first = match mine_searched == searched(other_meta) {
                true => other_meta.index() > meta.index(),
                false => mine_searched,
            };
            if theirs_first {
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

/// `value`, which stands under `depth` binders, as a solution of `meta`
/// read in its own scope: the value, and the term it is there. `None` when
/// the value is not of that scope.
///
/// # Cost
///
/// One renaming of the value ([`rename()`]), and an evaluation of what it
/// wrote where the value could not stand as it is.
///
/// # Called by
///
/// `crate::ctx::Ctx::solution_here`.
pub(crate) fn written_in_scope<'r>(
    cx: &mut Cx<'r>,
    meta: MetaId,
    depth: Lvl,
    value: &Value<'r>,
) -> Result<Option<(Value<'r>, TermId)>, CoreError> {
    let term = match rename(cx, meta, depth, &Scope::Own, &[], value) {
        Ok(term) => term,
        Err(RenameError::Blocked(_)) => return Ok(None),
        Err(RenameError::Core(error)) => return Err(error),
    };
    let env = cx.metas().scope(meta).ok_or(CoreError::BadId)?.env;
    let solution = lus_core::eval::eval(cx, &env, term)?;
    Ok(Some((solution, term)))
}

/// What a meta is applied to when its spine is a pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Pattern {
    /// How the meta reads the variables of its scope.
    scope: Scope,
    /// True when the meta, applied to its scope, is then called: it stands
    /// for a function (`lang.md` 2.3).
    called: bool,
    /// The distinct variables that call is made with, which are none of
    /// the variables of the scope. A call with no argument is the call of a
    /// function of no parameter.
    more: Vec<Lvl>,
}

/// How a meta reads the variables of its scope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Scope {
    /// As they were where it was made: each level stands for itself.
    Own,
    /// Given other values, each a distinct variable: the level of each, and
    /// the level of the scope it stands for.
    Given(BTreeMap<Lvl, Lvl>),
}

/// The pattern of a spine, or `None` when it is no pattern.
///
/// A meta reads its scope with no elimination, or with the values of
/// [`Elim::Scope`] first, which have to be distinct variables. A call
/// after that is a call the source wrote, `h()` with `h` unknown: a call
/// with no argument stays a pattern, as a call with more arguments does
/// when they are distinct variables, none of the scope: its one solution
/// is a function of them (`lang.md` 2.3). A call with no argument and its
/// head are two values, so `?m()` is never solved as `?m`.
fn pattern_of<'r>(
    cx: &Cx<'r>,
    meta: MetaId,
    spine: &Spine<'r>,
) -> Result<Option<Pattern>, CoreError> {
    let none: &[Value] = &[];
    let (given, called, then): (Option<&[Value]>, bool, &[Value]) = match spine.as_slice() {
        [] => (None, false, none),
        [Elim::App(then)] => (None, true, then),
        [Elim::Scope(args)] => (Some(args), false, none),
        [Elim::Scope(args), Elim::App(then)] => (Some(args), true, then),
        _ => return Ok(None),
    };
    // The levels met so far, by level: a meta reads every local in scope,
    // so a search of the list for each would be quadratic in the scope.
    let mut seen: Vec<bool> = Vec::new();
    let mut fresh = |level: Lvl| {
        let at = level.0 as usize;
        if seen.len() <= at {
            seen.resize(at + 1, false);
        }
        match seen.get_mut(at) {
            Some(slot) if !*slot => {
                *slot = true;
                true
            }
            _ => false,
        }
    };
    let scope = match given {
        None => Scope::Own,
        Some(args) => {
            let kept = cx.metas().kept(meta);
            if kept.len() != args.len() {
                return Ok(None);
            }
            let mut map = BTreeMap::new();
            for (argument, place) in args.iter().zip(kept.iter()) {
                let Some(level) = spine_variable(cx, argument)? else {
                    return Ok(None);
                };
                if !fresh(level) {
                    return Ok(None);
                }
                map.insert(level, *place);
            }
            Scope::Given(map)
        }
    };
    let depth = cx.metas().depth(meta);
    let mut more: Vec<Lvl> = Vec::with_capacity(then.len());
    for argument in then {
        let Some(level) = spine_variable(cx, argument)? else {
            return Ok(None);
        };
        // A variable the meta reads as its own is in its scope already.
        if scope == Scope::Own && level.0 < depth.0 || !fresh(level) {
            return Ok(None);
        }
        more.push(level);
    }
    Ok(Some(Pattern {
        scope,
        called,
        more,
    }))
}

/// The binders of the function a meta stands for, written in its scope:
/// the telescope of the lambda its solution is. `None` when the type of the
/// meta is not known to be a function of `count` binders.
fn inner_telescope<'r>(
    cx: &mut Cx<'r>,
    meta: MetaId,
    count: usize,
) -> Result<Option<TelescopeId>, CoreError> {
    let ty = cx.metas().ty(meta).cloned().ok_or(CoreError::BadId)?;
    let result = force(cx, ty)?;
    let Value::Pi(inner, _) = &result else {
        return Ok(None);
    };
    if cx.store().telescope_len(inner.telescope) as usize != count {
        return Ok(None);
    }
    let depth = cx.metas().depth(meta);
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
/// `successor(k)`. Only something else is forced.
fn spine_variable<'r>(cx: &Cx<'r>, value: &Value<'r>) -> Result<Option<Lvl>, CoreError> {
    if let Value::Rigid(Head::Var(level), spine) = value
        && spine.is_empty()
    {
        return Ok(Some(*level));
    }
    // A value a name stands for is the variable of the name (`lang.md` 4.2).
    if let Some(level) = cx.named(value) {
        return Ok(Some(level));
    }
    match force(cx, *value)? {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => Ok(Some(level)),
        _ => Ok(None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_core::eval::eval;
    use lus_core::meta::MetaMode;
    use lus_core::region::{Region, Thin};
    use lus_core::testing::Prelude;
    use lus_core::value::{Args, Env};
    use lus_term::ids::Mark;
    use lus_term::integer::IntegerType;

    /// `?m() = 5`, with `?m` of an empty context, solves `?m` with the
    /// function of no parameter that gives 5, and not with 5.
    #[test]
    fn a_meta_called_with_no_argument_is_solved_with_a_function() {
        let region = Region::new();
        let p = Prelude::new(true);
        let mut b = p.b;
        let u64_ty = b.sort();
        let fun_ty = b.pi(&[], u64_ty);
        let mut cx = b.take_cx(&region);
        let ty = eval(&cx, &Env::empty(), fun_ty).unwrap_or(Value::integer(IntegerType::U64, 0));
        let meta = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
        let nowhere = BTreeMap::new();
        let none = BTreeMap::new();
        let mut solver = Solver::new(&nowhere, &none);
        let at = ConvAt {
            depth: Lvl(0),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let spine = Spine::one(Elim::App(Thin::empty()));
        let answer = solver.flex(
            &mut cx,
            at,
            (meta, &spine),
            &Value::integer(IntegerType::U64, 5),
        );
        assert!(matches!(answer, Ok(Some(Conv::Equal))), "{answer:?}");
        let solution = cx.metas().lookup(meta).cloned();
        let Some(Value::Lam(closure)) = solution else {
            panic!("the solution is a function: {solution:?}");
        };
        assert_eq!(cx.store().telescope_len(closure.telescope), 0);
        let called = lus_core::eval::apply(&cx, Value::Lam(closure), Thin::empty());
        assert!(
            matches!(
                called.as_ref().map(Value::as_integer),
                Ok(Some((IntegerType::U64, 5)))
            ),
            "{called:?}"
        );
    }

    /// A meta called with an argument whose type is no function waits: its
    /// type says nothing of the binders its solution would have.
    #[test]
    fn a_meta_whose_type_is_no_function_waits_when_called() {
        let region = Region::new();
        let mut p = Prelude::new(true);
        let mut cx = p.b.take_cx(&region);
        let ty = Value::own_type_con(p.nat, Thin::empty());
        let meta = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
        let nowhere = BTreeMap::new();
        let none = BTreeMap::new();
        let mut solver = Solver::new(&nowhere, &none);
        let at = ConvAt {
            depth: Lvl(1),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let spine = Spine::one(Elim::App(region.run([Value::var(Lvl(0))])));
        let answer = solver.flex(&mut cx, at, (meta, &spine), &Value::var(Lvl(0)));
        assert!(matches!(answer, Ok(None)), "{answer:?}");
        assert!(!cx.metas().is_solved(meta));
    }

    /// A spine is a pattern when the meta reads its own scope, or when the
    /// values it gives the scope are distinct variables, and a call after
    /// that is made with distinct variables of no scope.
    #[test]
    fn a_spine_is_a_pattern_only_when_it_is_distinct_variables() {
        let region = Region::new();
        let mut p = Prelude::new(true);
        let nat_ty = p.nat_ty;
        let mut cx = p.b.take_cx(&region);
        let nat = eval(&cx, &Env::empty(), nat_ty).unwrap_or(Value::integer(IntegerType::U64, 0));
        let first = cx
            .metas_mut()
            .push_scope(None, Name(0), nat, Mark::Many, None);
        let second = cx
            .metas_mut()
            .push_scope(Some(first), Name(0), nat, Mark::Many, None);
        let scope = lus_core::meta::MetaScope {
            node: Some(second),
            depth: Lvl(2),
            env: Env::empty().extend(&region, [Value::var(Lvl(0)), Value::var(Lvl(1))]),
            defined: false,
        };
        let meta = cx
            .metas_mut()
            .fresh_in(nat, MetaMode::Erased, Origin::CHECKER, scope);
        let args =
            |levels: &[u32]| -> Args<'_> { region.run(levels.iter().map(|&l| Value::var(Lvl(l)))) };
        let given = |pairs: &[(u32, u32)]| {
            Scope::Given(pairs.iter().map(|&(l, p)| (Lvl(l), Lvl(p))).collect())
        };
        let pattern = |scope: Scope, called: bool, more: &[u32]| Pattern {
            scope,
            called,
            more: more.iter().map(|&l| Lvl(l)).collect(),
        };
        let of = |elims: Vec<_>| pattern_of(&cx, meta, &Spine::of(&region, &elims));
        // Nothing applied: the meta reads its own scope.
        assert_eq!(of(vec![]), Ok(Some(pattern(Scope::Own, false, &[]))));
        // The values of its scope, distinct variables.
        assert_eq!(
            of(vec![Elim::Scope(args(&[1, 0]))]),
            Ok(Some(pattern(given(&[(1, 0), (0, 1)]), false, &[])))
        );
        // The same variable twice is no pattern.
        assert_eq!(of(vec![Elim::Scope(args(&[0, 0]))]), Ok(None));
        // A call with no argument is a call, and not the meta alone.
        assert_eq!(
            of(vec![Elim::App(args(&[]))]),
            Ok(Some(pattern(Scope::Own, true, &[])))
        );
        // A call with a variable of no scope is the pattern of a function.
        assert_eq!(
            of(vec![Elim::App(args(&[2]))]),
            Ok(Some(pattern(Scope::Own, true, &[2])))
        );
        // A variable of its own scope given again is no pattern.
        assert_eq!(of(vec![Elim::App(args(&[0]))]), Ok(None));
        // The same after values of its scope.
        assert_eq!(
            of(vec![Elim::Scope(args(&[1, 0])), Elim::App(args(&[2]))]),
            Ok(Some(pattern(given(&[(1, 0), (0, 1)]), true, &[2])))
        );
        assert_eq!(
            of(vec![Elim::Scope(args(&[1, 0])), Elim::App(args(&[0]))]),
            Ok(None)
        );
        // Two calls are no pattern.
        assert_eq!(
            of(vec![Elim::App(args(&[])), Elim::App(args(&[]))]),
            Ok(None)
        );
        // A projection on a meta is no pattern.
        assert_eq!(of(vec![Elim::Proj(0, Name(0))]), Ok(None));
        // An argument that is not a variable is no pattern.
        let literal = region.run([Value::integer(IntegerType::U64, 1)]);
        assert_eq!(of(vec![Elim::App(literal)]), Ok(None));
    }
}
