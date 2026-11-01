//! The holes the checker decides (`lang.md` section 3).
//!
//! A hole whose type is a proposition is not for unification to solve: the
//! checker decides it. [`Decide`] is what the unifier hands every unsolved
//! erased metavariable of a goal form to at the end of a definition, and it
//! answers with a term or with an error that shows why the goal does not
//! hold.
//!
//! **What a goal form is.** A type whose head is `Le`, `Lt`, `Eq`, `Lex` or
//! `NoSize` of the prelude, or `Not` of a goal form. The head is read twice,
//! because the prelude states these five as five different things: `Le`, `Eq`
//! and `Lex` are definitions whose body is a type former, `Lt` and `Not` are
//! functions, and `NoSize` is an `axiom`. `Not` has to be seen before
//! anything is unfolded, since it gives a function type, and `Le` has to be
//! seen after, since the name of the definition hides the type former.
//!
//! **Which procedure decides which goal.** `Le`, `Lt`, `Eq(Nat, ..)` and a
//! `Not` of one are linear arithmetic (3.1): the goal is negated, the
//! hypotheses are read as inequalities, and a certificate refutes the lot.
//! `Eq(T, ..)` at another `T` is congruence closure (3.2) and leaves a proof
//! term of `trans`, `sym` and `cong`. `NoSize(T)` is a walk over `T` (3.3).
//! `Lex` is decided as its two cases (2.8), and one of them has to hold.
//!
//! **What the goal is.** The hole stood under the locals of its definition,
//! and the metavariable is a function of them, so its type is one `Pi` over
//! those locals. That whole `Pi` is the goal: it is closed, so the `Decided`
//! term stands anywhere, and its binders are what the hypotheses speak of.
//! The term the meta is solved with is that `Decided`, and the call the
//! elaborator wrote applies it to the locals, so the type at the hole is the
//! result of the `Pi` at those arguments.
//!
//! **When.** A hole of the program whose type holds no unknown where it
//! stands is decided there, and any other at the end of its definition, once
//! unification has fixed its type. A goal the checker asks of itself
//! while it elaborates a body is decided where its statement stands, with
//! the hypotheses in scope there (`lang.md` 3.1, "When"): [`Decide::ask`]
//! answers a proof, why the goal does not hold, or the unknown it waits for.
//! Both go through the same reading of the scope and the same procedures.
//!
//! What a report shows is that result: the type the `_` was written at, the
//! locals peeled off and nothing else. A `_` of a function type to a
//! proposition keeps its own parameters there, since the goal speaks of them.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_core::arith::certificate::check;
use lus_core::arith::problem::Problem;
use lus_core::arith::rational::Rational;
use lus_core::arith::translate::{
    self, Kind, NotInFragment, Reading, Translated, int_order, is_int, is_part, translate_terms,
};
use lus_core::check::nosize::is_fact_of;
use lus_core::check::nosize::{NoSize, SizeReason, covered_by, is_hypothesis, no_size};
use lus_core::check::typing::{Locals, field_type, type_of};
use lus_core::conv::{Conv, ConvAt, ConvMode, NoSolving, convert, full_cells};
use lus_core::depth::{NoMask, Reach, depth_of, no_mask, no_mask_of, reaches};
use lus_core::error::CoreError;
use lus_core::eval::{
    Cx, Decisions, SavedDefs, Unfolding, close_body, eval_at, force, force_at_with, open_telescope,
    project,
};
use lus_core::filled::{Filled, Why as FilledWhy, filled, filled_of, known_of};
use lus_core::ids::{
    CtorId, DecidedId, GlobalId, Ix, Lvl, Mark, MetaId, Name, Origin, TermId, TypeConId,
};
use lus_core::integer::{Integer, Sign, Width, integer_at, nat_keys};
use lus_core::level::LevelGraph;
use lus_core::library::Known;
use lus_core::nat::BigUint;
use lus_core::objective::{
    Objective, Part, capturable_of, objective, objective_captured, objective_of,
};
use lus_core::print::{Hooks, PrintOptions, PrintScope, print_open_term_in};
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::Builtins;
use lus_core::store::{Evidence, Refutation};
use lus_core::strict::variables_named;
use lus_core::term::{
    Binder, BranchData, DecidedData, LetData, MatchData, PiClass, SortClass, Term, Written,
};
use lus_core::valid::{
    Bound, Fails, Found, Leaf, Length, Placed, Valid, Why, kept, kept_goal, valid, valid_of,
};
use lus_core::valid_proof::{Unread, array_over_numbers, kept_proof, valid_proof};
use lus_core::value::{Args, Elim, Env, Head, Spine, UnfoldHead, Value};
use lus_core::zonk::{has_unsolved_meta, zonk};
use lus_decide::closure::{Closure, Node, Reason};
use lus_decide::contents::{self, ContentNames};
use lus_decide::omega::{Decision, decide_within};
use lus_decide::proof::{
    Reasons, Terms, closed_members, curry, evaluate, proof, read_by_a_literal_on,
};
use lus_diag::codes::{self, Code};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;

use crate::ctx::{Ctx, HoleSite};
use crate::hypotheses::{fresh_env, value_of};
use crate::unify::HoleSolver;
use lus_core::thin::ThinRc;

/// Which decision procedure of `lang.md` section 3 owns a goal, which is what
/// its error code is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum GoalKind {
    /// `Le`, `Lt`, `Eq(Nat, ..)` or `Lex`, or a `Not` of one: LUS3001.
    Arithmetic,
    /// `Eq` at another type, or a `Not` of it: LUS3002.
    Equality,
    /// `NoSize`: LUS3003.
    Layout,
    /// `Objective`: LUS3007.
    Objective,
    /// `Lt(depth(P), level)` at a `P` the checker reads: LUS3006.
    Depth,
    /// `Splits`: LUS4019.
    Parts,
    /// `NoMask`: LUS4025.
    Masks,
    /// `Valid`: LUS3005.
    Bytes,
    /// `Filled`: LUS4005.
    Cells,
}

impl GoalKind {
    /// The code a hole of this kind reports when it is not decided.
    ///
    /// # Cost
    ///
    /// Constant time: a match on the kind.
    pub fn code(self) -> Code {
        match self {
            GoalKind::Arithmetic => codes::ARITHMETIC_HOLE_FAILS,
            GoalKind::Equality => codes::EQUALITY_HOLE_FAILS,
            GoalKind::Layout => codes::NO_SIZE_FAILS,
            GoalKind::Objective => codes::OBJECTIVE_FAILS,
            GoalKind::Depth => codes::DEPTH_NOT_BELOW_A_LEVEL,
            GoalKind::Parts => codes::ACCESS_NOT_WHOLE,
            GoalKind::Masks => codes::MASK_OR_OPEN_INVARIANT_STORED,
            GoalKind::Bytes => codes::VALID_FAILS,
            GoalKind::Cells => codes::CELL_NOT_FULL,
        }
    }
}

/// What asked for a hole, when the program did not write the `_` itself
/// (`lang.md` section 8).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum AskedBy {
    /// A recursion whose fuel the checker made owes the decrease of its
    /// measure at each self call (`lang.md` 2.14).
    Measure,
    /// A value whose type differs from the expected one at one argument owes
    /// that the two arguments are equal (`lang.md` 3.4). The number is the
    /// place of the mismatch the cast stands at, which the definition reports
    /// as the ordinary type mismatch when the equation does not hold.
    Cast(u32),
}

impl AskedBy {
    /// The word the structured form writes under `asked_by`.
    ///
    /// # Cost
    ///
    /// Constant time: a match on the kind.
    pub fn name(self) -> &'static str {
        match self {
            AskedBy::Measure => "measure",
            AskedBy::Cast(_) => "cast",
        }
    }

    /// The one line the error of such a hole carries, when it reads better
    /// than the one the decision wrote.
    ///
    /// A cast keeps the line of its own goal: what a reader of the type
    /// mismatch needs is the equation and the counterexample, and those are
    /// what LUS3001 and LUS3002 already say (`lang.md` 3.4).
    ///
    /// # Cost
    ///
    /// Constant time: a match on the kind.
    pub fn message(self) -> Option<&'static str> {
        match self {
            AskedBy::Measure => Some("the measure does not go down"),
            AskedBy::Cast(_) => None,
        }
    }
}

/// One hole the checker looked at, with what it decided.
///
/// # Called by
///
/// [`Decide::solve`], [`crate::ctx::Ctx::attempt_sites`],
/// [`crate::ctx::Ctx::found_holes`].
#[derive(Clone, Debug)]
pub struct FoundHole {
    /// Where the hole is written.
    pub origin: Origin,
    /// Which procedure decided it.
    pub kind: GoalKind,
    /// The goal, under the names of its binders.
    pub goal: String,
    /// One `name: type` for each hypothesis that was read.
    pub hypotheses: Vec<String>,
    /// What asked for the hole, when the program did not write the `_` itself
    /// (`lang.md` section 8).
    pub asked_by: Option<AskedBy>,
    /// The hypotheses in scope that were not read, because the proof of each
    /// still mentions an unknown.
    pub set_aside: Vec<SetAside>,
    /// Why it was not decided, when it was not.
    pub error: Option<Box<HoleError>>,
}

/// A hypothesis a goal was decided without: its proof mentions an unknown, so
/// what it states is not fixed yet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetAside {
    /// How a reader names the hypothesis, as an error lists it.
    pub hypothesis: String,
    /// The first unknown its proof mentions.
    pub unknown: MetaId,
    /// That unknown as an error writes it, `?2`: numbered from the first
    /// one of the definition.
    pub shown: String,
}

/// What a goal asked where its statement stands answers (`lang.md` 3.1,
/// "When").
#[derive(Clone, Debug)]
pub enum Asked {
    /// The goal holds. The term is its proof, in the scope the goal was asked
    /// in: the `decided` term of 3.1 or the chain of 3.2, which a hole of the
    /// same goal written there is filled with.
    Proved(TermId),
    /// The goal is not proved from the hypotheses in scope, and every one of
    /// them was read. The error is the one a hole reports: LUS3001 with the
    /// counterexample, or LUS3002 with the two normal forms.
    Refuted(Box<HoleError>),
    /// Nothing is settled until an unknown is: the goal is asked again once
    /// unification has fixed it.
    Waits(Waits),
}

/// Why a goal asked where its statement stands waits.
#[derive(Clone, Debug)]
pub struct Waits {
    /// The unknown it waits for.
    pub unknown: MetaId,
    /// That unknown as an error writes it, `?2`: numbered from the first
    /// one of the definition.
    pub shown: String,
    /// What mentions that unknown.
    pub mentioned_by: MentionedBy,
}

/// What mentions the unknown a goal waits for.
#[derive(Clone, Debug)]
pub enum MentionedBy {
    /// The goal, or the type of a local it stands under. Nothing was
    /// decided.
    Goal,
    /// A hypothesis, which was set aside, and the goal was not proved
    /// without it.
    Hypothesis {
        /// Every hypothesis set aside, in scope order. The first is the one
        /// whose unknown the goal waits for.
        set_aside: Vec<SetAside>,
        /// What the goal answered without them: the error a hole reports,
        /// with one note for each hypothesis set aside. Its counterexample
        /// satisfies the hypotheses that were read and no more.
        without: Box<HoleError>,
    },
}

/// What [`Decide::ask`] answers: [`Asked`], with the proof still the closed
/// value a metavariable of that goal takes.
pub enum Answer {
    /// The proof, a function of the binders the goal is closed over.
    Proved(Value),
    /// Why the goal does not hold.
    Refuted(Box<HoleError>),
    /// The unknown it waits for.
    Waits(Waits),
}

/// Why a hole was not decided: everything its error shows but where it points,
/// which the report adds.
#[derive(Clone, Debug)]
pub struct HoleError {
    /// The code of the error.
    pub code: Code,
    /// The one line of the error.
    pub message: String,
    /// What the row of `lang.md` section 8 says the code shows.
    pub data: Vec<(&'static str, Data)>,
    /// Further sentences, each at the place of the hole.
    pub notes: Vec<String>,
}

/// The solver of `lang.md` section 3: it decides every hole of a goal form
/// and records the ones it cannot.
///
/// # Invariants
///
/// `found` only grows while a hole is decided, and [`Decide::attempt`] cuts it
/// back to its length at the start. `by_origin` stands for the hole being
/// decided and is emptied after each one. `binders` holds what the first stage
/// of a goal read, for the second stage of that goal and for no other: a value
/// kept there is used only if the solutions and the store stand as they did when
/// it was read. `budget` is at most the budget the search itself allows.
///
/// # Called by
///
/// `crate::ctx::Ctx::decide_hole_turns`, `crate::ctx::Ctx::ask_at`,
/// [`crate::ctx::Ctx::attempt_sites`], `crate::ctx::Ctx::decide_holes`,
/// [`crate::ctx::Ctx::cast_before`].
pub struct Decide<'a> {
    sites: &'a [HoleSite],
    found: &'a mut Vec<FoundHole>,
    texts: &'a [String],
    base: u32,
    /// How much work the search of one goal of 3.1 may do before the goal is
    /// refused as a limit of the compiler (`lang.md` 3.1, LUS9003).
    budget: u64,
    /// For each binder of the hole being decided, the text of the fact it
    /// holds when the program cannot name it: how its report writes it.
    by_origin: RefCell<Vec<Option<String>>>,
    /// What the holes decided before this one read of the scope, when it is
    /// kept.
    reads: Option<&'a crate::reads::Reads>,
    /// Whether every hole is written out with its goal and its hypotheses,
    /// and not only one that is not decided.
    reporting: bool,
    /// Whether a goal not proved is answered with its code alone: the
    /// caller asks whether the goal holds, and shows nothing of one that
    /// does not.
    quiet: bool,
    /// The module each definition a goal mentions is written behind, as
    /// every message writes it (`lang.md` 2.9). With none, every name is
    /// bare.
    modules: Option<crate::print::ModulePrefixes<'a>>,
    /// The names of the binders the last print wrote, as the printer writes
    /// them: every value one decision shows stands under the same ones.
    printing: RefCell<Option<Printing>>,
    /// The uses of what is kept that are tried against a new read, counted
    /// with the context's.
    tries: crate::tokens::Tries,
    /// Which stages of a decision run: the goal alone, then its scope.
    stages: Stages,
    /// The binders the first stage read, which the second reads on from.
    binders: RefCell<Option<Binders>>,
    /// The unknowns of the measures the checker is still searching.
    measures: Vec<MetaId>,
    /// True while a goal is decided under the facts its variables reach
    /// ([`Decide::rings`]): what is read of those facts is kept with that
    /// scope alone, and never for the holes after it.
    ringed: Cell<bool>,
}

/// The binders of a goal with their types, as the first stage of its
/// decision read them: the second stage reads the hypotheses into them.
///
/// # Invariants
///
/// `read` is the count of solutions and the rewrites of the store when the
/// binders were read. They are used again only while both are the same, and
/// only for a goal with as many binders.
pub(crate) struct Binders {
    scope: Scope,
    /// The solutions and the store they were read under.
    read: (u64, u64),
}

/// The two stages of a decision. The first reads the goal alone: its own
/// structure, the definitions a `match` put in force at its site, and no
/// hypothesis. A proof that reads no hypothesis is a proof under any of
/// them, so a goal it proves has the answer the scope would give, and only
/// a goal it does not prove reads the hypotheses (`lang.md` 3.1).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Stages {
    /// The goal alone, then the scope where that proves nothing.
    Both,
    /// The goal alone: a goal not proved is answered with no error text,
    /// since the scope is read next.
    Alone,
    /// The scope, where the goal alone was decided already.
    Scope,
}

/// The names a print writes its binders with (see [`Decide::print`]).
struct Printing {
    /// The names of the binders.
    names: Vec<Name>,
    /// The text that stood for each binder with no name.
    origins: Vec<Option<String>>,
    /// The texts written in place of those binders, by the names
    /// [`made_name`] gives them.
    made: Vec<String>,
    scope: PrintScope,
}

/// What the steps of the contents read of one hypothesis, added to `read`:
/// its type, or the sides of the equation it is.
fn read_of_a_fact(
    cx: &mut Cx,
    names: &ContentNames,
    known: &Value,
    read: &mut Vec<Value>,
) -> Result<(), CoreError> {
    // A hypothesis that says a read is a constructor has brought it
    // there: `Eq(.Init(got), content_at(cells, i))`, which a read at
    // an index leaves, asks no step.
    if let Some((_, left, right)) = sides_of_equation(cx, known)? {
        for (one, other) in [(&left, &right), (&right, &left)] {
            let stands = matches!(
                force_at_with(cx, one.clone(), 0, Unfolding::No)?,
                Value::Ctor(..) | Value::Nat(_)
            );
            let other = force_at_with(cx, other.clone(), 0, Unfolding::No)?;
            let reads = global_call(&other)
                .is_some_and(|(id, _)| id == names.content_at || id == names.length);
            if !(stands && reads) {
                read.push(other);
            }
        }
        return Ok(());
    }
    read.push(known.clone());
    Ok(())
}

/// Whether a type holds no unknown: what is read of it is read of what it
/// stays.
fn fixed(cx: &mut Cx, depth: Lvl, ty: &Value) -> bool {
    quote(cx, depth, ty, QuoteMode::Folded).is_ok_and(|term| has_unsolved_meta(cx, term).is_none())
}

/// Whether a value that was kept is the value of a term under `depth`
/// binders, as the two are written there. The read is not counted as work
/// of the definition, and the terms it writes are taken back.
fn same_value(cx: &mut Cx, depth: Lvl, kept: &Value, term: TermId) -> bool {
    let env = &fresh_env(depth);
    let left = cx.work_left();
    let mark = cx.store().mark();
    let written = |cx: &mut Cx, value: &Value| {
        let term = quote(cx, depth, value, QuoteMode::Folded).ok()?;
        let names = |name: Name| name.0.to_string();
        Some(lus_core::print::print_term(
            cx.store(),
            cx.signature(),
            &names,
            term,
        ))
    };
    let same = match eval_at(cx, env, term, 0) {
        Ok(now) => {
            let now = written(cx, &now);
            now.is_none() || now == written(cx, kept)
        }
        // A read the limit of work cuts short says nothing.
        Err(_) => true,
    };
    cx.set_work(left);
    cx.store_mut().rewind(mark);
    same
}

/// Whether a term written again with every solution is the term that was
/// kept for it, as the two are printed. The work and the terms it writes are
/// taken back.
fn same_zonk(cx: &mut Cx, depth: Lvl, term: TermId, kept: TermId) -> bool {
    let left = cx.work_left();
    let mark = cx.store().mark();
    let printed = |cx: &Cx, term: TermId| {
        let names = |name: Name| name.0.to_string();
        lus_core::print::print_term(cx.store(), cx.signature(), &names, term)
    };
    let same = match zonk(cx, depth, term) {
        Ok(now) => printed(cx, now) == printed(cx, kept),
        // A read the limit of work cuts short says nothing.
        Err(_) => true,
    };
    cx.set_work(left);
    cx.store_mut().rewind(mark);
    same
}

/// The name a binding the checker made carries, which prints as `_`.
const NO_NAME: Name = Name(0);

/// A name that stands, in one print, for the `at`th text written in place of
/// a binder with no name. The names count down from the last one, which no
/// run reaches.
fn made_name(at: usize) -> Name {
    Name(u32::MAX - u32::try_from(at).unwrap_or(u32::MAX))
}

/// Which text of one print a name from [`made_name`] stands for.
fn made_index(name: Name) -> Option<usize> {
    let at = u32::MAX - name.0;
    // A real name is far below the ones a print makes.
    (at < MAX_MADE_NAMES).then_some(at as usize)
}

/// How many binders with no name one print writes by their origin.
const MAX_MADE_NAMES: u32 = 1 << 16;

impl<'a> Decide<'a> {
    /// A solver over the places the `_` of the source were written. It writes
    /// every hole it looked at into `found`. `texts` is the name table the
    /// goals are printed with, and `base` the first metavariable of the
    /// definition, which the unknowns of a goal are numbered from. `tries`
    /// counts the uses of what is kept that are tried against a new read.
    ///
    /// # Cost
    ///
    /// Constant time: it builds the struct with empty lists and no cache.
    pub(crate) fn new(
        sites: &'a [HoleSite],
        found: &'a mut Vec<FoundHole>,
        texts: &'a [String],
        base: u32,
        tries: crate::tokens::Tries,
    ) -> Decide<'a> {
        Decide {
            sites,
            found,
            texts,
            base,
            budget: lus_decide::omega::BUDGET,
            by_origin: RefCell::new(Vec::new()),
            reads: None,
            reporting: false,
            quiet: false,
            modules: None,
            printing: RefCell::new(None),
            tries,
            stages: Stages::Both,
            binders: RefCell::new(None),
            ringed: Cell::new(false),
            measures: Vec::new(),
        }
    }

    /// The binders the first stage read of a goal it did not prove.
    ///
    /// # Cost
    ///
    /// Constant time: it moves the binders out of the cell and leaves it empty.
    pub(crate) fn take_binders(&self) -> Option<Binders> {
        self.binders.take()
    }

    /// The same solver, which reads the hypotheses into these binders: the
    /// first stage read them for the goal it is asked next.
    pub(crate) fn reading_on(self, binders: Option<Binders>) -> Decide<'a> {
        self.binders.replace(binders);
        self
    }

    /// The same solver, which runs these stages of a decision.
    pub(crate) fn staged(mut self, stages: Stages) -> Decide<'a> {
        self.stages = stages;
        self
    }

    /// The same solver, which writes out every hole it decides when
    /// `reporting` is set, as a report of the holes asks.
    pub fn reporting(mut self, reporting: bool) -> Decide<'a> {
        self.reporting = reporting;
        self
    }

    /// The same solver, which answers a goal not proved with its code
    /// alone.
    pub fn quiet(mut self, quiet: bool) -> Decide<'a> {
        self.quiet = quiet;
        self
    }

    /// The error of a goal not proved, with nothing but its code, for a
    /// caller that shows none.
    fn unshown(code: Code) -> Box<HoleError> {
        Box::new(HoleError {
            code,
            message: String::new(),
            data: Vec::new(),
            notes: Vec::new(),
        })
    }

    /// The same solver, which writes a definition of another module behind
    /// its module.
    pub fn naming(mut self, modules: crate::print::ModulePrefixes<'a>) -> Decide<'a> {
        self.modules = Some(modules);
        self
    }

    /// The same solver, which keeps what it reads of the scope of a hole
    /// for the holes after it.
    pub fn keeping(mut self, reads: &'a crate::reads::Reads) -> Decide<'a> {
        self.reads = Some(reads);
        self
    }

    /// What is kept, where it may be read: no local definition is in force.
    fn kept(&self, cx: &Cx) -> Option<&'a crate::reads::Reads> {
        self.reads.filter(|reads| reads.stands(cx))
    }

    /// The same solver, while the checker still searches these measures.
    pub fn searching(mut self, measures: Vec<MetaId>) -> Decide<'a> {
        self.measures = measures;
        self
    }

    /// Whether a binder or a hypothesis whose type or proof holds this
    /// unknown is set aside, and a goal not proved without it waits. The
    /// measure of a recursion the checker is still searching is no such
    /// unknown: only the fuel, its `below` and the equation of the fuel
    /// speak of it, the measure is erased, and which one is found changes
    /// nothing that is decided (`lang.md` 2.14). They are left out, as
    /// facts that say nothing.
    fn waits_for(&self, unknown: MetaId) -> bool {
        !self.measures.contains(&unknown)
    }

    /// Whether a goal closed over `arity` binders still holds an unknown it
    /// waits for, in itself or in the type of a binder: the fuel of a
    /// measure still searched holds that measure in its type, and the goal
    /// is fixed all the same (`lang.md` 2.14).
    fn not_fixed(&self, cx: &Cx, closed: TermId, arity: u32) -> Result<bool, CoreError> {
        let Some(unknown) = has_unsolved_meta(cx, closed) else {
            return Ok(false);
        };
        if self.waits_for(unknown) {
            return Ok(true);
        }
        let (Some(Term::Pi(telescope, body, _)), true) = (cx.store().term(closed), arity > 0)
        else {
            return Ok(true);
        };
        if has_unsolved_meta(cx, body).is_some() {
            return Ok(true);
        }
        let binders = cx.store().telescope(telescope).ok_or(CoreError::BadId)?;
        Ok(binders.iter().any(|binder| {
            has_unsolved_meta(cx, binder.ty).is_some_and(|unknown| self.waits_for(unknown))
        }))
    }

    /// The same solver with a budget of work of the caller's own, where it
    /// is less than the one the search allows itself.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn within(mut self, budget: Option<u64>) -> Decide<'a> {
        if let Some(budget) = budget {
            self.budget = budget;
        }
        self
    }
}

impl HoleSolver for Decide<'_> {
    fn solve(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        meta: MetaId,
    ) -> Result<bool, CoreError> {
        if cx.metas().ty(meta).is_none() {
            return Ok(false);
        }
        // The goal is read closed: the `Pi` over the locals of the scope of
        // the meta a solution may name, and those are the binders to peel.
        let ty = lus_core::meta::closed_type(cx, meta)?;
        let arity = match &ty {
            Value::Pi(closure, _) => cx.store().telescope_len(closure.telescope),
            _ => 0,
        };
        // The type of a meta is closed, so it is quoted under no binder. This
        // is the goal itself, and reading it back gives the binders.
        let closed = quote(cx, Lvl(0), &ty, QuoteMode::Folded)?;
        let Some(parts) = parts_of_goal(cx, closed, arity)? else {
            return Ok(false);
        };
        // A goal is decided after unification has fixed the type
        // (`lang.md` 3.1, "When"). One that still holds an unknown is not
        // fixed: the definition reports that unknown, and a counterexample
        // over it would send a reader after the wrong thing.
        if self.not_fixed(cx, closed, arity)? {
            return Ok(false);
        }
        // The site of the `_` says what was in scope and what a `match` branch
        // refined there. The meta that survived may be an earlier one that a
        // call made for a binder, and then its own binders are the scope.
        let site = self.sites.iter().rev().find(|site| {
            site.meta
                .is_some_and(|made| resolves_to_meta(cx, made, meta))
        });
        let mine = site.filter(|site| same_scope(cx, site, meta, arity));
        let (decided, hole) = self.decide(cx, levels, closed, &parts, mine, true)?;
        // What is decided is a function of the binders of the goal, and the
        // meta takes it applied to them where it was made.
        let solved = match decided {
            Some(value) => {
                let value = lus_core::meta::opened(cx, meta, value)?;
                lus_core::meta::solve_with_value(cx, meta, value)?;
                true
            }
            None => false,
        };
        // The error belongs at the `_`, so the site that stands for this very
        // hole is what says where it is.
        let mut hole = hole;
        hole.origin = site
            .map(|site| site.origin)
            .or_else(|| cx.metas().origin(meta))
            .unwrap_or(Origin::CHECKER);
        // A hole the program did not write says who asked for it
        // (`lang.md` section 8): the measure the checker found owes
        // its decrease, and "the measure does not go down" is what a reader of
        // that error needs first.
        hole.asked_by = site.and_then(|site| site.asked_by);
        if let Some(asked) = hole.asked_by
            && let Some(error) = hole.error.as_mut()
        {
            // A limit says nothing of the goal, so it keeps its own words.
            if let Some(said) = asked.message()
                && !is_a_limit(error.code)
            {
                said.clone_into(&mut error.message);
            }
            error.data.insert(0, ("asked_by", Data::str(asked.name())));
        }
        self.found.push(hole);
        Ok(solved)
    }
}

impl Decide<'_> {
    /// Decides one goal under what was read where it stands: what the
    /// branches of a `match` define there is in force while it is decided
    /// (`lang.md` 2.6). The first answer is the value a metavariable of that
    /// goal takes when the goal holds, and the second is the hole as a report
    /// writes it.
    ///
    /// It is the one way a goal is decided, whether a hole of the program is
    /// decided at the end of its definition or a goal is asked where its
    /// statement stands (`lang.md` 3.1, "When"). `shown` says whether the
    /// caller reads the goal and the hypotheses as a report writes them.
    fn decide(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        closed: TermId,
        parts: &Parts,
        site: Option<&HoleSite>,
        shown: bool,
    ) -> Result<(Option<Value>, FoundHole), CoreError> {
        let _prof = crate::prof::outer("decide");
        let held = cx.def_count();
        if let Some(site) = site {
            for (level, value) in &site.defs_at {
                cx.push_def(*level, value.clone());
            }
        }
        let made = self.run(cx, levels, closed, parts, site, shown);
        // What the binders of this hole are written as says nothing of the
        // next one.
        self.by_origin.borrow_mut().clear();
        cx.truncate_defs(held);
        made
    }

    /// Decides a goal where its statement stands (`lang.md` 3.1, "When", and
    /// 4.6): `closed` is the goal over the binders of `site`, and `site` is
    /// what was read of the scope there. Nothing is written into `found`: the
    /// answer is the caller's, and no hole of the program.
    ///
    /// A goal is decided after unification has fixed it. One that mentions
    /// an unknown, in itself or in the type of a binder it reads, waits; a
    /// binder it does not read waits for nothing (`lang.md` 4.6). A
    /// hypothesis whose proof mentions one is set aside: a proof found
    /// without it stands, and a goal not proved without it waits too, since
    /// the counterexample may break what that hypothesis will state.
    ///
    /// # Cost
    ///
    /// One [`unknown_read`] of the goal and of the types it reads, a walk of each
    /// term, then [`Decide::decide`] once. That reads the scope: for each hypothesis
    /// of the site it evaluates two terms with [`value_of`], writes the proof again
    /// with every solution ([`Decide::solved_proof`]) and scans the proof and the
    /// type for an unknown, so a goal costs the number and the size of the
    /// hypotheses in scope. When the reads are kept ([`Decide::keeping`]) the scope
    /// is read once for all the goals that share it; the key of a kept scope holds
    /// the count of solutions and the rewrites of the store, so any solution or
    /// rewrite in between drops it and the scope is read again. Then come the steps
    /// of the contents and of the constructors ([`Decide::content_steps`],
    /// [`Decide::constructor_steps`]) and one procedure for the kind of goal,
    /// first under the facts the goal reaches ([`Decide::rings`]) and under
    /// every fact only where those do not prove it. For
    /// arithmetic that is one translation of all the facts into a problem
    /// ([`lus_core::arith::translate::translate_kept`]) and one search
    /// ([`lus_decide::omega::decide_within`]) bounded by the budget; a goal that the
    /// first reading does not prove reads the closure over the equalities in scope
    /// and translates again. A proof is checked again with
    /// [`lus_core::arith::certificate::check`]. A goal that is not proved is written
    /// out: the goal and every hypothesis are quoted and printed.
    ///
    /// # Invariants
    ///
    /// Writes nothing into `found`. It leaves the definitions in force in `cx` as it
    /// found them. The proof it gives is a function of the binders the goal is
    /// closed over.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::ask_at`, which `crate::ctx::Ctx::ask_once` calls
    /// twice for a goal the goal alone does not prove: once with the goal alone and
    /// once with its scope.
    pub fn ask(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        closed: TermId,
        site: &HoleSite,
    ) -> Result<Answer, CoreError> {
        if let Some(unknown) = unknown_read(cx, closed, site.arity.0, &self.measures)? {
            return Ok(Answer::Waits(Waits {
                unknown,
                shown: self.unknown(unknown),
                mentioned_by: MentionedBy::Goal,
            }));
        }
        let Some(parts) = parts_of_goal(cx, closed, site.arity.0)? else {
            return Err(CoreError::Malformed);
        };
        let (decided, hole) = self.decide(cx, levels, closed, &parts, Some(site), false)?;
        if let Some(proof) = decided {
            return Ok(Answer::Proved(proof));
        }
        // The type is a goal form, so a goal that was not decided has its
        // error.
        let Some(error) = hole.error else {
            return Err(CoreError::Malformed);
        };
        // A limit of the compiler says nothing of the goal, whatever was set
        // aside (`lang.md` 3.1).
        let first = match error.code == codes::INTERNAL_ERROR {
            true => None,
            false => hole.set_aside.first(),
        };
        Ok(match first {
            Some(first) => Answer::Waits(Waits {
                unknown: first.unknown,
                shown: first.shown.clone(),
                mentioned_by: MentionedBy::Hypothesis {
                    set_aside: hole.set_aside.clone(),
                    without: error,
                },
            }),
            None => Answer::Refuted(error),
        })
    }

    /// Decides the holes of some sites alone, in order, and says whether every
    /// one of them held. It gives the first hole that did not, as a report
    /// would show it, and `None` when all held.
    ///
    /// It is a trial and leaves nothing behind: every solution it gave is
    /// taken back and every hole it looked at is taken off `found`, whether
    /// the holes held or not. It is what the search for the measure of a
    /// recursion runs once for each candidate (`lang.md` 2.14); the holes
    /// of the candidate that is kept are decided again with all the others,
    /// in the order of the definition, and give the same answer there, since
    /// their goals and the facts in scope are the same.
    ///
    /// A trial writes `Decided` terms and their evidence into the store,
    /// which only grows. Once the solutions are taken back nothing refers to
    /// them: no meta is solved with them and no term was built over them, so
    /// they are dead entries that no pass reads.
    ///
    /// A hole whose goal still holds an unknown is not looked at (the rule
    /// "When" of `lang.md` 3.1), so it rules nothing out here. It is decided
    /// with the others at the end, and its error is its own.
    ///
    /// # Cost
    ///
    /// One [`HoleSolver::solve`] for each of the sites, in order, until the first
    /// that is not decided. Each is a whole decision as [`Decide::ask`] describes it
    /// and also writes the hole out. Then one unsolve for each solution given, and a
    /// cut of `found`. So it costs the sum of the decisions of the sites it reaches,
    /// and the search for a measure runs it once for each candidate
    /// (`lang.md` 2.14).
    ///
    /// # Invariants
    ///
    /// A trial: every meta it solved is unsolved again and `found` has the length it
    /// had. It does not take back the terms it wrote in the store.
    ///
    /// # Called by
    ///
    /// [`crate::ctx::Ctx::attempt_sites`].
    pub fn attempt(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        sites: &[usize],
    ) -> Result<Option<FoundHole>, CoreError> {
        let mark = self.found.len();
        let mut solved = Vec::new();
        let mut failed = None;
        let mut made = Ok(());
        for at in sites {
            let Some(meta) = self.sites.get(*at).and_then(|site| site.meta) else {
                continue;
            };
            if cx.metas().is_solved(meta) {
                continue;
            }
            let before = self.found.len();
            match self.solve(cx, levels, meta) {
                Ok(true) => solved.push(meta),
                Ok(false) => {
                    let looked = self.found.get(before).cloned();
                    if let Some(hole) = looked.filter(|hole| hole.error.is_some()) {
                        failed = Some(hole);
                        break;
                    }
                }
                Err(error) => {
                    made = Err(error);
                    break;
                }
            }
        }
        for meta in solved {
            cx.metas_mut().unsolve(meta)?;
        }
        self.found.truncate(mark);
        made?;
        Ok(failed)
    }
}

/// The hypotheses 3.1 makes of `hypotheses` (`lang.md` 3.1), for a goal that
/// is no hole: the condition of a step of the contents. They are made as
/// for a hole whose scope is the first `depth` binders of `locals` and whose
/// facts are `hypotheses`: the first group of the scope, then the atoms the
/// closure of 3.2 proves equal in the reading of the goal with what comes
/// before. Each is a term under those binders with the type it proves.
///
/// # Cost
///
/// Builds a scope from `locals` ([`Scope::of_hypotheses`] clones the type of
/// every binder up to `depth`), then reads the numbers of the scope
/// ([`Decide::numbers_of_the_scope`]), translates the goal under all the facts
/// once ([`translate_goal`]) and, if that reads, asks the closure for the atoms
/// it identifies ([`Decide::identified_atoms`]). So it is linear in the binders and
/// the facts, plus the closure over their equalities. It runs for every
/// condition of a step of the contents.
///
/// # Called by
///
/// [`Decide::content_steps`].
pub(crate) fn made_hypotheses(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &Locals,
    depth: Lvl,
    goal: &Value,
    hypotheses: &[(TermId, Value)],
) -> Result<Vec<(TermId, Value)>, CoreError> {
    let mut found = Vec::new();
    let decide = Decide::new(&[], &mut found, &[], 0, crate::tokens::Tries::default());
    let scope = Scope::of_hypotheses(cx, locals, depth, goal, hypotheses)?;
    let mut made = decide.numbers_of_the_scope(cx, &scope)?;
    let mut read: Facts = hypotheses.to_vec();
    read.extend(made.iter().cloned());
    let Ok(first) = translate_goal(cx, levels, depth, goal, &read, None)? else {
        return Ok(made);
    };
    made.extend(decide.identified_atoms(cx, levels, &scope, &first)?);
    Ok(made)
}

/// What the goal of one hole is made of, once the binders of the
/// metavariable and the parameters of the written type are peeled.
#[derive(Clone)]
struct Scope {
    /// How many binders the goal stands under: those of the metavariable and
    /// those of the written function type.
    depth: Lvl,
    /// The name of each one, outermost first.
    names: Vec<Name>,
    /// The mark each one carries, in the same order.
    marks: Vec<Mark>,
    /// Whether each one is held in the program where the hole stands, a
    /// key among them: its value is one the program has in hand
    /// (`lang.md` 2.10).
    program: Vec<bool>,
    /// The type of each one, at its own level.
    types: Vec<Value>,
    /// The type of each one as the telescope of the metavariable wrote it,
    /// under the ones before it, when it was written with no unknown in it;
    /// the binders are written out from these terms and not quoted again.
    terms: Vec<Option<TermId>>,
    /// What is to be proved, under all of them.
    goal: Value,
    /// The type the `_` was written at, under the binders of the
    /// metavariable alone. A hole of a function type to a proposition is
    /// decided under its parameters, and this is what a reader wrote
    /// (`lang.md` section 3).
    written: Value,
    /// How many binders that type stands under.
    arity: Lvl,
    /// Whether who decides the goal writes the lambda over the parameters
    /// of a goal that is a function type: a proof of the closure may then
    /// stand under them.
    opened: bool,
    /// Every fact in scope: those of the scope of the hole, then the
    /// parameters of a goal that is a function type.
    facts: Vec<Fact>,
    /// How many of `facts` are of the scope of the hole. A decided hole of
    /// `lang.md` 3.1 holds those and no parameter: who checks it reads the
    /// parameters off the goal, after the hypotheses it holds.
    held: usize,
    /// The hypotheses that are no fact yet: the proof of each mentions an
    /// unknown.
    set_aside: Vec<SetAside>,
    /// One sentence for each limit that was reached while the goal was
    /// decided. A limit never answers that a goal does not hold: a
    /// counterexample found under one may break a fact the limit kept from
    /// the reading. So a goal not proved under a limit is LUS9002, and its
    /// error says which limit bit (`lang.md` 3.1).
    notes: RefCell<Vec<String>>,
    /// What every `Not(Eq(u64, a, b))` in scope says about numbers, read once
    /// so that every goal of the hole names the same proof terms.
    differ: RefCell<Option<Facts>>,
    /// The facts every goal of a depth is refuted under, once its bounds
    /// asked for different ones. A decided hole stores one list of
    /// hypotheses, and each certificate of its bounds numbers that list
    /// (`lang.md` 3.1, 3.6).
    fixed: RefCell<Option<Facts>>,
    /// Whether two bounds of a depth were refuted under different facts.
    mixed: Cell<bool>,
    /// The closure over the equalities the hole holds, as the atoms of a
    /// goal of 3.1 are read into it, for each of the two readings of
    /// `lang.md` 3.2: computed, then folded. The facts of a scope do not
    /// change while its goal is decided, so it is read once and each goal of
    /// arithmetic starts from a copy.
    atoms: RefCell<[Option<Rc<Read>>; 2]>,
    /// The closure over every equality in scope, read under every binder
    /// of the goal, for a goal of 3.2, kept as `atoms` is.
    closure: RefCell<[Option<Rc<Read>>; 2]>,
    /// The binders of the scope written as terms, by how many of them: the
    /// binders a decided hole is closed over.
    binders: RefCell<BTreeMap<Lvl, Rc<[Binder]>>>,
    /// The reading of its facts and of the numbers that differ made of
    /// them, which every problem of 3.1 a goal of it reads first.
    reading: RefCell<Option<translate::Kept>>,
    /// The limits that are being written down for a closure that is kept.
    noting: RefCell<Option<Vec<String>>>,
    /// What closing a goal reads of the scope, by the depth it is closed at.
    unfolded: RefCell<BTreeMap<Lvl, Rc<Unfolded>>>,
    /// True while a goal is asked whose failure nobody reads: the error is
    /// then not written out.
    unexplained: Cell<bool>,
}

/// What closing a goal at one depth reads of the scope and not of the goal:
/// it is the same for every goal closed there.
///
/// A definition is unfolded where what is read reaches it, directly or
/// through the definitions it names in turn, and not before: a name is read
/// as an atom by a goal that does not reach it (`lang.md` 3.1), so a scope
/// with a name for each statement before it costs a hole what the hole
/// reads.
struct Unfolded {
    /// How many binders the scope has.
    depth: Lvl,
    /// The definition in force of each local a branch or a name defines,
    /// as written.
    defs: BTreeMap<Lvl, Value>,
    /// Each local as it is read so far: a defined one that was reached,
    /// unfolded, and any other as itself.
    current: RefCell<Vec<Value>>,
    /// `current` as an environment.
    unfold: RefCell<Env>,
    /// The defined locals unfolded in `current`.
    reached: RefCell<BTreeSet<Lvl>>,
    /// The locals no branch defines.
    open: Vec<Lvl>,
    /// The locals that the definitions reached name.
    named_by_defs: RefCell<BTreeSet<Lvl>>,
    /// For the proof of a hypothesis, by its term: the proof with every
    /// definition unfolded, whether it names a parameter of the goal, and
    /// the locals it mentions.
    proofs: RefCell<BTreeMap<TermId, Mentions>>,
    /// For a binder: its type with every definition unfolded, and the locals
    /// the type mentions.
    types: RefCell<BTreeMap<Lvl, (TermId, Vec<Lvl>)>>,
}

/// A proof written with every definition unfolded, whether it names a
/// parameter of the goal, and the locals it mentions.
type Mentions = (TermId, bool, Vec<Lvl>);

/// What a hole is written out from, read off its scope before the steps of
/// the contents add to it: a report lists the hypotheses of the scope.
struct Unshown {
    /// The binders of the metavariable, which the goal stands under.
    arity: Lvl,
    /// Their names.
    arity_names: Vec<Name>,
    /// The goal as it was written.
    written: Value,
    /// The binders the hypotheses stand under, and their names.
    depth: Lvl,
    names: Vec<Name>,
    /// Each hypothesis: how a reader names it, its type, and the local it
    /// is, when it is one.
    facts: Vec<(String, Value, Option<u64>)>,
    /// The work that was left where the hole was taken up. Writing the
    /// hole out is given that much and counts none of it, so the decision
    /// has the same work whether the hole is written out or not.
    work: u64,
}

impl Unshown {
    fn of(scope: &Scope, arity_names: &[Name], work: u64) -> Unshown {
        Unshown {
            arity: scope.arity,
            arity_names: arity_names.to_vec(),
            written: scope.written.clone(),
            depth: scope.depth,
            names: scope.names.clone(),
            facts: scope
                .facts
                .iter()
                .map(|fact| (fact.text.clone(), fact.ty.clone(), fact.local))
                .collect(),
            work,
        }
    }
}

/// Whether some atom may be identified by a closure that merges no more
/// than `run` does: two atoms are one node, an atom shares its class, or its
/// class is tainted. A class is tainted where it holds a value written with a
/// constructor or a literal, or an application whose head or whose argument,
/// where congruence is taken, is in a tainted class: the reading modulo
/// evaluation merges nothing else.
fn atoms_may_meet(run: &mut Run, nodes: &[Node]) -> bool {
    let mut seen = BTreeSet::new();
    if !nodes.iter().all(|node| seen.insert(*node)) {
        return true;
    }
    if !nodes.iter().all(|node| run.closure.alone(*node)) {
        return true;
    }
    let written = |value: &Value| {
        matches!(
            value,
            Value::Ctor(..) | Value::Tuple(..) | Value::Nat(_) | Value::Integer(..) | Value::Str(_)
        )
    };
    let count = run.closure.count();
    let mut tainted: BTreeSet<Node> = BTreeSet::new();
    loop {
        let before = tainted.len();
        for at in 0..count {
            let node = Node(at);
            let Some(class) = run.closure.class(node) else {
                continue;
            };
            if tainted.contains(&class) {
                continue;
            }
            let taints = run.terms.value(node).is_some_and(written)
                || match run.closure.shape(node) {
                    Some(lus_decide::closure::Shape::Apply {
                        fun,
                        arg,
                        congruent,
                    }) => {
                        run.closure
                            .class(fun)
                            .is_some_and(|of| tainted.contains(&of))
                            || (congruent
                                && run
                                    .closure
                                    .class(arg)
                                    .is_some_and(|of| tainted.contains(&of)))
                    }
                    _ => false,
                };
            if taints {
                tainted.insert(class);
            }
        }
        if tainted.len() == before {
            break;
        }
    }
    nodes.iter().any(|node| {
        run.closure
            .class(*node)
            .is_some_and(|class| tainted.contains(&class))
    })
}

/// What the table of [`Equations`] is known by: the binders it is read
/// under, by the terms of their types, and the rewrites of the store.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct EquationsKey {
    depth: Lvl,
    types: Vec<TermId>,
    /// The definitions in force, each written at the depth of the goal.
    defs: Vec<(Lvl, TermId)>,
    rewrites: u64,
}

/// Every equation of the scopes read under some binders so far, each read
/// once, in one closure: what a scope asserts is added to it, and it is
/// dropped where [`crate::reads::Reads`] drops what it keeps. It holds the
/// equations of every scope read under those binders, so it merges at least
/// what the closure of any one of them merges (see [`Decide::atoms_apart`]).
pub(crate) struct Equations {
    key: EquationsKey,
    run: Run,
    /// Each fact read in, by the term of its proof, and whether a value of it
    /// went too deep.
    read: BTreeMap<TermId, bool>,
}

impl EquationsKey {
    pub(crate) fn depth_types(&self) -> (Lvl, &[TermId], u64) {
        (self.depth, &self.types, self.rewrites)
    }
}

impl Equations {
    /// What the table is known by.
    pub(crate) fn key(&self) -> &EquationsKey {
        &self.key
    }
}

/// A closure that is kept, with the limits its reading met.
struct Read {
    run: Run,
    notes: Vec<String>,
}

/// What a scope is known by (see [`Decide::scope_key`]).
///
/// # Invariants
///
/// Two keys are equal only when the read of the site, the names of the binders,
/// the count of solutions, the rewrites of the store and the budget are all the
/// same. A scope prepared under one key is used for a goal that has an equal one.
///
/// # Called by
///
/// [`Prepared`], [`crate::reads::Reads`].
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct ScopeKey {
    read: (u64, [bool; 2]),
    names: Vec<Name>,
    changes: u64,
    rewrites: u64,
    budget: u64,
}

/// What the decision prepares of a scope once for every goal asked in it.
///
/// # Invariants
///
/// `base` is the scope as the site reads it with no goal in it, and `ready` is
/// the scope after the steps, kept only for a goal that adds nothing to them. A
/// `Prepared` is used only under an equal `key`.
///
/// # Called by
///
/// [`Decide::prepared_scope`], [`crate::reads::Reads::prepared`].
pub(crate) struct Prepared {
    key: ScopeKey,
    /// The scope as the site reads it, before any goal is in it.
    base: Scope,
    /// The scope once the steps of the contents and of the constructors
    /// are taken, for a goal that adds nothing to them, with what the
    /// decisions of such goals read of its facts.
    ready: RefCell<Option<Scope>>,
}

impl Prepared {
    /// The key the scope was prepared under (see [`Decide::scope_key`]): what a goal
    /// has to equal for [`crate::reads::Reads`] to give it this scope.
    pub(crate) fn key(&self) -> &ScopeKey {
        &self.key
    }
}

/// Whether two scopes have the same binders, facts, limits and hypotheses
/// set aside, as printed.
fn same_facts(cx: &mut Cx, one: &Scope, other: &Scope) -> bool {
    let names = |name: Name| name.0.to_string();
    let printed = |cx: &Cx, term: TermId| {
        lus_core::print::print_term(cx.store(), cx.signature(), &names, term)
    };
    let value = |cx: &mut Cx, depth: Lvl, value: &Value| {
        quote(cx, depth, value, QuoteMode::Folded)
            .map(|term| printed(cx, term))
            .ok()
    };
    if one.depth != other.depth
        || one.arity != other.arity
        || one.held != other.held
        || one.names != other.names
        || one.set_aside != other.set_aside
        || *one.notes.borrow() != *other.notes.borrow()
        || one.facts.len() != other.facts.len()
        || one.types.len() != other.types.len()
    {
        return false;
    }
    let types = one.types.iter().zip(&other.types).zip(0u32..);
    for ((now, kept), at) in types {
        if value(cx, Lvl(at), now) != value(cx, Lvl(at), kept) {
            return false;
        }
    }
    for (now, kept) in one.facts.iter().zip(&other.facts) {
        if now.text != kept.text
            || now.local != kept.local
            || now.once != kept.once
            || printed(cx, now.term) != printed(cx, kept.term)
            || value(cx, one.depth, &now.ty) != value(cx, one.depth, &kept.ty)
        {
            return false;
        }
    }
    true
}

impl Scope {
    /// The scope of a goal that is no hole: the first `depth` binders of
    /// `locals`, every one of them in scope at the goal, and `hypotheses`
    /// its facts, each a proof term under them with its type.
    fn of_hypotheses(
        cx: &mut Cx,
        locals: &Locals,
        depth: Lvl,
        goal: &Value,
        hypotheses: &[(TermId, Value)],
    ) -> Result<Scope, CoreError> {
        let count = depth.0 as usize;
        let mut types = Vec::with_capacity(count);
        for level in 0..depth.0 {
            types.push(locals.ty(Lvl(level)).cloned().ok_or(CoreError::BadId)?);
        }
        let mut facts = Vec::with_capacity(hypotheses.len());
        for (term, ty) in hypotheses {
            facts.push(Fact {
                text: String::new(),
                term: *term,
                value: eval_at(cx, locals.env(), *term, 0)?,
                ty: ty.clone(),
                local: None,
                once: false,
            });
        }
        Ok(Scope {
            depth,
            names: vec![NO_NAME; count],
            marks: vec![Mark::Erased; count],
            program: vec![false; count],
            types,
            terms: Vec::new(),
            goal: goal.clone(),
            written: goal.clone(),
            arity: depth,
            opened: false,
            held: facts.len(),
            facts,
            set_aside: Vec::new(),
            notes: RefCell::new(Vec::new()),
            differ: RefCell::new(None),
            fixed: RefCell::new(None),
            mixed: Cell::new(false),
            atoms: RefCell::new([None, None]),
            closure: RefCell::new([None, None]),
            binders: RefCell::new(BTreeMap::new()),
            reading: RefCell::new(None),
            noting: RefCell::new(None),
            unfolded: RefCell::new(BTreeMap::new()),
            unexplained: Cell::new(false),
        })
    }

    /// Writes down a limit, once. One limit is reached by many values of one
    /// hole and says the same thing each time.
    fn note(&self, said: String) {
        if let Some(kept) = self.noting.borrow_mut().as_mut() {
            kept.push(said.clone());
        }
        let mut notes = self.notes.borrow_mut();
        if !notes.contains(&said) {
            notes.push(said);
        }
    }
}

/// One hypothesis as the decision uses it: how a reader names it, its proof
/// term at the depth of the goal, the value of that term, and the type it
/// proves.
#[derive(Clone)]
struct Fact {
    text: String,
    term: TermId,
    /// The proof itself, which names its binders by level, so that a term of
    /// it can be written again under more binders than the scope has.
    value: Value,
    ty: Value,
    /// Which local of the scope it is, when what is read of its type is
    /// kept by that local.
    local: Option<u64>,
    /// Whether its proof, written with every solution, was kept with that
    /// local: its proof and its type hold no unknown, and the reading of
    /// its type may be kept for the holes after this one.
    once: bool,
}

impl Decide<'_> {
    /// Decides one hole. The first answer is the value the metavariable takes
    /// when it was decided, and the second is the hole as a report writes it.
    fn run(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        closed: TermId,
        parts: &Parts,
        site: Option<&HoleSite>,
        shown: bool,
    ) -> Result<(Option<Value>, FoundHole), CoreError> {
        let now = (cx.metas().changes(), cx.store().rewrites());
        let binders = match self.binders.take() {
            Some(kept) if kept.read == now && kept.scope.arity.0 as usize == parts.names.len() => {
                kept.scope
            }
            _ => self.binders_of_site(cx, parts, site)?,
        };
        if self.stages != Stages::Scope {
            if let Some((value, mut hole)) =
                self.alone(cx, levels, closed, parts, site, binders.clone())?
            {
                if shown && self.reporting {
                    (hole.goal, hole.hypotheses) = self.listed(cx, parts, site, binders)?;
                }
                return Ok((Some(value), hole));
            }
            if self.stages == Stages::Alone {
                // The binders are read on from by the second stage.
                self.binders.replace(Some(Binders {
                    scope: binders,
                    read: now,
                }));
                let hole = FoundHole {
                    origin: Origin::CHECKER,
                    kind: parts.kind,
                    goal: String::new(),
                    hypotheses: Vec::new(),
                    asked_by: None,
                    set_aside: Vec::new(),
                    error: Some(Box::new(unexplained())),
                };
                return Ok((None, hole));
            }
        }
        let (mut scope, prepared) = self.prepared_scope(cx, parts, site, binders)?;
        crate::prof::list(
            "site",
            scope
                .facts
                .iter()
                .take(scope.held)
                .map(|fact| vec![fact.local.unwrap_or(u64::MAX), u64::from(fact.term.index())])
                .collect(),
        );
        crate::prof::list(
            "site_depth",
            scope
                .facts
                .iter()
                .take(scope.held)
                .map(|fact| {
                    vec![
                        fact.local.unwrap_or(u64::MAX),
                        u64::from(fact.term.index()),
                        u64::from(scope.arity.0),
                    ]
                })
                .collect(),
        );
        crate::prof::count("site.depth_sum", u64::from(scope.arity.0));
        self.under_the_parameters(cx, &mut scope)?;
        *self.by_origin.borrow_mut() = self.origins(cx, parts, site);
        // A goal asked where its statement stands is answered with a proof
        // or an error, and the text of the hole is read by nobody. Another
        // is written out now when every hole is reported, and otherwise
        // only if it is not decided, from the scope as it is now.
        let mut unshown = shown.then(|| Unshown::of(&scope, &parts.names, cx.work_left()));
        let (goal, hypotheses) = match unshown.take_if(|_| self.reporting) {
            Some(unshown) => self.written_out(cx, &unshown)?,
            None => (String::new(), Vec::new()),
        };
        // The hypotheses a report lists are those of the scope. What the
        // steps of the contents make of them comes after. A goal that reads
        // no content and has no parameter of its own adds nothing to them,
        // so the steps are taken once for every such goal of the scope.
        let plain = match &prepared {
            Some(_) => scope.depth == scope.arity && self.reads_no_content(cx, &scope.goal)?,
            None => false,
        };
        let ready = prepared
            .as_ref()
            .filter(|_| plain)
            .and_then(|prepared| prepared.ready.borrow().clone());
        // The goal is decided first under the facts its variables reach.
        // More facts prove whatever fewer prove, so a proof found there is
        // a proof under the scope; a goal it does not prove is decided under
        // every fact, and its answer is that one (`lang.md` 3.1). The steps
        // of the contents read every fact of the scope, and a goal is most
        // often proved without what they give, so the facts the goal reaches
        // are tried before the steps too. Steps that give nothing leave the
        // same facts, which were tried already.
        let mut ringed_first = false;
        let tried = match ready {
            Some(ready) => {
                debug_assert!(
                    !self.tries.tried() || self.steps_again_are(cx, levels, &scope, &ready),
                    "the steps taken for another goal of the scope are not its steps"
                );
                scope = Scope {
                    goal: scope.goal,
                    written: scope.written,
                    ..ready
                };
                None
            }
            None => {
                let (found, any) = self.in_rings(
                    cx,
                    levels,
                    closed,
                    parts,
                    site,
                    &scope,
                    (&goal, &hypotheses),
                )?;
                if let Some((value, hole)) = found {
                    return Ok((Some(value), hole));
                }
                ringed_first = any;
                let before = scope.facts.len();
                self.content_steps(cx, levels, &mut scope)?;
                self.constructor_steps(cx, levels, &mut scope, false)?;
                if let Some(prepared) = prepared.as_ref().filter(|_| plain) {
                    prepared.ready.replace(Some(scope.clone()));
                }
                Some(before)
            }
        };
        if tried.is_none_or(|before| scope.facts.len() != before) {
            let (found, any) = self.in_rings(
                cx,
                levels,
                closed,
                parts,
                site,
                &scope,
                (&goal, &hypotheses),
            )?;
            if let Some((value, hole)) = found {
                return Ok((Some(value), hole));
            }
            ringed_first |= any;
        }
        if ringed_first {
            Decisions::one(&cx.decisions().whole_scopes);
        }
        let prof_start = std::time::Instant::now();
        let prof_ctx = crate::prof::context("whole");
        let made = self.run_in(
            cx,
            levels,
            closed,
            parts,
            site,
            (&mut scope, unshown, goal, hypotheses),
        );
        drop(prof_ctx);
        let prof_ok = matches!(made, Ok((Some(_), _)));
        crate::prof::add_time(
            if prof_ok { "whole.ok" } else { "whole.fail" },
            prof_start.elapsed().as_nanos(),
        );
        // What the decision read of the facts once is kept for the next goal,
        // while the facts are the ones the steps gave.
        if let Some(prepared) = prepared.as_ref().filter(|_| plain)
            && let Some(ready) = prepared.ready.borrow_mut().as_mut()
            && ready.facts.len() == scope.facts.len()
        {
            ready.differ = scope.differ.clone();
            ready.atoms = scope.atoms.clone();
            ready.closure = scope.closure.clone();
            ready.unfolded = scope.unfolded.clone();
            ready.binders = scope.binders.clone();
            ready.reading = scope.reading.clone();
        }
        made
    }

    /// The first proof found under one of the [`Decide::rings`] of `scope`,
    /// and whether it has any. A ring that proves nothing gives its work
    /// back.
    ///
    /// # Cost
    ///
    /// One [`Decide::rings`], then one [`Decide::run_in`] for each ring until
    /// one proves the goal.
    ///
    /// # Called by
    ///
    /// [`Decide::run`].
    #[allow(clippy::too_many_arguments)]
    fn in_rings(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        closed: TermId,
        parts: &Parts,
        site: Option<&HoleSite>,
        scope: &Scope,
        (goal, hypotheses): (&str, &[String]),
    ) -> Result<(Option<(Value, FoundHole)>, bool), CoreError> {
        let _prof = crate::prof::timer("in_rings");
        let rings = self.rings(cx, scope)?;
        let any = !rings.is_empty();
        for mut ringed in rings {
            let left = cx.work_left();
            self.ringed.set(true);
            let prof_start = std::time::Instant::now();
            let _prof_ctx = crate::prof::context("ring");
            let made = self.run_in(
                cx,
                levels,
                closed,
                parts,
                site,
                (&mut ringed, None, goal.to_string(), hypotheses.to_vec()),
            );
            self.ringed.set(false);
            let prof_ok = matches!(made, Ok((Some(_), _))) && cx.work_left() > 0;
            crate::prof::add_time(
                if prof_ok { "ring.ok" } else { "ring.fail" },
                prof_start.elapsed().as_nanos(),
            );
            if let Ok((Some(value), hole)) = made
                && cx.work_left() > 0
            {
                return Ok((Some((value, hole)), any));
            }
            cx.set_work(left);
        }
        Ok((None, any))
    }

    /// The scopes a goal is decided under before the whole of its scope.
    /// First the [`RELEVANT`] facts that share the rarest paths with the
    /// goal: a path most facts name, as a parameter every type of the scope
    /// is over, weighs little, and one only the goal and a fact name weighs
    /// most. Then the facts that mention a path of the goal, then every fact
    /// the goal reaches through a chain of facts that share a path. A path
    /// is a local with the fields projected from it, and two paths meet
    /// when one reads within the other. A definition in force whose value is
    /// a path is that path; any other is an equation between its variable
    /// and those its value mentions, and is a link of such a chain. The
    /// parameters of the goal are in each. Only a scope with more facts
    /// than the one before and fewer than the whole is given; a goal that
    /// mentions no variable, such as `Empty`, is given none.
    ///
    /// # Cost
    ///
    /// One quote and one walk of the goal, of each definition in force, and
    /// of the type of each fact of the scope, written with the names in
    /// force; one count of the paths of every fact and one sort of the facts
    /// by their weight; then one pass over the facts for each step of the
    /// chains.
    ///
    /// # Invariants
    ///
    /// The facts of each are those of `scope`, in its order, and what was
    /// read of its whole list is not in the copy.
    ///
    /// # Called by
    ///
    /// [`Decide::run`].
    fn rings(&self, cx: &mut Cx, scope: &Scope) -> Result<Vec<Scope>, CoreError> {
        let _prof = crate::prof::timer("rings");
        let depth = scope.depth;
        // A definition whose value is a path, as `t` where `.Tasks(t, ..) =
        // tasks` stands for `tasks.v`, names that path: `t.fresh` is
        // `tasks.v.fresh`.
        let defs: Vec<Lvl> = cx.defs_in_force().map(|(level, _)| level).collect();
        let mut aliases: BTreeMap<Lvl, Path> = BTreeMap::new();
        let mut computed = Vec::with_capacity(defs.len());
        for level in defs {
            let Some(value) = cx.def(level).cloned() else {
                continue;
            };
            let written = quote(cx, depth, &value, QuoteMode::Folded)?;
            match path_of(cx, depth, written)? {
                Some(path) => {
                    aliases.insert(level, path);
                }
                None => computed.push((level, written)),
            }
        }
        let canonical = |paths: BTreeSet<Path>| -> BTreeSet<Path> {
            paths
                .into_iter()
                .map(|path| through_aliases(&aliases, path))
                .collect()
        };
        let goal = quote(cx, depth, &scope.goal, QuoteMode::Folded)?;
        let goal_paths = canonical(paths_named(cx, depth, goal)?);
        if goal_paths.is_empty() {
            return Ok(Vec::new());
        }
        let mut reached = goal_paths.clone();
        // Each link is the set of paths one fact or one definition mentions;
        // a definition mentions its own variable too.
        let mut links = Vec::with_capacity(computed.len());
        for (level, written) in computed {
            let mut named = canonical(paths_named(cx, depth, written)?);
            named.insert((level, Vec::new()));
            links.push(named);
        }
        let mut of_facts = Vec::with_capacity(scope.held);
        let mut prof_keys = Vec::new();
        for fact in scope.facts.iter().take(scope.held) {
            let prof_seen = crate::prof::seen(
                "rings.fact",
                vec![u64::from(fact.term.index()), u64::from(depth.0)],
            );
            prof_keys.push(vec![u64::from(fact.term.index()), u64::from(depth.0)]);
            let _prof = crate::prof::timer(if prof_seen {
                "rings.fact.seen"
            } else {
                "rings.fact.new"
            });
            let written = quote(cx, depth, &fact.ty, QuoteMode::Folded)?;
            of_facts.push(canonical(paths_named(cx, depth, written)?));
        }
        crate::prof::list("rings", prof_keys);
        let _prof_rest = crate::prof::timer("rings.after_facts");
        let meet = |(level, fields): &Path, (other, along): &Path| {
            level == other && (fields.starts_with(along) || along.starts_with(fields))
        };
        let meets = |named: &BTreeSet<Path>, reached: &BTreeSet<Path>| {
            named
                .iter()
                .any(|path| reached.iter().any(|other| meet(path, other)))
        };
        let relevant = relevant_facts(&of_facts, &goal_paths, meet);
        // The definitions are read through first: they are what the goal
        // is in the branch, and no fact.
        let through_defs = |reached: &mut BTreeSet<Path>| loop {
            let before = reached.len();
            for named in &links {
                if meets(named, reached) {
                    reached.extend(named.iter().cloned());
                }
            }
            if reached.len() == before {
                break;
            }
        };
        through_defs(&mut reached);
        let one_ring: Vec<bool> = of_facts
            .iter()
            .map(|named| meets(named, &reached))
            .collect();
        let mut chained = one_ring.clone();
        loop {
            let before = reached.len();
            for (at, named) in of_facts.iter().enumerate() {
                if chained.get(at) == Some(&true) {
                    reached.extend(named.iter().cloned());
                }
            }
            through_defs(&mut reached);
            for (at, named) in of_facts.iter().enumerate() {
                if meets(named, &reached)
                    && let Some(kept) = chained.get_mut(at)
                {
                    *kept = true;
                }
            }
            if reached.len() == before {
                break;
            }
        }
        let mut made = Vec::new();
        let mut last = 0;
        for keep in [relevant, one_ring, chained] {
            let count = keep.iter().filter(|kept| **kept).count();
            if count == 0 || count <= last || count == scope.held {
                continue;
            }
            last = count;
            made.push(self.ringed_scope(scope, &keep));
        }
        Ok(made)
    }

    /// A copy of `scope` with the facts of its own that `keep` says and
    /// every parameter of the goal, and nothing read of its facts.
    fn ringed_scope(&self, scope: &Scope, keep: &[bool]) -> Scope {
        let facts: Vec<Fact> = scope
            .facts
            .iter()
            .enumerate()
            .filter(|(at, _)| *at >= scope.held || keep.get(*at) == Some(&true))
            .map(|(_, fact)| fact.clone())
            .collect();
        let held = keep.iter().filter(|kept| **kept).count();
        let ringed = Scope {
            facts,
            held,
            notes: RefCell::new(Vec::new()),
            ..scope.clone()
        };
        ringed.read_again();
        ringed
    }

    /// The first stage of a decision (see [`Stages`]): the goal under the
    /// binders of its scope, with the definitions in force there and no
    /// hypothesis. It gives the decision when that proves the goal, and
    /// `None` when it does not. A goal it does not prove leaves nothing the
    /// second stage reads: the work it spent is given back, and no error is
    /// written for it.
    fn alone(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        closed: TermId,
        parts: &Parts,
        site: Option<&HoleSite>,
        binders: Scope,
    ) -> Result<Option<(Value, FoundHole)>, CoreError> {
        let _prof = crate::prof::timer("alone");
        let left = cx.work_left();
        let mut scope = binders;
        self.under_the_parameters(cx, &mut scope)?;
        *self.by_origin.borrow_mut() = self.origins(cx, parts, site);
        scope.unexplained.set(true);
        let _prof_ctx = crate::prof::context("alone");
        self.content_steps(cx, levels, &mut scope)?;
        self.constructor_steps(cx, levels, &mut scope, false)?;
        let made = self.run_in(
            cx,
            levels,
            closed,
            parts,
            site,
            (&mut scope, None, String::new(), Vec::new()),
        );
        match (made, cx.work_left() > 0) {
            (Ok((Some(value), hole)), true) => Ok(Some((value, hole))),
            _ => {
                cx.set_work(left);
                Ok(None)
            }
        }
    }

    /// The goal and the hypotheses a report writes of a hole the goal alone
    /// proved: those of its scope, as for any hole. They are read for the
    /// report alone, which counts none of that work.
    fn listed(
        &self,
        cx: &mut Cx,
        parts: &Parts,
        site: Option<&HoleSite>,
        binders: Scope,
    ) -> Result<(String, Vec<String>), CoreError> {
        let left = cx.work_left();
        let mut scope = binders;
        let read = self
            .read_hypotheses(cx, parts, site, &mut scope)
            .and_then(|()| self.under_the_parameters(cx, &mut scope));
        cx.set_work(left);
        read?;
        self.written_out(cx, &Unshown::of(&scope, &parts.names, left))
    }

    /// The decision of one hole, once its scope is read and its steps
    /// taken.
    fn run_in(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        closed: TermId,
        parts: &Parts,
        site: Option<&HoleSite>,
        (scope, unshown, goal, hypotheses): (&mut Scope, Option<Unshown>, String, Vec<String>),
    ) -> Result<(Option<Value>, FoundHole), CoreError> {
        let mut hole = FoundHole {
            origin: Origin::CHECKER,
            kind: parts.kind,
            goal,
            hypotheses,
            asked_by: None,
            set_aside: scope.set_aside.clone(),
            error: None,
        };
        let shape = shape_of(cx, &scope.goal, 0)?;
        if let Some(shape) = &shape {
            hole.kind = kind_of(shape);
        }
        let made = match shape {
            Some(Shape::Arithmetic) => {
                let mut made = self.arithmetic_goal(cx, levels, scope, closed, parts)?;
                if made.is_err() && self.constructor_steps(cx, levels, scope, true)? {
                    scope.read_again();
                    made = self.arithmetic_goal(cx, levels, scope, closed, parts)?;
                }
                made
            }
            Some(Shape::Equality { ty, left, right }) => {
                self.equality_hole(cx, levels, scope, (&ty, &left, &right), parts)?
            }
            Some(Shape::NotEquality) => {
                match self.not_equality_hole(cx, levels, scope, parts, site)? {
                    Some(value) => Ok(value),
                    None => Err(Box::new(HoleError {
                        code: codes::EQUALITY_HOLE_FAILS,
                        message: "this hole has to refute an equality, and congruence \
                          closure proves no difference"
                            .to_string(),
                        data: Vec::new(),
                        notes: vec![
                            "a `Not` of an equality between terms that are not `Nat` is \
                     proved by a lemma (`lang.md` 3.2)"
                                .to_string(),
                        ],
                    })),
                }
            }
            Some(Shape::NoSize(ty)) => self.no_size_hole(cx, levels, scope, &ty, closed)?,
            Some(Shape::Splits(ty)) => self.splits_hole(cx, levels, scope, &ty, closed)?,
            Some(Shape::Lex(args)) => self.lex_hole(cx, levels, scope, &args)?,
            Some(Shape::Objective(ty)) => {
                self.objective_hole(cx, levels, scope, &ty, closed, false)?
            }
            Some(Shape::Capturable(ty)) => {
                self.objective_hole(cx, levels, scope, &ty, closed, true)?
            }
            Some(Shape::NoMask(ty)) => self.no_mask_hole(cx, levels, scope, &ty, closed)?,
            Some(Shape::Depth { of, level }) => {
                self.depth_hole(cx, levels, scope, (&of, &level), closed)?
            }
            Some(Shape::Valid(ty, bytes)) => {
                self.valid_hole(cx, levels, scope, (&ty, &bytes), closed)?
            }
            Some(Shape::Kept(ty, bytes, part)) => {
                self.kept_hole(cx, levels, scope, (&ty, &bytes, &part), closed)?
            }
            Some(Shape::Filled(ty, value)) => {
                self.filled_hole(cx, levels, scope, (&ty, &value), closed)?
            }
            // The type is no goal form after all: nothing here decides it, and
            // the unknown is reported as the unknown it is (`lang.md` 2.2).
            None => {
                if let Some(unshown) = &unshown {
                    (hole.goal, hole.hypotheses) = self.written_out(cx, unshown)?;
                }
                return Ok((None, hole));
            }
        };
        if made.is_err()
            && let Some(unshown) = &unshown
        {
            (hole.goal, hole.hypotheses) = self.written_out(cx, unshown)?;
        }
        match made {
            Ok(value) => Ok((Some(value), hole)),
            Err(error) => {
                let limits = scope.notes.take();
                // A goal not proved where a limit bit is not decided: what
                // the limit kept from the reading may be what proves it, so
                // no counterexample is shown (`lang.md` 3.1, LUS9002).
                let mut error = match limits.is_empty() || is_a_limit(error.code) {
                    true => error,
                    false => self.not_decided(&error),
                };
                error.notes.extend(limits);
                for aside in &scope.set_aside {
                    error.notes.push(format!(
                        "the hypothesis `{}` was set aside: it mentions the unknown `{}`",
                        aside.hypothesis, aside.shown
                    ));
                }
                hole.error = Some(error);
                Ok((None, hole))
            }
        }
    }

    /// For each binder of the metavariable, the text its fact is listed by
    /// when the program cannot name it: a field matched by `_` or left out,
    /// the fact of a statement (`lang.md` 3.1). A term that mentions such a
    /// binder writes it so, and never as a `_` the reader cannot tell apart.
    fn origins(&self, cx: &Cx, parts: &Parts, site: Option<&HoleSite>) -> Vec<Option<String>> {
        let arity = parts.names.len();
        let mut found = vec![None; arity];
        let Some(site) = site else {
            return found;
        };
        for hypothesis in &site.hypotheses {
            let Some(Term::Var(ix)) = cx.store().term(hypothesis.term) else {
                continue;
            };
            let Some(position) = arity.checked_sub((ix.0 as usize).saturating_add(1)) else {
                continue;
            };
            if parts.names.get(position) != Some(&NO_NAME) {
                continue;
            }
            if let Some(slot) = found.get_mut(position) {
                *slot = Some(hypothesis.text.clone());
            }
        }
        found
    }

    /// The scope of a goal: the binders of the metavariable, then those of the
    /// written function type, with every fact that stands under them.
    fn scope(
        &self,
        cx: &mut Cx,
        parts: &Parts,
        site: Option<&HoleSite>,
    ) -> Result<Scope, CoreError> {
        let mut scope = self.scope_of_site(cx, parts, site)?;
        self.under_the_parameters(cx, &mut scope)?;
        Ok(scope)
    }

    /// The scope of a goal under the binders of the metavariable, with
    /// what was prepared of it for every goal asked there. A goal of a
    /// scope that was read for an earlier goal is given what was read then:
    /// the binders, the facts and the hypotheses set aside are those of the
    /// site, and the goal is the only part of the scope that is its own.
    fn prepared_scope(
        &self,
        cx: &mut Cx,
        parts: &Parts,
        site: Option<&HoleSite>,
        binders: Scope,
    ) -> Result<(Scope, Option<Rc<Prepared>>), CoreError> {
        let _prof = crate::prof::timer("prepared_scope");
        let key = self.scope_key(cx, parts, site);
        let kept = match (self.reads, &key) {
            (Some(reads), Some(key)) => reads.prepared(cx, key),
            _ => None,
        };
        if let Some(kept) = kept {
            let written = eval_at(cx, &fresh_env(kept.base.arity), parts.result, 0)?;
            let scope = Scope {
                goal: written.clone(),
                written,
                ..kept.base.clone()
            };
            debug_assert!(
                !self.tries.tried() || self.read_again_is(cx, parts, site, &scope),
                "the scope prepared for another goal is not the scope of this one"
            );
            return Ok((scope, Some(kept)));
        }
        let mut scope = binders;
        self.read_hypotheses(cx, parts, site, &mut scope)?;
        // A read the limit of work cut short is not the scope.
        let prepared = match (self.reads, key) {
            (Some(reads), Some(key)) if cx.work_left() > 0 => {
                let prepared = Rc::new(Prepared {
                    key,
                    base: scope.clone(),
                    ready: RefCell::new(None),
                });
                reads.keep_prepared(Rc::clone(&prepared));
                Some(prepared)
            }
            _ => None,
        };
        Ok((scope, prepared))
    }

    /// What a scope is known by: the read of the site, the binders of the
    /// goal, and what the decision reads under it, which is the solutions,
    /// the store, and its own budget. A scope under a definition of the
    /// caller's, past those of the site, is known by none.
    fn scope_key(&self, cx: &Cx, parts: &Parts, site: Option<&HoleSite>) -> Option<ScopeKey> {
        let site = site?;
        if usize::try_from(cx.def_count()).ok() != Some(site.defs_at.len()) {
            return None;
        }
        Some(ScopeKey {
            read: site.read?,
            names: parts.names.clone(),
            changes: cx.metas().changes(),
            rewrites: cx.store().rewrites(),
            budget: self.budget,
        })
    }

    /// Whether the goal reads no content: the steps of the contents then
    /// prove only what they prove of the hypotheses (`lang.md` 3.1,
    /// "Contents").
    fn reads_no_content(&self, cx: &Cx, goal: &Value) -> Result<bool, CoreError> {
        let builtins = *cx.signature().builtins();
        let Some(names) = ContentNames::from_builtins(&builtins) else {
            return Ok(true);
        };
        contents::reads_none(cx, &names, std::slice::from_ref(goal))
    }

    /// Whether reading the scope of the site again gives the scope that was
    /// prepared, as printed. The read is not counted as work.
    fn read_again_is(
        &self,
        cx: &mut Cx,
        parts: &Parts,
        site: Option<&HoleSite>,
        kept: &Scope,
    ) -> bool {
        let left = cx.work_left();
        let same = match self.scope_of_site(cx, parts, site) {
            Ok(now) => same_facts(cx, &now, kept) || cx.work_left() == 0,
            Err(_) => true,
        };
        cx.set_work(left);
        same
    }

    /// Whether taking the steps again on a scope gives the scope they gave
    /// another goal of it, as printed. The steps are not counted as work.
    fn steps_again_are(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        kept: &Scope,
    ) -> bool {
        let left = cx.work_left();
        let mut now = scope.clone();
        let taken = self
            .content_steps(cx, levels, &mut now)
            .and_then(|()| self.constructor_steps(cx, levels, &mut now, false));
        let same = match taken {
            Ok(_) => same_facts(cx, &now, kept) || cx.work_left() == 0,
            Err(_) => true,
        };
        cx.set_work(left);
        same
    }

    /// The scope of a goal under the binders of the metavariable alone.
    fn scope_of_site(
        &self,
        cx: &mut Cx,
        parts: &Parts,
        site: Option<&HoleSite>,
    ) -> Result<Scope, CoreError> {
        let mut scope = self.binders_of_site(cx, parts, site)?;
        self.read_hypotheses(cx, parts, site, &mut scope)?;
        Ok(scope)
    }

    /// The binders of the metavariable with their types, and the goal under
    /// them, before any hypothesis is read: what the goal alone is decided
    /// under, and what its scope reads the hypotheses into.
    fn binders_of_site(
        &self,
        cx: &mut Cx,
        parts: &Parts,
        site: Option<&HoleSite>,
    ) -> Result<Scope, CoreError> {
        let _prof = crate::prof::timer("binders_of_site");
        let arity = Lvl(u32::try_from(parts.names.len()).unwrap_or(u32::MAX));
        let under = fresh_env(arity);
        let written = eval_at(cx, &under, parts.result, 0)?;
        // Which binders of the metavariable are in hand, by the locals they
        // were where the hole stands: a variable of the program, or a key
        // (`lang.md` 2.10). A local that binds nothing, as the self name of
        // a definition, carries the level of the binder after it, and is not
        // that binder.
        // The first local that binds each level, read once for the site.
        let in_hand: BTreeMap<Lvl, bool> = site.map_or_else(BTreeMap::new, |site| {
            let mut found = BTreeMap::new();
            for local in site.locals.iter().filter(|local| local.kind.binds()) {
                found.entry(local.level).or_insert(local.in_hand);
            }
            found
        });
        let program = (0..parts.names.len())
            .map(|at| {
                site.and_then(|site| site.binders.get(at))
                    .and_then(|level| in_hand.get(level).copied())
                    .unwrap_or(false)
            })
            .collect();
        let mut scope = Scope {
            depth: arity,
            names: parts.names.clone(),
            marks: parts.marks.clone(),
            program,
            types: Vec::with_capacity(parts.types.len()),
            terms: Vec::with_capacity(parts.types.len()),
            goal: written.clone(),
            written,
            arity,
            opened: false,
            facts: Vec::new(),
            held: 0,
            set_aside: Vec::new(),
            notes: RefCell::new(Vec::new()),
            differ: RefCell::new(None),
            fixed: RefCell::new(None),
            mixed: Cell::new(false),
            atoms: RefCell::new([None, None]),
            closure: RefCell::new([None, None]),
            binders: RefCell::new(BTreeMap::new()),
            reading: RefCell::new(None),
            noting: RefCell::new(None),
            unfolded: RefCell::new(BTreeMap::new()),
            unexplained: Cell::new(false),
        };
        // The type of binder `i` stands under the binders before it. One
        // with no unknown is the same value at every hole that stands under
        // it, and is read once, unless its reading looked at what the
        // branches define.
        let mut before = Env::empty();
        for (at, ty) in parts.types.iter().enumerate() {
            let here = u32::try_from(at).unwrap_or(u32::MAX);
            let known = self
                .reads
                .and_then(|reads| reads.binder_type(cx, *ty, here));
            let (value, unknown) = match known {
                Some(value) => {
                    debug_assert!(
                        !self.tries.tried() || same_value(cx, Lvl(here), &value, *ty),
                        "what was kept of the type of a binder is not its value"
                    );
                    (value, None)
                }
                None => {
                    let asks = cx.def_asks();
                    let value = eval_at(cx, &before, *ty, 0)?;
                    let through = cx.def_asks() != asks;
                    let unknown = has_unsolved_meta(cx, *ty);
                    if let Some(kept) = self.reads.filter(|_| unknown.is_none() && !through) {
                        kept.keep_binder_type(cx, *ty, here, value.clone());
                    }
                    (value, unknown)
                }
            };
            scope.types.push(value);
            before = before.push(Value::var(Lvl(here)));
            // A binder whose type is not known yet may state a fact once it
            // is: a goal not proved without it waits for it.
            scope.terms.push(unknown.is_none().then_some(*ty));
            if let Some(unknown) = unknown.filter(|unknown| self.waits_for(*unknown)) {
                let name = parts.names.get(at).copied().unwrap_or(NO_NAME);
                scope.set_aside.push(SetAside {
                    hypothesis: self.text_of(name),
                    unknown,
                    shown: self.unknown(unknown),
                });
            }
        }
        Ok(scope)
    }

    /// The hypotheses of the site, read into the scope of its binders.
    fn read_hypotheses(
        &self,
        cx: &mut Cx,
        parts: &Parts,
        site: Option<&HoleSite>,
        scope: &mut Scope,
    ) -> Result<(), CoreError> {
        let _prof = crate::prof::timer("read_hypotheses");
        let arity = scope.arity;
        // What the scope of the `_` could not be read whole is a limit of
        // this hole like any other.
        if let Some(site) = site {
            scope.notes.borrow_mut().extend(site.limits.iter().cloned());
        }
        match site {
            // The hypotheses were read where the `_` was written, so they hold
            // the fields of records and the equations of operators as well.
            Some(site) => {
                // The values of a hypothesis that were kept with its local
                // are the values of its two terms, where no branch defines
                // a variable they would be read under.
                let kept = self.kept(cx).is_some();
                for hypothesis in &site.hypotheses {
                    let held = hypothesis.kept.as_ref().filter(|_| kept);
                    let read = match held {
                        Some(held) => {
                            debug_assert!(
                                !self.tries.tried()
                                    || (same_value(cx, arity, &held.ty, hypothesis.ty)
                                        && same_value(cx, arity, &held.value, hypothesis.term)),
                                "what was kept of a hypothesis is not what its terms say"
                            );
                            (Some(held.ty.clone()), Some(held.value.clone()))
                        }
                        None => (
                            value_of(cx, arity, hypothesis.ty),
                            value_of(cx, arity, hypothesis.term),
                        ),
                    };
                    let (Some(ty), Some(value)) = read else {
                        continue;
                    };
                    // The term was written where the `_` stood, before the
                    // unknowns in it were solved. It is stored with the
                    // decision and the core that stores it is fully explicit,
                    // so it is written again with every unknown solved, and a
                    // fact whose proof still holds one is not read at all.
                    let (term, once) = self.solved_proof(cx, arity, hypothesis, held)?;
                    // So is a fact whose type still holds one: what it says
                    // is not known yet (`lang.md` 4.6).
                    let unknown = has_unsolved_meta(cx, term)
                        .or_else(|| has_unsolved_meta(cx, hypothesis.ty));
                    if let Some(unknown) = unknown {
                        if !self.waits_for(unknown) {
                            continue;
                        }
                        let said = scope.set_aside.iter().any(|aside| {
                            aside.hypothesis == hypothesis.text && aside.unknown == unknown
                        });
                        if !said {
                            scope.set_aside.push(SetAside {
                                hypothesis: hypothesis.text.clone(),
                                unknown,
                                shown: self.unknown(unknown),
                            });
                        }
                        continue;
                    }
                    scope.facts.push(Fact {
                        text: hypothesis.text.clone(),
                        term,
                        value,
                        ty,
                        local: held.map(|held| held.local),
                        once,
                    });
                }
            }
            // No site stands for this meta: what is in scope is what its own
            // binders say.
            None => {
                for at in 0..scope.types.len() {
                    let here = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
                    let Some(value) = scope.types.get(at).cloned() else {
                        continue;
                    };
                    if decides_a_hole(cx, &value, 0).is_none() {
                        continue;
                    }
                    let Some(ix) = here.to_index(arity) else {
                        continue;
                    };
                    let term = cx.store_mut().add(Term::Var(ix), Origin::CHECKER);
                    let text = parts
                        .names
                        .get(at)
                        .map(|name| self.text_of(*name))
                        .unwrap_or_else(|| "_".to_string());
                    scope.facts.push(Fact {
                        text,
                        term,
                        value: Value::var(here),
                        ty: value,
                        local: None,
                        once: false,
                    });
                }
            }
        }
        scope.held = scope.facts.len();
        Ok(())
    }

    /// The proof of a hypothesis written again with every solution, under
    /// the `arity` binders of the hole.
    ///
    /// Each hole reads the proof of every hypothesis in scope, and a hole
    /// decided earlier in the body is a solution in that proof, which only
    /// writing it again applies. Once that gives a term with no unknown,
    /// another hole under as many binders gives the same term, so it is kept
    /// with what the hypothesis holds and written once. It is kept only
    /// when the type holds no unknown either, and the second answer says it
    /// was: the reading of that type may then be kept too.
    fn solved_proof(
        &self,
        cx: &mut Cx,
        arity: Lvl,
        hypothesis: &crate::hypotheses::Hypothesis,
        held: Option<&Rc<crate::tokens::FactKept>>,
    ) -> Result<(TermId, bool), CoreError> {
        let keeps = self.kept(cx).zip(held);
        if let Some((reads, held)) = keeps
            && let Some(term) = reads.proof(held, arity)
        {
            debug_assert!(
                !self.tries.tried() || same_zonk(cx, arity, hypothesis.term, term),
                "what was kept of the proof of a hypothesis is not its proof"
            );
            return Ok((term, true));
        }
        let term = zonk(cx, arity, hypothesis.term)?;
        if let Some((reads, held)) = keeps
            && has_unsolved_meta(cx, term).is_none()
            && fixed(cx, arity, &held.ty)
        {
            reads.keep_proof(held, arity, term);
            return Ok((term, true));
        }
        Ok((term, false))
    }

    /// The problem of a goal under these facts, as [`translate_goal`] reads
    /// it. The hypotheses of the scope that come first and whose reading
    /// may be kept are read on from what the holes before this one read of
    /// them, so each is read once along a body (`lang.md` 3.1).
    fn translate_held(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: &Value,
        facts: &Facts,
    ) -> Result<Result<Translated, NotInFragment>, CoreError> {
        let _prof = crate::prof::timer("translate_held");
        let read = read_of(scope, facts);
        let Some(reads) = self.kept(cx).filter(|_| !self.ringed.get()) else {
            return self.translate_in_scope(cx, levels, scope, goal, &read);
        };
        // A hypothesis is known by its local and by the term of its proof,
        // which is written once for the values kept with that local.
        let keys: Vec<(u64, TermId)> = scope
            .facts
            .iter()
            .take(scope.held)
            .zip(read.iter())
            .map_while(|(fact, (term, _))| match fact.local {
                Some(local) if fact.once && fact.term == *term => Some((local, *term)),
                _ => None,
            })
            .collect();
        let mut kept = reads.reading(scope.depth, &keys);
        let made = translate_goal(
            cx,
            levels,
            scope.depth,
            goal,
            &read,
            Some((&mut kept, keys.len())),
        );
        reads.keep_reading(scope.depth, keys, kept);
        debug_assert!(
            !self.tries.tried() || same_translation(cx, levels, scope.depth, goal, &read, &made),
            "the reading gone on from a kept one is not the reading of the hypotheses"
        );
        made
    }

    /// The problem of a goal under these facts, where nothing is kept from
    /// one scope to the next. The facts of the scope and the numbers that
    /// differ made of them come first in every problem a goal of the scope
    /// reads, and their reading is kept with the scope.
    fn translate_in_scope(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: &Value,
        read: &Facts,
    ) -> Result<Result<Translated, NotInFragment>, CoreError> {
        let differ = scope.differ.borrow().clone().unwrap_or_default();
        let first: Vec<TermId> = scope
            .facts
            .iter()
            .take(scope.held)
            .map(|fact| fact.term)
            .chain(differ.iter().map(|(term, _)| *term))
            .collect();
        let shared = read
            .iter()
            .zip(&first)
            .take_while(|((term, _), kept)| term == *kept)
            .count();
        if shared < first.len() {
            return translate_goal(cx, levels, scope.depth, goal, read, None);
        }
        let mut kept = scope.reading.take().unwrap_or_default();
        let made = translate_goal(
            cx,
            levels,
            scope.depth,
            goal,
            read,
            Some((&mut kept, first.len())),
        );
        scope.reading.replace(Some(kept));
        debug_assert!(
            !self.tries.tried() || same_translation(cx, levels, scope.depth, goal, read, &made),
            "the reading gone on from the one kept with the scope is not the reading of its facts"
        );
        made
    }

    /// The steps of the contents (`lang.md` 3.1, "Contents"), taken before
    /// the goal is decided: every `content_at` and every `length` of a
    /// content, in the goal and in the hypotheses, is brought to a
    /// constructor where it can. Each equation the steps prove is one more
    /// fact of the scope, with the chain of lemmas of the prelude as its
    /// proof, so 3.1 and 3.2 read it as they read any hypothesis and the
    /// decided term holds it.
    fn content_steps(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &mut Scope,
    ) -> Result<(), CoreError> {
        let _prof = crate::prof::timer("content_steps");
        let builtins = *cx.signature().builtins();
        let Some(names) = ContentNames::from_builtins(&builtins) else {
            return Ok(());
        };
        // A hypothesis whose type holds no read gives the steps nothing,
        // in any hole: that is kept, and it is not read again.
        let kept = self.kept(cx);
        let mut read = vec![scope.goal.clone()];
        for at in 0..scope.facts.len() {
            let Some((known, local)) = scope
                .facts
                .get(at)
                .map(|fact| (fact.ty.clone(), fact.local))
            else {
                continue;
            };
            let keeps = kept.zip(local);
            if let Some((reads, local)) = keeps
                && reads.fact(local).no_read == Some(true)
            {
                debug_assert!(
                    !self.tries.tried() || {
                        let left = cx.work_left();
                        let mark = cx.store().mark();
                        let mut now = Vec::new();
                        let read = read_of_a_fact(cx, &names, &known, &mut now)
                            .and_then(|()| contents::reads_none(cx, &names, &now));
                        cx.set_work(left);
                        cx.store_mut().rewind(mark);
                        read.unwrap_or(true)
                    },
                    "a hypothesis that was kept as holding no read holds one"
                );
                continue;
            }
            let from = read.len();
            read_of_a_fact(cx, &names, &known, &mut read)?;
            if let Some((reads, local)) = keeps
                && fixed(cx, scope.depth, &known)
            {
                let none = contents::reads_none(cx, &names, read.get(from..).unwrap_or_default())?;
                reads.keep_fact(local, |read| read.no_read = Some(none));
            }
        }
        // With no read in the goal or in a hypothesis, the steps prove
        // nothing.
        if contents::reads_none(cx, &names, &read)? {
            return Ok(());
        }
        let known: Vec<(TermId, Value)> = scope
            .facts
            .iter()
            .map(|fact| (fact.term, fact.ty.clone()))
            .collect();
        let mut locals = locals_of(scope, scope.depth);
        let found = {
            // A condition of a step is decided as a `Nat` leaf of 3.2 is:
            // closed over the binders it reads.
            let here: &Scope = scope;
            let mut close =
                |cx: &mut Cx, goal: &Value, terms: &[TermId], evidence: Evidence| match closing(
                    cx,
                    here,
                    here.depth,
                    goal,
                    terms,
                    &[],
                )? {
                    Some(closing) => decided_kept(cx, &closing, evidence, here.depth),
                    None => {
                        let closed = closed_goal(cx, here, goal)?;
                        decided_term(cx, closed, terms, evidence, here.depth)
                    }
                };
            let mut under = contents::Scope::new(cx, &names, levels, &mut locals, &known)?
                .closed_by(&mut close)
                .made_by(made_hypotheses);
            contents::equations(cx, &mut under, &read)?
        };
        for (from, ty, term) in found {
            let Some(value) = value_of(cx, scope.depth, term) else {
                continue;
            };
            let shown = self.show(cx, scope, &from)?;
            let text = format!("the steps of the contents on `{shown}`");
            // The decided hole holds the equation, as it holds every
            // hypothesis the checker makes of the scope (`lang.md` 3.1): it
            // is a term under the names in scope at the hole, and it is read
            // after the hypotheses of the scope and before the parameters of
            // the goal. One that names a parameter cannot be written there,
            // and is read with the parameters.
            let held = match scope.depth == scope.arity {
                true => Some(term),
                false => match quote(cx, scope.arity, &value, QuoteMode::Folded) {
                    Ok(term) => Some(term),
                    Err(CoreError::BadId) => None,
                    Err(error) => return Err(error),
                },
            };
            match held {
                Some(term) => {
                    scope.facts.insert(
                        scope.held,
                        Fact {
                            text,
                            term,
                            value,
                            ty,
                            local: None,
                            once: false,
                        },
                    );
                    scope.held = scope.held.saturating_add(1);
                }
                None => scope.facts.push(Fact {
                    text,
                    term,
                    value,
                    ty,
                    local: None,
                    once: false,
                }),
            }
        }
        Ok(())
    }

    /// Peels the parameters of a goal that is a function type to a
    /// proposition, bringing each one into the scope. A `_` of a function
    /// type to a proposition is decided under its own parameters, and they
    /// are hypotheses too, read after the others (`lang.md` 3.1,
    /// "Numbering").
    fn under_the_parameters(&self, cx: &mut Cx, scope: &mut Scope) -> Result<(), CoreError> {
        for _ in 0..MAX_TELESCOPES {
            if shape_of(cx, &scope.goal, 0)?.is_some() || !self.under_one_telescope(cx, scope)? {
                return Ok(());
            }
        }
        Ok(())
    }

    /// Opens the goal where it is a function type: its parameters are
    /// binders of the scope, the ones that are goal forms are hypotheses,
    /// and the goal is its result. `false` where the goal is no function
    /// type.
    fn under_one_telescope(&self, cx: &mut Cx, scope: &mut Scope) -> Result<bool, CoreError> {
        let Value::Pi(closure, _) = force_at_with(cx, scope.goal.clone(), 0, Unfolding::Yes)?
        else {
            return Ok(false);
        };
        let count = cx.store().telescope_len(closure.telescope);
        let fresh: Vec<Value> = (0..count)
            .map(|at| Value::var(Lvl(scope.depth.0.saturating_add(at))))
            .collect();
        let binders = open_telescope(cx, &closure, &fresh, 0)?;
        for (at, binder) in binders.iter().enumerate() {
            let level = Lvl(scope.depth.0.saturating_add(u32::try_from(at).unwrap_or(0)));
            scope.names.push(binder.name);
            scope.marks.push(binder.mark);
            scope.program.push(false);
            scope.types.push(binder.ty.clone());
            if decides_a_hole(cx, &binder.ty, 0).is_none() {
                continue;
            }
            let Some(ix) = level.to_index(Lvl(scope.depth.0.saturating_add(count))) else {
                continue;
            };
            let term = cx.store_mut().add(Term::Var(ix), Origin::CHECKER);
            scope.facts.push(Fact {
                text: self.text_of(binder.name),
                term,
                value: Value::var(level),
                ty: binder.ty.clone(),
                local: None,
                once: false,
            });
        }
        scope.goal = close_body(cx, &closure, &fresh, 0)?;
        scope.depth = Lvl(scope.depth.0.saturating_add(count));
        Ok(true)
    }

    // ---- the three procedures ------------------------------------------------

    /// A goal of linear arithmetic (`lang.md` 3.1): the closure identifies the
    /// atoms that an equality at another type makes one, then the goal is
    /// negated and refuted.
    fn arithmetic_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        closed: TermId,
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        let _prof = crate::prof::timer("arithmetic_hole");
        let goal = scope.goal.clone();
        match self.prove_once(cx, levels, scope, |this, cx, levels| {
            this.prove(cx, levels, scope, &goal)
        })? {
            Ok((evidence, facts)) => Ok(Ok(decided_meta(
                cx,
                scope,
                closed,
                &terms_of(&facts),
                evidence,
            )?)),
            Err(error) => Ok(Err(error)),
        }
    }

    /// Runs a decision, and runs it again under one list of facts when the
    /// bounds of a depth in it were refuted under different ones.
    ///
    /// A decided hole stores one list of hypotheses, and every certificate of
    /// its evidence numbers the facts of that list (`lang.md` 3.1). The bounds
    /// of a depth each read the scope, and one may add the equalities the
    /// closure finds for its own atoms. When those differ, the facts of every
    /// case together are the list, and each case is refuted again under all
    /// of them: more facts refute whatever fewer did.
    fn prove_once(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        decision: impl Fn(&Self, &mut Cx, &mut LevelGraph) -> Result<Proved, CoreError>,
    ) -> Result<Proved, CoreError> {
        scope.mixed.set(false);
        let made = decision(self, cx, levels)?;
        let facts = match &made {
            Ok((_, facts)) if scope.mixed.get() => facts.clone(),
            _ => return Ok(made),
        };
        *scope.fixed.borrow_mut() = Some(facts);
        let again = decision(self, cx, levels);
        *scope.fixed.borrow_mut() = None;
        scope.mixed.set(false);
        again
    }

    /// One goal of `lang.md` 3.1, with the evidence it leaves and the
    /// hypotheses it read.
    fn prove(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: &Value,
    ) -> Result<Proved, CoreError> {
        Ok(match self.refute(cx, levels, scope, goal)? {
            Refuted::Proved(found, facts) => Ok((Evidence::Refuted(found), facts)),
            Refuted::Failed(error) => Err(error),
        })
    }

    /// A goal `Eq(T, a, b)` at a `T` that is not `Nat` (`lang.md` 3.2):
    /// congruence closure over the equalities in scope, with the arithmetic
    /// asked about each pair of `Nat` leaves.
    ///
    /// Every value is read as far as it computes. When one of them, goal or
    /// hypothesis, computes deeper than the checker goes, it is left out. A
    /// proof found without it rests on fewer facts and stands. When there is
    /// none, the whole closure is read again with every value as it was
    /// written, and that reading is the answer: a goal cut at one place and a
    /// hypothesis cut at another never meet, where the same values all read
    /// folded may. The two readings never mix.
    fn equality_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: (&Value, &Value, &Value),
        parts: &Parts,
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        let term = match self.equality_proof(cx, levels, scope, goal, parts)? {
            Ok(term) => term,
            Err(why) => match self.under_contents(cx, levels, scope, goal, parts)? {
                Some(term) => term,
                None => {
                    let stated = equation_of(cx, goal);
                    match self.by_a_contradiction(cx, scope, &stated, parts)? {
                        Some(term) => term,
                        None => return Ok(Err(why)),
                    }
                }
            },
        };
        Ok(Ok(under_the_binders(cx, scope, parts, term)?))
    }

    /// The proof of an equality goal, as a term under the binders of the
    /// scope: the goal read computed, and read again folded when that
    /// reading went too deep.
    fn equality_proof(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: (&Value, &Value, &Value),
        parts: &Parts,
    ) -> Result<Result<TermId, Box<HoleError>>, CoreError> {
        let _prof = crate::prof::timer("equality_proof");
        if let Some(term) = self.by_conversion(cx, levels, scope, goal, parts)? {
            return Ok(Ok(term));
        }
        let noted = scope.notes.borrow().len();
        if let Some(made) = self.equality_reading(cx, levels, scope, goal, parts, Terms::new())? {
            return Ok(made);
        }
        // The limits the computed reading met say nothing about the answer,
        // which is the folded reading's alone.
        scope.notes.borrow_mut().truncate(noted);
        match self.equality_reading(cx, levels, scope, goal, parts, Terms::folded())? {
            Some(made) => Ok(made),
            None => Ok(Err(self.difference(cx, levels, scope, goal)?)),
        }
    }

    /// `.Refl`, under the binders of the scope, when the two sides of the
    /// goal are the same by conversion (`lang.md` 3.2): what `.Refl` proves
    /// written in the program, the hole finds, before the closure reads a
    /// hypothesis. A comparison that goes deeper than the checker goes shows
    /// nothing, and the closure is asked.
    fn by_conversion(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        (ty, left, right): (&Value, &Value, &Value),
        parts: &Parts,
    ) -> Result<Option<TermId>, CoreError> {
        // As for a chain of the closure, a goal that is a function type to
        // an equality would need the parameters of that type as well.
        let arity = u32::try_from(parts.names.len()).unwrap_or(u32::MAX);
        if scope.depth != Lvl(arity) && !scope.opened {
            return Ok(None);
        }
        let builtins = *cx.signature().builtins();
        let Some((refl, params)) = builtins
            .type_con(Known::PreludeEq)
            .and_then(|eq| cx.signature().type_con(eq))
            .and_then(|decl| Some((*decl.ctors.first()?, decl.params)))
        else {
            return Ok(None);
        };
        let params = cx.store().telescope_len(params);
        if params == 0 {
            return Ok(None);
        }
        let at = ConvAt {
            depth: scope.depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        match convert(cx, levels, at, left, right, &mut NoSolving) {
            Ok(answer) if answer.is_equal() => {}
            Ok(_) | Err(CoreError::TooDeep) => return Ok(None),
            Err(error) => return Err(error),
        }
        // `.Refl` takes the parameters of `Eq`: the type, then the left side
        // for each one after it, since it has no field.
        let ty = quote(cx, scope.depth, ty, QuoteMode::Folded)?;
        let side = quote(cx, scope.depth, left, QuoteMode::Folded)?;
        let mut args = vec![ty];
        args.resize(params as usize, side);
        let head = cx.store_mut().add(Term::Ctor(refl), Origin::CHECKER);
        let args = cx.store_mut().add_terms(&args);
        Ok(Some(
            cx.store_mut().add(Term::App(head, args), Origin::CHECKER),
        ))
    }

    /// A goal between `contents(x)` and a list whose cells are all `.Init`,
    /// which is `contents` of the list of their values by computation: it
    /// holds when `x` is that list, by congruence at `contents`
    /// (`lang.md` 3.2). The closure does not compute, so it never meets the
    /// call the list of cells came from, and the goal is read here as the
    /// goal between the two lists of values, with `cong` of its proof.
    fn under_contents(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: (&Value, &Value, &Value),
        parts: &Parts,
    ) -> Result<Option<TermId>, CoreError> {
        let builtins = *cx.signature().builtins();
        let (Some(contents), Some(cong), Some(list)) = (
            builtins.global(Known::PreludeContents),
            builtins.global(Known::PreludeCong),
            builtins.type_con(Known::PreludeList),
        ) else {
            return Ok(None);
        };
        let (ty, left, right) = goal;
        let called = |cx: &mut Cx, value: &Value| -> Result<Option<(Value, Value)>, CoreError> {
            let Value::Unfold(UnfoldHead::Global(id), spine, _) =
                force_at_with(cx, value.clone(), 0, Unfolding::No)?
            else {
                return Ok(None);
            };
            let [Elim::App(args)] = spine.as_slice() else {
                return Ok(None);
            };
            Ok(match args.as_ref() {
                [elem, items] if id == contents => Some((elem.clone(), items.clone())),
                _ => None,
            })
        };
        let (elem, from, to) = if let Some((elem, items)) = called(cx, left)?
            && let Some(values) = full_cells(cx, right, 0)?
        {
            (elem, items, values)
        } else if let Some((elem, items)) = called(cx, right)?
            && let Some(values) = full_cells(cx, left, 0)?
        {
            (elem, values, items)
        } else {
            return Ok(None);
        };
        let of = Value::TypeCon(list, ThinRc::from(vec![elem.clone()]));
        let Ok(inner) = self.equality_proof(cx, levels, scope, (&of, &from, &to), parts)? else {
            return Ok(None);
        };
        // cong(List(T), List(Content(T)), function (items: List(T)) { contents(T, items) }, from, to, inner)
        let depth = scope.depth;
        let values = quote(cx, depth, &of, QuoteMode::Folded)?;
        let cells = quote(cx, depth, ty, QuoteMode::Folded)?;
        let under = Lvl(depth.0.saturating_add(1));
        let elem = quote(cx, under, &elem, QuoteMode::Folded)?;
        let bound = cx.store_mut().add(Term::Var(Ix(0)), Origin::CHECKER);
        let head = cx.store_mut().add(Term::Global(contents), Origin::CHECKER);
        let args = cx.store_mut().add_terms(&[elem, bound]);
        let body = cx.store_mut().add(Term::App(head, args), Origin::CHECKER);
        let telescope =
            cx.store_mut()
                .add_telescope(&[Binder::new(NO_NAME, values, Written::None, false)]);
        let family = cx
            .store_mut()
            .add(Term::Lam(telescope, body), Origin::CHECKER);
        let from = quote(cx, depth, &from, QuoteMode::Folded)?;
        let to = quote(cx, depth, &to, QuoteMode::Folded)?;
        let args = cx
            .store_mut()
            .add_terms(&[values, cells, family, from, to, inner]);
        let head = cx.store_mut().add(Term::Global(cong), Origin::CHECKER);
        Ok(Some(
            cx.store_mut().add(Term::App(head, args), Origin::CHECKER),
        ))
    }

    /// One reading of an equality goal, with the table it is read into. It
    /// gives nothing when the reading computes, some value of it went too
    /// deep, and the goal was not proved: the goal is then to be read again
    /// folded.
    fn equality_reading(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: (&Value, &Value, &Value),
        parts: &Parts,
        terms: Terms,
    ) -> Result<Option<Result<TermId, Box<HoleError>>>, CoreError> {
        let _prof = crate::prof::timer("equality_reading");
        let (ty, left, right) = goal;
        let mut run = self.kept_closure(cx, levels, scope, true, terms)?;
        let from = self.curried(cx, levels, scope, &mut run, left)?;
        let to = self.curried(cx, levels, scope, &mut run, right)?;
        let (Some(from), Some(to)) = (from, to) else {
            if run.cut() {
                return Ok(None);
            }
            return Ok(Some(Err(self.difference(
                cx,
                levels,
                scope,
                (ty, left, right),
            )?)));
        };
        if !run.closure.same(from, to) {
            self.arithmetic_leaves(cx, levels, scope, &mut run, (left, right), (from, to))?;
        }
        // The constructors that this closure makes equal say what a
        // hypothesis between them would (`lang.md` 3.2).
        if !run.closure.same(from, to)
            && let Some(absurd) = self.constructors_of_the_closure(cx, levels, scope, &mut run)?
        {
            let arity = u32::try_from(parts.names.len()).unwrap_or(u32::MAX);
            if scope.depth == Lvl(arity) || scope.opened {
                let stated = equation(cx, ty, left, right);
                return Ok(Some(Ok(no_branch(cx, scope.depth, absurd, &stated)?)));
            }
        }
        // A hypothesis that two values differ, whose two sides this closure
        // makes equal, is a contradiction (`lang.md` 3.2).
        if !run.closure.same(from, to)
            && let Some(absurd) = self.differences_of_the_closure(cx, levels, scope, &mut run)?
        {
            let arity = u32::try_from(parts.names.len()).unwrap_or(u32::MAX);
            if scope.depth == Lvl(arity) || scope.opened {
                let stated = equation(cx, ty, left, right);
                return Ok(Some(Ok(no_branch(cx, scope.depth, absurd, &stated)?)));
            }
        }
        if run.closure.same(from, to)
            && let Some(term) = proof(
                cx,
                levels,
                &mut run.locals,
                &mut run.closure,
                &run.terms,
                &run.reasons,
                from,
                to,
                scope.depth,
            )?
        {
            // The term stands under the binders of the metavariable. A goal
            // that is a function type to an equality would need the
            // parameters of that type as well, which nothing writes.
            let arity = u32::try_from(parts.names.len()).unwrap_or(u32::MAX);
            if (scope.depth == Lvl(arity) || scope.opened)
                && self.proves_at(cx, levels, &mut run, term, (ty, left, right))?
            {
                return Ok(Some(Ok(term)));
            }
        }
        if run.cut() {
            return Ok(None);
        }
        // Two terms whose search stopped short may be equal, and the goal
        // with them: it is the limit, not a goal that fails.
        if let Some(fault) = run.fault {
            return Ok(Some(Err(fault)));
        }
        Ok(Some(Err(self.difference(
            cx,
            levels,
            scope,
            (ty, left, right),
        )?)))
    }

    /// Whether the chain the closure gives is a proof of the goal at the
    /// type the goal is stated at. The closure merges two terms whatever
    /// type the hypothesis that equates them is stated at, and the chain has
    /// the type of its steps: a hypothesis at `List(Content(T))` between two
    /// erased arrays proves nothing at `Array(T, n)` (`lang.md` 2.10 and
    /// 3.2). A chain whose type the core cannot read is left to the passes
    /// that check the definition.
    fn proves_at(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        run: &mut Run,
        term: TermId,
        goal: (&Value, &Value, &Value),
    ) -> Result<bool, CoreError> {
        let Ok(found) = type_of(cx, levels, &mut run.locals, term) else {
            return Ok(true);
        };
        let Some((at_type, _, _)) = sides_of_equation(cx, &found)? else {
            return Ok(true);
        };
        let at = ConvAt {
            depth: run.depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        Ok(convert(cx, levels, at, &at_type, goal.0, &mut NoSolving)?.is_equal())
    }

    /// A goal `NoSize(T)` (`lang.md` 3.3).
    fn no_size_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        ty: &Value,
        closed: TermId,
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        // A hypothesis in scope counts (`lang.md` 3.3): `NoSize(T)`, or a
        // function that gives one for every type its parameters make. It is
        // the proof, at the arguments that make the type.
        for fact in &scope.facts {
            if !is_hypothesis(cx, &fact.ty, 0)? {
                continue;
            }
            let hypothesis = (&fact.ty, &fact.value);
            if let Some(proof) = covered_by(cx, levels, scope.depth, hypothesis, ty)? {
                return Ok(Ok(decided_given(cx, scope, closed, &[], &proof)?));
            }
        }
        // Otherwise the size computes to `0`, and `.Refl` proves it.
        if let Some(proof) = lus_core::check::nosize::by_computation(cx, ty)? {
            return Ok(Ok(decided_given(cx, scope, closed, &[], &proof)?));
        }
        // The judgment of 3.3 says why it has a size, or that its layout is
        // not known here.
        let (_, known) = self.no_size_facts(cx, scope)?;
        let shown = self.show(cx, scope, ty)?;
        let (reason, notes) = match no_size(cx, levels, scope.depth, ty, &[], &known)? {
            NoSize::No(reason) => (self.why(cx, &reason), self.size_notes(cx, scope, &reason)?),
            NoSize::Yes => (
                format!("the layout of `{shown}` is not known here, so its size does not compute"),
                Vec::new(),
            ),
        };
        Ok(Err(Box::new(HoleError {
            code: codes::NO_SIZE_FAILS,
            message: format!("`{shown}` has a size: {reason}"),
            data: vec![("type", Data::str(shown)), ("reason", Data::str(reason))],
            notes,
        })))
    }

    /// A goal `Lt(depth(P), level)` (`lang.md` 3.6): one `Lt(bound, level)`
    /// for each bound that `P` reaches, each by 3.1, and `Lt(0, level)` when
    /// it reaches none. A part of `P` that nothing computes reaches `depth`
    /// of itself, which is an atom, so a `P` that is such a part as a whole
    /// is a goal of 3.1 and nothing else.
    fn depth_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        (of, level): (&Value, &Value),
        closed: TermId,
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        // A fact on a depth in scope bounds a part that nothing computes,
        // and the decided term holds each one that did, as a judgment read
        // off a type holds the facts of its form (`lang.md` 3).
        let mut depth_facts = Vec::new();
        let mut known = Vec::new();
        for fact in &scope.facts {
            if lus_core::check::nosize::is_depth_fact(cx, &fact.ty, 0)? {
                depth_facts.push(fact.term);
                known.push(fact.ty.clone());
            }
        }
        let locals = lus_core::class::Locals::Types(&scope.types);
        let (found, used) = reaches(cx, levels, locals, of, &known)?;
        let depth_facts: Vec<TermId> = used
            .iter()
            .filter_map(|number| depth_facts.get(*number).copied())
            .collect();
        if let [only] = &found[..]
            && !only.computed
            && only.under.is_empty()
            && only.path.is_empty()
        {
            let at = ConvAt {
                depth: scope.depth,
                mode: ConvMode::Full,
                origin: Origin::CHECKER,
            };
            if convert(cx, levels, at, &only.ty, of, &mut NoSolving)?.is_equal() {
                return self.arithmetic_hole(cx, levels, scope, closed);
            }
        }
        let Some(lt) = cx.signature().builtins().global(Known::PreludeLt) else {
            return Err(CoreError::Malformed);
        };
        let lt = cx.store_mut().add(Term::Global(lt), Origin::CHECKER);
        let lt = eval_at(cx, &Env::empty(), lt, 0)?;
        let mut goals = Vec::with_capacity(found.len().max(1));
        for reach in &found {
            // A bound that a field before it gives is no number of the
            // scope: nothing compares it with the level.
            match quote(cx, scope.depth, &reach.bound, QuoteMode::Folded) {
                Ok(_) => {}
                Err(CoreError::BadId) => {
                    return Ok(Err(self.depth_error(
                        cx,
                        scope,
                        (of, level),
                        Some(reach),
                        None,
                    )?));
                }
                Err(error) => return Err(error),
            }
            goals.push(applied(cx, &lt, &[reach.bound.clone(), level.clone()])?);
        }
        if goals.is_empty() {
            let zero = Value::Nat(BigUint::from(0u32));
            goals.push(applied(cx, &lt, &[zero, level.clone()])?);
        }
        let failed: RefCell<Option<usize>> = RefCell::new(None);
        let proved = self.prove_once(cx, levels, scope, |this, cx, levels| {
            let mut cases = Vec::with_capacity(goals.len());
            let mut facts: Option<Facts> = None;
            for (at, goal) in goals.iter().enumerate() {
                match this.prove(cx, levels, scope, goal)? {
                    Ok((evidence, rest)) => {
                        cases.push(evidence);
                        facts = Some(match facts.take() {
                            Some(first) => union(scope, first, rest),
                            None => rest,
                        });
                    }
                    Err(error) => {
                        *failed.borrow_mut() = Some(at);
                        return Ok(Err(error));
                    }
                }
            }
            Ok(Ok((Evidence::Depth(cases), facts.unwrap_or_default())))
        })?;
        match proved {
            Ok((evidence, facts)) => {
                let mut held = terms_of(&facts);
                for term in depth_facts {
                    if !held.contains(&term) {
                        held.push(term);
                    }
                }
                Ok(Ok(decided_meta(cx, scope, closed, &held, evidence)?))
            }
            Err(error) => {
                let reach = failed.borrow().and_then(|at| found.get(at));
                Ok(Err(self.depth_error(
                    cx,
                    scope,
                    (of, level),
                    reach,
                    Some(*error),
                )?))
            }
        }
    }

    /// LUS3006: the type, the level, and the `Mask` that the type reaches,
    /// with where (`lang.md` 3.6). `why` is what the arithmetic said of the
    /// bound, and `None` when the bound is no number of the scope.
    fn depth_error(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        (of, level): (&Value, &Value),
        reach: Option<&Reach>,
        why: Option<HoleError>,
    ) -> Result<Box<HoleError>, CoreError> {
        let shown = self.show(cx, scope, of)?;
        let level = self.show(cx, scope, level)?;
        let mut data = vec![
            ("type", Data::str(shown.clone())),
            ("level", Data::str(level.clone())),
        ];
        let message = match reach {
            Some(reach) => {
                let mut names = scope.names.clone();
                names.extend(reach.under.iter().copied());
                let depth = Lvl(u32::try_from(names.len()).unwrap_or(u32::MAX));
                let part = self.show_at(cx, depth, &names, &reach.ty)?;
                let stands = match reach.path.is_empty() {
                    true => String::new(),
                    false => format!(", in the field `{}`", self.path_text(&reach.path)),
                };
                data.push(("reaches", Data::str(part.clone())));
                if !reach.path.is_empty() {
                    data.push(("field", Data::str(self.path_text(&reach.path))));
                }
                match (reach.computed, why.is_some()) {
                    (_, false) => format!(
                        "`{shown}` reaches `{part}`{stands}, whose bound a field gives: \
                         nothing compares it with the level `{level}`"
                    ),
                    (true, true) => format!(
                        "`{shown}` reaches `{part}`{stands}, whose bound is not below the \
                         level `{level}`"
                    ),
                    (false, true) => format!(
                        "`{shown}` reaches what `{part}`{stands} reaches, and nothing says \
                         that `depth({part})` is below the level `{level}`"
                    ),
                }
            }
            None => format!(
                "`{shown}` reaches no `Mask`, so its depth is 0, and the level `{level}` \
                 is not above it"
            ),
        };
        let mut notes = Vec::new();
        if let Some(why) = why {
            data.extend(why.data);
            notes = why.notes;
        }
        Ok(Box::new(HoleError {
            code: codes::DEPTH_NOT_BELOW_A_LEVEL,
            message,
            data,
            notes,
        }))
    }

    /// A goal `Filled(T, value)` (`lang.md` 3.1, "`Full`"), decided by
    /// looking at `T` and then at the value. The facts `Filled` in scope
    /// answer for what is not written, so every one of them is stored with
    /// the decision.
    fn filled_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        (ty, value): (&Value, &Value),
        closed: TermId,
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        let mut known = Vec::new();
        for fact in &scope.facts {
            if let Some(said) = known_of(cx, scope.depth, &fact.ty, &fact.value, 0)? {
                known.push(said);
            }
        }
        let locals = lus_core::class::Locals::Types(&scope.types);
        let held = Self::held_in_program(scope);
        let stops = match filled(cx, levels, locals, &held, ty, value, &known)? {
            Filled::Yes(proof) => {
                return Ok(Ok(decided_given(cx, scope, closed, &[], &proof)?));
            }
            Filled::No(stops) => stops,
        };
        let shown = self.show(cx, scope, value)?;
        let of = self.show(cx, scope, ty)?;
        let field = self.path_text(&stops.path);
        let stands = match stops.path.is_empty() {
            true => String::new(),
            false => format!(", in the field `{field}`"),
        };
        let why = match &stops.why {
            FilledWhy::Uninit => match stops.cell {
                Some(cell) => format!("cell {cell} of an array in it is `.Uninit`{stands}"),
                None => format!("a cell of an array in it is `.Uninit`{stands}"),
            },
            FilledWhy::NotWritten(part, part_ty) => {
                let part = self.show(cx, scope, part)?;
                let part_ty = self.show(cx, scope, part_ty)?;
                format!(
                    "`{part}` is not written out{stands}, and a `{part_ty}` holds an array: \
                     nothing says its cells are full"
                )
            }
            FilledWhy::Cells(part) => {
                let part = self.show(cx, scope, part)?;
                let cell = match stops.cell {
                    Some(cell) => format!(", from cell {cell} on"),
                    None => String::new(),
                };
                format!(
                    "the cells of `{part}` are not written out{cell}{stands}, and nothing \
                     says they are full"
                )
            }
            FilledWhy::Layout(part) => {
                let part = self.show(cx, scope, part)?;
                format!(
                    "the layout of `{part}`{stands} is not known: `Filled` of it does not \
                     compute, and only a fact in scope gives it"
                )
            }
        };
        let mut data = vec![("type", Data::str(of)), ("value", Data::str(shown.clone()))];
        if !stops.path.is_empty() {
            data.push(("field", Data::str(field)));
        }
        Ok(Err(Box::new(HoleError {
            code: codes::CELL_NOT_FULL,
            message: format!("`{shown}` is not known to hold no empty cell: {why}"),
            data,
            notes: Vec::new(),
        })))
    }

    /// A goal `Valid(T, bytes)` (`lang.md` 3.5): a fact in scope that is the
    /// goal, or the value the bytes are with the proofs `Valid` asks of it,
    /// written as a term.
    fn valid_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        (ty, bytes): (&Value, &Value),
        closed: TermId,
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        let at = ConvAt {
            depth: scope.depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        for fact in &scope.facts {
            let Some((of, held)) = valid_of(cx, &fact.ty, 0)? else {
                continue;
            };
            if convert(cx, levels, at, &of, ty, &mut NoSolving)?.is_equal()
                && convert(cx, levels, at, &held, bytes, &mut NoSolving)?.is_equal()
            {
                return Ok(Ok(decided_given(cx, scope, closed, &[], &fact.value)?));
            }
        }
        Ok(match self.valid_body(cx, levels, scope, (ty, bytes))? {
            Ok(body) => Ok(meta_of_body(cx, scope, body)?),
            Err(error) => Err(error),
        })
    }

    /// The proof of `Valid(T, bytes)` as a term under the binders of the
    /// scope, or why there is none. The type is read first, then the bytes:
    /// a reading that fails says why.
    fn valid_body(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        (ty, bytes): (&Value, &Value),
    ) -> Result<Result<TermId, Box<HoleError>>, CoreError> {
        let locals = lus_core::class::Locals::Types(&scope.types);
        let program = Self::held_in_program(scope);
        let mut read = valid(cx, levels, locals, &program, ty, bytes, false)?;
        // The length is owed first, as a goal of 3.1: the proof holds it
        // again, and here it says why it fails.
        if let Valid::Length(length) = &read {
            let goal = match length_goal(cx, length)? {
                Some(goal) => goal,
                None => return Err(CoreError::Malformed),
            };
            if let Err(why) = self.prove(cx, levels, scope, &goal)? {
                return Ok(Err(self.length_error(cx, scope, (ty, bytes), *why)?));
            }
            let locals = lus_core::class::Locals::Types(&scope.types);
            read = valid(cx, levels, locals, &program, ty, bytes, true)?;
        }
        // Then the bound of each `Ref` read from the pieces of an address at
        // a larger type, a goal of 3.1 too.
        if let Valid::Bounds(bounds) = &read {
            for bound in bounds {
                let goal = match bound_goal(cx, bound)? {
                    Some(goal) => goal,
                    None => return Err(CoreError::Malformed),
                };
                if let Err(why) = self.prove(cx, levels, scope, &goal)? {
                    return Ok(Err(self.bound_error(
                        cx,
                        scope,
                        (ty, bytes),
                        bound,
                        *why,
                    )?));
                }
            }
            read = Valid::Yes;
        }
        let (decided, fails) = match read {
            Valid::Yes => {
                if let Some(made) = self.plain_array(cx, levels, scope, (ty, bytes))? {
                    return Ok(made);
                }
                let mut prover = Proves {
                    decide: self,
                    scope,
                };
                let depth = (scope.depth.0, scope.arity);
                return match valid_proof(cx, levels, &mut prover, depth, ty, bytes)? {
                    Ok(body) => Ok(Ok(body)),
                    Err(why) => Ok(Err(self.unread_error(cx, scope, (ty, bytes), &why)?)),
                };
            }
            Valid::No(fails) => (true, fails),
            Valid::Open(fails) => (false, fails),
            Valid::Length(_) | Valid::Bounds(_) | Valid::Filled(_) => {
                return Err(CoreError::Malformed);
            }
        };
        Ok(Err(self.valid_error(
            cx,
            scope,
            (ty, bytes),
            (decided, false),
            &fails,
        )?))
    }

    /// The proof at an array over numbers, `Valid(Array(E, n),
    /// contents(numbers(values)))` (`lang.md` 3.5): `plain_array(E, n, sized,
    /// each)(values, long)`. `sized` and `long` are goals of 3.1, and
    /// `each`, of `Plain(E)`, is the proof of `Valid` at `E` under the two
    /// binders of `Plain`, which comes back here at an array of arrays. No
    /// cell is written out, so the proof does not grow with the count.
    /// `None` where the goal is no such goal, and where the cells have no
    /// size: the array then has no cell, since its layout is whole.
    fn plain_array(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        (ty, bytes): (&Value, &Value),
    ) -> Result<Option<Result<TermId, Box<HoleError>>>, CoreError> {
        let builtins = *cx.signature().builtins();
        let (Some(plain_array), Some(unit)) = (
            builtins.global(Known::BytesPlainArray),
            builtins.ctor(Known::PreludeUnitCtorUnit),
        ) else {
            return Ok(None);
        };
        // The binders of `each` are written after those of the scope, so the
        // goal stands under the binders of the hole and under no parameter
        // of its own.
        if scope.depth != scope.arity {
            return Ok(None);
        }
        let Some((element, count, values)) = array_over_numbers(cx, ty, bytes)? else {
            return Ok(None);
        };
        let unit = Value::Ctor(unit, [].into());
        let args = [element.clone(), count.clone(), unit.clone(), unit.clone()];
        let (params, result) = signature_at(cx, plain_array, &args)?;
        let [_, _, sized_goal, plain] = params.as_slice() else {
            return Err(CoreError::Malformed);
        };
        let sized = match self.prove(cx, levels, scope, sized_goal)? {
            Ok((evidence, facts)) => {
                decided_body(cx, scope, sized_goal, &terms_of(&facts), evidence)?
            }
            Err(_) => return Ok(None),
        };
        let Value::Pi(closure, _) = force_at_with(cx, result, 0, Unfolding::Yes)? else {
            return Err(CoreError::Malformed);
        };
        let opened = open_telescope(cx, &closure, &[values.clone(), unit], 0)?;
        let long_goal = match opened.as_slice() {
            [_, long] => long.ty.clone(),
            _ => return Err(CoreError::Malformed),
        };
        let long = match self.prove(cx, levels, scope, &long_goal)? {
            Ok((evidence, facts)) => {
                decided_body(cx, scope, &long_goal, &terms_of(&facts), evidence)?
            }
            Err(why) => {
                return Ok(Some(Err(self.length_error(
                    cx,
                    scope,
                    (ty, bytes),
                    *why,
                )?)));
            }
        };
        let Some(inner) = self.under_plain(cx, levels, scope, plain)? else {
            return Err(CoreError::Malformed);
        };
        let Some((of, held)) = valid_of(cx, &inner.goal, 0)? else {
            return Err(CoreError::Malformed);
        };
        let body = match self.valid_body(cx, levels, &inner, (&of, &held))? {
            Ok(body) => body,
            Err(mut error) => {
                error.notes.extend(inner.notes.take());
                return Ok(Some(Err(error)));
            }
        };
        let mut binders = Vec::with_capacity(2);
        for at in scope.depth.0..inner.depth.0 {
            let ty = inner.types.get(at as usize).ok_or(CoreError::BadId)?;
            let ty = quote(cx, Lvl(at), ty, QuoteMode::Folded)?;
            binders.push(binder_of(&inner, at, ty));
        }
        let telescope = cx.store_mut().add_telescope(&binders);
        let each = cx
            .store_mut()
            .add(Term::Lam(telescope, body), Origin::CHECKER);
        let mut first = Vec::with_capacity(4);
        for arg in [&element, &count] {
            first.push(quote(cx, scope.arity, arg, QuoteMode::Folded)?);
        }
        first.extend([sized, each]);
        let head = cx
            .store_mut()
            .add(Term::Global(plain_array), Origin::CHECKER);
        let range = cx.store_mut().add_terms(&first);
        let lemma = cx.store_mut().add(Term::App(head, range), Origin::CHECKER);
        let values = quote(cx, scope.arity, &values, QuoteMode::Folded)?;
        let range = cx.store_mut().add_terms(&[values, long]);
        Ok(Some(Ok(cx
            .store_mut()
            .add(Term::App(lemma, range), Origin::CHECKER))))
    }

    /// The scope of the proof at the element of an array over numbers: the
    /// scope under the two binders of `plain`, a `Plain(E)`, the numbers of
    /// one cell and their length, which is a fact. The proof stands under
    /// them, so they are binders of the hole as the others are, and the goal
    /// is `Valid` at `E` (`lang.md` 3.5).
    fn under_plain(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        plain: &Value,
    ) -> Result<Option<Scope>, CoreError> {
        let facts = scope
            .facts
            .iter()
            .map(|fact| Fact {
                text: fact.text.clone(),
                term: fact.term,
                value: fact.value.clone(),
                ty: fact.ty.clone(),
                local: None,
                once: false,
            })
            .collect();
        let mut inner = Scope {
            depth: scope.depth,
            names: scope.names.clone(),
            marks: scope.marks.clone(),
            program: scope.program.clone(),
            types: scope.types.clone(),
            terms: scope.terms.clone(),
            goal: plain.clone(),
            written: plain.clone(),
            arity: scope.arity,
            opened: false,
            facts,
            held: scope.held,
            set_aside: scope.set_aside.clone(),
            notes: RefCell::new(Vec::new()),
            differ: RefCell::new(None),
            fixed: RefCell::new(None),
            mixed: Cell::new(false),
            atoms: RefCell::new([None, None]),
            closure: RefCell::new([None, None]),
            binders: RefCell::new(BTreeMap::new()),
            reading: RefCell::new(None),
            noting: RefCell::new(None),
            unfolded: RefCell::new(BTreeMap::new()),
            unexplained: Cell::new(scope.unexplained.get()),
        };
        let outer = scope.facts.len();
        if !self.under_one_telescope(cx, &mut inner)? {
            return Ok(None);
        }
        // The proofs of the facts were written under the binders of the
        // scope, and are written again under the two new ones.
        for at in 0..outer {
            let Some(value) = inner.facts.get(at).map(|fact| fact.value.clone()) else {
                continue;
            };
            let term = quote(cx, inner.depth, &value, QuoteMode::Folded)?;
            if let Some(fact) = inner.facts.get_mut(at) {
                fact.term = term;
            }
        }
        inner.arity = inner.depth;
        inner.written = inner.goal.clone();
        inner.held = inner.facts.len();
        self.content_steps(cx, levels, &mut inner)?;
        self.constructor_steps(cx, levels, &mut inner, false)?;
        Ok(Some(inner))
    }

    /// A goal `Kept(T, bytes, part)` (`lang.md` 3.5): the bytes of a filled
    /// value of `T` hold it, and other bytes are read as `Valid` reads them,
    /// with a number asked of each byte of an integer, and below part 1
    /// `.Uninit` of each byte of padding. A fact in scope that is the goal
    /// is the proof, and the facts that say a value is filled are read.
    fn kept_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        (ty, bytes, part): (&Value, &Value, &Value),
        closed: TermId,
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        let at = ConvAt {
            depth: scope.depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let goal = kept_goal(cx, (ty, bytes, part))?;
        for fact in &scope.facts {
            if let Some(goal) = &goal
                && convert(cx, levels, at, &fact.ty, goal, &mut NoSolving)?.is_equal()
            {
                return Ok(Ok(decided_given(cx, scope, closed, &[], &fact.value)?));
            }
        }
        let mut known = Vec::new();
        for fact in &scope.facts {
            if let Some(said) = known_of(cx, scope.depth, &fact.ty, &fact.value, 0)? {
                known.push(said);
            }
        }
        let locals = lus_core::class::Locals::Types(&scope.types);
        let program = Self::held_in_program(scope);
        let mut read = kept(
            cx,
            levels,
            locals,
            &program,
            (ty, bytes, part),
            false,
            &known,
        )?;
        if let Valid::Length(length) = &read {
            let goal = match length_goal(cx, length)? {
                Some(goal) => goal,
                None => return Err(CoreError::Malformed),
            };
            if let Err(why) = self.prove(cx, levels, scope, &goal)? {
                return Ok(Err(self.length_error(cx, scope, (ty, bytes), *why)?));
            }
            let locals = lus_core::class::Locals::Types(&scope.types);
            read = kept(
                cx,
                levels,
                locals,
                &program,
                (ty, bytes, part),
                true,
                &known,
            )?;
        }
        let (decided, fails) = match read {
            Valid::Yes | Valid::Bounds(_) | Valid::Filled(_) => {
                let mut prover = Proves {
                    decide: self,
                    scope,
                };
                let depth = (scope.depth.0, scope.arity);
                return match kept_proof(cx, levels, &mut prover, depth, (ty, bytes, part))? {
                    Ok(body) => Ok(Ok(meta_of_body(cx, scope, body)?)),
                    Err(why) => Ok(Err(self.unread_error(cx, scope, (ty, bytes), &why)?)),
                };
            }
            Valid::No(fails) => (true, fails),
            Valid::Open(fails) => (false, fails),
            Valid::Length(_) => return Err(CoreError::Malformed),
        };
        Ok(Err(self.valid_error(
            cx,
            scope,
            (ty, bytes),
            (decided, true),
            &fails,
        )?))
    }

    /// Which locals of the scope of a hole are held in the program, by level:
    /// those held at `1` or `*` (`lang.md` 2.10).
    fn held_in_program(scope: &Scope) -> Vec<bool> {
        scope.program.clone()
    }

    /// LUS3005 for bytes whose length 3.1 does not prove to be the size of
    /// the type (`lang.md` 3.5, "The length"): the type, the bytes, and what
    /// LUS3001 shows of the equation.
    fn length_error(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        (ty, bytes): (&Value, &Value),
        why: HoleError,
    ) -> Result<Box<HoleError>, CoreError> {
        let shown = self.show(cx, scope, ty)?;
        let listed = self.show(cx, scope, bytes)?;
        let message = format!(
            "these bytes are not known to be as many as `{shown}` has: {}",
            why.message
        );
        let mut data = vec![("type", Data::str(shown)), ("bytes", Data::str(listed))];
        data.extend(why.data);
        Ok(Box::new(HoleError {
            code: codes::VALID_FAILS,
            message,
            data,
            notes: why.notes,
        }))
    }

    /// LUS3005 for a `Ref` read from the pieces of an address whose cell, at
    /// the type it is read at, 3.1 does not prove to end below `2^64`
    /// (`lang.md` 3.5, "The bound of an address"): the type, the bytes, the
    /// bound, and what LUS3001 shows of it.
    fn bound_error(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        (ty, bytes): (&Value, &Value),
        bound: &Bound,
        why: HoleError,
    ) -> Result<Box<HoleError>, CoreError> {
        let shown = self.show(cx, scope, ty)?;
        let listed = self.show(cx, scope, bytes)?;
        let of = self.show(cx, scope, &bound.of)?;
        let from = self.show(cx, scope, &bound.from)?;
        let to = self.show(cx, scope, &bound.to)?;
        let size = self.show(cx, scope, &bound.size)?;
        let field = self.path_text(&bound.path);
        let stands = match bound.path.is_empty() {
            true => String::new(),
            false => format!(", in the field `{field}`"),
        };
        let owed = format!("Lt(add(nat(address({of})), {size}), pow2(64))");
        let message = format!(
            "these bytes are not known to be a value of `{shown}`: byte {} is the first \
             piece of `{of}`, the address of a `{from}`{stands}, and a `Ref({to})` there \
             owes that a cell of `{to}` ends below `2^64`: {}",
            bound.byte, why.message
        );
        let mut data = vec![
            ("type", Data::str(shown)),
            ("bytes", Data::str(listed)),
            ("byte", Data::str(bound.byte.to_string())),
            ("bound", Data::str(owed)),
        ];
        if !bound.path.is_empty() {
            data.push(("field", Data::str(field)));
        }
        data.extend(why.data);
        Ok(Box::new(HoleError {
            code: codes::VALID_FAILS,
            message,
            data,
            notes: why.notes,
        }))
    }

    /// LUS3005 for bytes that the steps of a proof do not read as a value of
    /// the type (`lang.md` 3.5): a byte of an integer that is no number, an
    /// address whose bound is not proved, or a part of the bytes whose place
    /// is not known.
    fn unread_error(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        (ty, bytes): (&Value, &Value),
        why: &Unread,
    ) -> Result<Box<HoleError>, CoreError> {
        let shown = self.show(cx, scope, ty)?;
        let listed = self.show(cx, scope, bytes)?;
        let mut data = vec![
            ("type", Data::str(shown.clone())),
            ("bytes", Data::str(listed)),
        ];
        let why = match why {
            Unread::Bound(of, to) => {
                let of = self.show(cx, scope, of)?;
                let to = self.show(cx, scope, to)?;
                let said = format!(
                    "the address `{of}` is read as a `Ref({to})`, and nothing says that it is \
                     not null and that a cell of `{to}` there ends below 2^64"
                );
                data.push(("address", Data::str(of)));
                said
            }
            Unread::Value => "no value of it is read from them".to_string(),
            Unread::NotWhole => "the type keeps a part that no byte holds: a field held at `0` or \
                                 tracked, the address of code, several constructors with no tag, or \
                                 an array of cells of no size"
                .to_string(),
            Unread::Proof(goal) => {
                let goal = self.show(cx, scope, goal)?;
                format!("nothing proves `{goal}`, which `Valid` asks of the value they make")
            }
        };
        Ok(Box::new(HoleError {
            code: codes::VALID_FAILS,
            message: format!("these bytes are not known to be a value of `{shown}`: {why}"),
            data,
            notes: Vec::new(),
        }))
    }

    /// LUS3005: the type, the bytes, and the byte that no rule reads or the
    /// field that is not made from bytes (`lang.md` 3.5).
    fn valid_error(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        (ty, bytes): (&Value, &Value),
        (decided, kept): (bool, bool),
        fails: &Fails,
    ) -> Result<Box<HoleError>, CoreError> {
        let shown = self.show(cx, scope, ty)?;
        let listed = self.show(cx, scope, bytes)?;
        let field = self.path_text(&fails.path);
        let stands = match fails.path.is_empty() {
            true => String::new(),
            false => format!(", in the field `{field}`"),
        };
        let byte = match fails.byte {
            Some(byte) => format!("byte {byte}"),
            None => "a byte".to_string(),
        };
        let full = |leaf: &Leaf| match leaf {
            Leaf::Integer => "at an integer type every byte is full",
            Leaf::Byte => "at `Byte` the byte is full",
        };
        let pieces = "at a `Ref` the bytes are the eight pieces of one address, in order";
        let part = |this: &Self, cx: &mut Cx, ty: &Value, under: &[Name]| {
            let mut names = scope.names.clone();
            names.extend(under.iter().copied());
            let depth = Lvl(u32::try_from(names.len()).unwrap_or(u32::MAX));
            this.show_at(cx, depth, &names, ty)
        };
        let why = match &fails.why {
            Why::Uninit(leaf) => format!("{byte} is `.Uninit`{stands}, and {}", full(leaf)),
            Why::NotFull(leaf, from) => {
                let from = self.show(cx, scope, from)?;
                format!(
                    "`{from}` is not known to be full{stands}, and {}",
                    full(leaf)
                )
            }
            Why::NotPiece(found, piece) => {
                let is = match found {
                    Found::Uninit => "is `.Uninit`".to_string(),
                    Found::Number => "is a number, and a number is no address".to_string(),
                    Found::NotKnown => "is not known to be a piece of an address".to_string(),
                    Found::Piece => "is a piece of an address".to_string(),
                    Found::OtherPiece => match piece {
                        0 => "is not piece 0 of an address".to_string(),
                        _ => format!("is not piece {piece} of the address of the pieces before it"),
                    },
                };
                format!("{byte} {is}{stands}: {pieces}")
            }
            Why::NoBound(to, from) => {
                let to = self.show(cx, scope, to)?;
                let from = self.show(cx, scope, from)?;
                format!(
                    "{byte} is the first piece of the address of a `{from}`{stands}, and \
                     a `Ref({to})` there owes that a cell of `{to}` ends below `2^64`: \
                     the address is held in a field of a value and no term names it, so \
                     the bound is not stated"
                )
            }
            Why::Short(have, size) => {
                let (have, size) = (counted(*have), counted(*size));
                format!("they are {have}, and the type has {size}: {byte} is missing{stands}")
            }
            Why::Long(size) => {
                let size = counted(*size);
                format!("the type has {size}, and no rule reads {byte}")
            }
            Why::NoPlaceOf(from, what) => {
                let from = self.show(cx, scope, from)?;
                let asks = match what {
                    Placed::Address => "the eight pieces of one address",
                    Placed::Tag => "a tag, read from closed numbers",
                    Placed::Niche => {
                        "the niche of a type of the niche shape, read from closed numbers or the pieces of one address"
                    }
                };
                format!(
                    "the length of `{from}` is no number, so the place of each byte past it \
                     is not known, and the type asks {asks}{stands}"
                )
            }
            Why::NoPlace(from) => {
                let from = self.show(cx, scope, from)?;
                format!(
                    "the length of `{from}` is no number, so the place of each byte past it \
                     is not known{stands}"
                )
            }
            Why::Function => match fails.path.is_empty() {
                true => "no bytes are a code address".to_string(),
                false => {
                    format!("the field `{field}` is a function, and no bytes are a code address")
                }
            },
            Why::Erased => match fails.path.is_empty() {
                true => "the type is erased, and a value of it is not made from bytes".to_string(),
                false => {
                    format!("the field `{field}` is erased, and a proof is not made from bytes")
                }
            },
            Why::Tracked => match fails.path.is_empty() {
                true => "the type is tracked, and a token is not made from bytes".to_string(),
                false => {
                    format!("the field `{field}` is tracked, and a token is not made from bytes")
                }
            },
            Why::NoSizeCells(count) => format!(
                "the array{stands} has {count} cells of no size, and one list of bytes is the \
                 value of every such array, whatever its cells hold"
            ),
            Why::NoTag => format!(
                "the type{stands} has several constructors and no tag, and no bytes tell which \
                 constructor a value is"
            ),
            Why::NotTag(found) => {
                let is = match found {
                    Found::Uninit => "is `.Uninit`",
                    Found::Piece => "is a piece of an address",
                    Found::Number | Found::NotKnown | Found::OtherPiece => {
                        "is not known to be a number"
                    }
                };
                format!(
                    "{byte} {is}{stands}: the bytes of a tag are `bytes.number`s that make \
                     the number of one constructor"
                )
            }
            Why::NoConstructor(number, count) => {
                format!(
                    "the tag at {byte} is {number}{stands}, and the type has {count} \
                     constructors, numbered from 0"
                )
            }
            Why::NotConstructor(value) => {
                let value = self.show(cx, scope, value)?;
                format!(
                    "`{value}` computes to no constructor{stands}, and the bytes of a value \
                     whose type has a tag are read only where it does"
                )
            }
            Why::Layout(of, under) => {
                let of = part(self, cx, of, under)?;
                format!("the layout of `{of}`{stands} is not known")
            }
            Why::NotNumber(found) => {
                let is = match found {
                    Found::Piece | Found::OtherPiece => "is a piece of an address",
                    _ => "is not known to be a number",
                };
                format!(
                    "{byte} {is}{stands}, and an integer read from it has bytes that \
                     are numbers"
                )
            }
            Why::Padding(found) => {
                let is = match found {
                    Found::NotKnown => "is not known to be `.Uninit`",
                    _ => "is full",
                };
                format!(
                    "{byte} {is}, and it is padding{stands}: the value has no byte there, \
                     and below part 1 another holder keeps the bytes"
                )
            }
        };
        let message = match (kept, decided) {
            (true, true) => format!(
                "these bytes are not the bytes of the value of `{shown}` they make, and the \
                 cell keeps them: {why}"
            ),
            (true, false) => format!(
                "these bytes are not known to be the bytes of the value of `{shown}` they \
                 make, and the cell keeps them: {why}"
            ),
            (false, true) => format!("these bytes are no value of `{shown}`: {why}"),
            (false, false) => {
                format!("these bytes are not known to be a value of `{shown}`: {why}")
            }
        };
        let mut data = vec![("type", Data::str(shown)), ("bytes", Data::str(listed))];
        if let Some(byte) = fails.byte {
            data.push(("byte", Data::str(byte.to_string())));
        }
        if !fails.path.is_empty() {
            data.push(("field", Data::str(field)));
        }
        Ok(Box::new(HoleError {
            code: codes::VALID_FAILS,
            message,
            data,
            notes: Vec::new(),
        }))
    }

    /// A goal `Objective(P)` (`lang.md` 3.8), decided by looking at `P`. A
    /// fact `Objective` in scope answers for the part the rules do not
    /// decide, so every one of them is stored with the decision. With
    /// `at_zero`, a goal `Capturable(P)`: `P` is read held at `0`, where a
    /// token counts as objective, and a fact `Capturable` answers too
    /// (`lang.md` 2.5).
    fn objective_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        ty: &Value,
        closed: TermId,
        at_zero: bool,
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        let mut facts = Vec::new();
        let mut known = Vec::new();
        let builtins = *cx.signature().builtins();
        let mut formers = vec![builtins.global(Known::PreludeObjective)];
        if at_zero {
            formers.push(builtins.global(Known::PreludeCapturable));
        }
        for fact in &scope.facts {
            for former in &formers {
                if is_fact_of(cx, *former, &fact.ty, 0)? {
                    facts.push(fact.term);
                    known.push(fact.ty.clone());
                    break;
                }
            }
        }
        let locals = lus_core::class::Locals::Types(&scope.types);
        let judged = match at_zero {
            true => objective_captured(cx, levels, locals, ty, &known)?,
            false => objective(cx, levels, locals, ty, &known)?,
        };
        let (decided, part) = match judged {
            Objective::Yes => {
                return Ok(Ok(decided_meta(
                    cx,
                    scope,
                    closed,
                    &facts,
                    Evidence::Objective,
                )?));
            }
            Objective::No(part) => (true, part),
            Objective::Open(part) => (false, part),
        };
        let shown = self.show(cx, scope, ty)?;
        let (held, stands) = self.shown_part(cx, scope, &part)?;
        let fact = if at_zero { "Capturable" } else { "Objective" };
        let message = match decided {
            true => format!("the content holds `{held}`{stands}: put it under `At`"),
            false => format!(
                "nothing says that `{held}`{stands} is objective: a fact `{fact}({held})` \
                 in scope decides it"
            ),
        };
        let mut data = vec![
            ("type", Data::str(shown)),
            ("holds", Data::str(held)),
            (
                "objective",
                Data::str(match decided {
                    true => "no",
                    false => "not decided",
                }),
            ),
        ];
        if !part.path.is_empty() {
            data.push(("field", Data::str(self.path_text(&part.path))));
        }
        Ok(Err(Box::new(HoleError {
            code: codes::OBJECTIVE_FAILS,
            message,
            data,
            notes: Vec::new(),
        })))
    }

    /// A goal `NoMask(S)` (`lang.md` 4.8), decided by looking at `S` with the
    /// walk of what a type mentions. A fact `NoMask` in scope answers for the
    /// part the rules do not decide, so every one of them is stored with the
    /// decision.
    fn no_mask_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        ty: &Value,
        closed: TermId,
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        let mut facts = Vec::new();
        let mut known = Vec::new();
        let former = cx.signature().builtins().global(Known::PreludeNoMask);
        for fact in &scope.facts {
            if is_fact_of(cx, former, &fact.ty, 0)? {
                facts.push(fact.term);
                known.push(fact.ty.clone());
            }
        }
        let locals = lus_core::class::Locals::Types(&scope.types);
        let (decided, part) = match no_mask(cx, levels, locals, ty, &known)? {
            NoMask::Yes => {
                return Ok(Ok(decided_meta(
                    cx,
                    scope,
                    closed,
                    &facts,
                    Evidence::NoMask,
                )?));
            }
            NoMask::No(part) => (true, part),
            NoMask::Open(part) => (false, part),
        };
        let shown = self.show(cx, scope, ty)?;
        let (held, stands) = self.shown_part(cx, scope, &part)?;
        let message = match decided {
            true if held == shown => format!(
                "`{shown}` is a mask or an open invariant, which is a binder or a result of a \
                 function, and nothing else"
            ),
            true => format!(
                "`{shown}` mentions `{held}`{stands}: a mask, an open invariant or a `Blocking` is a binder \
                 or a result of a function, and nothing else"
            ),
            false => format!(
                "nothing says that `{held}`{stands} mentions no mask: a fact `NoMask({held})` \
                 in scope decides it"
            ),
        };
        let mut data = vec![("type", Data::str(shown)), ("mention", Data::str(held))];
        if !part.path.is_empty() {
            data.push(("path", Data::str(self.path_text(&part.path))));
        }
        Ok(Err(Box::new(HoleError {
            code: codes::MASK_OR_OPEN_INVARIANT_STORED,
            message,
            data,
            notes: Vec::new(),
        })))
    }

    /// A part of a type as LUS3007 shows it: the part, under the names of
    /// the fields before it, and where it stands.
    fn shown_part(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        part: &Part,
    ) -> Result<(String, String), CoreError> {
        let mut names = scope.names.clone();
        names.extend(part.under.iter().copied());
        let depth = Lvl(u32::try_from(names.len()).unwrap_or(u32::MAX));
        let held = self.show_at(cx, depth, &names, &part.ty)?;
        let stands = match part.path.is_empty() {
            true => String::new(),
            false => format!(", in the field `{}`", self.path_text(&part.path)),
        };
        Ok((held, stands))
    }

    /// The fields a walk went into, as a path.
    fn path_text(&self, path: &[Name]) -> String {
        let fields: Vec<String> = path.iter().map(|name| self.text_of(*name)).collect();
        fields.join(".")
    }

    /// A goal `Splits(T)` (`lang.md` 3.7), decided by looking at `T`: every
    /// token a content of `T` holds has a part. A hypothesis `Splits(X)` in
    /// scope counts, and each is stored with the decision.
    fn splits_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        ty: &Value,
        closed: TermId,
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        let splits = cx.signature().builtins().global(Known::PreludeSplits);
        let mut facts = Vec::new();
        let mut known = Vec::new();
        for fact in &scope.facts {
            if is_fact_of(cx, splits, &fact.ty, 0)? {
                facts.push(fact.term);
                known.push(fact.ty.clone());
            }
        }
        let locals = lus_core::class::Locals::Types(&scope.types);
        match lus_core::check::nosize::splits(cx, levels, locals, ty, &known)? {
            lus_core::check::nosize::Splits::Yes => Ok(Ok(decided_meta(
                cx,
                scope,
                closed,
                &facts,
                Evidence::Splits,
            )?)),
            lus_core::check::nosize::Splits::No(reason) => {
                let shown = self.show(cx, scope, ty)?;
                let message = match reason {
                    lus_core::check::nosize::NoPart::Holds(id) => {
                        let token = cx
                            .signature()
                            .global(id)
                            .map(|decl| self.text_of(decl.name))
                            .unwrap_or_default();
                        format!(
                            "an access to a `{shown}` is not split by part: the content holds a `{token}`, which has no part"
                        )
                    }
                    lus_core::check::nosize::NoPart::Unknown => format!(
                        "an access to a `{shown}` is not split by part: nothing says that every token it holds has a part"
                    ),
                };
                Ok(Err(Box::new(HoleError {
                    code: codes::ACCESS_NOT_WHOLE,
                    message,
                    data: vec![("type", Data::str(shown))],
                    notes: Vec::new(),
                })))
            }
        }
    }

    /// A goal `Lex(A, B, less_a, less_b, small, big)` (`lang.md` 2.8), decided
    /// as its two cases: the first measure goes down, or it stays and the
    /// second goes down. The proof is the constructor of the case that
    /// holds, with a decided hole for each of its fields.
    fn lex_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        args: &[Value; 6],
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        match self.lex(cx, levels, scope, args, 0)? {
            Ok(body) => Ok(Ok(meta_of_body(cx, scope, body)?)),
            Err(error) => Ok(Err(error)),
        }
    }

    /// The two cases of a `Lex` (`lang.md` 2.8): `.LexFirst` where the first
    /// measure goes down, or `.LexSecond` where it stays and the second goes
    /// down, as a term under the binders of the hole. One of them has to
    /// hold.
    fn lex(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        args: &[Value; 6],
        rec: u32,
    ) -> Result<Result<TermId, Box<HoleError>>, CoreError> {
        let [a, _, less_a, less_b, small, big] = args;
        let (Some((small_first, small_second)), Some((big_first, big_second))) =
            (pair_of(cx, small)?, pair_of(cx, big)?)
        else {
            return Ok(Err(self.lex_is_no_pair()));
        };
        let builtins = *cx.signature().builtins();
        let (Some(lex_first), Some(lex_second)) = (
            builtins.ctor(Known::PreludeLexCtorFirst),
            builtins.ctor(Known::PreludeLexCtorSecond),
        ) else {
            return Err(CoreError::BadId);
        };
        let next = rec.saturating_add(1);
        let goes_down = applied(cx, less_a, &[small_first.clone(), big_first.clone()])?;
        let mut why = Vec::new();
        match self.lex_case(cx, levels, scope, &goes_down, next)? {
            Ok(smaller) => return Ok(Ok(lex_term(cx, scope, lex_first, args, &[smaller])?)),
            Err(error) => why.push(*error),
        }
        let same = equation(cx, a, &small_first, &big_first);
        let smaller = applied(cx, less_b, &[small_second.clone(), big_second.clone()])?;
        let same = match self.refute(cx, levels, scope, &same)? {
            Refuted::Proved(found, facts) => decided_body(
                cx,
                scope,
                &same,
                &terms_of(&facts),
                Evidence::Refuted(found),
            )?,
            Refuted::Failed(error) => {
                why.push(*error);
                return Ok(Err(self.both_cases(why)));
            }
        };
        match self.lex_case(cx, levels, scope, &smaller, next)? {
            Ok(smaller) => Ok(Ok(lex_term(cx, scope, lex_second, args, &[same, smaller])?)),
            Err(error) => {
                why.push(*error);
                Ok(Err(self.both_cases(why)))
            }
        }
    }

    /// What one case of a `Lex` owes, as a term under the binders of the
    /// hole: a `Lex` again where a measure is a pair of measures (`lang.md`
    /// 2.8), and otherwise a decided hole of 3.1.
    fn lex_case(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: &Value,
        rec: u32,
    ) -> Result<Result<TermId, Box<HoleError>>, CoreError> {
        if rec < MAX_TELESCOPES
            && let Some(Shape::Lex(args)) = shape_of(cx, goal, 0)?
        {
            return self.lex(cx, levels, scope, &args, rec);
        }
        Ok(match self.refute(cx, levels, scope, goal)? {
            Refuted::Proved(found, facts) => Ok(decided_body(
                cx,
                scope,
                goal,
                &terms_of(&facts),
                Evidence::Refuted(found),
            )?),
            Refuted::Failed(error) => Err(error),
        })
    }

    // ---- linear arithmetic ---------------------------------------------------

    /// Refutes the negation of one goal of linear arithmetic, with the
    /// hypotheses of the scope and the equalities the closure adds.
    fn refute(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: &Value,
    ) -> Result<Refuted, CoreError> {
        self.refute_with(cx, levels, scope, goal, Vec::new())
    }

    /// As `refute`, with `extra` read as hypotheses too: instances of
    /// lemmas, as terms under the binders of the hole with their types.
    fn refute_with(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: &Value,
        extra: Facts,
    ) -> Result<Refuted, CoreError> {
        let _prof = crate::prof::timer("refute_with");
        let fixed = scope.fixed.borrow().clone();
        if let Some(mut facts) = fixed {
            facts.extend(extra);
            return self.refute_under(cx, levels, scope, goal, facts);
        }
        let mut facts = self.held_facts(cx, scope)?;
        facts.extend(extra);
        let first = match self.translate_held(cx, levels, scope, goal, &facts)? {
            Ok(found) => found,
            Err(NotInFragment::Goal(reason)) => {
                return Ok(Refuted::Failed(
                    self.not_arithmetic(cx, scope, goal, reason)?,
                ));
            }
        };
        // `lang.md` 3.1: an `Eq` between terms that are not `Nat` identifies
        // atoms, so the closure is asked which of them are one before the
        // problem is built again. A goal the problem proves as it was read
        // needs none of them, since a proof from fewer facts is a proof.
        let read_once = facts.len();
        let added = match self.proves(cx, goal, &first)? {
            true => Vec::new(),
            false => self.identified_atoms(cx, levels, scope, &first)?,
        };
        let translated = match added.is_empty() {
            true => first,
            false => {
                facts.extend(added);
                match self.translate_held(cx, levels, scope, goal, &facts)? {
                    Ok(found) => found,
                    // The second reading gave nothing, so the certificate is
                    // about the first problem and only the facts that problem
                    // was built from stand behind it.
                    Err(NotInFragment::Goal(_)) => {
                        facts.truncate(read_once);
                        first
                    }
                }
            }
        };
        let (found, facts) = match self.settle(cx, scope, goal, &translated, facts)? {
            Refuted::Proved(found, facts) => (found, facts),
            failed => return Ok(failed),
        };
        // The decided hole holds the hypotheses its certificate names and no
        // other (`lang.md` section 3). The problem is read again from those
        // alone, and the certificate of that reading is the one it holds.
        let named = translated.named_by(&found.certificate);
        let kept: Facts = facts
            .iter()
            .zip(0u32..)
            .filter(|(_, at)| named.contains(at))
            .map(|(fact, _)| fact.clone())
            .collect();
        if kept.len() == facts.len() {
            return Ok(Refuted::Proved(found, facts));
        }
        // A reading that drops a hypothesis the certificate does not name
        // has a refutation too. Where the search does not find it within
        // its budget, the first reading stands with all it read.
        let was = scope.unexplained.replace(true);
        let again = self.refute_under(cx, levels, scope, goal, kept);
        scope.unexplained.set(was);
        Ok(match again? {
            Refuted::Proved(found, kept) => Refuted::Proved(found, kept),
            Refuted::Failed(_) => Refuted::Proved(found, facts),
        })
    }

    /// The hypotheses the decided hole holds: those of the scope, then the
    /// ones made of them (`lang.md` 3.1).
    fn held_facts(&self, cx: &mut Cx, scope: &Scope) -> Result<Facts, CoreError> {
        let mut facts: Facts = Vec::new();
        for fact in scope.facts.iter().take(scope.held) {
            facts.push((fact.term, fact.ty.clone()));
        }
        let differ = scope.differ.borrow().clone();
        let differ = match differ {
            Some(differ) => differ,
            None => {
                let found = self.numbers_of_the_scope(cx, scope)?;
                *scope.differ.borrow_mut() = Some(found.clone());
                found
            }
        };
        facts.extend(differ);
        Ok(facts)
    }

    /// The first group of the hypotheses 3.1 makes of the scope (`lang.md`
    /// 3.1): the values that differ, then the values that are literals.
    fn numbers_of_the_scope(&self, cx: &mut Cx, scope: &Scope) -> Result<Facts, CoreError> {
        let _prof = crate::prof::timer("numbers_of_the_scope");
        let mut found = self.numbers_that_differ(cx, scope)?;
        found.extend(self.numbers_of_literals(cx, scope)?);
        Ok(found)
    }

    /// Refutes the negation of one goal under exactly these facts, adding
    /// none: every bound of a depth is refuted under the one list the hole
    /// stores.
    fn refute_under(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: &Value,
        facts: Facts,
    ) -> Result<Refuted, CoreError> {
        let _prof = crate::prof::timer("refute_under");
        match translate_goal(cx, levels, scope.depth, goal, &read_of(scope, &facts), None)? {
            Ok(translated) => self.settle(cx, scope, goal, &translated, facts),
            Err(NotInFragment::Goal(reason)) => Ok(Refuted::Failed(
                self.not_arithmetic(cx, scope, goal, reason)?,
            )),
        }
    }

    /// LUS3001 for a goal that is not read as arithmetic.
    fn not_arithmetic(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        goal: &Value,
        reason: String,
    ) -> Result<Box<HoleError>, CoreError> {
        if scope.unexplained.get() {
            return Ok(Box::new(unexplained()));
        }
        if self.quiet {
            return Ok(Self::unshown(codes::ARITHMETIC_HOLE_FAILS));
        }
        let (shown, _) = self.shown_goal(cx, scope, goal)?;
        Ok(Box::new(HoleError {
            code: codes::ARITHMETIC_HOLE_FAILS,
            message: format!(
                "this hole has to prove `{shown}`, which is \
                 not read as arithmetic: {reason}"
            ),
            data: vec![("goal", Data::str(shown)), ("reason", Data::str(reason))],
            notes: Vec::new(),
        }))
    }

    /// Decides a problem of 3.1 within a budget, with what the searches
    /// before it kept when they are kept.
    fn search(&self, problem: &Problem, goal: &[u32], budget: u64) -> Decision {
        let _prof = crate::prof::timer("search");
        match self.reads {
            Some(reads) => reads.decide(problem, goal, budget),
            None => decide_within(problem, goal, budget),
        }
    }

    /// Whether the search proves a goal from a translated problem, searched
    /// as [`Decide::settle`] searches it. Where the decisions are kept,
    /// `settle` takes this one and does not search the problem again.
    fn proves(&self, cx: &Cx, goal: &Value, translated: &Translated) -> Result<bool, CoreError> {
        let hint = search_hint(cx, goal, translated)?;
        Ok(matches!(
            self.search(&translated.problem, &hint, self.budget),
            Decision::Proved(_)
        ))
    }

    /// Decides a translated problem, and gives its certificate with the facts
    /// the hole holds, or the counterexample. The problem was read from those
    /// facts and then from the parameters of the goal.
    fn settle(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        goal: &Value,
        translated: &Translated,
        facts: Facts,
    ) -> Result<Refuted, CoreError> {
        let _prof = crate::prof::timer("settle");
        let hint = search_hint(cx, goal, translated)?;
        let decision = self.search(&translated.problem, &hint, self.budget);
        match decision {
            Decision::Proved(certificate) => {
                // The checker of a certificate is the trusted side, so what is
                // about to be stored goes through it once more.
                if let Err(wrong) = check(&translated.problem, &certificate) {
                    return Ok(Refuted::Failed(Box::new(self.fault(format!(
                        "the checker refused a certificate of a decided hole: {wrong:?}"
                    )))));
                }
                // The problem goes with the certificate, so that whoever
                // checks it can tell that it read the same one (`lang.md`
                // 3.1).
                let found = Box::new(Refutation {
                    problem: translated.problem.clone(),
                    certificate,
                });
                Ok(Refuted::Proved(found, facts))
            }
            Decision::Counterexample(_) if scope.unexplained.get() => {
                Ok(Refuted::Failed(Box::new(unexplained())))
            }
            Decision::Counterexample(values) => Ok(Refuted::Failed(self.counterexample(
                cx,
                scope,
                goal,
                (translated, facts.len()),
                &values,
            )?)),
            Decision::Fault(what) => Ok(Refuted::Failed(Box::new(self.fault(what)))),
        }
    }

    /// What every hypothesis `Not(Eq(u64, a, b))` in scope says about numbers:
    /// `nat(a)` and `nat(b)` differ (`lang.md` 3.1). It is the `no` branch of
    /// `==`, and without this reading a loop that runs while two numbers
    /// differ has nothing to show that it ends. Between two values of a
    /// signed type it is `int(a)` and `int(b)` that differ.
    ///
    /// `int_inj` of `machine.lus` is the assumption behind it, so each fact
    /// carries the term `function (p) { d(int_inj(a, b, p)); }`, which proves
    /// what the fact states and names the assumption it rests on. On an
    /// unsigned type it cites `nat_inj`, the lemma of `int_inj` over `nat`.
    fn numbers_that_differ(
        &self,
        cx: &mut Cx,
        scope: &Scope,
    ) -> Result<Vec<(TermId, Value)>, CoreError> {
        let builtins = *cx.signature().builtins();
        let (Some(nat_inj), Some(nat_of), Some(not), Some(nat), Some(eq)) = (
            builtins.global(Known::MachineNatInj),
            builtins.global(Known::MachineNat),
            builtins.global(Known::PreludeNot),
            builtins.type_con(Known::PreludeNat),
            builtins.type_con(Known::PreludeEq),
        ) else {
            return Ok(Vec::new());
        };
        // Each fact is made of a hypothesis of the scope and is held by the
        // decided hole, so its term stands under the names in scope at the
        // hole and under no parameter of the goal (`lang.md` 3.1).
        let depth = scope.arity;
        // The body of the proof stands under one more binder, the
        // refutation's own parameter, so the two sides are written again
        // there. The type of that parameter stands outside it, at `depth`.
        let under = Lvl(depth.0.saturating_add(1));
        let mut found = Vec::new();
        for at in 0..scope.held {
            let Some(fact) = scope.facts.get(at) else {
                continue;
            };
            let (known, proof) = (fact.ty.clone(), fact.value.clone());
            let Some((of, left, right)) = not_of_an_equation(cx, &known)? else {
                continue;
            };
            // What gives the value of an integer of this type, with the
            // keys it takes and the type of the value, and what says two
            // integers of one value are one, with the keys it takes.
            let (names, keys, inj, inj_keys) = match unsigned(cx, &of)? {
                Some(keys) => ((nat_of, nat, eq), keys.clone(), nat_inj, keys),
                None => match signed(cx, &of)? {
                    Some(found) => (
                        (found.int_of, found.int, eq),
                        vec![found.sign, found.width],
                        found.int_inj,
                        vec![found.sign, found.width],
                    ),
                    None => continue,
                },
            };
            let goal = numbers_differ(cx, names, not, &keys, depth, (&left, &right))?;
            let inner = numbers_equal(cx, names, &keys, depth, (&left, &right))?;
            let a = quote(cx, under, &left, QuoteMode::Folded)?;
            let b = quote(cx, under, &right, QuoteMode::Folded)?;
            let refutation = quote(cx, under, &proof, QuoteMode::Folded)?;
            // The parameter of the refutation is the innermost binder, so it
            // is index zero there.
            let p = cx.store_mut().add(Term::Var(Ix(0)), Origin::CHECKER);
            // `nat_inj` takes what `nat` takes before the two integers, and
            // `int_inj` what `int` takes: the sign and the width.
            let mut given = key_terms(cx, &inj_keys);
            given.extend([a, b, p]);
            let args = cx.store_mut().add_terms(&given);
            let head = cx.store_mut().add(Term::Global(inj), Origin::CHECKER);
            let same = cx.store_mut().add(Term::App(head, args), Origin::CHECKER);
            let args = cx.store_mut().add_terms(&[same]);
            let body = cx
                .store_mut()
                .add(Term::App(refutation, args), Origin::CHECKER);
            // A proof stands in an erased position wherever it is written
            // (`lang.md` section 3).
            let erased = Binder::new(Name(0), inner, Written::Ghost, false);
            let telescope = cx.store_mut().add_telescope(&[erased]);
            let term = cx
                .store_mut()
                .add(Term::Lam(telescope, body), Origin::CHECKER);
            let ty = eval_at(cx, &fresh_env(depth), goal, 0)?;
            found.push((term, ty));
        }
        Ok(found)
    }

    /// What every hypothesis `Eq(u64, a, n)` in scope with a literal on one
    /// side says about numbers: `nat(a)` is the number of the literal
    /// (`lang.md` 3.1). It is the `yes` branch of `==` against a literal. A
    /// literal is no atom, so the closure identifies it with none. Between
    /// two values of a signed type it is `int(a)`.
    ///
    /// Each fact carries the term `cong(function (x) { nat(x) }, proof)`.
    fn numbers_of_literals(
        &self,
        cx: &mut Cx,
        scope: &Scope,
    ) -> Result<Vec<(TermId, Value)>, CoreError> {
        let builtins = *cx.signature().builtins();
        let (Some(cong), Some(nat_of), Some(nat), Some(eq)) = (
            builtins.global(Known::PreludeCong),
            builtins.global(Known::MachineNat),
            builtins.type_con(Known::PreludeNat),
            builtins.type_con(Known::PreludeEq),
        ) else {
            return Ok(Vec::new());
        };
        // As the facts of the numbers that differ, each stands under the
        // names in scope at the hole.
        let depth = scope.arity;
        let literal = |cx: &mut Cx, value: &Value| -> Result<bool, CoreError> {
            Ok(matches!(
                force_at_with(cx, value.clone(), 0, Unfolding::Yes)?,
                Value::Integer(..)
            ))
        };
        let mut found = Vec::new();
        for at in 0..scope.held {
            let Some(fact) = scope.facts.get(at) else {
                continue;
            };
            let (known, proof) = (fact.ty.clone(), fact.value.clone());
            let Some((of, left, right)) = sides_of_equation(cx, &known)? else {
                continue;
            };
            if literal(cx, &left)? == literal(cx, &right)? {
                continue;
            }
            let (names, keys) = match unsigned(cx, &of)? {
                Some(keys) => ((nat_of, nat, eq), keys),
                None => match signed(cx, &of)? {
                    Some(found) => ((found.int_of, found.int, eq), vec![found.sign, found.width]),
                    None => continue,
                },
            };
            let goal = numbers_equal(cx, names, &keys, depth, (&left, &right))?;
            // cong(T, Nat, function (x: T) { nat(x) }, a, b, proof)
            let whole = quote(cx, depth, &of, QuoteMode::Folded)?;
            let number = cx.store_mut().add(Term::TypeCon(names.1), Origin::CHECKER);
            let mut given = key_terms(cx, &keys);
            given.push(cx.store_mut().add(Term::Var(Ix(0)), Origin::CHECKER));
            let args = cx.store_mut().add_terms(&given);
            let head = cx.store_mut().add(Term::Global(names.0), Origin::CHECKER);
            let body = cx.store_mut().add(Term::App(head, args), Origin::CHECKER);
            let telescope =
                cx.store_mut()
                    .add_telescope(&[Binder::new(Name(0), whole, Written::None, false)]);
            let family = cx
                .store_mut()
                .add(Term::Lam(telescope, body), Origin::CHECKER);
            let from = quote(cx, depth, &left, QuoteMode::Folded)?;
            let to = quote(cx, depth, &right, QuoteMode::Folded)?;
            let proof = quote(cx, depth, &proof, QuoteMode::Folded)?;
            let args = cx
                .store_mut()
                .add_terms(&[whole, number, family, from, to, proof]);
            let head = cx.store_mut().add(Term::Global(cong), Origin::CHECKER);
            let term = cx.store_mut().add(Term::App(head, args), Origin::CHECKER);
            let ty = eval_at(cx, &fresh_env(depth), goal, 0)?;
            found.push((term, ty));
        }
        Ok(found)
    }

    /// The `Eq(Nat, a, b)` facts that the closure proves between two atoms of
    /// a problem, then those between an atom and the closed value the
    /// closure read modulo evaluation proves it is, each with the proof term
    /// that stands behind it. Of an atom of type `Int` the fact is an
    /// `Eq(Int, a, b)`.
    fn identified_atoms(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        translated: &Translated,
    ) -> Result<Vec<(TermId, Value)>, CoreError> {
        let _prof = crate::prof::timer("identified_atoms");
        // Every atom is compared: an equality the closure proves and that
        // is not read would let a counterexample break it (`lang.md` 3.1).
        let atoms = atoms_of(translated);
        if atoms.is_empty() {
            return Ok(Vec::new());
        }
        // As for an equality goal: read computed, and read everything again
        // folded when some value went too deep and the computed reading
        // identified no pair (`lang.md` 3.2).
        let apart = self.atoms_apart(cx, levels, scope, &atoms)?;
        crate::prof::count(if apart { "apart.yes" } else { "apart.no" }, 1);
        if apart && std::env::var_os("LUS_ATOMS_CHECK").is_none() {
            return Ok(Vec::new());
        }
        let noted = scope.notes.borrow().len();
        let (found, cut) = self.atoms_reading(cx, levels, scope, &atoms, Terms::new())?;
        if apart && (!found.is_empty() || cut) {
            crate::prof::count("apart.WRONG", 1);
            eprintln!(
                "atoms apart, but the closure found {} (cut {cut})",
                found.len()
            );
        }
        crate::prof::count(
            if found.is_empty() {
                "identified.empty"
            } else {
                "identified.found"
            },
            1,
        );
        crate::prof::count("identified.atoms", atoms.len() as u64);
        if !found.is_empty() || !cut {
            return Ok(found);
        }
        scope.notes.borrow_mut().truncate(noted);
        let (found, _) = self.atoms_reading(cx, levels, scope, &atoms, Terms::folded())?;
        Ok(found)
    }

    /// Whether the closure of the atoms of a goal would identify none of
    /// them, read off the table of every equation read under the same
    /// binders so far (see [`Equations`]).
    ///
    /// The closure over fewer equations merges fewer nodes, so what holds of
    /// the table holds of the closure of the scope. Each atom, and every part
    /// of it, is alone in its class there, no part of it is written with a
    /// constructor or a literal, no two atoms are one node, and no value of
    /// the scope or of the atoms went too deep. Then the closure of the scope
    /// puts no two atoms in one class and none with a closed value, and the
    /// reading modulo evaluation leaves them so: a call it computes has an
    /// argument whose class holds a written value, and no part of an atom
    /// has one. An atom read by a literal reads equations of the scope with
    /// a literal side as well, and is not answered here.
    ///
    /// It is read as nothing counted: the work it spends is given back, and
    /// the limits it meets are not written down.
    fn atoms_apart(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        atoms: &[(Value, bool)],
    ) -> Result<bool, CoreError> {
        let _prof = crate::prof::timer("atoms_apart");
        let Some(reads) = self.reads else {
            crate::prof::count("apart.why.noreads", 1);
            return Ok(false);
        };
        reads.forget_taken_back(cx);
        let depth = scope.arity;
        let count = depth.0 as usize;
        let types: Option<Vec<TermId>> = scope.terms.iter().take(count).copied().collect();
        let Some(types) = types.filter(|types| types.len() == count) else {
            crate::prof::count("apart.why.types", 1);
            return Ok(false);
        };
        if atoms
            .iter()
            .filter_map(|(atom, _)| read_by_a_literal_on(cx, atom))
            .any(|arguments| !arguments.is_empty())
        {
            crate::prof::count("apart.why.literal", 1);
            return Ok(false);
        }
        // What the branches define is read in every value of the table.
        let levels_defined: Vec<Lvl> = cx.defs_in_force().map(|(level, _)| level).collect();
        let mut defined = Vec::with_capacity(levels_defined.len());
        for level in levels_defined {
            let Some(value) = cx.def(level).cloned() else {
                continue;
            };
            match quote(cx, depth, &value, QuoteMode::Folded) {
                Ok(term) => defined.push((level, term)),
                Err(CoreError::BadId) => {
                    crate::prof::count("apart.why.defdepth", 1);
                    return Ok(false);
                }
                Err(error) => return Err(error),
            }
        }
        let key = EquationsKey {
            depth,
            types,
            defs: defined,
            rewrites: cx.store().rewrites(),
        };
        if crate::prof::on() {
            crate::prof::count("apart.defs", key.defs.len() as u64);
            crate::prof::list(
                "apart.defs.list",
                key.defs
                    .iter()
                    .map(|(l, t)| vec![u64::from(l.0), u64::from(t.index())])
                    .collect(),
            );
        }
        let taken = reads.take_equations(&key);
        crate::prof::count(
            if taken.is_some() {
                "table.reused"
            } else {
                "table.new"
            },
            1,
        );
        let mut table = taken.unwrap_or_else(|| Equations {
            key,
            run: Run {
                closure: Closure::new(),
                terms: Terms::new(),
                reasons: Reasons::new(),
                locals: locals_of(scope, depth),
                depth,
                too_deep: false,
                fault: None,
                tries: self.tries.clone(),
            },
            read: BTreeMap::new(),
        });
        let left = cx.work_left();
        let noted = scope.notes.borrow().len();
        let noting = scope.noting.borrow().as_ref().map(Vec::len);
        let made = self.apart_in(cx, levels, scope, atoms, &mut table);
        cx.set_work(left);
        scope.notes.borrow_mut().truncate(noted);
        if let (Some(noted), Some(kept)) = (noting, scope.noting.borrow_mut().as_mut()) {
            kept.truncate(noted);
        }
        // A table an error cut short holds part of a fact, and is dropped.
        match made {
            Ok(apart) => {
                reads.keep_equations(table);
                Ok(apart)
            }
            Err(_) => Ok(false),
        }
    }

    /// [`Decide::atoms_apart`] over its table.
    fn apart_in(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        atoms: &[(Value, bool)],
        table: &mut Equations,
    ) -> Result<bool, CoreError> {
        let mut deep = false;
        for fact in scope.facts.iter().take(scope.held) {
            let went = match table.read.get(&fact.term) {
                Some(went) => {
                    crate::prof::count("table.fact.hit", 1);
                    *went
                }
                None => {
                    crate::prof::count("table.fact.miss", 1);
                    let went = self.equation_into(cx, levels, scope, &mut table.run, fact)?;
                    table.read.insert(fact.term, went);
                    went
                }
            };
            deep |= went;
        }
        if deep {
            crate::prof::count("apart.why.deep", 1);
            return Ok(false);
        }
        let run = &mut table.run;
        let mut nodes = Vec::with_capacity(atoms.len());
        for (atom, _) in atoms {
            if scope.depth != scope.arity {
                match quote(cx, scope.arity, atom, QuoteMode::Folded) {
                    Ok(_) => {}
                    Err(CoreError::BadId) => continue,
                    Err(error) => return Err(error),
                }
            }
            match run.add(cx, levels, run.depth, atom)? {
                Some(node) if node != Node::NONE => nodes.push(node),
                _ => {
                    run.too_deep = false;
                    return Ok(false);
                }
            }
        }
        Ok(!atoms_may_meet(run, &nodes))
    }

    /// Reads one fact into the table of [`Decide::atoms_apart`] as
    /// [`Decide::closure_of`] reads it for the atoms of a goal, and says
    /// whether a value of it went too deep.
    fn equation_into(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        run: &mut Run,
        fact: &Fact,
    ) -> Result<bool, CoreError> {
        let builtins = *cx.signature().builtins();
        let Some((ty, left, right)) = sides_of_equation(cx, &fact.ty)? else {
            return Ok(false);
        };
        if is_nat(cx, &builtins, &ty)? {
            return Ok(false);
        }
        run.too_deep = false;
        let depth = run.depth;
        let one = run.add(cx, levels, depth, &left)?;
        let two = run.add(cx, levels, depth, &right)?;
        if let (Some(one), Some(two)) = (one, two) {
            let at = u32::try_from(run.reasons.hypotheses.len()).unwrap_or(u32::MAX);
            run.reasons.hypotheses.push(fact.term);
            run.closure.merge(one, two, Reason::Hypothesis(at));
            self.fields_of_an_equation(cx, levels, scope, run, (&ty, &left, &right), fact.term)?;
        }
        let deep = run.too_deep;
        run.too_deep = false;
        Ok(deep)
    }

    /// One reading of the atoms of a problem, with the table it is read into:
    /// the pairs it identified, and whether some value of it went too deep.
    /// A reading that computes and went too deep with no pair identified is
    /// to be read again folded. A pair it did identify rests on fewer facts
    /// and stands.
    fn atoms_reading(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        atoms: &[(Value, bool)],
        terms: Terms,
    ) -> Result<(Vec<(TermId, Value)>, bool), CoreError> {
        let _prof = crate::prof::timer("atoms_reading");
        let mut run = self.atoms_closure(cx, levels, scope, terms)?;
        // An atom that is a call 3.1 reads by a literal needs the closure to
        // know which of its arguments are literals: the equations between
        // such an argument and a closed number go in for it (`lang.md` 3.1).
        let arguments: Vec<Value> = atoms
            .iter()
            .filter_map(|(atom, _)| read_by_a_literal_on(cx, atom))
            .flatten()
            .collect();
        if !arguments.is_empty() {
            self.literal_equations(cx, levels, scope, &mut run, &arguments)?;
        }
        if run.reasons.hypotheses.is_empty() {
            crate::prof::count("atoms.no_equation", 1);
            return Ok((Vec::new(), run.cut()));
        }
        crate::prof::count("atoms.equations", run.reasons.hypotheses.len() as u64);
        let _prof_after = crate::prof::timer("atoms.after_closure");
        let mut nodes = Vec::with_capacity(atoms.len());
        for (atom, _) in atoms {
            // The equality of two atoms is a hypothesis the hole holds, a
            // term under the names in scope at the hole (`lang.md` 3.1). An
            // atom that names a parameter of the goal cannot be written
            // there, so it is compared with none.
            if scope.depth != scope.arity {
                match quote(cx, scope.arity, atom, QuoteMode::Folded) {
                    Ok(_) => {}
                    Err(CoreError::BadId) => {
                        nodes.push(None);
                        continue;
                    }
                    Err(error) => return Err(error),
                }
            }
            let node = self.curried(cx, levels, scope, &mut run, atom)?;
            nodes.push(node);
        }
        let builtins = *cx.signature().builtins();
        let Some(nat) = builtins.type_con(Known::PreludeNat) else {
            return Ok((Vec::new(), false));
        };
        let nat = Value::TypeCon(nat, Vec::new().into());
        let int = builtins
            .type_con(Known::PreludeInt)
            .map(|int| Value::TypeCon(int, Vec::new().into()));
        // The atoms are sorted into the classes of the closure, one look-up
        // each, and only two atoms of one class make a pair. Each class
        // lists its atoms in their order, so the pairs come in the order of
        // the number of `s`, then of `t` (`lang.md` 3.1).
        let mut classes: BTreeMap<Node, Vec<usize>> = BTreeMap::new();
        for (at, node) in nodes.iter().enumerate() {
            let Some(node) = node else {
                continue;
            };
            if let Some(class) = run.closure.class(*node) {
                classes.entry(class).or_default().push(at);
            }
        }
        if crate::prof::on() {
            let written = |value: &Value| {
                matches!(
                    value,
                    Value::Ctor(..)
                        | Value::Tuple(..)
                        | Value::Nat(_)
                        | Value::Integer(..)
                        | Value::Str(_)
                )
            };
            let mut sizes: BTreeMap<Node, (u32, bool)> = BTreeMap::new();
            for at in 0..run.closure.count() {
                let node = Node(at);
                let w = run.terms.value(node).is_some_and(written);
                if let Some(class) = run.closure.class(node) {
                    let entry = sizes.entry(class).or_default();
                    entry.0 += 1;
                    entry.1 |= w;
                }
            }
            let cond_a = classes.values().any(|members| members.len() > 1);
            let cond_b = classes
                .keys()
                .any(|class| sizes.get(class).is_some_and(|(_, w)| *w));
            let cond_c = sizes.values().any(|(size, w)| *size > 1 && *w);
            let atom_nontrivial = classes
                .keys()
                .any(|class| sizes.get(class).is_some_and(|(size, _)| *size > 1));
            crate::prof::count(if cond_a { "R.condA.yes" } else { "R.condA.no" }, 1);
            crate::prof::count(if cond_b { "R.condB.yes" } else { "R.condB.no" }, 1);
            crate::prof::count(if cond_c { "R.condC.yes" } else { "R.condC.no" }, 1);
            crate::prof::count(
                if atom_nontrivial {
                    "R.atomclass.nontrivial"
                } else {
                    "R.atomclass.trivial"
                },
                1,
            );
            crate::prof::count(
                if cond_a || cond_b || cond_c {
                    "R.any.yes"
                } else {
                    "R.any.no"
                },
                1,
            );
            crate::prof::count(
                if cond_a || cond_b || atom_nontrivial {
                    "R.atomsonly.yes"
                } else {
                    "R.atomsonly.no"
                },
                1,
            );
            let atom_nodes: Vec<Node> = nodes.iter().flatten().copied().collect();
            let mut copy = run.clone();
            let _t = crate::prof::timer("R.taint");
            crate::prof::count(
                if atoms_may_meet(&mut copy, &atom_nodes) {
                    "R.taint.may"
                } else {
                    "R.taint.apart"
                },
                1,
            );
        }
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        for members in classes.values() {
            for (first, &left) in members.iter().enumerate() {
                pairs.extend(members.iter().skip(first + 1).map(|&right| (left, right)));
            }
        }
        pairs.sort_unstable();
        let mut found = Vec::new();
        for (left, right) in pairs {
            let (Some(Some(one)), Some(Some(two))) = (nodes.get(left), nodes.get(right)) else {
                continue;
            };
            let (one, two) = (*one, *two);
            let made = proof(
                cx,
                levels,
                &mut run.locals,
                &mut run.closure,
                &run.terms,
                &run.reasons,
                one,
                two,
                run.depth,
            )?;
            let (Some(term), Some((a, a_int)), Some((b, b_int))) =
                (made, atoms.get(left), atoms.get(right))
            else {
                continue;
            };
            // Two atoms of two types are never one number to 3.1.
            let of = match (a_int, b_int, &int) {
                (false, false, _) => &nat,
                (true, true, Some(int)) => int,
                _ => continue,
            };
            found.push((term, equation(cx, of, a, b)));
        }
        // Then the atoms that are numbers: the closure is read modulo
        // evaluation, and an atom it proves equal to a closed value is
        // that value, in the order of the atoms (`lang.md` 3.1).
        let (deep, by_literal) = evaluate(
            cx,
            levels,
            &mut run.locals,
            &mut run.closure,
            &mut run.terms,
            &mut run.reasons,
            run.depth,
        )?;
        crate::prof::count(
            if deep.is_empty() && by_literal.is_empty() {
                "R.eval.quiet"
            } else {
                "R.eval.acts"
            },
            1,
        );
        for call in deep {
            let shown = self.show(cx, scope, &call)?;
            scope.note(format!(
                "the value of `{shown}` goes deeper than the checker goes, so \
                 it was not read as a number"
            ));
        }
        let values = closed_members(cx, &mut run.closure, &run.terms)?;
        for (at, node) in nodes.iter().enumerate() {
            let Some(node) = *node else {
                continue;
            };
            let Some(member) = run
                .closure
                .class(node)
                .and_then(|class| values.get(&class).copied())
            else {
                continue;
            };
            let (Some((atom, is_int)), Some(value)) =
                (atoms.get(at), run.terms.value(member).cloned())
            else {
                continue;
            };
            let of = match (is_int, &int) {
                (false, _) => &nat,
                (true, Some(int)) => int,
                (true, None) => continue,
            };
            let made = proof(
                cx,
                levels,
                &mut run.locals,
                &mut run.closure,
                &run.terms,
                &run.reasons,
                node,
                member,
                run.depth,
            )?;
            let Some(term) = made else {
                continue;
            };
            found.push((term, equation(cx, of, atom, &value)));
        }
        // Then the atoms that are a call 3.1 reads by a literal on
        // arguments the closure proves literals: each is that call on the
        // literals, a term of the problem (`lang.md` 3.1).
        for (at, node) in nodes.iter().enumerate() {
            let Some(node) = *node else {
                continue;
            };
            let Some(class) = run.closure.class(node) else {
                continue;
            };
            if values.contains_key(&class) {
                continue;
            }
            let Some(member) = by_literal
                .iter()
                .copied()
                .find(|member| run.closure.class(*member) == Some(class))
            else {
                continue;
            };
            let (Some((atom, is_int)), Some(value)) =
                (atoms.get(at), run.terms.value(member).cloned())
            else {
                continue;
            };
            let of = match (is_int, &int) {
                (false, _) => &nat,
                (true, Some(int)) => int,
                (true, None) => continue,
            };
            let made = proof(
                cx,
                levels,
                &mut run.locals,
                &mut run.closure,
                &run.terms,
                &run.reasons,
                node,
                member,
                run.depth,
            )?;
            let Some(term) = made else {
                continue;
            };
            found.push((term, equation(cx, of, atom, &value)));
        }
        Ok((found, run.cut()))
    }

    // ---- congruence closure --------------------------------------------------

    /// Whether a value converts to one of `values`.
    fn is_one_of(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        depth: Lvl,
        value: &Value,
        values: &[Value],
    ) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        for one in values {
            if convert(cx, levels, at, value, one, &mut NoSolving)?.is_equal() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Merges into the closure each equation of the scope between one of
    /// `arguments` and a closed number, which the closure of the atoms
    /// leaves to arithmetic otherwise.
    fn literal_equations(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        run: &mut Run,
        arguments: &[Value],
    ) -> Result<(), CoreError> {
        let _prof = crate::prof::timer("literal_equations");
        let builtins = *cx.signature().builtins();
        let int = builtins.type_con(Known::PreludeInt);
        for fact in scope.facts.iter().take(scope.held) {
            let prof_seen = crate::prof::seen(
                "literal.fact",
                vec![
                    u64::from(fact.term.index()),
                    u64::from(run.depth.0),
                    u64::from(run.terms.is_folded()),
                ],
            );
            let _prof = crate::prof::timer(if prof_seen {
                "literal_equations.fact.seen"
            } else {
                "literal_equations.fact.new"
            });
            let Some((ty, left, right)) = sides_of_equation(cx, &fact.ty)? else {
                continue;
            };
            let number = is_nat(cx, &builtins, &ty)?
                || matches!(force_at_with(cx, ty.clone(), 0, Unfolding::Yes)?,
                    Value::TypeCon(id, args) if Some(id) == int && args.is_empty());
            let open = match (is_closed_value(cx, &left)?, is_closed_value(cx, &right)?) {
                (true, false) => &right,
                (false, true) => &left,
                _ => continue,
            };
            if !number || !self.is_one_of(cx, levels, run.depth, open, arguments)? {
                continue;
            }
            let (Some(one), Some(two)) = (
                self.curried(cx, levels, scope, run, &left)?,
                self.curried(cx, levels, scope, run, &right)?,
            ) else {
                continue;
            };
            let at = u32::try_from(run.reasons.hypotheses.len()).unwrap_or(u32::MAX);
            run.reasons.hypotheses.push(fact.term);
            run.closure.merge(one, two, Reason::Hypothesis(at));
        }
        Ok(())
    }

    /// Curries one value into the closure, and says so when it does not go in.
    ///
    /// The closure reads values in normal form, and an open call of a
    /// recursive function has none, so such a value is left out. The goal is
    /// then decided with less than the scope says, which is a limit and not
    /// an answer, so an error of this hole names it.
    fn curried(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        run: &mut Run,
        value: &Value,
    ) -> Result<Option<Node>, CoreError> {
        let node = run.add(cx, levels, run.depth, value)?;
        if node.is_none() {
            let shown = self.show(cx, scope, value)?;
            scope.note(format!(
                "the value `{shown}` could not be brought to normal form, so \
                 the closure did not read it"
            ));
        }
        Ok(node)
    }

    /// The closure the atoms of a goal of 3.1 are read into: the one over
    /// the equalities the hole holds, read once for the scope and copied for
    /// each goal. `terms` is empty and says which reading it is.
    fn atoms_closure(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        terms: Terms,
    ) -> Result<Run, CoreError> {
        self.kept_closure(cx, levels, scope, false, terms)
    }

    /// The closure of [`Decide::closure_of`], read once for the scope and
    /// copied for each goal: the facts of a scope do not change while its
    /// goals are decided.
    fn kept_closure(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        at_nat: bool,
        terms: Terms,
    ) -> Result<Run, CoreError> {
        let _prof = crate::prof::timer("kept_closure");
        let slots = match at_nat {
            true => &scope.closure,
            false => &scope.atoms,
        };
        let reading = usize::from(terms.is_folded());
        let kept = slots.borrow().get(reading).and_then(|kept| kept.clone());
        if let Some(read) = kept {
            // The limits the reading met are limits of every goal that
            // starts from it.
            for said in &read.notes {
                scope.note(said.clone());
            }
            let _prof = crate::prof::timer("kept_closure.hit_clone");
            return Ok(read.run.clone());
        }
        let outer = scope.noting.replace(Some(Vec::new()));
        let made = self.closure_of(cx, levels, scope, at_nat, terms);
        let notes = scope.noting.replace(outer).unwrap_or_default();
        let run = made?;
        let read = Rc::new(Read {
            run: run.clone(),
            notes,
        });
        if let Some(slot) = slots.borrow_mut().get_mut(reading) {
            *slot = Some(read);
        }
        Ok(run)
    }

    /// The closure over every equality in scope, with the proof term of each
    /// one (`lang.md` 3.2), read into the table it is given.
    ///
    /// For a goal of 3.2, `at_nat`, it is read under every binder of the
    /// goal, with the parameters of a function type among the equalities.
    /// For the atoms of a goal of 3.1 it is read under the names in scope at
    /// the hole, from the equalities of that scope alone: what it proves is
    /// a hypothesis the decided hole holds.
    fn closure_of(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        at_nat: bool,
        terms: Terms,
    ) -> Result<Run, CoreError> {
        let _prof = crate::prof::timer("closure_of");
        let builtins = *cx.signature().builtins();
        let (depth, read) = match at_nat {
            true => (scope.depth, scope.facts.len()),
            false => (scope.arity, scope.held),
        };
        let mut run = Run {
            closure: Closure::new(),
            terms,
            reasons: Reasons::new(),
            locals: locals_of(scope, depth),
            depth,
            too_deep: false,
            fault: None,
            tries: self.tries.clone(),
        };
        let mut prof_keys = Vec::new();
        let mut prof_defs: Vec<u64> = Vec::new();
        if crate::prof::on() {
            let levels_defined: Vec<Lvl> = cx.defs_in_force().map(|(level, _)| level).collect();
            for level in levels_defined {
                if let Some(value) = cx.def(level).cloned() {
                    prof_defs.push(u64::from(level.0));
                    prof_defs.push(
                        quote(cx, scope.depth, &value, QuoteMode::Folded)
                            .map_or(u64::MAX, |t| u64::from(t.index())),
                    );
                }
            }
        }
        for fact in scope.facts.iter().take(read) {
            let mut prof_key = vec![
                u64::from(fact.term.index()),
                u64::from(depth.0),
                u64::from(at_nat),
                u64::from(run.terms.is_folded()),
            ];
            let prof_seen_nodefs = crate::prof::seen("closure.fact.nodefs", prof_key.clone());
            crate::prof::count(
                if prof_seen_nodefs {
                    "closure.fact.nodefs.seen"
                } else {
                    "closure.fact.nodefs.new"
                },
                1,
            );
            prof_key.extend(scope.types.iter().take(depth.0 as usize).map(|_| 0));
            prof_key.extend(
                scope
                    .terms
                    .iter()
                    .take(depth.0 as usize)
                    .map(|t| t.map_or(u64::MAX, |t| u64::from(t.index()))),
            );
            prof_key.extend(prof_defs.iter().copied());
            prof_keys.push(vec![u64::from(fact.term.index()), u64::from(depth.0)]);
            let prof_seen = crate::prof::seen("closure.fact", prof_key);
            let _prof = crate::prof::timer(match (at_nat, prof_seen) {
                (true, true) => "closure_of.nat.fact.seen",
                (true, false) => "closure_of.nat.fact.new",
                (false, true) => "closure_of.atoms.fact.seen",
                (false, false) => "closure_of.atoms.fact.new",
            });
            let Some((ty, left, right)) = sides_of_equation(cx, &fact.ty)? else {
                continue;
            };
            // An equation between two `Nat` terms is read as two inequalities
            // (`lang.md` 3.1), so a goal of arithmetic needs nothing of the
            // closure for it. A goal of 3.2 does: it may hold the two sides
            // of a congruence step.
            if !at_nat && is_nat(cx, &builtins, &ty)? {
                continue;
            }
            let (Some(one), Some(two)) = (
                self.curried(cx, levels, scope, &mut run, &left)?,
                self.curried(cx, levels, scope, &mut run, &right)?,
            ) else {
                continue;
            };
            let at = u32::try_from(run.reasons.hypotheses.len()).unwrap_or(u32::MAX);
            run.reasons.hypotheses.push(fact.term);
            run.closure.merge(one, two, Reason::Hypothesis(at));
            self.fields_of_an_equation(
                cx,
                levels,
                scope,
                &mut run,
                (&ty, &left, &right),
                fact.term,
            )?;
        }
        crate::prof::list(
            if at_nat {
                "closure.nat"
            } else {
                "closure.atoms"
            },
            prof_keys,
        );
        Ok(run)
    }

    /// What an equation says of the fields of its two sides, where one side
    /// is written with its fields: `Eq(e, (a, b))`, the hypothesis of the
    /// branch that took `e` apart (`lang.md` 2.6), says that `e.first` is
    /// `a`. It is congruence at the field (`lang.md` 3.2), and the field of
    /// the side written out is the value by computation, so the equation of
    /// the two is merged with `cong` of the hypothesis as its proof.
    ///
    /// A field whose type depends on the value it is a field of is left
    /// out: `cong` proves nothing there.
    fn fields_of_an_equation(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        run: &mut Run,
        (ty, left, right): (&Value, &Value, &Value),
        proof: TermId,
    ) -> Result<(), CoreError> {
        let Some(cong) = cx.signature().builtins().global(Known::PreludeCong) else {
            return Ok(());
        };
        let written = |value: &Value| matches!(value, Value::Tuple(..) | Value::Ctor(..));
        let one = force_at_with(cx, left.clone(), 0, Unfolding::No)?;
        let two = force_at_with(cx, right.clone(), 0, Unfolding::No)?;
        if !written(&one) && !written(&two) {
            return Ok(());
        }
        let Some(names) = names_of_fields(cx, ty)? else {
            return Ok(());
        };
        let depth = run.depth;
        let fresh = Value::var(depth);
        let at = ConvAt {
            depth: Lvl(depth.0.saturating_add(1)),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        for (number, name) in names.into_iter().enumerate() {
            let number = u32::try_from(number).unwrap_or(u32::MAX);
            let (Ok((_, here)), Ok((_, there))) = (
                field_type(cx, left, ty, number),
                field_type(cx, &fresh, ty, number),
            ) else {
                continue;
            };
            if !convert(cx, levels, at, &here, &there, &mut NoSolving)?.is_equal() {
                continue;
            }
            let (Ok(first), Ok(second)) = (
                project(cx, left.clone(), number, name),
                project(cx, right.clone(), number, name),
            ) else {
                continue;
            };
            let (Some(a), Some(b)) = (
                self.curried(cx, levels, scope, run, &first)?,
                self.curried(cx, levels, scope, run, &second)?,
            ) else {
                continue;
            };
            if a == b {
                continue;
            }
            // cong(T, F, function (x: T) { x.field }, left, right, proof)
            let whole = quote(cx, depth, ty, QuoteMode::Folded)?;
            let part = quote(cx, depth, &here, QuoteMode::Folded)?;
            let bound = cx.store_mut().add(Term::Var(Ix(0)), Origin::CHECKER);
            let body = cx
                .store_mut()
                .add(Term::Proj(bound, number, name), Origin::CHECKER);
            let telescope =
                cx.store_mut()
                    .add_telescope(&[Binder::new(name, whole, Written::None, false)]);
            let family = cx
                .store_mut()
                .add(Term::Lam(telescope, body), Origin::CHECKER);
            let from = quote(cx, depth, left, QuoteMode::Folded)?;
            let to = quote(cx, depth, right, QuoteMode::Folded)?;
            let args = cx
                .store_mut()
                .add_terms(&[whole, part, family, from, to, proof]);
            let head = cx.store_mut().add(Term::Global(cong), Origin::CHECKER);
            let term = cx.store_mut().add(Term::App(head, args), Origin::CHECKER);
            let reason = u32::try_from(run.reasons.hypotheses.len()).unwrap_or(u32::MAX);
            run.reasons.hypotheses.push(term);
            run.closure.merge(a, b, Reason::Hypothesis(reason));
        }
        Ok(())
    }

    /// Merges the terms of type `Nat`, `Int` and `Part` that linear
    /// arithmetic proves equal (`lang.md` 3.2: it is asked, it never asks
    /// back).
    ///
    /// Every such term of the two sides is a leaf, not only the atoms: an
    /// argument may be a call of its own, and `nat(x)` against `nat(y)` is
    /// what 3.1 decides from the bounds in scope. The terms of the equalities
    /// in scope come too, so that a congruence step over them closes as well.
    ///
    /// Two leaves are asked about only when they are of one type and stand
    /// in the same position (`lang.md` 3.2): arguments of two functions the
    /// closure makes equal, where congruence is taken, in calls that reach
    /// a pair of values the closure asks to be equal: the two sides of the
    /// goal, of a hypothesis that two values differ, and two values written
    /// with constructors of one type. Two leaves anywhere else merge no call
    /// such a pair depends on. Two leaves in the two classes of such a pair
    /// are asked about too. A merge may make two more functions equal, so
    /// the positions are read again after each one, until no merge is left.
    fn arithmetic_leaves(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        run: &mut Run,
        sides: (&Value, &Value),
        ends: (Node, Node),
    ) -> Result<(), CoreError> {
        let _prof = crate::prof::timer("arithmetic_leaves");
        // Under the parameters of a function type no term is written for the
        // goal, so nothing is asked.
        if scope.depth != scope.arity {
            return Ok(());
        }
        let mut leaves: Vec<NumberTerm> = Vec::new();
        let (left, right) = sides;
        number_terms(cx, levels, scope, run, (left, &mut leaves), 0)?;
        number_terms(cx, levels, scope, run, (right, &mut leaves), 0)?;
        for at in 0..scope.facts.len() {
            let Some(fact) = scope.facts.get(at) else {
                continue;
            };
            let known = fact.ty.clone();
            let Some((_, one, two)) = sides_of_equation(cx, &known)? else {
                continue;
            };
            number_terms(cx, levels, scope, run, (&one, &mut leaves), 0)?;
            number_terms(cx, levels, scope, run, (&two, &mut leaves), 0)?;
        }
        if leaves.len() < 2 {
            return Ok(());
        }
        // The pairs of values the closure asks to be equal once the leaves
        // are merged: the two sides of the goal, those of each hypothesis
        // that two values differ, and two values written with constructors
        // of one type that the hypotheses equate. Those are read there only
        // where the goal is not decided yet, so a value too deep here is a
        // limit there alone.
        let deep = run.too_deep;
        let mut read = vec![ends];
        for fact in &scope.facts {
            if let Some((_, one, two)) = differing(cx, &fact.ty)? {
                let one = run.add(cx, levels, run.depth, &one)?;
                let two = run.add(cx, levels, run.depth, &two)?;
                read.extend(one.zip(two));
            }
        }
        let mut written = Vec::new();
        for (former, _, side) in written_sides(cx, scope)? {
            written.push((former, run.add(cx, levels, run.depth, &side)?));
        }
        run.too_deep = deep;
        for (at, (former, one)) in written.iter().enumerate() {
            for (theirs, two) in written.iter().skip(at.saturating_add(1)) {
                if former == theirs
                    && let (Some(one), Some(two)) = (one, two)
                {
                    read.push((*one, *two));
                }
            }
        }
        let mut places = Places::of(&mut run.closure, &leaves, &read);
        let mut asked: BTreeSet<(usize, usize)> = BTreeSet::new();
        // The model is read when a pair first needs it, with the leaves that
        // meet another: a leaf that meets none is never asked about. A leaf
        // that meets one only after a merge has no reading in it, and its
        // pairs are refuted.
        let mut models: Option<(Option<Models>, Vec<Option<usize>>)> = None;
        loop {
            let mut merged = false;
            for left in 0..leaves.len() {
                for right in (left + 1)..leaves.len() {
                    let (Some(a), Some(b)) = (leaves.get(left), leaves.get(right)) else {
                        continue;
                    };
                    let (one, two) = (a.node, b.node);
                    if a.sort != b.sort
                        || asked.contains(&(left, right))
                        || run.closure.same(one, two)
                        || !places.meet(left, right)
                    {
                        continue;
                    }
                    asked.insert((left, right));
                    let (models, kept) = match &mut models {
                        Some(read) => read,
                        None => {
                            let meeting = places.meeting(&mut run.closure, &leaves);
                            let chosen: Vec<&NumberTerm> =
                                meeting.iter().filter_map(|at| leaves.get(*at)).collect();
                            let mut kept = vec![None; leaves.len()];
                            for (number, at) in meeting.iter().enumerate() {
                                if let Some(slot) = kept.get_mut(*at) {
                                    *slot = Some(number);
                                }
                            }
                            let found = self.model_of_leaves(cx, levels, scope, &chosen)?;
                            models.insert((found, kept))
                        }
                    };
                    // Two leaves that a model of the scope tells apart are
                    // not proved equal: the refutation would find that model.
                    if let (Some(models), Some(Some(mine)), Some(Some(theirs))) =
                        (models.as_mut(), kept.get(left), kept.get(right))
                        && models.tell_apart(self, *mine, *theirs)
                    {
                        continue;
                    }
                    let goal = equation(cx, &a.ty, &a.value, &b.value);
                    // Two leaves that arithmetic does not prove equal are left
                    // apart, and nothing is said of why.
                    let was = scope.unexplained.replace(true);
                    let refuted = self.refute(cx, levels, scope, &goal);
                    scope.unexplained.set(was);
                    let (found, facts) = match refuted? {
                        Refuted::Proved(found, facts) => (found, facts),
                        // A search that stopped short says nothing of the two
                        // terms: the limit is the compiler's (`lang.md` 3.1).
                        Refuted::Failed(error) if error.code == codes::INTERNAL_ERROR => {
                            run.fault.get_or_insert(error);
                            continue;
                        }
                        Refuted::Failed(_) => continue,
                    };
                    let terms = terms_of(&facts);
                    let evidence = Evidence::Refuted(found);
                    let term = match closing(cx, scope, scope.depth, &goal, &terms, &[])? {
                        Some(closing) => decided_kept(cx, &closing, evidence, scope.depth)?,
                        None => {
                            let closed = closed_goal(cx, scope, &goal)?;
                            decided_term(cx, closed, &terms, evidence, scope.depth)?
                        }
                    };
                    let at = u32::try_from(run.reasons.arithmetic.len()).unwrap_or(u32::MAX);
                    run.reasons.arithmetic.push(term);
                    run.closure.merge(one, two, Reason::Arithmetic(at));
                    merged = true;
                    places = Places::of(&mut run.closure, &leaves, &read);
                }
            }
            if !merged {
                return Ok(());
            }
        }
    }

    /// The problem of the scope read with the leaves given, and a first
    /// model of it, when that problem stands for every goal between two of
    /// them: only leaves that every model makes equal can be proved equal,
    /// which is model-based theory combination as Z3 does it.
    ///
    /// A goal between two leaves is refuted under the facts the hole holds,
    /// with the equalities the closure finds between the atoms of that goal
    /// (`lang.md` 3.1). Here the facts are read once with every leaf, and
    /// with every equality the closure finds between any two atoms of them,
    /// so the problem of each goal says nothing this one does not, past its
    /// negated goal. That holds while the closure compares every atom and
    /// reads them all as they compute, and while the goals read the facts of
    /// the scope and not a list of their own: anything else gives `None`, and
    /// every goal is refuted. A limit met here would be one the goals did not
    /// meet, so that gives `None` too, and so does a value the reading could
    /// not go through: the goals meet it there or not at all.
    fn model_of_leaves(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        leaves: &[&NumberTerm],
    ) -> Result<Option<Models>, CoreError> {
        if leaves.len() < 2 || scope.fixed.borrow().is_some() || scope.noting.borrow().is_some() {
            return Ok(None);
        }
        let noted = scope.notes.borrow().clone();
        let found = self.leaves_read(cx, levels, scope, leaves);
        if *scope.notes.borrow() != noted {
            *scope.notes.borrow_mut() = noted;
            return Ok(None);
        }
        Ok(found.unwrap_or(None))
    }

    /// [`Decide::model_of_leaves`], before what it noted is looked at.
    fn leaves_read(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        leaves: &[&NumberTerm],
    ) -> Result<Option<Models>, CoreError> {
        let terms: Vec<Value> = leaves
            .iter()
            .map(|leaf| equation(cx, &leaf.ty, &leaf.value, &leaf.value))
            .collect();
        let mut facts = self.held_facts(cx, scope)?;
        let read = |cx: &mut Cx, levels: &mut LevelGraph, facts: &Facts| {
            translate_terms(cx, levels, scope.depth, &read_of(scope, facts), &terms)
        };
        let Some((first, _)) = read(cx, levels, &facts)? else {
            return Ok(None);
        };
        let atoms = atoms_of(&first);
        let (added, cut) = match atoms.is_empty() {
            true => (Vec::new(), false),
            false => self.atoms_reading(cx, levels, scope, &atoms, Terms::new())?,
        };
        if cut {
            return Ok(None);
        }
        facts.extend(added);
        let Some((translated, readings)) = read(cx, levels, &facts)? else {
            return Ok(None);
        };
        let Decision::Counterexample(values) = self.search(&translated.problem, &[], self.budget)
        else {
            return Ok(None);
        };
        let mut models = Models {
            problem: translated.problem,
            readings,
            found: Vec::new(),
        };
        models.keep(&values);
        Ok(Some(models))
    }

    /// LUS3002: the two normal forms, the first place where they differ, and
    /// the sentence of `lang.md` 3.2 when that place is an argument something
    /// depends on.
    fn difference(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        goal: (&Value, &Value, &Value),
    ) -> Result<Box<HoleError>, CoreError> {
        if self.quiet || scope.unexplained.get() {
            return Ok(Self::unshown(codes::EQUALITY_HOLE_FAILS));
        }
        let (_, left, right) = goal;
        let found = self.show(cx, scope, left)?;
        let expected = self.show(cx, scope, right)?;
        let at = ConvAt {
            depth: scope.depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let difference = convert(cx, levels, at, left, right, &mut NoSolving)?;
        let mut data = vec![
            ("left", Data::str(found.clone())),
            ("right", Data::str(expected.clone())),
            (
                "hypotheses",
                Data::List(
                    scope
                        .facts
                        .iter()
                        .map(|fact| Data::str(fact.text.clone()))
                        .collect(),
                ),
            ),
        ];
        let mut notes = Vec::new();
        if let Conv::Different {
            left,
            right,
            path,
            under,
        } = difference
        {
            let mut names = scope.names.clone();
            names.extend_from_slice(&under);
            let depth = Lvl(u32::try_from(names.len()).unwrap_or(u32::MAX));
            let one = self.show_at(cx, depth, &names, &left)?;
            let two = self.show_at(cx, depth, &names, &right)?;
            let at = steps(&path);
            data.push((
                "difference",
                Data::Map(vec![
                    ("at".to_string(), Data::str(at)),
                    ("left".to_string(), Data::str(one)),
                    ("right".to_string(), Data::str(two)),
                ]),
            ));
        }
        if let Some(position) = dependent_argument(cx, levels, scope.depth, left, right)? {
            notes.push(format!(
                "argument {position} is one that something depends on, so \
                 congruence is not taken there (`lang.md` 3.2): the two \
                 arguments have to be equal by computation, and a lemma of \
                 this shape covers the rest"
            ));
            data.push((
                "lemma",
                Data::str(self.show(cx, scope, &equation_of(cx, goal))?),
            ));
        }
        Ok(Box::new(HoleError {
            code: codes::EQUALITY_HOLE_FAILS,
            message: format!("this hole has to prove `{found}` equal to `{expected}`"),
            data,
            notes,
        }))
    }

    // ---- what a hole shows ---------------------------------------------------

    /// LUS3001 with a counterexample: the goal in normal form, the hypotheses
    /// that share an unknown with it, and a number for each atom.
    fn counterexample(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        goal: &Value,
        read: (&Translated, usize),
        values: &[Rational],
    ) -> Result<Box<HoleError>, CoreError> {
        let _prof = crate::prof::timer("counterexample");
        if self.quiet {
            return Ok(Self::unshown(codes::ARITHMETIC_HOLE_FAILS));
        }
        let (translated, held) = read;
        let (shown, as_written) = self.shown_goal(cx, scope, goal)?;
        let mut lines = Vec::new();
        for (at, value) in translated.unknowns.iter().enumerate() {
            // A `sub` or a `half` is an unknown the reading made, and not an
            // atom a reader wrote. A part and a product of two parts are
            // written, and each is given a part. An atom of type `Int` is
            // given the integer its unknowns stand for.
            let Some(number) = translated.value_of(at, values) else {
                continue;
            };
            let text = self.show(cx, scope, value)?;
            lines.push((text, number.to_string()));
        }
        // For `Empty` every hypothesis is read, and the numbers are a model of
        // them all (`lang.md` 3.1).
        let refuting = is_empty_type(cx, &force(cx, goal.clone())?);
        let shared = self.shared_with_the_goal(cx, scope, (translated, held), refuting)?;
        // The parameters of a goal written as a function type are in what
        // the goal shows, and the goal is no `Empty` as it is written.
        let (shared, refuting) = match as_written {
            true => {
                let parameters: Vec<&str> = scope
                    .facts
                    .iter()
                    .skip(scope.held)
                    .map(|fact| fact.text.as_str())
                    .collect();
                let shared = shared
                    .into_iter()
                    .filter(|name| !parameters.contains(&name.as_str()))
                    .collect();
                (shared, false)
            }
            false => (shared, refuting),
        };
        let mut data = vec![
            ("goal", Data::str(shown.clone())),
            (
                "hypotheses",
                Data::List(shared.into_iter().map(Data::Str).collect()),
            ),
        ];
        // A goal of closed numbers has no atom, so there is no assignment to
        // show: it is false as it is written and an empty list would say
        // nothing (`lang.md` 3.1).
        let message = match (lines.is_empty(), refuting) {
            (true, true) => format!(
                "this hole has to prove `{shown}`, and the hypotheses do not contradict each other"
            ),
            (true, false) => {
                format!("this hole has to prove `{shown}`, which is false as it stands")
            }
            (false, _) => {
                data.push((
                    "counterexample",
                    Data::Map(
                        lines
                            .into_iter()
                            .map(|(atom, number)| (atom, Data::Str(number)))
                            .collect(),
                    ),
                ));
                if refuting {
                    format!(
                        "this hole has to prove `{shown}`, and these numbers satisfy every \
                         hypothesis"
                    )
                } else {
                    format!("this hole has to prove `{shown}`, and these numbers break it")
                }
            }
        };
        Ok(Box::new(HoleError {
            code: codes::ARITHMETIC_HOLE_FAILS,
            message,
            data,
            notes: Vec::new(),
        }))
    }

    /// The hypotheses that share an unknown with the goal, by name or path;
    /// with `every`, each hypothesis that states a fact, which is what the
    /// goal `Empty` reads.
    ///
    /// Two hypotheses may carry one name: the three equations that the
    /// operators of one expression leave behind are all `eq`
    /// (`lang.md` 2.12). A name that stands for more than one of them is
    /// written with what it states, so that a reader knows which is which.
    ///
    /// The problem was read from `held` hypotheses, those of the scope first,
    /// and then from the parameters of the goal. A hypothesis the checker
    /// made of the scope has no name and is not listed.
    fn shared_with_the_goal(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        read: (&Translated, usize),
        every: bool,
    ) -> Result<Vec<String>, CoreError> {
        let (translated, held) = read;
        // The fact of the scope a hypothesis of the problem is.
        let fact_of = |at: u32| -> Option<&Fact> {
            let at = at as usize;
            if at < scope.held {
                return scope.facts.get(at);
            }
            let parameter = at.checked_sub(held)?;
            scope.facts.get(scope.held.checked_add(parameter)?)
        };
        // The report reads every fact that names no hypothesis, those that
        // say what a head means included, so it names more than the goal's
        // component.
        let goal: Vec<u32> = unnamed_facts(translated);
        let mut wanted: Vec<lus_core::arith::linear::Unknown> = Vec::new();
        for at in &goal {
            let Some(fact) = translated.problem.facts.get(*at as usize) else {
                continue;
            };
            for (unknown, _) in &fact.terms {
                if !wanted.contains(unknown) {
                    wanted.push(*unknown);
                }
            }
        }
        let mut found: Vec<u32> = Vec::new();
        for (at, fact) in translated.problem.facts.iter().enumerate() {
            let Some(Some(from)) = translated.facts.get(at) else {
                continue;
            };
            if !every
                && !fact
                    .terms
                    .iter()
                    .any(|(unknown, _)| wanted.contains(unknown))
            {
                continue;
            }
            if !found.contains(from) {
                found.push(*from);
            }
        }
        // A `Not(Eq)` states a difference and no fact, and `Empty` reads it too.
        if every {
            for from in translated.differ_from.iter().flatten() {
                if !found.contains(from) {
                    found.push(*from);
                }
            }
        }
        let names: Vec<String> = found
            .iter()
            .filter_map(|at| fact_of(*at))
            .map(|fact| fact.text.clone())
            .collect();
        let mut shown = Vec::with_capacity(found.len());
        for at in &found {
            let Some(fact) = fact_of(*at) else {
                continue;
            };
            let (text, ty) = (fact.text.clone(), fact.ty.clone());
            if names.iter().filter(|name| **name == text).count() < 2 {
                shown.push(text);
                continue;
            }
            let stated = self.show(cx, scope, &ty)?;
            shown.push(format!("{text}: {stated}"));
        }
        Ok(shown)
    }

    /// Every hypothesis of a hole as `name: type`, which is what a report and
    /// a dump show.
    ///
    /// The text of a type is the same in every hole its hypothesis stands
    /// in under the same names, where no branch defines a variable, no
    /// binder is written by the fact it holds, and no two binders share a
    /// name: a print tells a name that a later binder hides from that
    /// binder's, and a binder of the type from a name in scope.
    fn shown_facts(&self, cx: &mut Cx, scope: &Unshown) -> Result<Vec<String>, CoreError> {
        let plain = self.by_origin.borrow().iter().all(Option::is_none) && {
            let mut names: Vec<Name> = scope.names.clone();
            names.sort();
            names.windows(2).all(|pair| pair[0] != pair[1])
        };
        let kept = self.kept(cx).filter(|_| plain);
        let under = {
            use std::hash::{Hash, Hasher};
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            scope.names.hash(&mut hasher);
            hasher.finish()
        };
        let mut found = Vec::with_capacity(scope.facts.len());
        for at in 0..scope.facts.len() {
            let Some((text, ty, local)) = scope.facts.get(at).cloned() else {
                continue;
            };
            let shown = match kept.zip(local) {
                Some((reads, local)) => {
                    match reads.fact(local).shown.filter(|(at, _)| *at == under) {
                        Some((_, shown)) => {
                            debug_assert!(
                                !self.tries.tried() || {
                                    let left = cx.work_left();
                                    let mark = cx.store().mark();
                                    let now = self.show_at(cx, scope.depth, &scope.names, &ty);
                                    cx.set_work(left);
                                    cx.store_mut().rewind(mark);
                                    now.map_or(true, |now| now == shown)
                                },
                                "what was kept of the text of a hypothesis is not its text"
                            );
                            shown
                        }
                        None => {
                            let shown = self.show_at(cx, scope.depth, &scope.names, &ty)?;
                            if fixed(cx, scope.depth, &ty) {
                                reads.keep_fact(local, |read| {
                                    read.shown = Some((under, shown.clone()))
                                });
                            }
                            shown
                        }
                    }
                }
                None => self.show_at(cx, scope.depth, &scope.names, &ty)?,
            };
            found.push(format!("{text}: {shown}"));
        }
        Ok(found)
    }

    /// The goal of a hole and its hypotheses, as a report writes them. The
    /// writing is given the work that was left where the hole was taken up,
    /// and the work left after it is what it was before.
    fn written_out(
        &self,
        cx: &mut Cx,
        unshown: &Unshown,
    ) -> Result<(String, Vec<String>), CoreError> {
        let _prof = crate::prof::timer("written_out");
        let left = cx.set_work(unshown.work);
        let goal = self.show_at(cx, unshown.arity, &unshown.arity_names, &unshown.written);
        let hypotheses = match goal {
            Ok(_) => self.shown_facts(cx, unshown),
            Err(_) => Ok(Vec::new()),
        };
        cx.set_work(left);
        Ok((goal?, hypotheses?))
    }

    /// The goal as an error shows it, and whether that is the goal as the
    /// hole was written. A `_` of a function type to a proposition, as
    /// `NotZero(b)` is once it computes, is decided under its parameters,
    /// and what is left is often `Empty`, which says nothing of what was
    /// asked: the error shows what was written (`lang.md` 8, LUS3001).
    fn shown_goal(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        goal: &Value,
    ) -> Result<(String, bool), CoreError> {
        let shown = self.show(cx, scope, goal)?;
        if scope.depth == scope.arity || self.show(cx, scope, &scope.goal)? != shown {
            return Ok((shown, false));
        }
        let names = scope
            .names
            .get(..scope.arity.0 as usize)
            .unwrap_or(&scope.names);
        let written = self.show_at(cx, scope.arity, names, &scope.written)?;
        Ok((written, true))
    }

    /// A value as a hole writes it: in normal form, under the names of the
    /// binders of the goal.
    fn show(&self, cx: &mut Cx, scope: &Scope, value: &Value) -> Result<String, CoreError> {
        self.show_at(cx, scope.depth, &scope.names, value)
    }

    /// The same at a depth of the caller's own, for a sub-value found under
    /// more binders.
    ///
    /// What a `match` branch says a binder is stands in the print, because it
    /// stood in the decision: the branch where `items` is `nil` decides
    /// `Lt(0, length(nil))`, and a reader who is shown `Lt(0, length(items))`
    /// is shown another goal than the one that failed (`lang.md` 2.6).
    fn show_at(
        &self,
        cx: &mut Cx,
        depth: Lvl,
        names: &[Name],
        value: &Value,
    ) -> Result<String, CoreError> {
        let mut term = quote(cx, depth, value, QuoteMode::Folded)?;
        let mut text = self.print(cx, names, term);
        // A branch may define a binder by one that another branch defines
        // again, so the reading is repeated until it says the same thing
        // twice.
        for _ in 0..MAX_REFINEMENTS {
            let value = eval_at(cx, &refining_env(cx, depth), term, 0)?;
            let next = quote(cx, depth, &value, QuoteMode::Folded)?;
            let shown = self.print(cx, names, next);
            if shown == text {
                break;
            }
            term = next;
            text = shown;
        }
        Ok(text)
    }

    /// One term as an error writes it: in the grammar of the source
    /// (`lang.md` 2.1), with a binder the program cannot name written as the
    /// hypothesis it holds is listed, by where it comes from (`lang.md` 3.1).
    fn print(&self, cx: &Cx, names: &[Name], term: TermId) -> String {
        let options = PrintOptions {
            meta_base: Some(self.base),
            surface: true,
            ..PrintOptions::default()
        };
        let by_origin = self.by_origin.borrow();
        let written = self
            .printing
            .borrow()
            .as_ref()
            .is_some_and(|kept| kept.names == names && kept.origins == *by_origin);
        if !written {
            let mut made: Vec<String> = Vec::new();
            let mut shown = Vec::with_capacity(names.len());
            for (position, name) in names.iter().enumerate() {
                match by_origin.get(position).and_then(Option::as_ref) {
                    Some(origin) if *name == NO_NAME => {
                        shown.push(made_name(made.len()));
                        made.push(origin.clone());
                    }
                    _ => shown.push(*name),
                }
            }
            let text = |name: Name| match made_index(name).and_then(|at| made.get(at)) {
                Some(origin) => origin.clone(),
                None => self.text_of(name),
            };
            let scope = PrintScope::new(&text, &shown);
            self.printing.replace(Some(Printing {
                names: names.to_vec(),
                origins: by_origin.clone(),
                made,
                scope,
            }));
        }
        let printing = self.printing.borrow();
        let Some(printing) = printing.as_ref() else {
            return String::new();
        };
        let text = |name: Name| match made_index(name).and_then(|at| printing.made.get(at)) {
            Some(origin) => origin.clone(),
            None => self.text_of(name),
        };
        let hooks = match &self.modules {
            Some(modules) => Hooks {
                modules,
                ..Hooks::none()
            },
            None => Hooks::none(),
        };
        print_open_term_in(
            cx.store(),
            cx.signature(),
            &text,
            &printing.scope,
            term,
            options,
            hooks,
        )
    }

    /// An unknown as an error writes it: numbered from the first one of the
    /// definition.
    fn unknown(&self, meta: MetaId) -> String {
        let number = meta.index();
        format!("?{}", number.checked_sub(self.base).unwrap_or(number))
    }

    /// The text of a name the run made.
    fn text_of(&self, name: Name) -> String {
        self.texts
            .get(name.0 as usize)
            .cloned()
            .unwrap_or_else(|| "_".to_string())
    }

    /// LUS9002 for a goal that a limit of its reading kept from being
    /// decided: the goal the failure showed, as a goal of 3.1 or as the two
    /// sides of an equation, and nothing that says the goal does not hold
    /// (`lang.md` 3.1).
    fn not_decided(&self, failed: &HoleError) -> Box<HoleError> {
        let data = failed
            .data
            .iter()
            .filter(|(name, _)| matches!(*name, "goal" | "left" | "right"))
            .cloned()
            .collect();
        Box::new(HoleError {
            code: codes::TERM_TOO_DEEP,
            message: "a limit of the checker kept this hole from reading what it \
                      needs: the goal is neither proved nor refuted"
                .to_string(),
            data,
            notes: Vec::new(),
        })
    }

    /// LUS9003: the search itself went wrong.
    fn fault(&self, what: String) -> HoleError {
        HoleError {
            code: codes::INTERNAL_ERROR,
            message: format!("the compiler found its own data wrong: {what}"),
            data: vec![("what", Data::str(what))],
            notes: Vec::new(),
        }
    }

    /// LUS3001 for a `Lex` whose two measures are not a pair.
    fn lex_is_no_pair(&self) -> Box<HoleError> {
        Box::new(HoleError {
            code: codes::ARITHMETIC_HOLE_FAILS,
            message: "this hole has to prove a `Lex` whose measures are not a pair \
                      of terms"
                .to_string(),
            data: Vec::new(),
            notes: Vec::new(),
        })
    }

    /// LUS3001 for a `Lex` where neither case holds: the counterexample of
    /// each (`lang.md` 2.8).
    fn both_cases(&self, why: Vec<HoleError>) -> Box<HoleError> {
        let mut cases = Vec::new();
        let mut notes = Vec::new();
        for (at, error) in why.iter().enumerate() {
            let case = match at {
                0 => "the first measure goes down",
                _ => "the first measure stays and the second goes down",
            };
            notes.push(format!("{case}: {}", error.message));
            let mut entries = vec![("case".to_string(), Data::str(case))];
            entries.extend(
                error
                    .data
                    .iter()
                    .map(|(name, value)| ((*name).to_string(), value.clone())),
            );
            cases.push(Data::Map(entries));
        }
        Box::new(HoleError {
            code: codes::ARITHMETIC_HOLE_FAILS,
            message: "neither case of this `Lex` holds".to_string(),
            data: vec![("cases", Data::List(cases))],
            notes,
        })
    }

    /// Every hypothesis about sizes in scope: its term, and its whole type,
    /// which is `NoSize(T')` or a function that gives one (`lang.md` 3.3).
    fn no_size_facts(
        &self,
        cx: &mut Cx,
        scope: &Scope,
    ) -> Result<(Vec<TermId>, Vec<Value>), CoreError> {
        let mut facts = Vec::new();
        let mut known = Vec::new();
        for number in 0..scope.facts.len() {
            let Some(fact) = scope.facts.get(number) else {
                continue;
            };
            let (ty, term) = (fact.ty.clone(), fact.term);
            if !is_hypothesis(cx, &ty, 0)? {
                continue;
            }
            facts.push(term);
            known.push(ty);
        }
        Ok((facts, known))
    }

    /// Why a type has a size, as one sentence (`lang.md` 3.3).
    fn why(&self, cx: &Cx, reason: &SizeReason) -> String {
        why_it_has_a_size(cx, &|name| self.text_of(name), reason)
    }

    /// The further sentences LUS3003 shows: the equation that two constructors
    /// left open, when that is the reason.
    ///
    /// The two sides of that equation speak of the fields of both
    /// constructors, which stand above the scope of the hole (`lang.md` 3.3:
    /// "with the fields of both constructors as variables"), and a field of a
    /// constructor is judged under the fields before it. So the equation is
    /// shown under all of those, each with its name. A field of a tuple type
    /// stands above a depth the reason does not say, so an equation under one
    /// is not shown.
    fn size_notes(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        reason: &SizeReason,
    ) -> Result<Vec<String>, CoreError> {
        let mut at = reason;
        let mut names = scope.names.clone();
        for _ in 0..MAX_TELESCOPES {
            match at {
                SizeReason::Field(field) => {
                    let Some(ctor) = field.ctor else {
                        return Ok(Vec::new());
                    };
                    let before = field_names(cx, ctor)?;
                    names.extend(before.into_iter().take(field.field as usize));
                    at = &field.why;
                }
                SizeReason::TwoCtors(two) => {
                    let Some((left, right)) = &two.equation else {
                        return Ok(Vec::new());
                    };
                    names.extend(field_names(cx, two.first)?);
                    names.extend(field_names(cx, two.second)?);
                    let depth = Lvl(u32::try_from(names.len()).unwrap_or(u32::MAX));
                    let one = self.show_at(cx, depth, &names, left)?;
                    let other = self.show_at(cx, depth, &names, right)?;
                    return Ok(vec![format!(
                        "the equation `{one}` = `{other}` was left open, which counts \
                         as \"may unify\" (`lang.md` 3.3)"
                    )]);
                }
                _ => return Ok(Vec::new()),
            }
        }
        Ok(Vec::new())
    }
}

/// The names of the fields of a constructor, in order.
fn field_names(cx: &Cx, ctor: CtorId) -> Result<Vec<Name>, CoreError> {
    let fields = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?.fields;
    let binders = cx.store().telescope(fields).ok_or(CoreError::BadId)?;
    Ok(binders.iter().map(|binder| binder.name).collect())
}

/// Why a type has a size, as one sentence (`lang.md` 3.3). LUS3003 and
/// LUS6001 both say it, with the names of the run.
///
/// # Cost
///
/// Walks the chain of reasons once, one call for each field it goes through, and
/// writes one sentence. Each level puts the text of the level below inside its
/// own, so the text is copied once for each level: quadratic in the depth of
/// the chain at worst. It reads the signature for each name.
///
/// # Called by
///
/// [`Decide::why`], `crate::passes::shown_plainly`.
pub(crate) fn why_it_has_a_size(
    cx: &Cx,
    text_of: &dyn Fn(Name) -> String,
    reason: &SizeReason,
) -> String {
    let global = |id: GlobalId| match cx.signature().global(id) {
        Some(decl) => text_of(decl.name),
        None => "?".to_string(),
    };
    let ctor = |id: CtorId| match cx.signature().ctor(id) {
        Some(decl) => text_of(decl.name),
        None => "?".to_string(),
    };
    match reason {
        SizeReason::Extern(id) => format!("`{}` is in the backend's table", global(*id)),
        SizeReason::FunctionType => "a function type has a size".to_string(),
        SizeReason::Field(field) => {
            let name = text_of(field.name);
            let why = why_it_has_a_size(cx, text_of, &field.why);
            match field.ctor {
                Some(id) => format!(
                    "the field `{name}` of `{}` has one, because {why}",
                    ctor(id)
                ),
                None => format!("the field `{name}` has one, because {why}"),
            }
        }
        SizeReason::TwoCtors(two) => format!(
            "`{}` and `{}` have result types that unify, so a tag tells them apart",
            ctor(two.first),
            ctor(two.second)
        ),
        SizeReason::Unknown => {
            "nothing of `lang.md` 3.3 reads it, and a type that is not known to \
             have no size has one"
                .to_string()
        }
    }
}

/// A count of bytes, as an error says it.
fn counted(count: u64) -> String {
    match count {
        1 => "1 byte".to_string(),
        _ => format!("{count} bytes"),
    }
}

/// What one goal of `lang.md` 3.1 or 2.8 left: the evidence and the
/// hypotheses it read, or why it was not proved.
type Proved = Result<(Evidence, Facts), Box<HoleError>>;

/// Hypotheses as a refutation reads them: each proof term with the type it
/// proves, in the order the translation numbers them.
type Facts = Vec<(TermId, Value)>;

/// What the problem of a goal is read from: the hypotheses the decided hole
/// holds, then the parameters of a goal that is a function type, in their
/// order (`lang.md` 3.1, "Numbering"). The negated goal is read after them.
fn read_of(scope: &Scope, held: &Facts) -> Facts {
    let mut read = held.clone();
    for fact in scope.facts.iter().skip(scope.held) {
        read.push((fact.term, fact.ty.clone()));
    }
    read
}

/// Whether a problem read on from a kept reading is the one a reading of
/// all the facts gives. The read is not counted as work, and the terms it
/// writes are taken back.
fn same_translation(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    goal: &Value,
    read: &Facts,
    made: &Result<Result<Translated, NotInFragment>, CoreError>,
) -> bool {
    let left = cx.work_left();
    let mark = cx.store().mark();
    let again = translate_goal(cx, levels, depth, goal, read, None);
    cx.set_work(left);
    cx.store_mut().rewind(mark);
    match (made, &again) {
        (Ok(Ok(one)), Ok(Ok(other))) => {
            one.problem == other.problem
                && one.facts == other.facts
                && one.differ_from == other.differ_from
                && one.guarded_from == other.guarded_from
                && one.goal == other.goal
                && one.kinds == other.kinds
        }
        (Ok(Err(_)), Ok(Err(_))) => true,
        // A read the limit of work cuts short says nothing.
        _ => true,
    }
}

/// The proof terms of some facts, in order.
fn terms_of(facts: &Facts) -> Vec<TermId> {
    facts.iter().map(|(term, _)| *term).collect()
}

/// `Eq(Nat, length, size)` for bytes with parts whose length is no number:
/// the lengths of those parts and the count of the others, added up, against
/// the size of the type (`lang.md` 3.5, "The length").
fn length_goal(cx: &mut Cx, length: &Length) -> Result<Option<Value>, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(eq), Some(nat), Some(add)) = (
        builtins.type_con(Known::PreludeEq),
        builtins.type_con(Known::PreludeNat),
        builtins.global(Known::PreludeAdd),
    ) else {
        return Ok(None);
    };
    let add = cx.store_mut().add(Term::Global(add), Origin::CHECKER);
    let add = eval_at(cx, &Env::empty(), add, 0)?;
    let mut sum = Value::Nat(BigUint::from(length.counted));
    for count in length.counts.iter().rev() {
        sum = applied(cx, &add, &[count.clone(), sum])?;
    }
    let nat = Value::TypeCon(nat, Vec::new().into());
    let size = Value::Nat(BigUint::from(length.size));
    Ok(Some(Value::TypeCon(eq, vec![nat, sum, size].into())))
}

/// The goal that a `Ref(T)` read from the pieces of the address `of` owes
/// (`lang.md` 3.5, "The bound of an address"): `Lt(add(nat(address(of)),
/// size(T)), pow2(64))`.
fn bound_goal(cx: &mut Cx, bound: &Bound) -> Result<Option<Value>, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(lt), Some(add), Some(address)) = (
        builtins.global(Known::PreludeLt),
        builtins.global(Known::PreludeAdd),
        builtins.global(Known::MemoryAddress),
    ) else {
        return Ok(None);
    };
    let global = |cx: &mut Cx, id| {
        let term = cx.store_mut().add(Term::Global(id), Origin::CHECKER);
        eval_at(cx, &Env::empty(), term, 0)
    };
    let address = global(cx, address)?;
    let number = applied(cx, &address, &[bound.from.clone(), bound.of.clone()])?;
    let Some(number) =
        lus_core::integer::nat_at(cx, lus_core::integer::IntegerType::U64, &number, 0)?
    else {
        return Ok(None);
    };
    let add = global(cx, add)?;
    let end = applied(cx, &add, &[number, bound.size.clone()])?;
    let lt = global(cx, lt)?;
    let limit = Value::Nat(BigUint::from(1u8) << 64u32);
    Ok(Some(applied(cx, &lt, &[end, limit])?))
}

/// The error of a goal of arithmetic whose failure nobody reads.
fn unexplained() -> HoleError {
    HoleError {
        code: codes::ARITHMETIC_HOLE_FAILS,
        message: String::new(),
        data: Vec::new(),
        notes: Vec::new(),
    }
}

/// The facts of two bounds of a depth as one list: the first, then what the
/// second read that the first did not. It notes on the scope when the two
/// differ, since then neither certificate numbers the list.
fn union(scope: &Scope, first: Facts, second: Facts) -> Facts {
    if terms_of(&first) == terms_of(&second) {
        return first;
    }
    scope.mixed.set(true);
    let mut all = first;
    for (term, ty) in second {
        if !all.iter().any(|(known, _)| *known == term) {
            all.push((term, ty));
        }
    }
    all
}

/// What refuting one goal of linear arithmetic left.
enum Refuted {
    /// The certificate with the problem it refutes, and the hypotheses the
    /// decided hole holds, in the order the translation numbered them. The
    /// parameters of the goal were read after them and are not among them.
    Proved(Box<Refutation>, Facts),
    /// Why it was not refuted.
    Failed(Box<HoleError>),
}

/// The closure of one hole, with the table and the reasons behind it.
#[derive(Clone)]
struct Run {
    closure: Closure,
    terms: Terms,
    reasons: Reasons,
    locals: Locals,
    /// How many binders every value of the run stands under.
    depth: Lvl,
    /// Whether some value went deeper than the checker goes on its way in.
    too_deep: bool,
    /// The fault of a search of 3.1 that two terms were asked about and
    /// that passed its budget: those terms are not known to differ.
    fault: Option<Box<HoleError>>,
    /// The uses of what is kept that are tried, as the solver counts them.
    tries: crate::tokens::Tries,
}

impl Run {
    /// Whether this run computes and some value of it went too deep, so that
    /// the closure is to be read again folded. A folded run that goes too
    /// deep only leaves the value out, as [`Run::add`] says.
    fn cut(&self) -> bool {
        self.too_deep && !self.terms.is_folded()
    }

    /// Puts one value into the closure.
    ///
    /// The closure reads values in normal form (`lang.md` 3.2), and an open
    /// call of a recursive function has none: `length(items)` computes to a
    /// `match` that holds `length(tail)` again, without end. Such a value is
    /// left out, so the closure says less about the goal, which can lose a
    /// proof and can never make one up. The run remembers it, since a run
    /// that computes is then read again folded (`Run::cut`).
    fn add(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        depth: Lvl,
        value: &Value,
    ) -> Result<Option<Node>, CoreError> {
        match curry(
            cx,
            levels,
            &mut self.locals,
            &mut self.closure,
            &mut self.terms,
            value,
            depth,
        ) {
            Ok(node) => Ok(Some(node)),
            Err(CoreError::TooDeep) => {
                self.too_deep = true;
                Ok(None)
            }
            Err(error) => Err(error),
        }
    }
}

/// The problem of a scope read with the leaves of an equality goal, with
/// the models of it found so far (`Decide::model_of_leaves`).
struct Models {
    problem: Problem,
    /// How each leaf reads, in the order of the leaves.
    readings: Vec<Reading>,
    /// For each model, the number of each leaf.
    found: Vec<Vec<Option<Rational>>>,
}

impl Models {
    /// Writes down the number each leaf is in one more model.
    fn keep(&mut self, values: &[Rational]) {
        let numbers = self
            .readings
            .iter()
            .map(|reading| reading.at(values))
            .collect();
        self.found.push(numbers);
    }

    /// Whether a model gives two leaves two numbers. When none found so far
    /// does, the search is asked for one that does, and it is kept for the
    /// pairs after this one.
    fn tell_apart(&mut self, decide: &Decide<'_>, left: usize, right: usize) -> bool {
        let apart = |numbers: &Vec<Option<Rational>>| {
            matches!((numbers.get(left), numbers.get(right)),
                (Some(Some(mine)), Some(Some(theirs))) if mine != theirs)
        };
        if self.found.iter().any(apart) {
            return true;
        }
        let (Some(mine), Some(theirs)) = (self.readings.get(left), self.readings.get(right)) else {
            return false;
        };
        let mut problem = self.problem.clone();
        problem.differ.push(mine.minus(theirs));
        let Decision::Counterexample(values) = decide.search(&problem, &[], decide.budget) else {
            return false;
        };
        self.keep(&values);
        true
    }
}

/// The atoms of a problem, each with true when its type is `Int`.
fn atoms_of(translated: &Translated) -> Vec<(Value, bool)> {
    translated
        .kinds
        .iter()
        .zip(translated.unknowns.iter())
        .filter_map(|(kind, value)| match kind {
            Kind::Atom => Some((value.clone(), false)),
            Kind::Int | Kind::IntOf(_) => Some((value.clone(), true)),
            _ => None,
        })
        .collect()
}

/// How many times a value is read again with what the branches of a `match`
/// define. Nothing real nests deeper than this.
const MAX_REFINEMENTS: u32 = 8;

/// One value for each binder in scope: what a `match` branch says it is
/// (`lang.md` 2.6), or the binder itself when no branch says anything.
fn refining_env(cx: &Cx, depth: Lvl) -> Env {
    let mut env = Env::empty();
    for at in 0..depth.0 {
        let level = Lvl(at);
        let value = cx
            .def_or_name(level)
            .cloned()
            .unwrap_or_else(|| Value::var(level));
        env = env.push(value);
    }
    env
}

/// The facts of a problem that name no hypothesis: those the negated goal
/// left, and those that say what an interpreted head means.
fn unnamed_facts(translated: &Translated) -> Vec<u32> {
    translated
        .facts
        .iter()
        .enumerate()
        .filter(|(_, from)| from.is_none())
        .filter_map(|(at, _)| u32::try_from(at).ok())
        .collect()
}

/// The first `depth` binders of the scope of a goal as the typing pass reads
/// them, which is what the closure needs to find the type of a term
/// (`lang.md` 3.2).
fn locals_of(scope: &Scope, depth: Lvl) -> Locals {
    let mut locals = Locals::new();
    for ty in scope.types.iter().take(depth.0 as usize) {
        locals.push_bound(ty.clone());
    }
    locals
}

/// `Eq(T, a, b)` as a value.
fn equation(cx: &Cx, ty: &Value, left: &Value, right: &Value) -> Value {
    match cx.signature().builtins().type_con(Known::PreludeEq) {
        Some(eq) => Value::TypeCon(eq, vec![ty.clone(), left.clone(), right.clone()].into()),
        None => Value::Sort(lus_core::ids::LevelId::new(0), SortClass::Any),
    }
}

/// The goal of an equality hole again, which is the statement a lemma would
/// have to have.
fn equation_of(cx: &Cx, goal: (&Value, &Value, &Value)) -> Value {
    let (ty, left, right) = goal;
    equation(cx, ty, left, right)
}

/// The type and the two sides of a hypothesis that is an equality.
fn sides_of_equation(cx: &mut Cx, ty: &Value) -> Result<Option<(Value, Value, Value)>, CoreError> {
    let builtins = *cx.signature().builtins();
    let Value::TypeCon(id, args) = force_at_with(cx, ty.clone(), 0, Unfolding::Yes)? else {
        return Ok(None);
    };
    if builtins.type_con(Known::PreludeEq) != Some(id) {
        return Ok(None);
    }
    let [at, left, right] = &args[..] else {
        return Ok(None);
    };
    Ok(Some((at.clone(), left.clone(), right.clone())))
}

/// The names of the fields of a type that a path reads: a tuple type, or a
/// type with one constructor (`lang.md` 2.10).
fn names_of_fields(cx: &mut Cx, ty: &Value) -> Result<Option<Vec<Name>>, CoreError> {
    let telescope = match force_at_with(cx, ty.clone(), 0, Unfolding::Yes)? {
        Value::TupleTy(closure, _) => closure.telescope,
        Value::TypeCon(id, _) => {
            let Some(decl) = cx.signature().type_con(id) else {
                return Ok(None);
            };
            let [only] = decl.ctors.as_slice() else {
                return Ok(None);
            };
            match cx.signature().ctor(*only) {
                Some(ctor) => ctor.fields,
                None => return Ok(None),
            }
        }
        _ => return Ok(None),
    };
    Ok(cx
        .store()
        .telescope(telescope)
        .map(|binders| binders.iter().map(|binder| binder.name).collect()))
}

/// The type and the two sides of a hypothesis that refutes an equality.
fn not_of_an_equation(cx: &mut Cx, ty: &Value) -> Result<Option<(Value, Value, Value)>, CoreError> {
    let not = cx.signature().builtins().global(Known::PreludeNot);
    let folded = force_at_with(cx, ty.clone(), 0, Unfolding::No)?;
    let Some((id, args)) = global_call(&folded) else {
        return Ok(None);
    };
    if not != Some(id) {
        return Ok(None);
    }
    let Some(inner) = args.first().cloned() else {
        return Ok(None);
    };
    sides_of_equation(cx, &inner)
}

/// `Eq(Nat, nat(a), nat(b))` as a term of a scope of `depth` binders. `keys`
/// is what `nat` takes before each integer.
fn numbers_equal(
    cx: &mut Cx,
    names: (GlobalId, TypeConId, TypeConId),
    keys: &[CtorId],
    depth: Lvl,
    sides: (&Value, &Value),
) -> Result<TermId, CoreError> {
    let (nat_of, nat, eq) = names;
    let (left, right) = sides;
    let number = |cx: &mut Cx, value: &Value| -> Result<TermId, CoreError> {
        let written = quote(cx, depth, value, QuoteMode::Folded)?;
        let mut given = key_terms(cx, keys);
        given.push(written);
        let args = cx.store_mut().add_terms(&given);
        let head = cx.store_mut().add(Term::Global(nat_of), Origin::CHECKER);
        Ok(cx.store_mut().add(Term::App(head, args), Origin::CHECKER))
    };
    let a = number(cx, left)?;
    let b = number(cx, right)?;
    let of = cx.store_mut().add(Term::TypeCon(nat), Origin::CHECKER);
    let args = cx.store_mut().add_terms(&[of, a, b]);
    let head = cx.store_mut().add(Term::TypeCon(eq), Origin::CHECKER);
    Ok(cx.store_mut().add(Term::App(head, args), Origin::CHECKER))
}

/// `Not(Eq(Nat, nat(a), nat(b)))` as a term of a scope of `depth` binders.
fn numbers_differ(
    cx: &mut Cx,
    names: (GlobalId, TypeConId, TypeConId),
    not: GlobalId,
    keys: &[CtorId],
    depth: Lvl,
    sides: (&Value, &Value),
) -> Result<TermId, CoreError> {
    let same = numbers_equal(cx, names, keys, depth, sides)?;
    let args = cx.store_mut().add_terms(&[same]);
    let head = cx.store_mut().add(Term::Global(not), Origin::CHECKER);
    Ok(cx.store_mut().add(Term::App(head, args), Origin::CHECKER))
}

/// The keys `nat` takes, as terms.
fn key_terms(cx: &mut Cx, keys: &[CtorId]) -> Vec<TermId> {
    keys.iter()
        .map(|ctor| cx.store_mut().add(Term::Ctor(*ctor), Origin::CHECKER))
        .collect()
}

/// What `nat` takes before a value of this type, when the type is an
/// unsigned integer type whose width is closed: the width (`lang.md` 2.11).
/// `None` for any other type.
///
/// # Cost
///
/// One [`integer_at`], a force of the type, then [`nat_keys`]: constant after the
/// force.
///
/// # Called by
///
/// [`Decide::numbers_that_differ`],
/// [`Decide::numbers_of_literals`],
/// `crate::memory::index_nat`, `crate::measure_search::states`,
/// `crate::measure_search::width`.
pub(crate) fn unsigned(cx: &Cx, ty: &Value) -> Result<Option<Vec<CtorId>>, CoreError> {
    Ok(match integer_at(cx, ty, 0)? {
        Integer::Closed(found) => nat_keys(cx, found),
        _ => None,
    })
}

/// What reads a value of a signed integer type as an `Int`.
struct Signed {
    /// `int` of `machine.lus`.
    int_of: GlobalId,
    /// `Int` of the prelude.
    int: TypeConId,
    /// `int_inj` of `machine.lus`.
    int_inj: GlobalId,
    /// `.Signed`, the first key `int` takes before the value.
    sign: CtorId,
    /// The width of the type: the second key of `int`, and of `int_inj`.
    width: CtorId,
}

/// The names that read a value of this type as an `Int`, when the type is a
/// signed integer type whose width is closed. `None` for any other type, and
/// for a library that declares none of them.
fn signed(cx: &Cx, ty: &Value) -> Result<Option<Signed>, CoreError> {
    let Integer::Closed(found) = integer_at(cx, ty, 0)? else {
        return Ok(None);
    };
    if found.sign != Sign::Signed {
        return Ok(None);
    }
    let builtins = cx.signature().builtins();
    let width = Width::ALL
        .into_iter()
        .zip(builtins.ctors(Known::WIDTHS))
        .find(|(width, _)| *width == found.width)
        .and_then(|(_, ctor)| ctor);
    let names = (
        builtins.global(Known::MachineInt),
        builtins.type_con(Known::PreludeInt),
        builtins.global(Known::MachineIntInj),
        builtins.ctor(Known::MachineSignCtorSigned),
        width,
    );
    Ok(match names {
        (Some(int_of), Some(int), Some(int_inj), Some(sign), Some(width)) => Some(Signed {
            int_of,
            int,
            int_inj,
            sign,
            width,
        }),
        _ => None,
    })
}

/// The types whose terms 3.1 reads as numbers.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sort {
    Nat,
    Int,
    Part,
}

/// A term 3.1 reads as a number, inside a value of a goal of 3.2.
struct NumberTerm {
    /// The node it stands for in the closure.
    node: Node,
    /// The term, as the source wrote it.
    value: Value,
    /// Its type.
    ty: Value,
    sort: Sort,
}

/// Where the leaves of an equality goal stand in its closure (`lang.md`
/// 3.2), for [`Decide::arithmetic_leaves`].
struct Places {
    /// For each leaf, the classes of the functions it is an argument of at
    /// a position where congruence is taken, sorted.
    under: Vec<Vec<Node>>,
    /// The class of each leaf.
    classes: Vec<Option<Node>>,
    /// The pairs of classes the closure asks to be one, the lower first.
    wanted: BTreeSet<(Node, Node)>,
}

impl Places {
    /// Reads the places of the leaves off the closure as it stands.
    ///
    /// A call counts only when its class reaches a value the closure asks
    /// about: that value, or a call whose function or argument it is, and
    /// so on down. Two calls of no such class may be merged and nothing the
    /// closure asks about changes.
    fn of(closure: &mut Closure, leaves: &[NumberTerm], read: &[(Node, Node)]) -> Places {
        let count = closure.count() as usize;
        let classes: Vec<Option<Node>> =
            leaves.iter().map(|leaf| closure.class(leaf.node)).collect();
        // Each call by its class: its function and argument, by their own.
        let mut calls: Vec<Vec<(Node, Node, bool)>> = vec![Vec::new(); count];
        for number in 0..closure.count() {
            let Some(lus_decide::closure::Shape::Apply {
                fun,
                arg,
                congruent,
            }) = closure.shape(Node(number))
            else {
                continue;
            };
            if let (Some(class), Some(fun), Some(arg)) = (
                closure.class(Node(number)),
                closure.class(fun),
                closure.class(arg),
            ) && let Some(here) = calls.get_mut(class.0 as usize)
            {
                here.push((fun, arg, congruent));
            }
        }
        let mut reached = vec![false; count];
        let mut next: Vec<Node> = Vec::new();
        let mut reach = |class: Node, next: &mut Vec<Node>| {
            if let Some(seen) = reached.get_mut(class.0 as usize)
                && !*seen
            {
                *seen = true;
                next.push(class);
            }
        };
        let mut wanted = BTreeSet::new();
        for (one, two) in read {
            if let (Some(one), Some(two)) = (closure.class(*one), closure.class(*two)) {
                wanted.insert((one.min(two), one.max(two)));
                reach(one, &mut next);
                reach(two, &mut next);
            }
        }
        let mut under: Vec<Vec<Node>> = vec![Vec::new(); count];
        while let Some(class) = next.pop() {
            for (fun, arg, congruent) in calls.get(class.0 as usize).into_iter().flatten() {
                reach(*fun, &mut next);
                if *congruent {
                    reach(*arg, &mut next);
                    if let Some(funs) = under.get_mut(arg.0 as usize) {
                        funs.push(*fun);
                    }
                }
            }
        }
        Places {
            under: classes
                .iter()
                .map(|class| {
                    let mut funs = class
                        .and_then(|class| under.get(class.0 as usize).cloned())
                        .unwrap_or_default();
                    funs.sort_unstable();
                    funs.dedup();
                    funs
                })
                .collect(),
            classes,
            wanted,
        }
    }

    /// Whether two leaves stand in the same position, or in two classes
    /// the closure asks to be one.
    fn meet(&self, left: usize, right: usize) -> bool {
        if let (Some(Some(one)), Some(Some(two))) =
            (self.classes.get(left), self.classes.get(right))
            && self.wanted.contains(&(*one.min(two), *one.max(two)))
        {
            return true;
        }
        let (Some(mine), Some(theirs)) = (self.under.get(left), self.under.get(right)) else {
            return false;
        };
        let (mut one, mut two) = (mine.iter().peekable(), theirs.iter().peekable());
        while let (Some(a), Some(b)) = (one.peek(), two.peek()) {
            match a.cmp(b) {
                std::cmp::Ordering::Less => _ = one.next(),
                std::cmp::Ordering::Greater => _ = two.next(),
                std::cmp::Ordering::Equal => return true,
            }
        }
        false
    }

    /// The leaves that meet another of their type that the closure does not
    /// make equal to them, in order.
    fn meeting(&self, closure: &mut Closure, leaves: &[NumberTerm]) -> Vec<usize> {
        let mut found = Vec::new();
        for (at, leaf) in leaves.iter().enumerate() {
            let met = leaves.iter().enumerate().any(|(other, theirs)| {
                other != at
                    && theirs.sort == leaf.sort
                    && !closure.same(leaf.node, theirs.node)
                    && self.meet(at, other)
            });
            if met {
                found.push(at);
            }
        }
        found
    }
}

/// Every term of type `Nat`, `Int` or `Part` inside a value, with the node
/// it stands for, each one once.
///
/// The terms are collected as the source wrote them and not in normal
/// form: `sub` and `add` are what 3.1 reads, and unfolding them leaves a
/// `match` that it can only take for an atom (`lang.md` 3.1, "Terms").
fn number_terms(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    scope: &Scope,
    run: &mut Run,
    at: (&Value, &mut Vec<NumberTerm>),
    rec: u32,
) -> Result<(), CoreError> {
    let (value, out) = at;
    if rec >= MAX_TELESCOPES {
        return Ok(());
    }
    let mut folded = force_at_with(cx, value.clone(), 0, Unfolding::No)?;
    match number_sort(cx, levels, scope, run, &folded)? {
        Some((ty, sort)) => {
            if let Some(node) = run.add(cx, levels, run.depth, &folded)?
                && !out.iter().any(|leaf| leaf.node == node)
            {
                out.push(NumberTerm {
                    node,
                    value: folded.clone(),
                    ty,
                    sort,
                });
            }
        }
        // A call that is no number and computes to a value written with its
        // fields is read as that value: the closure holds its normal form
        // (`lang.md` 3.2), and the numbers to compare are the fields of it.
        None if matches!(folded, Value::Unfold(..)) => {
            let computed = force_at_with(cx, folded.clone(), 0, Unfolding::Yes)?;
            if matches!(computed, Value::Ctor(..) | Value::Tuple(..)) {
                folded = computed;
            }
        }
        None => {}
    }
    for argument in arguments_of(&folded) {
        number_terms(
            cx,
            levels,
            scope,
            run,
            (&argument, out),
            rec.saturating_add(1),
        )?;
    }
    Ok(())
}

/// The type of a value in the scope of the hole, when it is `Nat`, `Int` or
/// `Part`. A value the core cannot read the type of is no number here, and
/// asking 3.1 about it would state an equation of a type it does not have.
fn number_sort(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    scope: &Scope,
    run: &mut Run,
    value: &Value,
) -> Result<Option<(Value, Sort)>, CoreError> {
    if !may_be_a_number(cx, value) {
        debug_assert!(
            !run.tries.tried() || {
                let left = cx.work_left();
                let mark = cx.store().mark();
                let typed = typed_sort(cx, levels, scope, run, value);
                cx.set_work(left);
                cx.store_mut().rewind(mark);
                !matches!(typed, Ok(Some(_)))
            },
            "a value whose form is no number has a type of numbers"
        );
        return Ok(None);
    }
    typed_sort(cx, levels, scope, run, value)
}

/// Whether the form of a value leaves its type open to be `Nat`, `Int` or
/// `Part`, each a type with no argument. A type, a function and a tuple
/// are none, and neither is a value of a constructor of another type or a
/// literal of a machine integer, whose type is `Integer` at its keys.
fn may_be_a_number(cx: &Cx, value: &Value) -> bool {
    match value {
        Value::Sort(..)
        | Value::Pi(..)
        | Value::TupleTy(..)
        | Value::TypeCon(..)
        | Value::Lam(..)
        | Value::Tuple(..)
        | Value::Integer(..) => false,
        Value::Ctor(id, _) => {
            let builtins = cx.signature().builtins();
            cx.signature().ctor(*id).is_none_or(|decl| {
                [Known::PreludeNat, Known::PreludeInt, Known::MemoryPart]
                    .into_iter()
                    .any(|known| builtins.type_con(known) == Some(decl.type_con))
            })
        }
        _ => true,
    }
}

/// [`number_sort`], from the type the core reads of the value.
fn typed_sort(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    scope: &Scope,
    run: &mut Run,
    value: &Value,
) -> Result<Option<(Value, Sort)>, CoreError> {
    let builtins = *cx.signature().builtins();
    let Ok(term) = quote(cx, scope.depth, value, QuoteMode::Folded) else {
        return Ok(None);
    };
    let Ok(ty) = type_of(cx, levels, &mut run.locals, term) else {
        return Ok(None);
    };
    let sort = if is_nat(cx, &builtins, &ty)? {
        Sort::Nat
    } else if is_int(cx, &builtins, &ty)? {
        Sort::Int
    } else if is_part(cx, &builtins, &ty)? {
        Sort::Part
    } else {
        return Ok(None);
    };
    Ok(Some((ty, sort)))
}

/// The arguments of a value that is a call, whatever its head: a global, a
/// constructor or a type former, and the fields of a tuple. Any other value
/// has none.
fn arguments_of(value: &Value) -> Vec<Value> {
    let spine = match value {
        Value::TypeCon(_, args) | Value::Ctor(_, args) | Value::Tuple(_, args) => {
            return args.to_vec();
        }
        Value::Rigid(_, spine) | Value::Unfold(_, spine, _) => spine,
        _ => return Vec::new(),
    };
    match spine.as_slice() {
        [Elim::App(args)] => args.to_vec(),
        _ => Vec::new(),
    }
}

/// The two parts of a pair, when a value is one.
fn pair_of(cx: &mut Cx, value: &Value) -> Result<Option<(Value, Value)>, CoreError> {
    let Value::Tuple(_, fields) = force(cx, value.clone())? else {
        return Ok(None);
    };
    let [first, second] = &fields[..] else {
        return Ok(None);
    };
    Ok(Some((first.clone(), second.clone())))
}

/// The types of the parameters of the global `id` at `args`, one for each,
/// and the type of its result there.
fn signature_at(
    cx: &mut Cx,
    id: GlobalId,
    args: &[Value],
) -> Result<(Vec<Value>, Value), CoreError> {
    let ty = cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
    let ty = eval_at(cx, &Env::empty(), ty, 0)?;
    let Value::Pi(closure, _) = force_at_with(cx, ty, 0, Unfolding::Yes)? else {
        return Err(CoreError::Malformed);
    };
    let params = open_telescope(cx, &closure, args, 0)?
        .into_iter()
        .map(|binder| binder.ty)
        .collect();
    Ok((params, close_body(cx, &closure, args, 0)?))
}

/// A function value applied to its arguments.
fn applied(cx: &Cx, fun: &Value, args: &[Value]) -> Result<Value, CoreError> {
    lus_core::eval::apply(cx, fun.clone(), args.to_vec().into())
}

/// Whether a value names no local: written with constructors and literals
/// only, as a closed number is.
fn is_closed_value(cx: &mut Cx, value: &Value) -> Result<bool, CoreError> {
    match quote(cx, Lvl(0), value, QuoteMode::Folded) {
        Ok(_) => Ok(true),
        Err(CoreError::BadId) => Ok(false),
        Err(error) => Err(error),
    }
}

/// Whether a type is `Nat`.
///
/// # Cost
///
/// One [`force_at_with`] of `ty`, unfolding: the head only.
///
/// # Called by
///
/// [`Decide::literal_equations`],
/// [`Decide::closure_of`], [`typed_sort`],
/// [`shape_of`], `crate::measure_search::states`.
pub(crate) fn is_nat(cx: &mut Cx, builtins: &Builtins, ty: &Value) -> Result<bool, CoreError> {
    Ok(match force_at_with(cx, ty.clone(), 0, Unfolding::Yes)? {
        Value::TypeCon(id, args) => {
            builtins.type_con(Known::PreludeNat) == Some(id) && args.is_empty()
        }
        _ => false,
    })
}

/// The first argument of two calls of one head where the two sides are not
/// convertible and something depends on that position (`lang.md` 3.2).
///
/// Congruence is taken at the positions that nothing depends on. At one that
/// something depends on, `index` of `nth(items, index, in_bounds)`, the two
/// arguments have to be the same by computation and no chain of `cong`
/// closes the gap: a lemma does, once for each such function.
fn dependent_argument(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    left: &Value,
    right: &Value,
) -> Result<Option<u32>, CoreError> {
    let folded = force_at_with(cx, left.clone(), 0, Unfolding::No)?;
    let Some((head, one)) = global_call(&folded) else {
        return Ok(None);
    };
    let folded = force_at_with(cx, right.clone(), 0, Unfolding::No)?;
    let Some((other, two)) = global_call(&folded) else {
        return Ok(None);
    };
    if head != other || one.len() != two.len() || one.is_empty() {
        return Ok(None);
    }
    let depends = depends_on(cx, levels, head)?;
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    for number in 0..one.len() {
        let (Some(a), Some(b)) = (one.get(number), two.get(number)) else {
            continue;
        };
        let (a, b) = (a.clone(), b.clone());
        if convert(cx, levels, at, &a, &b, &mut NoSolving)?.is_equal() {
            continue;
        }
        let number = u32::try_from(number).unwrap_or(u32::MAX);
        return Ok(depends
            .get(number as usize)
            .copied()
            .unwrap_or(false)
            .then_some(number));
    }
    Ok(None)
}

/// For each parameter of a global, whether a later parameter or the result
/// mentions it (`lang.md` 3.2).
///
/// It is read by changing that one parameter and comparing: a type that is
/// the same under both variables mentions neither.
fn depends_on(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    head: GlobalId,
) -> Result<Vec<bool>, CoreError> {
    let Some(decl) = cx.signature().global(head) else {
        return Ok(Vec::new());
    };
    let ty = decl.ty;
    let Value::Pi(closure, _) = eval_at(cx, &Env::empty(), ty, 0)? else {
        return Ok(Vec::new());
    };
    let count = cx.store().telescope_len(closure.telescope);
    // The type is closed and a branch may have defined a local of the hole:
    // its parameters are opened past every such local, so none of them reads
    // as one (`lang.md` 2.6).
    let base = cx.past_defs().0;
    let here: Vec<Value> = (0..count)
        .map(|at| Value::var(Lvl(base.saturating_add(at))))
        .collect();
    let changed = base.saturating_add(count);
    let at = ConvAt {
        // The parameter that is changed takes a variable of its own, one past
        // the parameters themselves.
        depth: Lvl(changed.saturating_add(1)),
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let mut found = Vec::with_capacity(count as usize);
    for number in 0..count {
        let mut other = here.clone();
        if let Some(slot) = other.get_mut(number as usize) {
            *slot = Value::var(Lvl(changed));
        }
        found.push(mentions(cx, levels, at, &closure, &here, &other, number)?);
    }
    Ok(found)
}

/// Whether anything after parameter `number` changes when that parameter does.
fn mentions(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    at: ConvAt,
    closure: &lus_core::value::Closure,
    here: &[Value],
    other: &[Value],
    number: u32,
) -> Result<bool, CoreError> {
    let one = open_telescope(cx, closure, here, 0)?;
    let two = open_telescope(cx, closure, other, 0)?;
    for later in (number.saturating_add(1)) as usize..one.len() {
        let (Some(a), Some(b)) = (one.get(later), two.get(later)) else {
            continue;
        };
        let (a, b) = (a.ty.clone(), b.ty.clone());
        if !convert(cx, levels, at, &a, &b, &mut NoSolving)?.is_equal() {
            return Ok(true);
        }
    }
    let a = close_body(cx, closure, here, 0)?;
    let b = close_body(cx, closure, other, 0)?;
    Ok(!convert(cx, levels, at, &a, &b, &mut NoSolving)?.is_equal())
}

/// The path of a difference as one line, the outermost step first.
fn steps(path: &[lus_core::conv::Step]) -> String {
    if path.is_empty() {
        return "the whole type".to_string();
    }
    path.iter()
        .map(|step| step.to_string())
        .collect::<Vec<String>>()
        .join(", ")
}

/// The goal of a hole as a closed type: the `Pi` over the binders of its
/// metavariable, which is how a `Decided` term stands anywhere.
///
/// Each binder carries the type it really has, which `Scope::types` holds at
/// its own level: the `Decided` is applied to the variables of the scope, and
/// a `Pi` that said `Type` where `Nat` stands would not be the type of that
/// application.
fn closed_goal(cx: &mut Cx, scope: &Scope, goal: &Value) -> Result<TermId, CoreError> {
    let written = quote(cx, scope.depth, goal, QuoteMode::Folded)?;
    if scope.depth.0 == 0 {
        return Ok(written);
    }
    let binders = scope_binders(cx, scope, scope.depth)?;
    Ok(pi_over(cx, &binders, written))
}

/// The first `count` binders of a scope, each with the type it has under the
/// ones before it.
fn scope_binders(cx: &mut Cx, scope: &Scope, count: Lvl) -> Result<Rc<[Binder]>, CoreError> {
    if let Some(kept) = scope.binders.borrow().get(&count) {
        return Ok(Rc::clone(kept));
    }
    let binders: Rc<[Binder]> = written_binders(cx, scope, count)?.into();
    scope
        .binders
        .borrow_mut()
        .insert(count, Rc::clone(&binders));
    Ok(binders)
}

/// The first `count` binders of a scope written as terms.
fn written_binders(cx: &mut Cx, scope: &Scope, count: Lvl) -> Result<Vec<Binder>, CoreError> {
    let mut binders: Vec<Binder> = Vec::with_capacity(count.0 as usize);
    // A type is written under the binders before its own, so a binder it
    // opens takes the number of a later local. What a branch said of that
    // local is not said of the binder (`lang.md` 2.6): the types are written
    // with no definition in force.
    let held = cx.swap_defs(SavedDefs::default());
    let mut written = Ok(());
    for at in 0..count.0 {
        let Some(ty) = scope.types.get(at as usize).cloned() else {
            written = Err(CoreError::BadId);
            break;
        };
        let term = match scope.terms.get(at as usize).copied().flatten() {
            Some(term) => Ok(term),
            None => quote(cx, Lvl(at), &ty, QuoteMode::Folded),
        };
        match term {
            Ok(ty) => binders.push(binder_of(scope, at, ty)),
            Err(error) => {
                written = Err(error);
                break;
            }
        }
    }
    cx.swap_defs(held);
    written?;
    Ok(binders)
}

/// The binder of level `at` of a scope, with the type it is given.
fn binder_of(scope: &Scope, at: u32, ty: TermId) -> Binder {
    Binder::new(
        scope.names.get(at as usize).copied().unwrap_or(Name(0)),
        ty,
        Written::from_mark(scope.marks.get(at as usize).copied().unwrap_or(Mark::Many)),
        false,
    )
}

/// The `Pi` over some binders to a result.
fn pi_over(cx: &mut Cx, binders: &[Binder], result: TermId) -> TermId {
    let telescope = cx.store_mut().add_telescope(binders);
    cx.store_mut().add(
        Term::Pi(telescope, result, PiClass::Computed),
        Origin::CHECKER,
    )
}

/// A goal closed over only the locals it reads (`lang.md` section 3). A
/// local that a branch defined is read as its definition (2.6).
struct Closing {
    /// The goal, a closed `Pi` over the kept locals, or the goal itself when
    /// none is kept.
    goal: TermId,
    /// The proofs the certificate numbers, each under the kept locals.
    hypotheses: Vec<TermId>,
    /// The proofs the checker wrote, each under the kept locals, and then
    /// the parameters of a goal of function type.
    given: Vec<TermId>,
    /// The locals kept, in the order of the binders of `goal`.
    kept: Vec<Lvl>,
}

/// The order of some binders in which each one's type mentions only binders
/// before it, and `None` when no such order exists. Each entry is a binder
/// with the binders its type mentions. The scope's own order is kept wherever
/// it holds: the binder of the lowest level that is ready goes next.
///
/// # Cost
///
/// At most one placement for each binder. Each looks through the whole table for
/// the first entry not yet placed whose needs are all placed, and tests
/// membership in `placed` by a linear search. For `n` binders and `m` mentions
/// in all, that is `n³ + m·n²` at worst. The table is not copied.
///
/// # Called by
///
/// [`closing`].
pub fn binder_order(mentions: &BTreeMap<Lvl, Vec<Lvl>>) -> Option<Vec<Lvl>> {
    let mut placed: Vec<Lvl> = Vec::with_capacity(mentions.len());
    while placed.len() < mentions.len() {
        let ready = mentions.iter().find(|(level, needs)| {
            !placed.contains(level) && needs.iter().all(|need| placed.contains(need))
        });
        placed.push(*ready?.0);
    }
    Some(placed)
}

/// The environment that reads every local as what a branch defined it to be,
/// with each definition itself read the same way. One round reads one more
/// layer of definitions. With it, the locals below `depth` that a
/// definition names, read off the terms of the first round.
fn unfolding_env(cx: &mut Cx, depth: Lvl) -> Result<(Env, BTreeSet<Lvl>), CoreError> {
    let defined: Vec<Lvl> = (0..depth.0)
        .map(Lvl)
        .filter(|level| cx.def(*level).is_some())
        .collect();
    // With no definition every local reads as itself.
    if defined.is_empty() {
        return Ok((fresh_env(depth), BTreeSet::new()));
    }
    let mut current: Vec<Value> = (0..depth.0)
        .map(|at| {
            cx.def(Lvl(at))
                .cloned()
                .unwrap_or_else(|| Value::var(Lvl(at)))
        })
        .collect();
    // A definition does not mention what it defines (`lang.md` 2.6), so a
    // chain of them is no longer than their number: that many rounds read
    // every layer. Once no definition names a defined local, a round reads
    // each one where every local it names is itself, and writes it back
    // as it was, so the rounds stop there. The first round writes each
    // definition as it stands, so what it names is read there.
    let mut named_by_defs: Option<BTreeSet<Lvl>> = None;
    for _ in 0..defined.len() {
        let mut written = Vec::with_capacity(defined.len());
        let mut deeper = false;
        let mut named_here = named_by_defs.is_none().then(BTreeSet::new);
        for &level in &defined {
            let Some(value) = current.get(level.0 as usize) else {
                continue;
            };
            let term = quote(cx, depth, value, QuoteMode::Folded)?;
            if let Some(named_here) = &mut named_here {
                let named = levels_named(cx, depth, term)?;
                deeper = deeper || named.iter().any(|named| defined.contains(named));
                named_here.extend(named);
            } else if !deeper {
                deeper = levels_named(cx, depth, term)?
                    .iter()
                    .any(|named| defined.contains(named));
            }
            written.push((level, term));
        }
        if let Some(named_here) = named_here {
            named_by_defs = Some(named_here);
        }
        if !deeper {
            break;
        }
        let env = env_of(&current);
        for (level, term) in written {
            let read = eval_at(cx, &env, term, 0)?;
            if let Some(slot) = current.get_mut(level.0 as usize) {
                *slot = read;
            }
        }
    }
    debug_assert!(
        read_as_written(cx, depth, &defined, &current),
        "a round past the last layer of definitions changed one"
    );
    Ok((env_of(&current), named_by_defs.unwrap_or_default()))
}

/// Whether one more round of [`unfolding_env`] writes every definition as
/// it is written now. The read is not counted as work of the definition,
/// and the terms it writes are taken back.
fn read_as_written(cx: &mut Cx, depth: Lvl, defined: &[Lvl], current: &[Value]) -> bool {
    let left = cx.work_left();
    let mark = cx.store().mark();
    let printed = |cx: &Cx, term: TermId| {
        let names = |name: Name| name.0.to_string();
        lus_core::print::print_term(cx.store(), cx.signature(), &names, term)
    };
    let env = env_of(current);
    let mut same = true;
    for level in defined {
        let Some(value) = current.get(level.0 as usize) else {
            continue;
        };
        let again = quote(cx, depth, value, QuoteMode::Folded).and_then(|term| {
            let read = eval_at(cx, &env, term, 0)?;
            Ok((term, quote(cx, depth, &read, QuoteMode::Folded)?))
        });
        // A read the limit of work cuts short says nothing.
        if let Ok((term, again)) = again
            && printed(cx, term) != printed(cx, again)
        {
            same = false;
            break;
        }
    }
    cx.set_work(left);
    cx.store_mut().rewind(mark);
    same
}

/// An environment of these values, the first at level 0.
fn env_of(values: &[Value]) -> Env {
    Env::empty().extend(values.iter().cloned())
}

/// How many facts the first ring of a goal holds: those that share the
/// rarest paths with it (`Decide::rings`). On `std/` eight decide most goals
/// a ring decides at all, and more cost more than they decide.
const RELEVANT: usize = 8;

/// A local read by the fields projected from it, outermost first: `t.v.fresh`
/// is the local `t` with the fields `v` then `fresh`, and a local read whole
/// has none.
type Path = (Lvl, Vec<u32>);

/// The paths by which a term at `depth` reads the locals it names: a chain
/// of projections down to a local is the one path it reads, and a local
/// read any other way, or in the scope of a metavariable, is read whole.
fn paths_named(cx: &Cx, depth: Lvl, term: TermId) -> Result<BTreeSet<Path>, CoreError> {
    let free = |ix: u32, under: u32| -> Option<Lvl> {
        let free = ix.checked_sub(under)?;
        depth.0.checked_sub(free.checked_add(1)?).map(Lvl)
    };
    let mut found = BTreeSet::new();
    let mut todo = vec![(term, 0u32)];
    let mut seen: lus_core::ids::IdSet<(TermId, u32)> = lus_core::ids::IdSet::default();
    while let Some((term, under)) = todo.pop() {
        if !seen.insert((term, under)) {
            continue;
        }
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        let mut fields = Vec::new();
        let mut base = node;
        while let Term::Proj(inner, field, _) = base {
            fields.push(field);
            base = cx.store().term(inner).ok_or(CoreError::BadId)?;
        }
        if !fields.is_empty()
            && let Term::Var(ix) = base
        {
            if let Some(level) = free(ix.0, under) {
                fields.reverse();
                found.insert((level, fields));
            }
            continue;
        }
        match node {
            Term::Var(ix) => {
                if let Some(level) = free(ix.0, under) {
                    found.insert((level, Vec::new()));
                }
            }
            Term::Meta(meta) => {
                for level in cx.metas().kept(meta).iter() {
                    if level.0 < depth.0 {
                        found.insert((*level, Vec::new()));
                    }
                }
            }
            _ => {}
        }
        lus_core::children::each_child(cx.store(), cx.signature(), node, &mut |child| {
            todo.push((child.term, under.saturating_add(child.binders)));
        })?;
    }
    Ok(found)
}

/// The path a term at `depth` is, when it is a local or a chain of
/// projections down to one.
fn path_of(cx: &Cx, depth: Lvl, term: TermId) -> Result<Option<Path>, CoreError> {
    let mut fields = Vec::new();
    let mut at = cx.store().term(term).ok_or(CoreError::BadId)?;
    while let Term::Proj(inner, field, _) = at {
        fields.push(field);
        at = cx.store().term(inner).ok_or(CoreError::BadId)?;
    }
    let Term::Var(ix) = at else {
        return Ok(None);
    };
    let Some(level) = depth.0.checked_sub(ix.0.saturating_add(1)) else {
        return Ok(None);
    };
    fields.reverse();
    Ok(Some((Lvl(level), fields)))
}

/// `path` with each local that is defined as a path read as that path, as
/// many times as a definition names another.
fn through_aliases(aliases: &BTreeMap<Lvl, Path>, mut path: Path) -> Path {
    for _ in 0..crate::path::MAX_PATH {
        let Some((root, fields)) = aliases.get(&path.0) else {
            break;
        };
        let mut whole = fields.clone();
        whole.extend_from_slice(&path.1);
        path = (*root, whole);
    }
    path
}

/// Which of the facts, whose paths are `of_facts`, are the [`RELEVANT`] ones
/// that share the rarest paths with the goal. A path weighs the logarithm of
/// how many facts there are over how many name it, as the weight of a word
/// in a search of text, and a fact weighs the sum of its paths that meet one
/// of the goal. Facts that weigh nothing are left out; ties keep the order
/// of the scope. With no more facts than [`RELEVANT`] there is no choice to
/// make, and none is kept. The weights are integers, so that every machine
/// keeps the same facts and decides the same goals.
fn relevant_facts(
    of_facts: &[BTreeSet<Path>],
    goal: &BTreeSet<Path>,
    meet: impl Fn(&Path, &Path) -> bool,
) -> Vec<bool> {
    if of_facts.len() <= RELEVANT {
        return vec![false; of_facts.len()];
    }
    let total = log2_fixed(of_facts.len());
    let mut counts: BTreeMap<&Path, usize> = BTreeMap::new();
    for named in of_facts {
        for path in named {
            *counts.entry(path).or_default() += 1;
        }
    }
    let mut weighed: Vec<(u64, usize)> = of_facts
        .iter()
        .enumerate()
        .map(|(at, named)| {
            let weight = named
                .iter()
                .filter(|path| goal.iter().any(|other| meet(path, other)))
                .map(|path| {
                    total.saturating_sub(log2_fixed(counts.get(path).copied().unwrap_or(1)))
                })
                .fold(0u64, u64::saturating_add);
            (weight, at)
        })
        .filter(|(weight, _)| *weight > 0)
        .collect();
    weighed.sort_by(|one, two| two.0.cmp(&one.0).then(one.1.cmp(&two.1)));
    let mut keep = vec![false; of_facts.len()];
    for (_, at) in weighed.into_iter().take(RELEVANT) {
        keep[at] = true;
    }
    keep
}

/// How many bits after the point [`log2_fixed`] gives.
const LOG_BITS: u32 = 16;

/// `log2(count)` with [`LOG_BITS`] bits after the point, by integers alone:
/// the whole part is the place of the top bit, and each bit after the point
/// is read off by squaring what is left. A count of zero is read as one.
fn log2_fixed(count: usize) -> u64 {
    let count = u64::try_from(count).unwrap_or(u64::MAX).max(1);
    let whole = count.ilog2();
    // What is left, in [1, 2) with 32 bits after the point.
    let mut left = (u128::from(count) << 32) >> whole;
    let mut fraction = 0u64;
    for bit in (0..LOG_BITS).rev() {
        left = (left * left) >> 32;
        if left >= 2 << 32 {
            left >>= 1;
            fraction |= 1 << bit;
        }
    }
    (u64::from(whole) << LOG_BITS) | fraction
}

/// The levels a term at `depth` names, from the indices it names them by.
fn levels_named(cx: &Cx, depth: Lvl, term: TermId) -> Result<BTreeSet<Lvl>, CoreError> {
    Ok(variables_named(cx, term, depth)?
        .into_iter()
        .filter_map(|ix| depth.0.checked_sub(ix.saturating_add(1)).map(Lvl))
        .collect())
}

/// The locals among the open ones of `read` that a term at `depth`, as
/// [`unfolded`] writes it, mentions. A local is mentioned when reading the
/// term with that one local moved out of the scope cannot be written back.
fn mentioned(
    cx: &mut Cx,
    depth: Lvl,
    term: TermId,
    read: &Unfolded,
) -> Result<Vec<Lvl>, CoreError> {
    let found = mentioned_at_once(cx, depth, term, read)?;
    // The check writes terms, so it runs on every call: a run makes the
    // same terms whatever ran before it in the same thread. It reads the
    // term once for each local, so a scope the reading at once takes may be
    // deeper than it goes, and a check that meets that limit says nothing.
    debug_assert!(
        match mentioned_by_each(cx, depth, term, &read.open) {
            Ok(each) => each == found,
            Err(error) => error == CoreError::TooDeep,
        },
        "the locals a term mentions are not the ones each read finds"
    );
    Ok(found)
}

/// The same, read once for every local where that gives the same answer.
///
/// Evaluation looks a local up and computes the same on any variable that
/// has no definition: so the term read with every local as itself and
/// written back names a local exactly when reading it with that local moved
/// out cannot be written back. The term was written back from a reading
/// already, and reads back as itself, so it is the locals it names that it
/// mentions. Where the reading reaches a local a branch
/// defined, the definition is read in its place, and a local the definition
/// names shows there, though moving that local out of the scope does not
/// move it out of the definition. So when the term names a defined local,
/// or a definition stands past `depth` where the term opens its own
/// binders, each local a definition names is read alone.
///
/// A local moved out of the scope is no variable of the program either, so
/// a call given it may be a term where it was none (rule 6 of `lang.md`
/// 1.3). A call that stays folded names the local both ways; one that
/// stands for a binding that gives a new value may name it here alone, and
/// then the goal is closed over one more local than it needs.
fn mentioned_at_once(
    cx: &mut Cx,
    depth: Lvl,
    term: TermId,
    read: &Unfolded,
) -> Result<Vec<Lvl>, CoreError> {
    if read.open.is_empty() {
        return Ok(Vec::new());
    }
    let named = levels_named(cx, depth, term)?;
    let reaches_a_def = cx
        .defs_in_force()
        .any(|(level, _)| level.0 >= depth.0 || named.contains(&level));
    let alone: Vec<Lvl> = match reaches_a_def {
        true => read
            .open
            .iter()
            .copied()
            .filter(|level| read.named_by_defs.borrow().contains(level))
            .collect(),
        false => Vec::new(),
    };
    let alone = match alone.is_empty() {
        true => Vec::new(),
        false => mentioned_by_each(cx, depth, term, &alone)?,
    };
    Ok(read
        .open
        .iter()
        .copied()
        .filter(
            |level| match reaches_a_def && read.named_by_defs.borrow().contains(level) {
                true => alone.contains(level),
                false => named.contains(level),
            },
        )
        .collect())
}

/// The same, read once for each local the term names and once for all the
/// others.
fn mentioned_by_each(
    cx: &mut Cx,
    depth: Lvl,
    term: TermId,
    open: &[Lvl],
) -> Result<Vec<Lvl>, CoreError> {
    // A local the term does not name is never looked up, so reading the
    // term gives one answer for all of those: it is asked once for them,
    // and once for each local the term names.
    let named: Option<Vec<Lvl>> = match variables_named(cx, term, depth) {
        Ok(found) => Some(
            found
                .into_iter()
                .filter_map(|ix| depth.0.checked_sub(ix.saturating_add(1)).map(Lvl))
                .collect(),
        ),
        Err(_) => None,
    };
    let mut others: Option<bool> = None;
    let mut found = Vec::new();
    for &level in open {
        let is_named = named.as_ref().is_none_or(|named| named.contains(&level));
        let mentions = match (is_named, others) {
            (false, Some(known)) => known,
            _ => {
                let mentions = mentions_one(cx, depth, term, level)?;
                if !is_named {
                    others = Some(mentions);
                }
                mentions
            }
        };
        if mentions {
            found.push(level);
        }
    }
    Ok(found)
}

/// Whether reading a term at `depth` with one local moved out of the scope
/// cannot be written back.
fn mentions_one(cx: &mut Cx, depth: Lvl, term: TermId, level: Lvl) -> Result<bool, CoreError> {
    // A level no scope reaches, so that it is never taken for a binder the
    // value opens itself.
    let away = Value::var(Lvl(1 << 30));
    let mut values: Vec<Value> = (0..depth.0).map(|at| Value::var(Lvl(at))).collect();
    if let Some(slot) = values.get_mut(level.0 as usize) {
        *slot = away;
    }
    let moved = eval_at(cx, &env_of(&values), term, 0)?;
    match lus_core::quote::quotable(cx, depth, &moved) {
        Ok(()) => Ok(false),
        Err(CoreError::BadId) => Ok(true),
        Err(error) => Err(error),
    }
}

/// A value at `at`, at or past the depth of the scope, read with every
/// definition it reaches unfolded and written again at that depth. The
/// binders past the scope are the parameters of a goal, which no branch
/// defines.
///
/// # Cost
///
/// A quote and a zonk of the value, an evaluation under the definitions
/// reached and a second quote, besides what [`reach`] unfolds for the first
/// time.
///
/// # Called by
///
/// [`closing`].
fn unfolded(cx: &mut Cx, at: Lvl, read: &Unfolded, value: &Value) -> Result<TermId, CoreError> {
    let term = quote(cx, at, value, QuoteMode::Folded)?;
    let term = zonk(cx, at, term)?;
    reach(cx, at, read, term)?;
    let env = (read.depth.0..at.0).fold(read.unfold.borrow().clone(), |env, level| {
        env.push(Value::var(Lvl(level)))
    });
    let moved = eval_at(cx, &env, term, 0)?;
    quote(cx, at, &moved, QuoteMode::Folded)
}

/// What closing reads of the scope at `depth`, with no definition reached
/// yet.
///
/// # Cost
///
/// One look at each definition in force and one value for each binder.
///
/// # Called by
///
/// [`closing`].
fn unfolding(cx: &Cx, depth: Lvl) -> Unfolded {
    let defs = cx.defs_below(depth);
    let current: Vec<Value> = (0..depth.0).map(|at| Value::var(Lvl(at))).collect();
    let open = (0..depth.0)
        .map(Lvl)
        .filter(|level| !defs.contains_key(level))
        .collect();
    Unfolded {
        depth,
        defs,
        unfold: RefCell::new(env_of(&current)),
        current: RefCell::new(current),
        reached: RefCell::new(BTreeSet::new()),
        open,
        named_by_defs: RefCell::new(BTreeSet::new()),
        proofs: RefCell::new(BTreeMap::new()),
        types: RefCell::new(BTreeMap::new()),
    }
}

/// Unfolds each definition the term, written at `at` with no solved unknown
/// in it, names, and the definitions those name in turn, each after the
/// ones it names. A definition does not mention what it defines (`lang.md`
/// 2.6); where the definitions still name each other in a ring, every one
/// is unfolded as [`unfolding_env`] reads them all.
///
/// # Cost
///
/// One walk of the term, then for each definition reached for the first
/// time a quote, a zonk, a walk, an evaluation and one environment of the
/// scope. A definition reached before costs a lookup.
///
/// # Called by
///
/// [`unfolded`].
fn reach(cx: &mut Cx, at: Lvl, read: &Unfolded, term: TermId) -> Result<(), CoreError> {
    if read.defs.len() == read.reached.borrow().len() {
        return Ok(());
    }
    let named = levels_named(cx, at, term)?;
    let mut path = BTreeSet::new();
    for level in named {
        if read.defs.contains_key(&level) && !visit(cx, read, level, &mut path)? {
            let (env, named_by_defs) = unfolding_env(cx, read.depth)?;
            *read.unfold.borrow_mut() = env;
            *read.named_by_defs.borrow_mut() = named_by_defs;
            *read.reached.borrow_mut() = read.defs.keys().copied().collect();
            return Ok(());
        }
    }
    Ok(())
}

/// Unfolds the definition of `level` after those it names. False where the
/// definitions it reaches name each other in a ring, or go deeper than the
/// checker reads.
///
/// # Cost
///
/// For each definition reached for the first time: a quote, a zonk, a walk,
/// an evaluation and one environment of the scope.
///
/// # Called by
///
/// [`reach`], and itself for the definitions a definition names.
fn visit(
    cx: &mut Cx,
    read: &Unfolded,
    level: Lvl,
    path: &mut BTreeSet<Lvl>,
) -> Result<bool, CoreError> {
    if read.reached.borrow().contains(&level) {
        return Ok(true);
    }
    if !path.insert(level) || path.len() > lus_core::error::MAX_DEPTH as usize {
        return Ok(false);
    }
    let Some(value) = read.defs.get(&level).cloned() else {
        return Ok(true);
    };
    let depth = read.depth;
    let term = quote(cx, depth, &value, QuoteMode::Folded)?;
    let term = zonk(cx, depth, term)?;
    let named = levels_named(cx, depth, term)?;
    read.named_by_defs
        .borrow_mut()
        .extend(named.iter().copied());
    for one in named {
        if read.defs.contains_key(&one) && !visit(cx, read, one, path)? {
            return Ok(false);
        }
    }
    let env = read.unfold.borrow().clone();
    let unfolded = eval_at(cx, &env, term, 0)?;
    {
        let mut current = read.current.borrow_mut();
        if let Some(slot) = current.get_mut(level.0 as usize) {
            *slot = unfolded;
        }
        *read.unfold.borrow_mut() = env_of(&current);
    }
    read.reached.borrow_mut().insert(level);
    path.remove(&level);
    Ok(true)
}

/// The goal of a hole closed over the locals it reads (`lang.md` section 3),
/// and `None` when it cannot be written so.
///
/// The goal and the proofs it reads are written with every definition
/// unfolded, so a defined name is no binder. The binders are the locals they
/// mention, and those that the types of the binders kept mention in turn, in
/// the order of the scope where each type mentions only earlier binders and
/// otherwise in an order that holds. A definition of a branch comes from a
/// unification that checks that it does not mention what it defines, so such
/// an order exists (`lang.md` 2.6).
///
/// A goal of function type is decided under its own parameters (`lang.md`
/// section 3), and a proof the certificate numbers may be one of them. The
/// parameters stand past `depth`, and no branch defines one. A proof that
/// names one is written under the kept locals and then the parameters, and
/// any other under the kept locals alone, as each is where no branch defined
/// a name.
/// The first unknown a goal closed over `arity` binders reads: one in the
/// goal itself, or in the type of a binder the goal mentions, or of one
/// that such a type mentions in turn. The type of a binder nothing reads
/// does not hold the goal back, and a hypothesis that mentions an unknown
/// is set aside where it is read. The measures still searched are no such
/// unknown: the fuel holds one in its type, and says nothing a goal reads
/// (`lang.md` 2.14).
fn unknown_read(
    cx: &Cx,
    closed: TermId,
    arity: u32,
    measures: &[MetaId],
) -> Result<Option<MetaId>, CoreError> {
    let (types, goal) = match (arity, cx.store().term(closed)) {
        (0, _) => (Vec::new(), closed),
        (_, Some(Term::Pi(telescope, body, _))) => {
            let binders = cx.store().telescope(telescope).ok_or(CoreError::BadId)?;
            (binders.iter().map(|binder| binder.ty).collect(), body)
        }
        _ => return Ok(has_unsolved_meta(cx, closed)),
    };
    if let Some(unknown) = has_unsolved_meta(cx, goal) {
        return Ok(Some(unknown));
    }
    let depth = u32::try_from(types.len()).unwrap_or(u32::MAX);
    let level_of = |under: u32, ix: u32| under.checked_sub(ix.saturating_add(1));
    let mut todo: Vec<u32> = variables_named(cx, goal, Lvl(depth))?
        .into_iter()
        .filter_map(|ix| level_of(depth, ix))
        .collect();

    let mut read = BTreeSet::new();
    while let Some(level) = todo.pop() {
        if !read.insert(level) {
            continue;
        }
        let Some(&ty) = types.get(level as usize) else {
            continue;
        };
        if let Some(unknown) = has_unsolved_meta(cx, ty) {
            if measures.contains(&unknown) {
                continue;
            }
            return Ok(Some(unknown));
        }
        todo.extend(
            variables_named(cx, ty, Lvl(level))?
                .into_iter()
                .filter_map(|ix| level_of(level, ix)),
        );
    }
    Ok(None)
}

/// Whether a term is a variable, or fields of one: its type is the one its
/// binder declares.
fn is_a_path(cx: &Cx, term: TermId) -> bool {
    let mut at = term;
    for _ in 0..lus_core::error::MAX_DEPTH {
        match cx.store().term(at) {
            Some(Term::Var(_)) => return true,
            Some(Term::Proj(base, ..)) => at = base,
            _ => return false,
        }
    }
    false
}

fn closing(
    cx: &mut Cx,
    scope: &Scope,
    depth: Lvl,
    goal: &Value,
    hypotheses: &[TermId],
    given: &[Value],
) -> Result<Option<Closing>, CoreError> {
    let _prof = crate::prof::timer("closing");
    // The definitions of the branches, the proofs of the scope and the types
    // of its binders are the same for every goal closed at this depth, so
    // each is read once.
    let kept = scope.unfolded.borrow().get(&depth).cloned();
    let read = match kept {
        Some(read) => read,
        None => {
            let read = Rc::new(unfolding(cx, depth));
            scope.unfolded.borrow_mut().insert(depth, read.clone());
            read
        }
    };
    let goal_term = unfolded(cx, depth, &read, goal)?;
    // The parameters of the goal, which a proof may name, stay as they are.
    let inner = Lvl(scope.depth.0.max(depth.0));
    let mut proofs = Vec::with_capacity(hypotheses.len());
    let mut waiting = mentioned(cx, depth, goal_term, &read)?;
    for &term in hypotheses {
        let known = read.proofs.borrow().get(&term).cloned();
        if let Some((written, names_parameter, mentions)) = known {
            waiting.extend(mentions);
            proofs.push((written, names_parameter));
            continue;
        }
        let held = scope.facts.iter().take(scope.held);
        let (proof, declared) = match held.into_iter().find(|fact| fact.term == term) {
            Some(fact) => (fact.value.clone(), Some(fact.ty.clone())),
            None => match value_of(cx, scope.arity, term) {
                Some(value) => (value, None),
                None => return Ok(None),
            },
        };
        // A proof that cannot be written under the locals alone names a
        // parameter of the goal.
        let (written, names_parameter) = match unfolded(cx, depth, &read, &proof) {
            Ok(term) => (term, false),
            Err(CoreError::BadId) if inner.0 > depth.0 => {
                (unfolded(cx, inner, &read, &proof)?, true)
            }
            Err(error) => return Err(error),
        };
        let at = if names_parameter { inner } else { depth };
        // The type a proof is held at below is not read where the proof is,
        // so the proof mentions what its value does.
        let mentions = mentioned(cx, at, written, &read)?;
        // A proof that a binding of a block defined is its value, and is
        // read by the type the binding declares: the term holds the value
        // under that type (`lang.md` section 3, "The locals").
        let written = match declared {
            Some(ty) if !is_a_path(cx, written) => {
                let ty = unfolded(cx, at, &read, &ty)?;
                let body = cx.store_mut().add(Term::Var(Ix(0)), Origin::CHECKER);
                let id = cx.store_mut().add_let(LetData {
                    name: NO_NAME,
                    ty,
                    written: Written::None,
                    value: written,
                    body,
                });
                cx.store_mut().add(Term::Let(id), Origin::CHECKER)
            }
            _ => written,
        };
        waiting.extend(mentions.iter().copied());
        read.proofs
            .borrow_mut()
            .insert(term, (written, names_parameter, mentions));
        proofs.push((written, names_parameter));
    }
    // A proof the checker wrote is written as a proof of the scope is.
    for proof in given {
        let (written, names_parameter) = match unfolded(cx, depth, &read, proof) {
            Ok(term) => (term, false),
            Err(CoreError::BadId) if inner.0 > depth.0 => {
                (unfolded(cx, inner, &read, proof)?, true)
            }
            Err(error) => return Err(error),
        };
        let at = if names_parameter { inner } else { depth };
        waiting.extend(mentioned(cx, at, written, &read)?);
        proofs.push((written, names_parameter));
    }
    // What each binder kept needs, found from the goal and the proofs and then
    // from the types of what they found.
    let mut needs: BTreeMap<Lvl, Vec<Lvl>> = BTreeMap::new();
    let mut types: BTreeMap<Lvl, TermId> = BTreeMap::new();
    while let Some(level) = waiting.pop() {
        if needs.contains_key(&level) {
            continue;
        }
        let known = read.types.borrow().get(&level).cloned();
        let (ty, mentions) = match known {
            Some(known) => known,
            None => {
                let ty = scope
                    .types
                    .get(level.0 as usize)
                    .ok_or(CoreError::BadId)?
                    .clone();
                let ty = unfolded(cx, depth, &read, &ty)?;
                let mentions = mentioned(cx, depth, ty, &read)?;
                read.types
                    .borrow_mut()
                    .insert(level, (ty, mentions.clone()));
                (ty, mentions)
            }
        };
        waiting.extend(mentions.iter().copied());
        types.insert(level, ty);
        needs.insert(level, mentions);
    }
    let Some(kept) = binder_order(&needs) else {
        return Ok(None);
    };
    // The kept locals are numbered again from zero, and so are the locals
    // the branches defined. Read under those definitions, a kept local would
    // take what a branch said of the local that had its new number, and so
    // would a field of a tuple type opened there (`lang.md` 2.6). Every
    // definition is unfolded already, so the terms are moved with none in
    // force.
    let moving = Moving {
        depth,
        inner,
        types: &types,
        goal: goal_term,
        proofs: &proofs,
    };
    let held = cx.swap_defs(SavedDefs::default());
    let moved = moved_onto(cx, scope, &kept, &moving);
    cx.swap_defs(held);
    let (goal, mut written) = moved?;
    let given = written.split_off(hypotheses.len());
    Ok(Some(Closing {
        goal,
        hypotheses: written,
        given,
        kept,
    }))
}

/// What `closing` moves onto the kept locals: each written at `depth`, or at
/// `inner` for a proof that names a parameter of the goal.
struct Moving<'a> {
    depth: Lvl,
    inner: Lvl,
    types: &'a BTreeMap<Lvl, TermId>,
    goal: TermId,
    proofs: &'a [(TermId, bool)],
}

/// The closed goal over the kept locals and the proofs under them. The
/// caller puts every definition of a branch away first.
fn moved_onto(
    cx: &mut Cx,
    scope: &Scope,
    kept: &[Lvl],
    moving: &Moving,
) -> Result<(TermId, Vec<TermId>), CoreError> {
    let Moving {
        depth,
        inner,
        types,
        goal: goal_term,
        proofs,
    } = *moving;
    // Each term is read again with the locals kept at the places they now
    // have; the others are never mentioned.
    let mut places: Vec<Value> = (0..depth.0).map(|_| Value::var(Lvl(0))).collect();
    for (place, level) in kept.iter().enumerate() {
        if let Some(slot) = places.get_mut(level.0 as usize) {
            *slot = Value::var(Lvl(u32::try_from(place).unwrap_or(u32::MAX)));
        }
    }
    let places = env_of(&places);
    let mut binders = Vec::with_capacity(kept.len());
    for (place, level) in kept.iter().enumerate() {
        let ty = types.get(level).copied().ok_or(CoreError::BadId)?;
        let here = Lvl(u32::try_from(place).unwrap_or(u32::MAX));
        let moved = eval_at(cx, &places, ty, 0)?;
        let ty = quote(cx, here, &moved, QuoteMode::Folded)?;
        binders.push(binder_of(scope, level.0, ty));
    }
    let under = Lvl(u32::try_from(kept.len()).unwrap_or(u32::MAX));
    let moved = eval_at(cx, &places, goal_term, 0)?;
    let goal = quote(cx, under, &moved, QuoteMode::Folded)?;
    let places_inner = (depth.0..inner.0).fold(places.clone(), |env, at| {
        env.push(Value::var(Lvl(under
            .0
            .saturating_add(at.saturating_sub(depth.0)))))
    });
    let under_inner = Lvl(under.0.saturating_add(inner.0.saturating_sub(depth.0)));
    let mut written = Vec::with_capacity(proofs.len());
    for &(proof, names_parameter) in proofs {
        let (places, under) = match names_parameter {
            true => (&places_inner, under_inner),
            false => (&places, under),
        };
        // A proof held under its declared type is moved part by part: the
        // binding is transparent, and moving it whole would unfold it.
        if let Some(Term::Let(id)) = cx.store().term(proof) {
            let data = cx.store().let_data(id).ok_or(CoreError::BadId)?;
            let ty = eval_at(cx, places, data.ty, 0)?;
            let ty = quote(cx, under, &ty, QuoteMode::Folded)?;
            let value = eval_at(cx, places, data.value, 0)?;
            let value = quote(cx, under, &value, QuoteMode::Folded)?;
            let id = cx.store_mut().add_let(LetData { ty, value, ..data });
            written.push(cx.store_mut().add(Term::Let(id), Origin::CHECKER));
            continue;
        }
        let moved = eval_at(cx, places, proof, 0)?;
        written.push(quote(cx, under, &moved, QuoteMode::Folded)?);
    }
    let goal = if binders.is_empty() {
        goal
    } else {
        pi_over(cx, &binders, goal)
    };
    Ok((goal, written))
}

/// A decided hole as a term of a scope, applied to the locals its closed goal
/// was made over.
fn decided_kept(
    cx: &mut Cx,
    closing: &Closing,
    evidence: Evidence,
    depth: Lvl,
) -> Result<TermId, CoreError> {
    let id = add_decided(cx, closing.goal, &closing.hypotheses, evidence);
    let head = cx.store_mut().add(Term::Decided(id), Origin::CHECKER);
    if closing.kept.is_empty() {
        return Ok(head);
    }
    let mut args = Vec::with_capacity(closing.kept.len());
    for level in &closing.kept {
        let Some(ix) = level.to_index(depth) else {
            return Err(CoreError::BadId);
        };
        args.push(cx.store_mut().add(Term::Var(ix), Origin::CHECKER));
    }
    let range = cx.store_mut().add_terms(&args);
    Ok(cx.store_mut().add(Term::App(head, range), Origin::CHECKER))
}

/// The value a metavariable of a decided hole takes, over the scope of the
/// hole. It is a function of every binder of the metavariable that applies
/// the decided hole to the locals it reads alone (`lang.md` section 3).
fn decided_meta(
    cx: &mut Cx,
    scope: &Scope,
    closed: TermId,
    terms: &[TermId],
    evidence: Evidence,
) -> Result<Value, CoreError> {
    let _prof = crate::prof::timer("decided_meta");
    let Some(closing) = closing(cx, scope, scope.arity, &scope.written, terms, &[])? else {
        return decided_value(cx, closed, terms, evidence);
    };
    decided_closed(cx, scope, &closing, evidence)
}

/// As [`decided_meta`], with a proof the checker wrote, a value under the
/// binders of the goal, closed as the hypotheses are: the evidence itself.
fn decided_given(
    cx: &mut Cx,
    scope: &Scope,
    closed: TermId,
    terms: &[TermId],
    proof: &Value,
) -> Result<Value, CoreError> {
    let closing = closing(
        cx,
        scope,
        scope.arity,
        &scope.written,
        terms,
        std::slice::from_ref(proof),
    )?;
    let Some(mut closing) = closing else {
        let term = quote(cx, scope.depth, proof, QuoteMode::Folded)?;
        return decided_value(cx, closed, terms, Evidence::Term(term));
    };
    let written = closing.given.pop().ok_or(CoreError::Malformed)?;
    decided_closed(cx, scope, &closing, Evidence::Term(written))
}

/// The value a metavariable of a decided hole takes, once its goal and its
/// proofs are closed over the locals they read.
fn decided_closed(
    cx: &mut Cx,
    scope: &Scope,
    closing: &Closing,
    evidence: Evidence,
) -> Result<Value, CoreError> {
    let body = decided_kept(cx, closing, evidence, scope.arity)?;
    // Under no binder the metavariable is the term itself.
    if scope.arity.0 == 0 {
        return eval_at(cx, &Env::empty(), body, 0);
    }
    // The body applies a decided hole to locals, and its proof was closed
    // when the hole was written: there is no `cong` or `cast` left to close.
    let binders = scope_binders(cx, scope, scope.arity)?;
    let telescope = cx.store_mut().add_telescope(&binders);
    let function = cx
        .store_mut()
        .add(Term::Lam(telescope, body), Origin::CHECKER);
    eval_at(cx, &Env::empty(), function, 0)
}

/// A decided hole of `goal`, a goal of the scope, as a term under the
/// binders of the hole's metavariable: the `Decided` applied to the locals
/// it reads.
fn decided_body(
    cx: &mut Cx,
    scope: &Scope,
    goal: &Value,
    terms: &[TermId],
    evidence: Evidence,
) -> Result<TermId, CoreError> {
    match closing(cx, scope, scope.arity, goal, terms, &[])? {
        Some(closing) => decided_kept(cx, &closing, evidence, scope.arity),
        None => {
            let closed = closed_goal(cx, scope, goal)?;
            decided_term(cx, closed, terms, evidence, scope.arity)
        }
    }
}

/// The constructor `ctor` of `Lex` at the six arguments of its goal and with
/// `fields`, as a term under the binders of the hole (`lang.md` 2.8).
fn lex_term(
    cx: &mut Cx,
    scope: &Scope,
    ctor: CtorId,
    args: &[Value; 6],
    fields: &[TermId],
) -> Result<TermId, CoreError> {
    let mut terms = Vec::with_capacity(args.len() + fields.len());
    for arg in args {
        terms.push(quote(cx, scope.arity, arg, QuoteMode::Folded)?);
    }
    terms.extend_from_slice(fields);
    let head = cx.store_mut().add(Term::Ctor(ctor), Origin::CHECKER);
    let range = cx.store_mut().add_terms(&terms);
    Ok(cx.store_mut().add(Term::App(head, range), Origin::CHECKER))
}

/// The value a metavariable takes whose proof is `body`, a term under its
/// binders: the function of them that gives `body`.
fn meta_of_body(cx: &mut Cx, scope: &Scope, body: TermId) -> Result<Value, CoreError> {
    if scope.arity.0 == 0 {
        return eval_at(cx, &Env::empty(), body, 0);
    }
    let binders = scope_binders(cx, scope, scope.arity)?;
    let telescope = cx.store_mut().add_telescope(&binders);
    let function = cx
        .store_mut()
        .add(Term::Lam(telescope, body), Origin::CHECKER);
    eval_at(cx, &Env::empty(), function, 0)
}

/// The value a metavariable of a decided hole takes: the `Decided` term with
/// its goal, the hypotheses it read and its evidence.
fn decided_value(
    cx: &mut Cx,
    goal: TermId,
    hypotheses: &[TermId],
    evidence: Evidence,
) -> Result<Value, CoreError> {
    let id = add_decided(cx, goal, hypotheses, evidence);
    let term = cx.store_mut().add(Term::Decided(id), Origin::CHECKER);
    eval_at(cx, &Env::empty(), term, 0)
}

/// A decided hole as a term of a scope: the `Decided` applied to the binders
/// its goal stands under.
fn decided_term(
    cx: &mut Cx,
    goal: TermId,
    hypotheses: &[TermId],
    evidence: Evidence,
    depth: Lvl,
) -> Result<TermId, CoreError> {
    let id = add_decided(cx, goal, hypotheses, evidence);
    let head = cx.store_mut().add(Term::Decided(id), Origin::CHECKER);
    if depth.0 == 0 {
        return Ok(head);
    }
    let mut args = Vec::with_capacity(depth.0 as usize);
    for at in 0..depth.0 {
        let Some(ix) = Lvl(at).to_index(depth) else {
            return Err(CoreError::BadId);
        };
        args.push(cx.store_mut().add(Term::Var(ix), Origin::CHECKER));
    }
    let range = cx.store_mut().add_terms(&args);
    Ok(cx.store_mut().add(Term::App(head, range), Origin::CHECKER))
}

/// Writes one decided hole into the store.
fn add_decided(cx: &mut Cx, goal: TermId, hypotheses: &[TermId], evidence: Evidence) -> DecidedId {
    let evidence = match evidence {
        Evidence::Term(proof) => Evidence::Term(closed_evidence(cx, goal, proof)),
        other => other,
    };
    let certificate = cx.store_mut().add_evidence(evidence);
    let hypotheses = cx.store_mut().add_terms(hypotheses);
    cx.store_mut().add_decided(DecidedData {
        goal,
        hypotheses,
        certificate: Some(certificate),
    })
}

/// A proof of a goal, with each `cong` and `cast` of its chain closed over
/// what its function would capture of the binders of the goal
/// (`lang.md` 2.5 and 3.4). A proof that cannot be read so stays as it was.
fn closed_evidence(cx: &mut Cx, goal: TermId, proof: TermId) -> TermId {
    match cx.store().term(goal) {
        Some(Term::Pi(telescope, _, _)) => closed_under(cx, telescope, proof),
        _ => proof,
    }
}

/// A proof under the binders of `telescope`, closed as [`closed_evidence`]
/// says.
fn closed_under(cx: &mut Cx, telescope: lus_core::ids::TelescopeId, proof: TermId) -> TermId {
    let Ok(scope) = lus_decide::closed::Scope::of_telescope(cx, telescope, NO_NAME) else {
        return proof;
    };
    let mut levels = LevelGraph::new();
    lus_decide::closed::closed_proof(cx, &mut levels, &scope, proof).unwrap_or(proof)
}

/// The same under the binders of the metavariable of a scope, whose types
/// the scope holds at their own levels already.
fn closed_under_scope(cx: &mut Cx, scope: &Scope, proof: TermId) -> TermId {
    let arity = scope.arity.0 as usize;
    let types: Vec<Value> = scope.types.iter().take(arity).cloned().collect();
    let names: Vec<Name> = scope.names.iter().take(arity).copied().collect();
    let closed = lus_decide::closed::Scope::of_binders(types, names, NO_NAME);
    let mut levels = LevelGraph::new();
    lus_decide::closed::closed_proof(cx, &mut levels, &closed, proof).unwrap_or(proof)
}

/// True when a site and a metavariable stand in one scope, so that what the
/// site read there can be read here.
///
/// The metavariable that survived may not be the one the `_` made:
/// unification solves the later of two with the earlier, so a meta a call
/// made for a binder may be what is left. The two scopes are one when that
/// earlier meta takes the very binders the site's meta takes, each at its own
/// place; the hypotheses and the refinements the site holds are written of
/// those binders and stand as they are.
fn same_scope(cx: &Cx, site: &HoleSite, meta: MetaId, arity: u32) -> bool {
    if site.arity != Lvl(arity) {
        return false;
    }
    let Some(made) = site.meta else {
        return false;
    };
    if made == meta {
        return true;
    }
    let Ok(Value::Flex(found, spine)) = force(cx, Value::Flex(made, Spine::new())) else {
        return false;
    };
    if found != meta {
        return false;
    }
    // Each meta reads the levels of its scope a solution may name, so the
    // two take the same binders when those levels are the same.
    let binders = cx.metas().kept(made);
    match spine.as_slice() {
        [] => *cx.metas().kept(meta) == *binders,
        [Elim::Scope(args)] => {
            args.len() == binders.len()
                && args.iter().zip(binders.iter()).all(|(value, at)| {
                    matches!(value, Value::Rigid(Head::Var(level), rest)
                        if rest.is_empty() && level == at)
                })
        }
        _ => false,
    }
}

/// True when this metavariable, applied to the context it is a function of,
/// is that one. A meta stands for a function, so it has to be applied before
/// its head can be seen.
fn resolves_to_meta(cx: &Cx, site: MetaId, meta: MetaId) -> bool {
    if site == meta {
        return true;
    }
    matches!(
        force(cx, Value::Flex(site, Spine::new())),
        Ok(Value::Flex(found, _)) if found == meta
    )
}

/// A goal taken apart: the locals it stands under, the type of each of them,
/// the type the hole itself has, and which procedure decides it.
struct Parts {
    /// The names of the locals, outermost first.
    names: Vec<Name>,
    /// The mark each local carries, in the same order.
    marks: Vec<Mark>,
    /// The type of each binder, under the binders before it.
    types: Vec<TermId>,
    /// What the hole has to prove, under all of them.
    result: TermId,
    /// The binders of the metavariable, when it has any.
    telescope: Option<lus_core::ids::TelescopeId>,
    /// Which procedure decides it.
    kind: GoalKind,
}

/// The locals of a goal, the type the hole itself has, and which procedure
/// decides it. `None` when no hole of this type is decided at all.
///
/// A metavariable is a function of the locals it stood under, so its type is a
/// `Pi` over them, `locals` of them, and only those are peeled. What is left is
/// the type the `_` was written at. A `_` whose own type is a function type to
/// a proposition is decided under its parameters (`lang.md` section 3), and
/// those parameters stay in the goal: `flat: function (shares: Nat) ->
/// NoSize(..)` is one proof for every `shares`, and the goal a reader has to
/// read is that whole function type, with the name of every variable it speaks
/// of in it.
fn parts_of_goal(cx: &Cx, goal: TermId, locals: u32) -> Result<Option<Parts>, CoreError> {
    let mut names: Vec<Name> = Vec::new();
    let mut marks: Vec<Mark> = Vec::new();
    let mut types: Vec<TermId> = Vec::new();
    let mut telescope = None;
    let mut result = goal;
    if locals > 0 {
        let node = cx.store().term(result).ok_or(CoreError::BadId)?;
        let Term::Pi(id, body, _) = node else {
            return Ok(None);
        };
        let binders = cx.store().telescope(id).ok_or(CoreError::BadId)?;
        names.extend(binders.iter().map(|binder| binder.name));
        marks.extend(binders.iter().map(|binder| binder.mark_shim()));
        types.extend(binders.iter().map(|binder| binder.ty));
        telescope = Some(id);
        result = body;
    }
    let under = fresh_env(Lvl(u32::try_from(names.len()).unwrap_or(u32::MAX)));
    let value = eval_at(cx, &under, result, 0)?;
    let Some(kind) = decides_a_hole(cx, &value, 0) else {
        return Ok(None);
    };
    Ok(Some(Parts {
        names,
        marks,
        types,
        result,
        telescope,
        kind,
    }))
}

/// How deep a stack of `Not` a goal form may be. Nothing real writes two.
const MAX_NOT: u32 = 64;

/// How many function types a goal may stand under. A hole of a function type
/// to a proposition takes one, and nothing real writes more.
const MAX_TELESCOPES: u32 = 64;

/// Which procedure decides a hole of this type, looking under the parameters of
/// a function type as well.
///
/// A `_` whose type is a function type to a proposition is a proof for every
/// value of its parameters, so it is decided under them (`lang.md` section 3),
/// and a proof stands in an erased position wherever it is written. This is
/// what says so before the hole is made.
///
/// # Cost
///
/// One [`goal_kind`] of the type. When that is `None` and the type is a function
/// type, it forces the type, closes its body once under fresh variables and
/// asks again of the result, at most `MAX_TELESCOPES` (64) times. Each step is
/// the head of the type, not a walk of it.
///
/// # Called by
///
/// [`parts_of_goal`], [`Decide::read_hypotheses`]
/// (for the type of each binder when there is no site),
/// `crate::ctx::Ctx::proves_a_proposition`, `crate::tokens::proposition`,
/// `crate::moves::decided_now`, `crate::block::is_fact`,
/// `crate::call::match_with`, `crate::call::pairs_before_requests`.
pub(crate) fn decides_a_hole(cx: &Cx, ty: &Value, rec: u32) -> Option<GoalKind> {
    if let Some(kind) = goal_kind(cx, ty, 0) {
        return Some(kind);
    }
    if rec >= MAX_TELESCOPES {
        return None;
    }
    // The binders stand for nothing here: only the head of the result says
    // which procedure decides the goal, so fresh variables do.
    let Value::Pi(closure, _) = force_at_with(cx, ty.clone(), 0, Unfolding::Yes).ok()? else {
        return None;
    };
    let count = cx.store().telescope_len(closure.telescope);
    // They are opened past every local a branch defined, so the head is
    // never read as what a branch said of a local (`lang.md` 2.6).
    let base = cx.past_defs().0;
    let fresh: Vec<Value> = (0..count)
        .map(|at| Value::var(Lvl(base.saturating_add(at))))
        .collect();
    let result = close_body(cx, &closure, &fresh, 0).ok()?;
    decides_a_hole(cx, &result, rec.saturating_add(1))
}

/// Which procedure decides this type, and `None` when no hole of it is decided
/// at all.
///
/// The head is read twice. First as the source wrote it, with nothing
/// unfolded: `Not` is a definition that gives a function type, so unfolding it
/// would lose the one name that says what it is. Then in head normal form:
/// `Le` and `Eq` are definitions whose body is the type former, and `Lt` is
/// one that gives `Le`, so nothing but the forced head names them.
///
/// A type the checker cannot force is no goal form. Forcing a type that is
/// not one may not end, and this solver may not turn a hole that nothing
/// solved into an error of the checker: the definition reports the error it
/// really has, as it did before.
///
/// # Cost
///
/// Two forces of the head of the type, one without unfolding and one with, an
/// [`int_order`] read of it, and some lookups: no walk of the type. A `Not` is
/// looked through at most `MAX_NOT` (64) times, one force each.
///
/// # Called by
///
/// [`decides_a_hole`], `crate::ctx::Ctx::hole_under_parameters`,
/// `crate::memory::facts_of`.
pub(crate) fn goal_kind(cx: &Cx, ty: &Value, rec: u32) -> Option<GoalKind> {
    if rec >= MAX_NOT {
        return None;
    }
    let builtins = *cx.signature().builtins();
    let folded = force_at_with(cx, ty.clone(), 0, Unfolding::No).ok()?;
    if let Some((id, args)) = global_call(&folded) {
        if builtins.global(Known::PreludeNot) == Some(id) {
            // `Not` of a goal form is a goal form of the same kind: the `no`
            // branch of a decision is decided by the same procedure.
            return goal_kind(cx, args.first()?, rec.saturating_add(1));
        }
        if builtins.global(Known::PreludeLt) == Some(id) {
            return Some(GoalKind::Arithmetic);
        }
        // `Filled` is a definition, read where it is written (`lang.md`
        // 3.1).
        if builtins.global(Known::PreludeFilled) == Some(id) {
            return Some(GoalKind::Cells);
        }
        // So is `NoSize` (`lang.md` 3.3).
        if builtins.global(Known::PreludeNoSize) == Some(id) {
            return Some(GoalKind::Layout);
        }
    }
    // The orders of `Int` are definitions by cases, so a forced one names
    // neither (`lang.md` 3.1).
    if matches!(int_order(cx, ty), Ok(Some(_))) {
        return Some(GoalKind::Arithmetic);
    }
    match force_at_with(cx, ty.clone(), 0, Unfolding::Yes).ok()? {
        // `Empty` is decided from the hypotheses alone (`lang.md` 3.1).
        ref forced @ Value::TypeCon(..) if is_empty_type(cx, forced) => Some(GoalKind::Arithmetic),
        Value::TypeCon(id, _) => type_con_kind(&builtins, id),
        // `Objective` is declared, and stays stuck as well (`lang.md` 3.8).
        Value::Rigid(Head::Global(id), _)
            if builtins.global(Known::PreludeObjective) == Some(id)
                || builtins.global(Known::PreludeCapturable) == Some(id) =>
        {
            Some(GoalKind::Objective)
        }
        // `Splits` is declared the same way (`lang.md` 3.7).
        Value::Rigid(Head::Global(id), _) if builtins.global(Known::PreludeSplits) == Some(id) => {
            Some(GoalKind::Parts)
        }
        // And so is `NoMask` (`lang.md` 4.8).
        Value::Rigid(Head::Global(id), _) if builtins.global(Known::PreludeNoMask) == Some(id) => {
            Some(GoalKind::Masks)
        }
        // The orders of parts are declared, and stay stuck as well.
        Value::Rigid(Head::Global(id), _) if is_part_order(&builtins, id) => {
            Some(GoalKind::Arithmetic)
        }
        _ => None,
    }
}

/// True for `PartLe` and `PartLt` of `memory.lus`, the orders of parts that
/// arithmetic decides (`lang.md` 3.1).
fn is_part_order(builtins: &Builtins, id: GlobalId) -> bool {
    builtins.global(Known::MemoryPartLe) == Some(id)
        || builtins.global(Known::MemoryPartLt) == Some(id)
}

/// True when a forced type is the prelude's `Empty`, the one goal form of
/// `lang.md` 3.1 with no atom: what a hole of it decides is that the
/// hypotheses contradict each other. Another type with no constructor is no
/// goal form.
///
/// # Cost
///
/// Constant time: a match and a lookup.
///
/// # Called by
///
/// [`goal_kind`], [`search_hint`], [`translate_goal`], [`shape_of`],
/// [`Decide::counterexample`].
pub(crate) fn is_empty_type(cx: &Cx, forced: &Value) -> bool {
    match forced {
        Value::TypeCon(id, args) => {
            args.is_empty() && cx.signature().builtins().type_con(Known::PreludeEmpty) == Some(*id)
        }
        _ => false,
    }
}

/// The facts of a translated problem the search tries first: those of the
/// negated goal. `Empty` has no goal of its own: every group of hypotheses
/// is read for a contradiction alike (`lang.md` 3.1).
fn search_hint(cx: &Cx, goal: &Value, translated: &Translated) -> Result<Vec<u32>, CoreError> {
    Ok(match is_empty_type(cx, &force(cx, goal.clone())?) {
        true => Vec::new(),
        false => translated.goal.clone(),
    })
}

/// The problem of a goal of 3.1 under `facts`, as `translate` reads it. The
/// goal `Empty` has nothing to negate, and its problem is the hypotheses
/// alone (`lang.md` 3.1), numbered as the kernel numbers the problem of
/// `Empty`. A reading kept of the first facts is gone on from, and left
/// holding the reading of as many as it is given.
fn translate_goal(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    goal: &Value,
    facts: &[(TermId, Value)],
    kept: Option<(&mut translate::Kept, usize)>,
) -> Result<Result<Translated, NotInFragment>, CoreError> {
    let forced = force_at_with(cx, goal.clone(), 0, Unfolding::Yes)?;
    let mut none = translate::Kept::default();
    let kept = kept.unwrap_or((&mut none, 0));
    if is_empty_type(cx, &forced) {
        return Ok(Ok(translate::translate_empty_kept(
            cx, levels, depth, facts, kept,
        )?));
    }
    translate::translate_kept(cx, levels, depth, goal, facts, kept)
}

/// The kind of a goal whose head is an inductive type.
fn type_con_kind(builtins: &Builtins, id: TypeConId) -> Option<GoalKind> {
    if builtins.type_con(Known::PreludeLe) == Some(id)
        || builtins.type_con(Known::PreludeLex) == Some(id)
    {
        return Some(GoalKind::Arithmetic);
    }
    if builtins.type_con(Known::PreludeEq) == Some(id) {
        return Some(GoalKind::Equality);
    }
    // `Valid` and `Kept` (`lang.md` 3.5).
    if builtins.type_con(Known::BytesValid) == Some(id)
        || builtins.type_con(Known::BytesKept) == Some(id)
    {
        return Some(GoalKind::Bytes);
    }
    None
}

/// What a goal really is, once its head is read (`lang.md` section 3).
enum Shape {
    /// `Le`, `Lt`, `Eq(Nat, ..)`, or a `Not` of one: linear arithmetic.
    Arithmetic,
    /// `Eq(T, a, b)` at a `T` that is not `Nat`: congruence closure.
    Equality {
        ty: Value,
        left: Value,
        right: Value,
    },
    /// `Not` of such an equality, which no closure proves.
    NotEquality,
    /// `NoSize(T)`.
    NoSize(Value),
    /// `Splits(T)`.
    Splits(Value),
    /// `Lex(A, B, less_a, less_b, small, big)`.
    Lex(Box<[Value; 6]>),
    /// `Objective(P)`.
    Objective(Value),
    /// `Capturable(P)`.
    Capturable(Value),
    /// `NoMask(S)`.
    NoMask(Value),
    /// `Lt(depth(P), level)`.
    Depth { of: Value, level: Value },
    /// `Valid(T, bytes)`.
    Valid(Value, Value),
    /// `Kept(T, bytes, part)`.
    Kept(Value, Value, Value),
    /// `Filled(T, value)`.
    Filled(Value, Value),
}

/// Which procedure decides a goal, with what it needs out of the type.
fn shape_of(cx: &mut Cx, ty: &Value, rec: u32) -> Result<Option<Shape>, CoreError> {
    if rec >= MAX_NOT {
        return Ok(None);
    }
    let builtins = *cx.signature().builtins();
    let folded = force_at_with(cx, ty.clone(), 0, Unfolding::No)?;
    if let Some((id, _)) = global_call(&folded)
        && builtins.global(Known::PreludeFilled) == Some(id)
    {
        return Ok(filled_of(cx, &folded, 0)?.map(|(ty, value)| Shape::Filled(ty, value)));
    }
    if let Some((id, args)) = global_call(&folded)
        && builtins.global(Known::PreludeNoSize) == Some(id)
    {
        return Ok(args.first().map(|ty| Shape::NoSize(ty.clone())));
    }
    if let Some((id, args)) = global_call(&folded) {
        if builtins.global(Known::PreludeNot) == Some(id) {
            let Some(inner) = args.first() else {
                return Ok(None);
            };
            let inner = inner.clone();
            // `Not(P)` of a `P` that is no comparison, a `Not` or `Empty`, is
            // a goal of function type: `P` is a hypothesis and the goal is
            // `Empty` (`lang.md` 3.1).
            let inner_folded = force_at_with(cx, inner.clone(), 0, Unfolding::No)?;
            let negation = matches!(
                global_call(&inner_folded),
                Some((id, _)) if builtins.global(Known::PreludeNot) == Some(id)
            );
            let inner_forced = force_at_with(cx, inner.clone(), 0, Unfolding::Yes)?;
            if negation || is_empty_type(cx, &inner_forced) {
                return Ok(None);
            }
            return Ok(match shape_of(cx, &inner, rec.saturating_add(1))? {
                // `Not(Le(a, b))` and `Not(Eq(Nat, a, b))` are read as
                // inequalities (`lang.md` 3.1).
                Some(Shape::Arithmetic) => Some(Shape::Arithmetic),
                Some(Shape::Equality { .. }) | Some(Shape::NotEquality) => Some(Shape::NotEquality),
                _ => None,
            });
        }
        if builtins.global(Known::PreludeLt) == Some(id) {
            // The level of an invariant owes it of the depth of its content
            // (`lang.md` 3.6).
            if let [left, level] = &args[..]
                && let Some(of) = depth_of(cx, left, 0)?
            {
                let level = level.clone();
                return Ok(Some(Shape::Depth { of, level }));
            }
            return Ok(Some(Shape::Arithmetic));
        }
    }
    if int_order(cx, ty)?.is_some() {
        return Ok(Some(Shape::Arithmetic));
    }
    let forced = force_at_with(cx, ty.clone(), 0, Unfolding::Yes)?;
    if is_empty_type(cx, &forced) {
        return Ok(Some(Shape::Arithmetic));
    }
    match forced {
        Value::TypeCon(id, args) => {
            if builtins.type_con(Known::PreludeLe) == Some(id) {
                return Ok(Some(Shape::Arithmetic));
            }
            if builtins.type_con(Known::BytesValid) == Some(id)
                && let [ty, bytes] = &args[..]
            {
                return Ok(Some(Shape::Valid(ty.clone(), bytes.clone())));
            }
            if builtins.type_con(Known::BytesKept) == Some(id)
                && let [ty, bytes, part] = &args[..]
            {
                return Ok(Some(Shape::Kept(ty.clone(), bytes.clone(), part.clone())));
            }
            if builtins.type_con(Known::PreludeEq) == Some(id) {
                let [ty, left, right] = &args[..] else {
                    return Ok(None);
                };
                let (ty, left, right) = (ty.clone(), left.clone(), right.clone());
                if is_nat(cx, &builtins, &ty)?
                    || is_int(cx, &builtins, &ty)?
                    || is_part(cx, &builtins, &ty)?
                {
                    return Ok(Some(Shape::Arithmetic));
                }
                return Ok(Some(Shape::Equality { ty, left, right }));
            }
            if builtins.type_con(Known::PreludeLex) == Some(id)
                && let [a, b, less_a, less_b, small, big] = &args[..]
            {
                return Ok(Some(Shape::Lex(Box::new([
                    a.clone(),
                    b.clone(),
                    less_a.clone(),
                    less_b.clone(),
                    small.clone(),
                    big.clone(),
                ]))));
            }
            Ok(None)
        }
        Value::Rigid(Head::Global(id), spine)
            if builtins.global(Known::PreludeSplits) == Some(id) =>
        {
            let [Elim::App(args)] = &spine[..] else {
                return Ok(None);
            };
            Ok(args.first().map(|ty| Shape::Splits(ty.clone())))
        }
        Value::Rigid(Head::Global(id), _) if is_part_order(&builtins, id) => {
            Ok(Some(Shape::Arithmetic))
        }
        ref forced @ Value::Rigid(Head::Global(id), _)
            if builtins.global(Known::PreludeObjective) == Some(id) =>
        {
            Ok(objective_of(cx, forced, 0)?.map(Shape::Objective))
        }
        ref forced @ Value::Rigid(Head::Global(id), _)
            if builtins.global(Known::PreludeCapturable) == Some(id) =>
        {
            Ok(capturable_of(cx, forced, 0)?.map(Shape::Capturable))
        }
        ref forced @ Value::Rigid(Head::Global(id), _)
            if builtins.global(Known::PreludeNoMask) == Some(id) =>
        {
            Ok(no_mask_of(cx, forced, 0)?.map(Shape::NoMask))
        }
        _ => Ok(None),
    }
}

/// The code a goal of this shape reports when it fails.
fn kind_of(shape: &Shape) -> GoalKind {
    match shape {
        Shape::Arithmetic | Shape::Lex(_) => GoalKind::Arithmetic,
        Shape::Equality { .. } | Shape::NotEquality => GoalKind::Equality,
        Shape::NoSize(_) => GoalKind::Layout,
        Shape::Objective(_) | Shape::Capturable(_) => GoalKind::Objective,
        Shape::Depth { .. } => GoalKind::Depth,
        Shape::Splits(_) => GoalKind::Parts,
        Shape::NoMask(_) => GoalKind::Masks,
        Shape::Valid(..) | Shape::Kept(..) => GoalKind::Bytes,
        Shape::Filled(..) => GoalKind::Cells,
    }
}

/// A global applied to its arguments, whether it has a body to unfold or not.
/// A global that is applied to nothing gives an empty list.
fn global_call(value: &Value) -> Option<(GlobalId, Args)> {
    let (id, spine) = match value {
        Value::Rigid(Head::Global(id), spine) => (*id, spine),
        Value::Unfold(UnfoldHead::Global(id), spine, _) => (*id, spine),
        _ => return None,
    };
    let args = match spine.as_slice() {
        [] => Args::from(Vec::new()),
        [Elim::App(args)] => Args::clone(args),
        // A projection or a `match` on a type former is no goal form.
        _ => return None,
    };
    Some((id, args))
}

/// One hole as a report writes it: where it is, what it asks, the hypotheses
/// that were in scope, and the error when it was not decided.
///
/// # Called by
///
/// [`reported`].
#[derive(Clone, Debug)]
pub struct ReportedHole {
    /// Where the hole is written.
    pub loc: Loc,
    /// Which procedure decided it.
    pub kind: GoalKind,
    /// The goal, printed under the names of the context.
    pub goal: String,
    /// One `name: type` for each hypothesis, in the order they were bound.
    pub hypotheses: Vec<String>,
    /// The error, when the hole was not decided.
    pub failed: Option<Diagnostic>,
}

impl ReportedHole {
    /// True when the checker decided the hole.
    pub fn is_decided(&self) -> bool {
        self.failed.is_none()
    }
}

/// Every hole a run looked at, in the order they were found.
///
/// # Cost
///
/// Clones the whole list of holes found, then writes one [`ReportedHole`] for
/// each, which clones its goal and hypotheses and builds its diagnostic: linear
/// in the holes and the text they hold.
///
/// # Called by
///
/// [`crate::passes::finish`], [`crate::dump::print_holes`].
pub fn reported(ctx: &mut Ctx) -> Vec<ReportedHole> {
    let holes: Vec<FoundHole> = ctx.found_holes().to_vec();
    holes.iter().map(|hole| report(ctx, hole)).collect()
}

/// One hole with its goal, its hypotheses and its error.
fn report(ctx: &mut Ctx, hole: &FoundHole) -> ReportedHole {
    let loc = ctx.loc(hole.origin);
    ReportedHole {
        loc,
        kind: hole.kind,
        goal: hole.goal.clone(),
        hypotheses: hole.hypotheses.clone(),
        failed: hole.error.as_ref().map(|error| diagnostic(loc, error)),
    }
}

/// Whether the error of a hole is a limit of the compiler, which says
/// nothing of the program: its code starts with 9 (`lang.md` section 8).
///
/// # Cost
///
/// Constant time.
///
/// # Called by
///
/// [`Decide::solve`], `crate::ctx::Ctx::ask_once`.
pub(crate) fn is_a_limit(code: Code) -> bool {
    code.0 / 1000 == 9
}

/// The error of a hole the checker could not decide, at the place of the `_`.
///
/// # Cost
///
/// One clone of the message, of each datum and of each note: linear in the size
/// of the error.
///
/// # Called by
///
/// [`report`], [`error_of`], `crate::ctx::Ctx::ask_once`.
pub fn diagnostic(loc: Loc, error: &HoleError) -> Diagnostic {
    let mut made = Diagnostic::new(error.code, loc, error.message.clone());
    for (name, value) in &error.data {
        made = made.with_data(name, value.clone());
    }
    for note in &error.notes {
        made = made.with_note(loc, note.clone());
    }
    made
}

/// The error one hole of a definition reports, by its place in the run.
///
/// # Cost
///
/// One clone of the error of the hole, then [`diagnostic`]: linear in its text.
///
/// # Called by
///
/// `crate::error::Ctx::made`.
pub(crate) fn error_of(ctx: &mut Ctx, at: u32) -> Option<Diagnostic> {
    let hole = ctx.found_holes().get(at as usize)?;
    let origin = hole.origin;
    let error = hole.error.clone()?;
    let loc = ctx.loc(origin);
    Some(diagnostic(loc, &error))
}

// ---- constructors ------------------------------------------------------------

/// How many equations between constructors one reading takes apart. A
/// program has a handful. Each is taken apart once, and the rounds of the
/// closure stop when one adds nothing, so this is the one bound on the work.
/// A goal not proved where it bit is not decided (`lang.md` 3.2, LUS9002).
const MAX_CONSTRUCTOR_STEPS: usize = 64;

/// The note of a hole where [`MAX_CONSTRUCTOR_STEPS`] bit.
fn constructors_cut() -> String {
    format!(
        "the fields of an equation between constructors were not read: a hole \
         takes apart {MAX_CONSTRUCTOR_STEPS} such equations"
    )
}

/// Whether two values were already taken apart as an equation, by this
/// reading: what they give is in scope, or was left out for a reason that
/// still holds.
fn taken_apart(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    taken: &[(Value, Value)],
    built: &Built,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    for (left, right) in taken {
        if convert(cx, levels, at, left, &built.left, &mut NoSolving)?.is_equal()
            && convert(cx, levels, at, right, &built.right, &mut NoSolving)?.is_equal()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// An equation between two values written with a constructor, with its
/// proof.
struct Built {
    ty: Value,
    left: Value,
    right: Value,
    proof: Value,
}

impl Scope {
    /// Forgets what was read of the facts, after one was added: the next
    /// goal reads them all again. The limits already met stay: the scope of
    /// the hole and the steps of its constructors met them, and the next
    /// reading reads more, not less (`lang.md` 3.1).
    fn read_again(&self) {
        *self.atoms.borrow_mut() = [None, None];
        *self.closure.borrow_mut() = [None, None];
        *self.reading.borrow_mut() = None;
        *self.differ.borrow_mut() = None;
        *self.fixed.borrow_mut() = None;
    }
}

impl Decide<'_> {
    /// A goal of 3.1, and where it is not proved, the goal from a
    /// contradiction in scope (`lang.md` 3.2).
    fn arithmetic_goal(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        closed: TermId,
        parts: &Parts,
    ) -> Result<Result<Value, Box<HoleError>>, CoreError> {
        Ok(match self.arithmetic_hole(cx, levels, scope, closed)? {
            Ok(value) => Ok(value),
            Err(why) => {
                let goal = scope.goal.clone();
                match self.by_a_contradiction(cx, scope, &goal, parts)? {
                    Some(term) => Ok(under_the_binders(cx, scope, parts, term)?),
                    None => {
                        // The goal `Empty` itself is read by 3.2 too: a
                        // hypothesis that two values differ, whose sides
                        // the closure makes equal, proves it.
                        let forced = force_at_with(cx, goal.clone(), 0, Unfolding::Yes)?;
                        let arity = u32::try_from(parts.names.len()).unwrap_or(u32::MAX);
                        let found = match is_empty_type(cx, &forced) && scope.depth == Lvl(arity) {
                            true => self.by_a_difference(cx, levels, scope, parts)?,
                            false => None,
                        };
                        match found {
                            Some(term) => Ok(under_the_binders(cx, scope, parts, term)?),
                            None => Err(why),
                        }
                    }
                }
            }
        })
    }

    /// What the constructors of a `type` say of the equalities in scope
    /// (`lang.md` 3.2). Constructors are injective: an equation between two
    /// values of one constructor gives the equation of each pair of fields
    /// whose type does not depend on the other fields. They are disjoint:
    /// an equation between two values of two constructors gives `Empty`.
    /// Each is one more fact of the scope with its proof, so 3.1 and 3.2
    /// read it as any hypothesis. It says whether it added one.
    ///
    /// The hypotheses whose two sides are written with a constructor are
    /// read before the goal is decided. With `closed`, two values that the
    /// hypotheses make equal through other terms are found by the closure
    /// too: it is read only for a goal that was not proved without it, and
    /// only where two hypotheses each have one side written with a
    /// constructor of one type. More facts prove whatever fewer did, so the
    /// answer is the one of reading them all at once.
    fn constructor_steps(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &mut Scope,
        closed: bool,
    ) -> Result<bool, CoreError> {
        let _prof = crate::prof::timer("constructor_steps");
        let builtins = *cx.signature().builtins();
        if builtins.global(Known::PreludeCong).is_none()
            || builtins.type_con(Known::PreludeEmpty).is_none()
        {
            return Ok(false);
        }
        let mut added = false;
        let mut made = 0usize;
        // A round reads every fact again, and a pair it took apart before
        // gives nothing new.
        let mut taken: Vec<(Value, Value)> = Vec::new();
        loop {
            // The equations whose two sides are written with a constructor.
            let mut queue: Vec<Built> = Vec::new();
            // The sides written with a constructor of an equation whose
            // other side is not.
            let mut lone: Vec<(TypeConId, Value, Value)> = Vec::new();
            for fact in &scope.facts {
                let Some((ty, left, right)) = sides_of_equation(cx, &fact.ty)? else {
                    continue;
                };
                // Only an equation with a side written with a constructor is
                // computed: the other side may compute to one.
                let written = |cx: &mut Cx, side: &Value| {
                    force_at_with(cx, side.clone(), 0, Unfolding::No)
                        .map(|side| matches!(side, Value::Ctor(..)))
                };
                if !written(cx, &left)? && !written(cx, &right)? {
                    continue;
                }
                let Some(former) = constructed_type(cx, &builtins, &ty)? else {
                    continue;
                };
                let one = force_at_with(cx, left.clone(), 0, Unfolding::Yes)?;
                let two = force_at_with(cx, right.clone(), 0, Unfolding::Yes)?;
                match (
                    matches!(one, Value::Ctor(..)),
                    matches!(two, Value::Ctor(..)),
                ) {
                    // A branch says its scrutinee is the constructor it took:
                    // where the scrutinee is defined as that, the two sides
                    // are one value and say nothing.
                    (true, true) => {
                        let at = ConvAt {
                            depth: scope.depth,
                            mode: ConvMode::Full,
                            origin: Origin::CHECKER,
                        };
                        if !convert(cx, levels, at, &one, &two, &mut NoSolving)?.is_equal() {
                            queue.push(Built {
                                ty,
                                left: one,
                                right: two,
                                proof: fact.value.clone(),
                            });
                        }
                    }
                    (true, false) => lone.push((former, ty, one)),
                    (false, true) => lone.push((former, ty, two)),
                    (false, false) => {}
                }
            }
            if closed {
                self.equal_constructors(cx, levels, scope, &lone, &mut queue)?;
            }
            let mut found: Vec<(Value, TermId, String)> = Vec::new();
            while let Some(built) = queue.pop() {
                if taken_apart(cx, levels, scope.depth, &taken, &built)? {
                    continue;
                }
                if made >= MAX_CONSTRUCTOR_STEPS {
                    scope.note(constructors_cut());
                    break;
                }
                made = made.saturating_add(1);
                taken.push((built.left.clone(), built.right.clone()));
                self.constructor_step(cx, levels, scope, built, &mut queue, &mut found)?;
            }
            // A fact the scope has already is said once.
            let at = ConvAt {
                depth: scope.depth,
                mode: ConvMode::Full,
                origin: Origin::CHECKER,
            };
            let mut new = false;
            for (ty, term, text) in found {
                let mut known = false;
                for fact in &scope.facts {
                    known =
                        known || convert(cx, levels, at, &fact.ty, &ty, &mut NoSolving)?.is_equal();
                }
                if known {
                    continue;
                }
                let Some(value) = value_of(cx, scope.depth, term) else {
                    continue;
                };
                // The decided hole holds the fact, with its proof, after
                // the hypotheses of the scope: who checks the hole reads it
                // there (`lang.md` 3.1). One that names a parameter of the
                // goal cannot be written there, so it is not read at all.
                let term = match scope.depth == scope.arity {
                    true => term,
                    false => match quote(cx, scope.arity, &value, QuoteMode::Folded) {
                        Ok(term) => term,
                        Err(CoreError::BadId) => continue,
                        Err(error) => return Err(error),
                    },
                };
                new = true;
                added = true;
                scope.facts.insert(
                    scope.held,
                    Fact {
                        text,
                        term,
                        value,
                        ty,
                        local: None,
                        once: false,
                    },
                );
                scope.held = scope.held.saturating_add(1);
            }
            // What the new equations make equal is read in the next round.
            // A round goes on only after a new fact, which a new step made,
            // so the steps bound the rounds. Once they are all made, the
            // next round only says whether a step was left.
            if !new {
                break;
            }
            // The closure the next round reads holds the new facts.
            scope.read_again();
        }
        Ok(added)
    }

    /// The pairs of values written with a constructor that the closure over
    /// the hypotheses makes equal, each as an equation with the proof the
    /// closure gives.
    fn equal_constructors(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        lone: &[(TypeConId, Value, Value)],
        queue: &mut Vec<Built>,
    ) -> Result<(), CoreError> {
        let pairs = lone.iter().enumerate().any(|(at, (former, _, _))| {
            lone.iter()
                .skip(at.saturating_add(1))
                .any(|(other, _, _)| other == former)
        });
        if !pairs {
            return Ok(());
        }
        // The closure over the equalities the hole holds, which a goal of
        // 3.1 reads its atoms into: it is read once for the scope.
        let outer = scope.noting.replace(Some(Vec::new()));
        let read = self.atoms_closure(cx, levels, scope, Terms::new());
        let nodes = match read {
            Ok(mut run) => {
                let mut nodes = Vec::with_capacity(lone.len());
                for (_, _, value) in lone {
                    nodes.push(run.add(cx, levels, run.depth, value)?);
                }
                Ok((run, nodes))
            }
            Err(error) => Err(error),
        };
        scope.noting.replace(outer);
        let (mut run, nodes) = nodes?;
        equal_pairs(
            cx,
            levels,
            &mut run,
            lone,
            &nodes,
            &mut BTreeSet::new(),
            queue,
        )
    }

    /// What the constructors say of the values that one closure makes
    /// equal, read into that closure: each equation of two fields is merged
    /// with its proof, until nothing new is equal. It gives the proof of
    /// `Empty` where two constructors are equal.
    fn constructors_of_the_closure(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        run: &mut Run,
    ) -> Result<Option<TermId>, CoreError> {
        let _prof = crate::prof::timer("constructors_of_the_closure");
        let builtins = *cx.signature().builtins();
        if builtins.global(Known::PreludeCong).is_none()
            || builtins.type_con(Known::PreludeEmpty).is_none()
        {
            return Ok(None);
        }
        let lone = written_sides(cx, scope)?;
        let pairs = lone.iter().enumerate().any(|(at, (former, _, _))| {
            lone.iter()
                .skip(at.saturating_add(1))
                .any(|(other, _, _)| other == former)
        });
        if !pairs {
            return Ok(None);
        }
        let mut nodes = Vec::with_capacity(lone.len());
        for (_, _, value) in &lone {
            nodes.push(run.add(cx, levels, run.depth, value)?);
        }
        let mut done = BTreeSet::new();
        let mut made = 0usize;
        let mut taken: Vec<(Value, Value)> = Vec::new();
        // A round goes on only after a merge, which a new step made, so the
        // steps bound the rounds.
        loop {
            let mut queue: Vec<Built> = Vec::new();
            equal_pairs(cx, levels, run, &lone, &nodes, &mut done, &mut queue)?;
            let mut found: Vec<(Value, TermId, String)> = Vec::new();
            while let Some(built) = queue.pop() {
                if taken_apart(cx, levels, scope.depth, &taken, &built)? {
                    continue;
                }
                if made >= MAX_CONSTRUCTOR_STEPS {
                    scope.note(constructors_cut());
                    break;
                }
                made = made.saturating_add(1);
                taken.push((built.left.clone(), built.right.clone()));
                self.constructor_step(cx, levels, scope, built, &mut queue, &mut found)?;
            }
            let mut merged = false;
            for (ty, term, _) in found {
                let Some((_, left, right)) = sides_of_equation(cx, &ty)? else {
                    // No equation: it is the `Empty` of two constructors.
                    return Ok(Some(term));
                };
                let (Some(one), Some(two)) = (
                    run.add(cx, levels, run.depth, &left)?,
                    run.add(cx, levels, run.depth, &right)?,
                ) else {
                    continue;
                };
                if run.closure.same(one, two) {
                    continue;
                }
                let at = u32::try_from(run.reasons.hypotheses.len()).unwrap_or(u32::MAX);
                run.reasons.hypotheses.push(term);
                run.closure.merge(one, two, Reason::Hypothesis(at));
                merged = true;
            }
            if !merged {
                break;
            }
        }
        Ok(None)
    }
}

/// The sides of the equations in scope that are values written with a
/// constructor of a `type` with no index, each with that type and the type
/// the equation is at, where one side of the equation is written so
/// (`lang.md` 3.2).
fn written_sides(cx: &mut Cx, scope: &Scope) -> Result<Vec<(TypeConId, Value, Value)>, CoreError> {
    let builtins = *cx.signature().builtins();
    let mut lone = Vec::new();
    for fact in &scope.facts {
        let Some((ty, left, right)) = sides_of_equation(cx, &fact.ty)? else {
            continue;
        };
        let written = |cx: &mut Cx, side: &Value| {
            force_at_with(cx, side.clone(), 0, Unfolding::No)
                .map(|side| matches!(side, Value::Ctor(..)))
        };
        if !written(cx, &left)? && !written(cx, &right)? {
            continue;
        }
        let Some(former) = constructed_type(cx, &builtins, &ty)? else {
            continue;
        };
        for side in [left, right] {
            let side = force_at_with(cx, side, 0, Unfolding::Yes)?;
            if matches!(side, Value::Ctor(..)) {
                lone.push((former, ty.clone(), side));
            }
        }
    }
    Ok(lone)
}

/// The pairs of values written with a constructor that a closure makes
/// equal and that were not read yet, each as an equation with the proof the
/// closure gives.
fn equal_pairs(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    run: &mut Run,
    lone: &[(TypeConId, Value, Value)],
    nodes: &[Option<Node>],
    done: &mut BTreeSet<(usize, usize)>,
    queue: &mut Vec<Built>,
) -> Result<(), CoreError> {
    {
        for (at, (former, ty, left)) in lone.iter().enumerate() {
            for (other, (theirs, _, right)) in lone.iter().enumerate().skip(at.saturating_add(1)) {
                let (Some(Some(one)), Some(Some(two))) = (nodes.get(at), nodes.get(other)) else {
                    continue;
                };
                if former != theirs
                    || one == two
                    || done.contains(&(at, other))
                    || !run.closure.same(*one, *two)
                {
                    continue;
                }
                done.insert((at, other));
                let Some(term) = proof(
                    cx,
                    levels,
                    &mut run.locals,
                    &mut run.closure,
                    &run.terms,
                    &run.reasons,
                    *one,
                    *two,
                    run.depth,
                )?
                else {
                    continue;
                };
                let Some(value) = value_of(cx, run.depth, term) else {
                    continue;
                };
                queue.push(Built {
                    ty: ty.clone(),
                    left: left.clone(),
                    right: right.clone(),
                    proof: value,
                });
            }
        }
        Ok(())
    }
}

impl Decide<'_> {
    /// One equation between two values written with a constructor: `Empty`
    /// where the constructors differ, and the equation of each pair of
    /// fields where they are one.
    fn constructor_step(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        built: Built,
        queue: &mut Vec<Built>,
        found: &mut Vec<(Value, TermId, String)>,
    ) -> Result<(), CoreError> {
        let builtins = *cx.signature().builtins();
        let (Some(cong), Some(empty), Some(eq)) = (
            builtins.global(Known::PreludeCong),
            builtins.type_con(Known::PreludeEmpty),
            builtins.type_con(Known::PreludeEq),
        ) else {
            return Ok(());
        };
        let (Value::Ctor(one, left), Value::Ctor(two, right)) = (&built.left, &built.right) else {
            return Ok(());
        };
        let depth = scope.depth;
        let proof = quote(cx, depth, &built.proof, QuoteMode::Folded)?;
        if one != two {
            // match proof { }: no constructor of `Eq` fits two constructors.
            let motive = cx.store_mut().add(Term::TypeCon(empty), Origin::CHECKER);
            let branches = cx.store_mut().add_branches(&[]);
            let id = cx.store_mut().add_match(MatchData {
                scrutinee: proof,
                type_con: Some(eq),
                motive_name: NO_NAME,
                motive,
                branches,
                default: None,
                place: None,
            });
            let term = cx.store_mut().add(Term::Match(id), Origin::CHECKER);
            found.push((
                Value::TypeCon(empty, Vec::new().into()),
                term,
                "an equation between two constructors".to_string(),
            ));
            return Ok(());
        }
        let Some(decl) = cx.signature().ctor(*one).copied() else {
            return Ok(());
        };
        let Some(former) = cx.signature().type_con(decl.type_con).cloned() else {
            return Ok(());
        };
        let params = cx.store().telescope_len(former.params);
        let params = usize::try_from(params).unwrap_or(usize::MAX);
        let fields = cx
            .store()
            .telescope(decl.fields)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let (Some(given), Some(theirs)) = (left.get(params..), right.get(params..)) else {
            return Ok(());
        };
        if given.len() != fields.len() || theirs.len() != fields.len() {
            return Ok(());
        }
        let count = u32::try_from(fields.len()).unwrap_or(u32::MAX);
        let outer: Vec<Value> = left.iter().take(params).cloned().collect();
        let fresh: Vec<Value> = (0..count)
            .map(|at| Value::var(Lvl(depth.0.saturating_add(at))))
            .collect();
        let at = ConvAt {
            depth: Lvl(depth.0.saturating_add(count)),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let whole = quote(cx, depth, &built.ty, QuoteMode::Folded)?;
        let from = quote(cx, depth, &built.left, QuoteMode::Folded)?;
        let to = quote(cx, depth, &built.right, QuoteMode::Folded)?;
        for (number, binder) in fields.iter().enumerate() {
            let (Some(first), Some(second)) = (given.get(number), theirs.get(number)) else {
                continue;
            };
            // The type of the field as this value has it, and as a value of
            // any other fields has it: congruence is taken only where the
            // two are one type.
            let here = Env::empty()
                .extend(outer.iter().cloned())
                .extend(given.iter().take(number).cloned());
            let there = Env::empty()
                .extend(outer.iter().cloned())
                .extend(fresh.iter().take(number).cloned());
            let part = eval_at(cx, &here, binder.ty, 0)?;
            let open = eval_at(cx, &there, binder.ty, 0)?;
            if !convert(cx, levels, at, &part, &open, &mut NoSolving)?.is_equal() {
                continue;
            }
            let same = ConvAt {
                depth,
                mode: ConvMode::Full,
                origin: Origin::CHECKER,
            };
            if convert(cx, levels, same, first, second, &mut NoSolving)?.is_equal() {
                continue;
            }
            // cong(T, F, function (x: T) { match x { .C(fields) { field }
            // _ { the field of the left side } } }, left, right, proof)
            let under = Lvl(depth.0.saturating_add(1));
            let part_term = quote(cx, depth, &part, QuoteMode::Folded)?;
            let motive = quote(cx, Lvl(under.0.saturating_add(1)), &part, QuoteMode::Folded)?;
            // The body stands under the fields and then under the
            // hypothesis of its branch, which says that the value taken
            // apart is this constructor of its fields (`lang.md` 2.6).
            let index = count.saturating_sub(u32::try_from(number).unwrap_or(u32::MAX));
            let body = cx.store_mut().add(Term::Var(Ix(index)), Origin::CHECKER);
            let names: Vec<Name> = fields.iter().map(|field| field.name).collect();
            let names = cx.store_mut().add_names(&names);
            let inside = Lvl(under.0.saturating_add(count));
            let mut taken_apart: Vec<Value> = outer.clone();
            taken_apart.extend((0..count).map(|at| Value::var(Lvl(under.0.saturating_add(at)))));
            let says = equation(
                cx,
                &built.ty,
                &Value::var(depth),
                &Value::Ctor(*one, taken_apart.into()),
            );
            let says = quote(cx, inside, &says, QuoteMode::Folded)?;
            let hypotheses =
                cx.store_mut()
                    .add_telescope(&[Binder::new(NO_NAME, says, Written::Ghost, false)]);
            let branches = cx.store_mut().add_branches(&[BranchData {
                ctor: Some(*one),
                names,
                hypotheses,
                body,
            }]);
            let default = match former.ctors.len() > 1 {
                true => Some(quote(cx, under, first, QuoteMode::Folded)?),
                false => None,
            };
            let scrutinee = cx.store_mut().add(Term::Var(Ix(0)), Origin::CHECKER);
            let id = cx.store_mut().add_match(MatchData {
                scrutinee,
                type_con: Some(decl.type_con),
                motive_name: NO_NAME,
                motive,
                branches,
                default,
                place: None,
            });
            let taken = cx.store_mut().add(Term::Match(id), Origin::CHECKER);
            let telescope =
                cx.store_mut()
                    .add_telescope(&[Binder::new(NO_NAME, whole, Written::None, false)]);
            let family = cx
                .store_mut()
                .add(Term::Lam(telescope, taken), Origin::CHECKER);
            let args = cx
                .store_mut()
                .add_terms(&[whole, part_term, family, from, to, proof]);
            let head = cx.store_mut().add(Term::Global(cong), Origin::CHECKER);
            let term = cx.store_mut().add(Term::App(head, args), Origin::CHECKER);
            let name = self.text_of(binder.name);
            found.push((
                equation(cx, &part, first, second),
                term,
                format!("the field `{name}` of an equation between two constructors"),
            ));
            // A field written with a constructor says the same of its own
            // fields.
            let one = force_at_with(cx, first.clone(), 0, Unfolding::Yes)?;
            let two = force_at_with(cx, second.clone(), 0, Unfolding::Yes)?;
            if matches!((&one, &two), (Value::Ctor(..), Value::Ctor(..)))
                && constructed_type(cx, &builtins, &part)?.is_some()
                && let Some(value) = value_of(cx, depth, term)
            {
                queue.push(Built {
                    ty: part,
                    left: one,
                    right: two,
                    proof: value,
                });
            }
        }
        Ok(())
    }

    /// The proof of a goal of 3.1 or of 3.2 from a hypothesis `Empty` in
    /// scope: contradictory hypotheses prove any goal (`lang.md` 3.2). It is
    /// the `match` with no branch on that hypothesis.
    fn by_a_contradiction(
        &self,
        cx: &mut Cx,
        scope: &Scope,
        stated: &Value,
        parts: &Parts,
    ) -> Result<Option<TermId>, CoreError> {
        let _prof = crate::prof::timer("by_a_contradiction");
        if cx
            .signature()
            .builtins()
            .type_con(Known::PreludeEmpty)
            .is_none()
        {
            return Ok(None);
        }
        let arity = u32::try_from(parts.names.len()).unwrap_or(u32::MAX);
        if scope.depth != Lvl(arity) {
            return Ok(None);
        }
        let mut absurd = None;
        for fact in &scope.facts {
            let forced = force_at_with(cx, fact.ty.clone(), 0, Unfolding::Yes)?;
            if is_empty_type(cx, &forced) {
                absurd = Some(fact.value.clone());
                break;
            }
        }
        let Some(absurd) = absurd else {
            return Ok(None);
        };
        let scrutinee = quote(cx, scope.depth, &absurd, QuoteMode::Folded)?;
        Ok(Some(no_branch(cx, scope.depth, scrutinee, stated)?))
    }
}

/// The `match` with no branch on a proof of `Empty`, at the type `stated`:
/// the proof of any goal under a contradiction (`lang.md` 3.2).
fn no_branch(
    cx: &mut Cx,
    depth: Lvl,
    scrutinee: TermId,
    stated: &Value,
) -> Result<TermId, CoreError> {
    let empty = cx.signature().builtins().type_con(Known::PreludeEmpty);
    let motive = quote(
        cx,
        Lvl(depth.0.saturating_add(1)),
        stated,
        QuoteMode::Folded,
    )?;
    let branches = cx.store_mut().add_branches(&[]);
    let id = cx.store_mut().add_match(MatchData {
        scrutinee,
        type_con: empty,
        motive_name: NO_NAME,
        motive,
        branches,
        default: None,
        place: None,
    });
    Ok(cx.store_mut().add(Term::Match(id), Origin::CHECKER))
}

/// The value a metavariable takes for a proof written under its binders:
/// the metavariable stands for a function of them, so the term goes under a
/// lambda over them. The scope holds the types of those binders.
fn under_the_binders(
    cx: &mut Cx,
    scope: &Scope,
    parts: &Parts,
    term: TermId,
) -> Result<Value, CoreError> {
    let term = match parts.telescope {
        Some(telescope) if !parts.names.is_empty() => {
            let term = closed_under_scope(cx, scope, term);
            cx.store_mut()
                .add(Term::Lam(telescope, term), Origin::CHECKER)
        }
        _ => term,
    };
    eval_at(cx, &Env::empty(), term, 0)
}

/// The `type` an equation is stated at, when its constructors say something
/// of the equation: a `type` with no index, and none that 3.1 reads as a
/// number (`lang.md` 3.2).
fn constructed_type(
    cx: &mut Cx,
    builtins: &Builtins,
    ty: &Value,
) -> Result<Option<TypeConId>, CoreError> {
    let Value::TypeCon(id, _) = force_at_with(cx, ty.clone(), 0, Unfolding::Yes)? else {
        return Ok(None);
    };
    if builtins.type_con(Known::PreludeNat) == Some(id)
        || builtins.type_con(Known::PreludeInt) == Some(id)
        || builtins.type_con(Known::PreludeEq) == Some(id)
    {
        return Ok(None);
    }
    let Some(decl) = cx.signature().type_con(id) else {
        return Ok(None);
    };
    Ok(match cx.store().telescope_len(decl.indices) {
        0 => Some(id),
        _ => None,
    })
}

impl Decide<'_> {
    /// A goal `Not(Eq(T, a, b))` at a type that is no number
    /// (`lang.md` 3.2). It is a function type from the equation to `Empty`,
    /// so it is decided under its parameter: with `Eq(T, a, b)` among the
    /// hypotheses, a hypothesis `Not(Eq(T, c, d))` whose two sides the
    /// closure makes equal gives `Empty`. The proof is the function of the
    /// equation that applies that hypothesis to the chain of the closure.
    fn not_equality_hole(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        read: &Scope,
        parts: &Parts,
        site: Option<&HoleSite>,
    ) -> Result<Option<Value>, CoreError> {
        let _prof = crate::prof::timer("not_equality_hole");
        // Only a hypothesis that two values differ refutes an equation.
        let mut any = false;
        for fact in &read.facts {
            if differing(cx, &fact.ty)?.is_some() {
                any = true;
                break;
            }
        }
        if !any {
            return Ok(None);
        }
        // The scope is read again, to be opened under the parameter.
        let mut scope = self.scope(cx, parts, site)?;
        self.content_steps(cx, levels, &mut scope)?;
        let outer = scope.depth;
        let held = scope.facts.len();
        if !self.under_one_telescope(cx, &mut scope)? {
            return Ok(None);
        }
        scope.opened = true;
        // The proofs of the hypotheses were written under the binders of
        // the metavariable: the closure names them under the parameter too.
        for at in 0..held {
            let Some(value) = scope.facts.get(at).map(|fact| fact.value.clone()) else {
                continue;
            };
            let term = quote(cx, scope.depth, &value, QuoteMode::Folded)?;
            if let Some(fact) = scope.facts.get_mut(at) {
                fact.term = term;
            }
        }
        let Some(mut term) = self.by_a_difference(cx, levels, &scope, parts)? else {
            return Ok(None);
        };
        // The proof stands under the parameters of the goal: one lambda
        // over them, each type written under the ones before it.
        let mut binders = Vec::new();
        for at in outer.0..scope.depth.0 {
            let (Some(name), Some(ty)) = (
                scope.names.get(at as usize).copied(),
                scope.types.get(at as usize).cloned(),
            ) else {
                return Ok(None);
            };
            let ty = quote(cx, Lvl(at), &ty, QuoteMode::Folded)?;
            binders.push(Binder::new(name, ty, Written::None, false));
        }
        if !binders.is_empty() {
            let telescope = cx.store_mut().add_telescope(&binders);
            term = cx
                .store_mut()
                .add(Term::Lam(telescope, term), Origin::CHECKER);
        }
        Ok(Some(under_the_binders(cx, &scope, parts, term)?))
    }

    /// A proof of `Empty` under the binders of the scope, from a
    /// hypothesis `Not(Eq(T, c, d))` whose two sides the closure proves
    /// equal: the hypothesis applied to that proof (`lang.md` 3.2).
    fn by_a_difference(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        parts: &Parts,
    ) -> Result<Option<TermId>, CoreError> {
        for fact in &scope.facts {
            let Some((ty, left, right)) = differing(cx, &fact.ty)? else {
                continue;
            };
            let noted = scope.notes.borrow().len();
            let proved = self.equality_proof(cx, levels, scope, (&ty, &left, &right), parts)?;
            let Ok(same) = proved else {
                // What a reading that proved nothing met says nothing of
                // the goal of the hole. The one closure read every
                // hypothesis, so the others say no more.
                scope.notes.borrow_mut().truncate(noted);
                return Ok(None);
            };
            // The closure answered with the two sides equal, or with the
            // `match` on a contradiction, at the type of the equation.
            let hypothesis = quote(cx, scope.depth, &fact.value, QuoteMode::Folded)?;
            let args = cx.store_mut().add_terms(&[same]);
            return Ok(Some(
                cx.store_mut()
                    .add(Term::App(hypothesis, args), Origin::CHECKER),
            ));
        }
        Ok(None)
    }

    /// The proof of `Empty` from a hypothesis `Not(Eq(T, c, d))` in scope
    /// whose two sides one closure makes equal: the hypothesis applied to
    /// the chain of the closure between them.
    fn differences_of_the_closure(
        &self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        run: &mut Run,
    ) -> Result<Option<TermId>, CoreError> {
        let _prof = crate::prof::timer("differences_of_the_closure");
        for fact in &scope.facts {
            let Some((ty, left, right)) = differing(cx, &fact.ty)? else {
                continue;
            };
            let (Some(one), Some(two)) = (
                run.add(cx, levels, run.depth, &left)?,
                run.add(cx, levels, run.depth, &right)?,
            ) else {
                continue;
            };
            if !run.closure.same(one, two) {
                continue;
            }
            let Some(same) = proof(
                cx,
                levels,
                &mut run.locals,
                &mut run.closure,
                &run.terms,
                &run.reasons,
                one,
                two,
                scope.depth,
            )?
            else {
                continue;
            };
            if !self.proves_at(cx, levels, run, same, (&ty, &left, &right))? {
                continue;
            }
            let hypothesis = quote(cx, scope.depth, &fact.value, QuoteMode::Folded)?;
            let args = cx.store_mut().add_terms(&[same]);
            return Ok(Some(
                cx.store_mut()
                    .add(Term::App(hypothesis, args), Origin::CHECKER),
            ));
        }
        Ok(None)
    }
}

/// The type and the two sides of `Not(Eq(T, a, b))`, where a type is one:
/// written with `Not`, or as the function type from the equation to
/// `Empty` that `Not` is.
fn differing(cx: &mut Cx, ty: &Value) -> Result<Option<(Value, Value, Value)>, CoreError> {
    let builtins = *cx.signature().builtins();
    let folded = force_at_with(cx, ty.clone(), 0, Unfolding::No)?;
    let inner = match global_call(&folded) {
        Some((id, args)) if builtins.global(Known::PreludeNot) == Some(id) => args.first().cloned(),
        _ => None,
    };
    let inner = match inner {
        Some(inner) => inner,
        None => {
            let Value::Pi(closure, _) = force_at_with(cx, folded, 0, Unfolding::Yes)? else {
                return Ok(None);
            };
            if cx.store().telescope_len(closure.telescope) != 1 {
                return Ok(None);
            }
            // The result says nothing of the proof it takes, so any value
            // stands for it.
            let fresh = [Value::var(Lvl(1 << 30))];
            let binders = open_telescope(cx, &closure, &fresh, 0)?;
            let result = close_body(cx, &closure, &fresh, 0)?;
            let result = force_at_with(cx, result, 0, Unfolding::Yes)?;
            if !is_empty_type(cx, &result) {
                return Ok(None);
            }
            match binders.first() {
                Some(binder) => binder.ty.clone(),
                None => return Ok(None),
            }
        }
    };
    let Value::TypeCon(eq, sides) = force_at_with(cx, inner, 0, Unfolding::Yes)? else {
        return Ok(None);
    };
    if builtins.type_con(Known::PreludeEq) != Some(eq) {
        return Ok(None);
    }
    Ok(match &sides[..] {
        [of, left, right] => Some((of.clone(), left.clone(), right.clone())),
        _ => None,
    })
}

/// What proves the goals of a proof of `Valid` that are not the builder's
/// own: 3.1, `Filled`, and whether a value is in hand.
struct Proves<'d, 'a> {
    decide: &'d Decide<'a>,
    scope: &'d Scope,
}

impl lus_core::valid_proof::Prover for Proves<'_, '_> {
    fn arithmetic_with(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        goal: &Value,
        lemmas: Vec<(TermId, Value)>,
    ) -> Result<Option<TermId>, CoreError> {
        Ok(
            match self
                .decide
                .refute_with(cx, levels, self.scope, goal, lemmas)?
            {
                Refuted::Proved(found, facts) => Some(decided_body(
                    cx,
                    self.scope,
                    goal,
                    &terms_of(&facts),
                    Evidence::Refuted(found),
                )?),
                Refuted::Failed(_) => None,
            },
        )
    }

    fn filled(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        ty: &Value,
        value: &Value,
    ) -> Result<Option<TermId>, CoreError> {
        let mut known = Vec::new();
        for fact in &self.scope.facts {
            if let Some(said) = known_of(cx, self.scope.depth, &fact.ty, &fact.value, 0)? {
                known.push(said);
            }
        }
        let locals = lus_core::class::Locals::Types(&self.scope.types);
        let held = Decide::held_in_program(self.scope);
        Ok(
            match filled(cx, levels, locals, &held, ty, value, &known)? {
                Filled::Yes(proof) => Some(quote(cx, self.scope.arity, &proof, QuoteMode::Folded)?),
                Filled::No(_) => None,
            },
        )
    }

    fn in_hand(&mut self, cx: &mut Cx, value: &Value) -> Result<bool, CoreError> {
        let locals = lus_core::class::Locals::Types(&self.scope.types);
        let held = Decide::held_in_program(self.scope);
        let held = |level: Lvl| held.get(level.0 as usize).copied().unwrap_or(false);
        lus_core::filled::in_hand(cx, locals, &held, value, 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_logarithm_by_integers_is_exact_at_powers_of_two_and_rounds_down_between() {
        assert_eq!(log2_fixed(0), 0);
        assert_eq!(log2_fixed(1), 0);
        assert_eq!(log2_fixed(2), 1 << LOG_BITS);
        assert_eq!(log2_fixed(8), 3 << LOG_BITS);
        // floor(log2(3) * 2^16) and floor(log2(100) * 2^16).
        assert_eq!(log2_fixed(3), 103_872);
        assert_eq!(log2_fixed(100), 435_411);
    }

    #[test]
    fn a_path_every_fact_names_weighs_nothing_and_a_rare_one_keeps_its_fact() {
        let path = |level: u32, fields: &[u32]| (Lvl(level), fields.to_vec());
        let meet = |(level, fields): &Path, (other, along): &Path| {
            level == other && (fields.starts_with(along) || along.starts_with(fields))
        };
        let goal = BTreeSet::from([path(0, &[]), path(5, &[])]);
        let mut of_facts = vec![BTreeSet::from([path(0, &[])]); RELEVANT + 1];
        of_facts.push(BTreeSet::from([path(0, &[]), path(5, &[1])]));
        let kept = relevant_facts(&of_facts, &goal, meet);
        assert_eq!(kept.iter().filter(|kept| **kept).count(), 1);
        assert_eq!(kept.last(), Some(&true));
        of_facts.truncate(RELEVANT);
        assert!(!relevant_facts(&of_facts, &goal, meet).contains(&true));
    }
}
