//! Conversion: whether two values are the same, and where they differ.
//!
//! [`convert`] is one traversal of two values. It is also unification: the
//! elaborator passes a [`FlexHandler`] that solves metavariables, and the same
//! walk that decides two closed types decides an equation with unknowns in it.
//! The core's own handler, [`NoSolving`], never solves, so `convert` itself
//! never changes a meta.
//!
//! **Why it takes `&mutable Cx`.** Evaluation takes `&Cx`, and conversion could
//! too, but a handler that solves needs the metavariables, which `Cx` owns,
//! and solves by quoting the other side with a renaming, which writes terms
//! to the store. A handler cannot be given `&mutable Cx` from a `&Cx`, and the
//! crate has no interior mutability, so the borrow has to come in from the
//! caller. Conversion itself only reads: every `&mutable Cx` it holds is passed on
//! to the handler and nowhere else.
//!
//! **An id is a shortcut, never the meaning.** Two local functions with
//! different `FixId`s are compared by what they hold, because `quote` and
//! renaming build a copy with `add_fix` and a copy has a new id: a value
//! has to be convertible with its own quotation. The same id is only the cheap
//! answer, where what they captured is all that is left to compare.
//!
//! **The level equalities are a transaction.** `Sort(a)` against `Sort(b)`
//! gathers `a = b` instead of writing it, and the graph takes the whole list,
//! in order, only when the comparison comes out `Equal`: those constraints are
//! what that answer rests on, and an answer of `Different` or `Stuck`, or a
//! speculative attempt that failed, rests on nothing. Without this a thrown-away
//! attempt would leave constraints behind and a program with no level error
//! could fail LUS2006.
//!
//! **A `Different` wins over a `Stuck`.** Where a comparison has several
//! places — a list of arguments, a spine, a telescope, the branches of two
//! `match`es — every place is looked at, and the answer is the first
//! `Different`, else the first `Stuck`, else `Equal`. An equation that cannot
//! hold is an error at once and not one the elaborator postpones and reports
//! late.
//!
//! **Why the work is bounded.** Two glued calls of the same thing are first
//! compared by their spines, with nothing unfolded. If that says `Equal` the
//! answer is `Equal` and neither body was ever run. If it does not, they are
//! unfolded, one side at a time, and compared again. That second attempt runs
//! in [`ConvMode::Rigid`] and starts no speculation of its own: it fails, and
//! the caller that started it unfolds. So on any path into a term there is at most one speculative
//! attempt, and the work is at most twice the work of comparing the unfolded
//! forms. This is the scheme of smalltt.

mod linear;
mod rewrite;

pub use rewrite::read_by_rule;

pub(crate) use linear::reads_call;

use crate::region::Region;
use std::fmt;

use crate::eval::{
    Cx, DefStamp, Unfolding, apply_at, apply_spine, close_body, eval_at, force_at, force_at_with,
    force_borrowed, repeat_of, take_branch,
};
use crate::eval::{OpenBinder, open_telescope};
use crate::level::LevelGraph;
use crate::nat::{self, BigUint};
use crate::value::Value;
use crate::value::{Args, Closure, Elim, Env, FormValue, Head, Identity, Lazy, Spine};
use crate::value::{Levels, UnfoldHead};
use lus_term::children::branch_fields;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{
    CtorId, DecidedId, FixId, GlobalId, IdMap, Ix, LevelId, Lvl, MatchId, MetaId, Name, Origin,
    TelescopeId, TermId,
};
use lus_term::level::Variance;
use lus_term::library::Known;
use lus_term::term::BranchData;

/// Where the declared types of a list of arguments are read, so that
/// conversion skips the arguments whose declared type is a claim or a type
/// that is all there is of its values (`lang.md` 1.5). It reads the type the
/// binder, the field or the item is declared at, and never asks which terms
/// are proofs.
#[derive(Clone, Copy)]
enum Declared<'r> {
    /// No declared type is read.
    Nothing,
    /// The parameters and then the indices of a type former, at the levels
    /// of the mention (`lang.md` 1.4).
    Former(lus_term::ids::TypeConId, Levels<'r>),
    /// The parameters of the type of a constructor, and then its fields, at
    /// the levels of the mention.
    Ctor(CtorId, Levels<'r>),
    /// The binders of the type of the callee, a function type.
    Callee(Value<'r>),
    /// The fields of the type a tuple was written with.
    Tuple(Lazy<'r>),
}

/// What a comparison says about two values.
#[derive(Clone, Debug)]
pub enum Conv<'r> {
    /// They are the same value.
    Equal,
    /// They are not. The two values are the sub-values where the difference
    /// was found, and the path says where those stand inside the values that
    /// were compared.
    Different {
        /// The sub-value on the left.
        left: Value<'r>,
        /// The sub-value on the right.
        right: Value<'r>,
        /// How to get to them, outermost step first.
        path: Vec<Step>,
        /// The binders the comparison went under to reach them, outermost
        /// first. The two sub-values stand at the depth of the top of the
        /// comparison plus this many binders, so whoever quotes them has to
        /// quote them there and with these names in scope; at the outer depth
        /// a variable of one of these binders has no index and prints as `?`.
        under: Vec<Name>,
    },
    /// The comparison met an unsolved metavariable and the handler did not
    /// solve it, so the answer waits on that meta.
    Stuck(MetaId),
}

impl<'r> Conv<'r> {
    /// True for `Equal` only.
    pub fn is_equal(&self) -> bool {
        matches!(self, Conv::Equal)
    }
}

/// One step into a value, for the path of a [`Conv::Different`]. This is what
/// the type mismatch error of `lang.md` section 8 walks.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Step {
    /// The argument at this place of a call, or of a constructor.
    Argument(u32),
    /// The field at this place of a tuple.
    Field(u32),
    /// The result of a function type, or the body of a function under its
    /// binders.
    Result,
    /// The type of the binder at this place of a telescope.
    Binder(u32),
    /// The motive of a stuck `match`.
    Motive,
    /// The body of the branch at this place.
    Branch(u32),
    /// The body of a catch-all branch.
    Default,
    /// What the eliminations of a spine wait on: the scrutinee of a stuck
    /// `match`, the function of a call, the base of a projection.
    Scrutinee,
    /// The value at this place of an environment that a local function or a
    /// stuck `match` carries.
    Captured(u32),
}

impl fmt::Display for Step {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Step::Argument(place) => write!(out, "argument {place}"),
            Step::Field(place) => write!(out, "field {place}"),
            Step::Result => out.write_str("the result"),
            Step::Binder(place) => write!(out, "binder {place}"),
            Step::Motive => out.write_str("the motive"),
            Step::Branch(place) => write!(out, "branch {place}"),
            Step::Default => out.write_str("the catch-all"),
            Step::Scrutinee => out.write_str("the scrutinee"),
            Step::Captured(place) => write!(out, "captured {place}"),
        }
    }
}

/// Whether a comparison may unfold what it meets.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ConvMode {
    /// The speculative attempt: nothing is unfolded, and an answer that is not
    /// `Equal` only means that this attempt failed. A [`FlexHandler`] must not
    /// solve and must not record anything here, because the attempt may be
    /// thrown away; it answers `None`.
    Rigid,
    /// What a caller asks for: unfold whatever stands in the way.
    Full,
}

/// Where a comparison stands and what made it: the binders the two values are
/// under, whether this is the speculative attempt, and the use that asked. The
/// origin goes on the level edges, so that a universe cycle can say which use
/// made each of its steps (`lang.md` section 8).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ConvAt {
    /// How many binders the two values stand under.
    pub depth: Lvl,
    /// Whether what is in the way may be unfolded.
    pub mode: ConvMode,
    /// The use this comparison stands for.
    pub origin: Origin,
}

/// What decides an equation with an unsolved metavariable on one side.
///
/// `convert` asks the handler when it meets `?m` applied to a spine. `Some`
/// means the handler settled it, and `Some(Conv::Equal)` usually means it
/// solved the meta; `None` means it does not solve, and the answer is
/// [`Conv::Stuck`].
pub trait FlexHandler<'r> {
    /// Settles the meta of `flexible`, applied to its spine, against `other`,
    /// or declines. It gets `&mutable Cx` because solving writes to the
    /// metavariables and to the terms.
    fn flex(
        &mut self,
        cx: &mut Cx<'r>,
        at: ConvAt,
        flexible: (MetaId, &Spine<'r>),
        other: &Value<'r>,
    ) -> Result<Option<Conv<'r>>, CoreError>;
}

/// The handler of the core: it never solves, so every unsolved meta a
/// comparison meets makes the answer [`Conv::Stuck`].
pub struct NoSolving;

impl<'r> FlexHandler<'r> for NoSolving {
    fn flex(
        &mut self,
        _cx: &mut Cx<'r>,
        _at: ConvAt,
        _flexible: (MetaId, &Spine<'r>),
        _other: &Value<'r>,
    ) -> Result<Option<Conv<'r>>, CoreError> {
        Ok(None)
    }
}

/// Pairs of terms found not to convert with nothing solved, each pair as
/// written under the binders both stand under. The reading of 3.1 asks of
/// every two atoms whether they convert, the steps of the contents ask it of
/// a list and the sides of each equation in scope, and the readings of one
/// goal ask the same pairs again (`lang.md` 3.1). A pair is known while what the
/// comparison read stands: the solutions, the nodes of the store, the local
/// definitions in force and the module whose constructors are seen. A
/// level never makes two values differ, so the levels are not read.
///
/// # Invariants
///
/// `pairs` holds only pairs found apart under `under`: when what a comparison
/// reads has changed since (the solutions, the store, the definitions in force,
/// the module), the next [`note_apart`] empties `pairs` before it adds one,
/// and [`known_apart`] answers `false` for every pair until then. The table
/// only grows between two such changes.
#[derive(Default)]
pub struct Apart {
    under: Option<ApartUnder>,
    /// Each pair found apart, with the reads of the comparison that found
    /// it, which a later finding notes again.
    pairs: IdMap<(TermId, TermId, Lvl), lus_term::read_set::Kept>,
}

/// What a pair kept in [`Apart`] was compared under.
#[derive(Clone, Copy, PartialEq, Eq)]
struct ApartUnder {
    changes: u64,
    rewrites: u64,
    defs: Option<DefStamp>,
    here: Option<u32>,
}

impl ApartUnder {
    fn now<'r>(cx: &Cx<'r>) -> ApartUnder {
        ApartUnder {
            changes: cx.metas().changes(),
            rewrites: cx.store().rewrites(),
            defs: cx.def_stamp(),
            here: cx.here(),
        }
    }
}

/// Whether two values under `depth` binders convert with nothing solved and
/// every definition unfolded, as a decision reads two atoms or two lists.
/// A comparison that cannot be made is read as "not the same", and only
/// running out of depth is an error. Two values found apart are kept as
/// written, so the next reading of the same goal does not compare them
/// again.
///
/// # Cost
///
/// Quotes both values in `Folded` mode on every call, a whole-value
/// [`crate::quote::quote`] each (each memoised in [`crate::quote::Quoted`]
/// only for a value that has an identity), then one table lookup. If the pair
/// is not known apart it runs one [`convert`] in `Full` mode with
/// [`NoSolving`], and on an answer that is not `Equal` adds the pair to the
/// table. So a call that finds the pair known apart costs two quotes and no
/// comparison, and a call on a new pair costs two quotes and one comparison.
/// The arithmetic translation asks it, argument by argument, of each unknown
/// it names against every unknown it named before that its print does not
/// tell apart, so a reading of `n` unknowns calls it up to `n` squared times
/// and quotes twice each time.
///
/// # Called by
///
/// `crate::arith::translate::Translation::convertible`.
pub fn converts_unsolved<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    left: &Value<'r>,
    right: &Value<'r>,
) -> Result<bool, CoreError> {
    let written = match (
        crate::quote::quote(cx, depth, left, crate::quote::QuoteMode::Folded),
        crate::quote::quote(cx, depth, right, crate::quote::QuoteMode::Folded),
    ) {
        (Ok(left), Ok(right)) => Some((left, right)),
        _ => None,
    };
    if let Some((one, other)) = written
        && known_apart(cx, depth, one, other)
    {
        return Ok(false);
    }
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let (answer, reads) =
        lus_term::read_set::capture(|| convert(cx, levels, at, left, right, &mut NoSolving));
    match answer {
        Ok(answer) if answer.is_equal() => Ok(true),
        Ok(_) => {
            if let Some((one, other)) = written {
                note_apart(cx, depth, one, other, reads);
            }
            Ok(false)
        }
        Err(CoreError::TooDeep) => Err(CoreError::TooDeep),
        Err(_) => Ok(false),
    }
}

/// Whether the values written `left` and `right` under `depth` binders were
/// found not to convert, with nothing solved, under what stands now, with
/// the reads that found it noted again.
fn known_apart<'r>(cx: &Cx<'r>, depth: Lvl, left: TermId, right: TermId) -> bool {
    let apart = cx.apart().borrow();
    apart.under == Some(ApartUnder::now(cx))
        && apart
            .pairs
            .get(&(left, right, depth))
            .is_some_and(lus_term::read_set::replay)
}

/// Keeps that the values written `left` and `right` under `depth` binders
/// do not convert, with nothing solved, under what stands now.
fn note_apart<'r>(
    cx: &Cx<'r>,
    depth: Lvl,
    left: TermId,
    right: TermId,
    reads: lus_term::read_set::Kept,
) {
    let now = ApartUnder::now(cx);
    let mut apart = cx.apart().borrow_mut();
    if apart.under != Some(now) {
        apart.pairs.clear();
        apart.under = Some(now);
    }
    apart.pairs.insert((left, right, depth), reads);
}

/// Whether two values are the same, where `at` says they stand.
///
/// `levels` takes the `a = b` that two `Sort`s record, with `at.origin` on the
/// edges, and only when the whole comparison comes out `Equal`: they are the
/// constraints that answer rests on, and an answer that is not `Equal` rests on
/// nothing. The cycle is looked for once at the end of the run, so conversion
/// never fails on a level. `flex` is asked about every unsolved metavariable;
/// pass [`NoSolving`] to compare without solving anything.
///
/// # Cost
///
/// One [`convert_at`] from depth 0 of the recursion: see there for what it
/// walks.
///
/// # Mirrors
///
/// `lus_kernel::conv::conv` checks this again: definitional equality of two
/// values, eta for functions and none for tuples (`lang.md` 2.10).
///
/// # Called by
///
/// [`converts_unsolved`], `lus_elab::unify::Unifier::unify`,
/// `lus_elab::call::converts_as_is`, `lus_elab::block::agreed`,
/// `lus_elab::holes::Decide::proves_at`.
pub fn convert<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    at: ConvAt,
    left: &Value<'r>,
    right: &Value<'r>,
    flex: &mut dyn FlexHandler<'r>,
) -> Result<Conv<'r>, CoreError> {
    // The types a caller put in place for its scope stay known: a
    // comparison knows the type of each variable of its scope (`lang.md`
    // 1.5).
    convert_at(cx, levels, at, left, right, flex, 0)
}

/// [`convert`], where `types` gives the type of each variable around the
/// two values, by level: a variable whose type is a claim is any proof of
/// it, and one whose type has one value is that value (`lang.md` 1.5).
///
/// # Cost
///
/// That of [`convert`].
///
/// # Called by
///
/// `lus_elab::unify::Unifier::unify`, `lus_elab::unify::Unifier::round`.
pub fn convert_in<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    at: ConvAt,
    types: Option<std::rc::Rc<Vec<Value<'r>>>>,
    (left, right): (&Value<'r>, &Value<'r>),
    flex: &mut dyn FlexHandler<'r>,
) -> Result<Conv<'r>, CoreError> {
    cx.with_scope_types(types, at.depth, |cx| {
        convert_at(cx, levels, at, left, right, flex, 0)
    })
}

/// The same, counting from a depth a caller already reached.
///
/// # Cost
///
/// One traversal of the two values at once, forcing each node as it is reached
/// ([`force_borrowed`]) and going under binders by opening closures over fresh
/// variables. Linear in the size of the two values when the heads agree and
/// nothing needs unfolding. A pair of glued calls of one head is compared up to
/// three ways: a speculative walk of the spines with nothing unfolded (`Rigid`,
/// which starts no speculation of its own), then in `Full` mode a second walk
/// of the arguments when no unknown is among them, then the two unfolded by one
/// side at a time and compared again. Down a path of nested calls of the same
/// head the speculative walk re-reads the arguments once per level, so the work
/// is bounded by twice the comparison of the unfolded forms, plus that
/// re-reading. Every place of a spine, a telescope or the branches of a `match`
/// is looked at before the answer is given (`Different` wins over `Stuck`). A
/// comparison that meets an unsolved meta calls the handler `flex` once; a
/// `Sort` against a `Sort` is added to a pending list that goes to `levels` in
/// one pass only on `Equal`. The `Different` answer copies the path and the
/// names under which it was found. Recursion past [`MAX_DEPTH`] is `TooDeep`.
///
/// # Invariants
///
/// Reads the store and the signature, and writes through `cx` only what `flex`
/// does. Nothing is left in `levels` unless the answer is `Equal`.
///
/// # Called by
///
/// [`convert`], [`crate::walk::Walk::same`],
/// `lus_elab::matching::same_type`, `lus_elab::matching::fits_its_binders`.
pub fn convert_at<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    at: ConvAt,
    left: &Value<'r>,
    right: &Value<'r>,
    flex: &mut dyn FlexHandler<'r>,
    rec: u32,
) -> Result<Conv<'r>, CoreError> {
    run_at(cx, levels, at, (left, right), flex, rec, false)
}

/// Whether a term of type `found` stands where one of type `expected` is
/// asked, `types` as for [`convert_in`] (`lang.md` 1.4): a type at one level
/// is a type at every level above, so a sort on the `found` side may be at a
/// lower level than the sort it meets on the other side, at the top and in
/// the result of a function type. Anywhere else, and wherever [`convert`]
/// compares two values, two sorts are one level.
///
/// # Cost
///
/// That of [`convert`].
///
/// # Called by
///
/// `lus_elab::unify::Unifier::fit`, `lus_elab::unify::Unifier::round`.
pub fn convert_against<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    at: ConvAt,
    types: Option<std::rc::Rc<Vec<Value<'r>>>>,
    (found, expected): (&Value<'r>, &Value<'r>),
    flex: &mut dyn FlexHandler<'r>,
) -> Result<Conv<'r>, CoreError> {
    cx.with_scope_types(types, at.depth, |cx| {
        run_at(cx, levels, at, (found, expected), flex, 0, true)
    })
}

/// One run of a comparison, cumulative at its top where `cumulative` says.
fn run_at<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    at: ConvAt,
    (left, right): (&Value<'r>, &Value<'r>),
    flex: &mut dyn FlexHandler<'r>,
    rec: u32,
    cumulative: bool,
) -> Result<Conv<'r>, CoreError> {
    let mut run = Conversion {
        cx,
        levels,
        flex,
        path: Vec::new(),
        under: Vec::new(),
        top: at.depth,
        opened: Vec::new(),
        pending: Vec::new(),
        cumulative,
        reading_bound: false,
        same: IdMap::default(),
        found: Vec::new(),
        asked: 0,
        apart: IdMap::default(),
        quiet: false,
        quiet_apart: IdMap::default(),
    };
    let answer = run.values(At::of(at, rec), left, right)?;
    if answer.is_equal() {
        run.flush()?;
    }
    Ok(answer)
}

/// What a comparison carries through its own recursion: what the caller asked
/// for, and how deep it has gone.
#[derive(Clone, Copy)]
struct At {
    depth: Lvl,
    mode: ConvMode,
    origin: Origin,
    rec: u32,
}

impl At {
    /// The place a caller named, at a depth it already reached.
    fn of(at: ConvAt, rec: u32) -> At {
        At {
            depth: at.depth,
            mode: at.mode,
            origin: at.origin,
            rec,
        }
    }

    /// The part of it a handler is given.
    fn outer(self) -> ConvAt {
        ConvAt {
            depth: self.depth,
            mode: self.mode,
            origin: self.origin,
        }
    }

    /// One step deeper, or `TooDeep` at the limit. Every recursion of a
    /// comparison goes through this, and the count is the one that `eval`,
    /// `force` and `apply` are given, so one number bounds the whole stack.
    fn deeper(self) -> Result<At, CoreError> {
        if self.rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        Ok(At {
            rec: self.rec.saturating_add(1),
            ..self
        })
    }

    /// The same place, under `binders` more binders.
    fn under(self, binders: u32) -> At {
        At {
            depth: Lvl(self.depth.0.saturating_add(binders)),
            ..self
        }
    }

    /// The same place, as the speculative attempt.
    fn rigid(self) -> At {
        At {
            mode: ConvMode::Rigid,
            ..self
        }
    }
}

/// One run of `convert`, with the path it has walked so far and the level
/// equalities it has gathered.
struct Conversion<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    flex: &'a mut dyn FlexHandler<'r>,
    /// The steps from the two values that were given to the two that are being
    /// compared now. A `Different` copies it.
    path: Vec<Step>,
    /// The binders the comparison has gone under to get here, outermost
    /// first. Its length is the depth of the place less the depth of the top,
    /// so a `Different` copies it and its reader knows where the two
    /// sub-values stand.
    under: Vec<Name>,
    /// The depth the comparison started at: a variable below it is of the
    /// scope, whose types [`Cx::local_type`] gives, and one at or past it
    /// is a binder the comparison opened.
    top: Lvl,
    /// The type of each binder the comparison opened, from `top` on, where
    /// it is known (`lang.md` 1.5).
    opened: Vec<Option<Value<'r>>>,
    /// The `a = b` that `Sort` against `Sort` met, in order, and the use that
    /// made each, or `a <= b`, or two marks of mentions found to be one term.
    /// They reach the graph only through `flush`.
    pending: Vec<(LevelId, LevelId, Origin, Gathered)>,
    /// True where the left side stands where the right side is expected, so
    /// that a sort on the left may be at a lower level (`lang.md` 1.4): at the
    /// top of a comparison [`convert_against`] makes, and in the result of a
    /// function type under it. Anywhere else two sorts are one level.
    cumulative: bool,
    /// True while every value is read as it is: while it asks whether a
    /// value is the value of a binding a branch defined.
    reading_bound: bool,
    /// The pairs of glued calls captured in an environment and found `Equal`
    /// in this run by unfolding, at the depth they were compared at, each
    /// with the two values, which keeps their addresses from being reused
    /// while the pair is kept.
    same: IdMap<SameKey, (Value<'r>, Value<'r>)>,
    /// The keys of `same` in the order they were found. A pair is taken back
    /// with the level equalities its answer rests on, so a pair kept is
    /// always one whose equalities are in `pending`.
    found: Vec<SameKey>,
    /// How many times the handler was asked.
    asked: u64,
    /// The pairs of shared calls this run found different, each with what it
    /// found (`Seen`).
    apart: IdMap<Pair, Seen<'r>>,
    /// True where the handler solves nothing ([`NoSolving`]): an answer
    /// then reads no handler, and a pair is kept whether or not it was
    /// asked.
    quiet: bool,
    /// The pairs found different by the runs with nothing solved that this
    /// run makes, to compare two atoms of linear arithmetic or two calls by
    /// their arguments, kept for the next such run
    /// ([`Conversion::take_quiet`]).
    quiet_apart: IdMap<Pair, Seen<'r>>,
}

/// Two glued calls by their identity, and the depth they stand at.
type SameKey = (Identity, Identity, Lvl);

/// How a level of the variance `variance` is compared where two mentions
/// meet (`lang.md` 1.4): not at all where it is irrelevant, or a `Binder`
/// level of two calls that give every argument; at most the other where it
/// is covariant and the comparison is a fit; equal otherwise.
fn by_variance(variance: Variance, full: bool, fit: bool) -> Option<Gathered> {
    match variance {
        Variance::Irrelevant => None,
        Variance::Binder if full => None,
        Variance::Covariant if fit => Some(Gathered::Below),
        Variance::Binder | Variance::Covariant | Variance::Invariant => Some(Gathered::Equal),
    }
}

/// Whether two spines are both calls that give every argument: each starts
/// with the application of all of them, since a call carries every argument
/// (`lang.md` 2.3).
fn full_calls(left: &Spine<'_>, right: &Spine<'_>) -> bool {
    matches!(left.first(), Some(Elim::App(_))) && matches!(right.first(), Some(Elim::App(_)))
}

/// What a pair of levels a comparison gathered asks of the level graph.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Gathered {
    /// The two levels are one.
    Equal,
    /// The first is at most the second.
    Below,
    /// The two levels mark two mentions found to be one term, whose inner
    /// levels are then one (`lang.md` 1.4).
    Marks,
}

/// How far `pending` and `found` reached at a point of the run, so that what
/// came after it can be taken back.
#[derive(Clone, Copy)]
struct Mark {
    pending: usize,
    found: usize,
}

/// Two shared values compared at one depth, in one mode.
type Pair = (Identity, Identity, Lvl, ConvMode);

/// What one comparison of a [`Pair`] found: a difference below it, at the
/// steps and under the binders taken from it. The two values compared are
/// kept, so that no other value takes their identity while the run lasts.
struct Seen<'r> {
    _compared: (Value<'r>, Value<'r>),
    left: Value<'r>,
    right: Value<'r>,
    path: Vec<Step>,
    under: Vec<Name>,
    /// The count of changes to the solutions when it was found.
    changes: u64,
}

impl<'r> Conversion<'_, 'r> {
    /// A run under this one that solves nothing: it reads the bindings of
    /// the scope where `reading_bound` is false, and starts from the pairs
    /// `apart` already found different.
    ///
    /// # Cost
    ///
    /// Constant: every table starts empty but `apart`, which is moved.
    fn quiet<'b>(
        &'b mut self,
        none: &'b mut NoSolving,
        reading_bound: bool,
        apart: IdMap<Pair, Seen<'r>>,
    ) -> Conversion<'b, 'r> {
        Conversion {
            cx: &mut *self.cx,
            levels: &mut *self.levels,
            flex: none,
            path: Vec::new(),
            under: Vec::new(),
            top: self.top,
            opened: self.opened.clone(),
            pending: Vec::new(),
            cumulative: false,
            reading_bound,
            same: IdMap::default(),
            found: Vec::new(),
            asked: 0,
            apart,
            quiet: true,
            quiet_apart: IdMap::default(),
        }
    }

    // ---- the top of the comparison -----------------------------------------

    /// Whether two values are the same. Inside a branch that defines a
    /// binding as its constructor, the value the binding was bound to is that
    /// constructor too: a binding is its value (`lang.md` 2.6, 2.7). A type
    /// that names the binding and one that holds its value meet here, and
    /// where the two sides differ each is read so and compared again.
    fn values(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let mark = self.mark();
        let found = self.values_as_they_are(at, left, right)?;
        // A `match` of a type with one constructor and no field is that
        // constructor's branch once its indices are the constructor's
        // (`lang.md` 2.3). It is read so only where the two differ as they
        // are, so a comparison that needs no such reading pays nothing for it.
        if matches!(found, Conv::Different { .. }) && at.mode != ConvMode::Rigid {
            let left_taken = self.taken_by_its_indices(at, left)?;
            let right_taken = self.taken_by_its_indices(at, right)?;
            if left_taken.is_some() || right_taken.is_some() {
                let left = left_taken.unwrap_or(*left);
                let right = right_taken.unwrap_or(*right);
                return self.values(at.deeper()?, &left, &right);
            }
        }
        if !matches!(found, Conv::Different { .. }) {
            return Ok(found);
        }
        // Two numbers that are one by linear arithmetic (`lang.md` 1.5). The
        // answer rests on the atoms alone: the level equalities of the
        // comparison that failed are taken back.
        if at.mode != ConvMode::Rigid && !self.reading_bound {
            let failed = self.mark();
            if self.arithmetic(at, left, right)? == Some(true) {
                let atoms: Vec<_> = self.pending.drain(failed.pending..).collect();
                self.take_back(mark);
                self.pending.extend(atoms);
                return Ok(Conv::Equal);
            }
            self.take_back(failed);
            // A side that a rule of computation reads is compared as it
            // reads (`lang.md` 1.5).
            let read_left = self.rewritten(at, left)?;
            let read_right = match read_left {
                Some(_) => None,
                None => self.rewritten(at, right)?,
            };
            if read_left.is_some() || read_right.is_some() {
                let left = read_left.unwrap_or(*left);
                let right = read_right.unwrap_or(*right);
                let again = self.values(at.deeper()?, &left, &right)?;
                if again.is_equal() {
                    let atoms: Vec<_> = self.pending.drain(failed.pending..).collect();
                    self.take_back(mark);
                    self.pending.extend(atoms);
                    return Ok(Conv::Equal);
                }
                self.take_back(failed);
            }
        }
        if !self.reading_bound && at.mode != ConvMode::Rigid && self.cx.has_bound_values() {
            let read_left = self.read_bound(at, left)?;
            let read_right = self.read_bound(at, right)?;
            if read_left.is_some() || read_right.is_some() {
                let left = read_left.unwrap_or(*left);
                let right = read_right.unwrap_or(*right);
                return self.values(at.deeper()?, &left, &right);
            }
        }
        // Eta reads a stuck value against another or against a tuple or a
        // constructor; two values neither of which is stuck are no case of it.
        let stuck = |value: &Value<'r>| matches!(value, Value::Rigid(..) | Value::Unfold(..));
        if !stuck(left) && !stuck(right) {
            return Ok(found);
        }
        match self.eta_holds(at, left, right)? {
            true => Ok(Conv::Equal),
            false => Ok(found),
        }
    }

    /// Whether two values are one by eta for tuples and records, compared
    /// in full and solving no unknown: an attempt that fails leaves nothing
    /// behind, and the difference found as the two stand is the answer.
    fn eta_holds(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<bool, CoreError> {
        let mut none = NoSolving;
        let mut run = self.quiet(&mut none, self.reading_bound, IdMap::default());
        let full = At {
            mode: ConvMode::Full,
            ..at
        };
        // An attempt that reaches the bound of the walk does not hold: the
        // difference found as the two stand is the answer.
        let answer = match run.eta_records(full, left, right) {
            Ok(answer) => answer,
            Err(CoreError::TooDeep) => return Ok(false),
            Err(other) => return Err(other),
        };
        let pending = std::mem::take(&mut run.pending);
        if !matches!(answer, Some(Conv::Equal)) {
            return Ok(false);
        }
        self.pending.extend(pending);
        Ok(true)
    }

    /// Eta for tuples and records (`lang.md` 1.5): a value is the tuple of
    /// its fields, and a value of a `type` of one constructor that refines
    /// no index is that constructor applied to its fields. It is the last
    /// rule tried, once the two are found different as they stand and as the
    /// bindings of the scope read them: a stuck value against a tuple, or
    /// against such a constructor, is compared field by field through its
    /// projections. `None` where neither side is one.
    fn eta_records(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Option<Conv<'r>>, CoreError> {
        let at = at.deeper()?;
        // The two are read as they are, with nothing unfolded: what a call
        // unfolds to was compared already, and reaches this rule itself.
        let left = force_at_with(self.cx, *left, at.rec, Unfolding::No)?;
        let right = force_at_with(self.cx, *right, at.rec, Unfolding::No)?;
        let here = (&left, &right);
        // A some-type is told by its field `self`, and is no record of its
        // fields (`lang.md` 2.3).
        for side in [&left, &right] {
            if let Value::Tuple(ty, _) = side
                && let Value::TupleTy(closure, _) =
                    force_at(self.cx, ty.get(self.cx, at.rec)?, at.rec)?
                && let Some(binders) = self.cx.store().telescope(closure.telescope)
                && crate::check::tokens::is_some_type(self.cx, binders)
            {
                return Ok(None);
            }
        }
        // A value of a type of one constructor with no field, or of a tuple
        // type of no field, is that one value. The type of a stuck value is
        // read off its head and spine, so a value of another type is never
        // taken for it (`lang.md` 1.5).
        let fieldless = |value: &Value<'r>| -> Result<bool, CoreError> {
            Ok(match value {
                Value::Tuple(_, fields) => fields.is_empty(),
                Value::Ctor(id, ..) => {
                    let ctor = self.cx.signature().ctor(*id).ok_or(CoreError::BadId)?;
                    self.cx.store().telescope_len(ctor.own_fields) == 0
                }
                _ => false,
            })
        };
        let one_of = |value: &Value<'r>| -> Result<Option<Value<'r>>, CoreError> {
            if !matches!(value, Value::Rigid(..)) {
                return Ok(None);
            }
            let cx: &Cx<'r> = self.cx;
            let lookup = |level: Lvl| self.local_type(level);
            let locals = crate::class::Locals::Lookup(at.depth, &lookup);
            match crate::class::type_of_stuck(cx, locals, value)? {
                Some(ty) => crate::class::one_value(cx, &ty),
                None => Ok(None),
            }
        };
        let same_one = |one: &Value<'r>, other: &Value<'r>| match (one, other) {
            (Value::Ctor(a, ..), Value::Ctor(b, ..)) => a == b,
            (Value::Tuple(_, a), Value::Tuple(_, b)) => a.is_empty() && b.is_empty(),
            _ => false,
        };
        match (&left, &right) {
            (Value::Rigid(..), Value::Rigid(..)) => {
                // The other side is read only where this one has one value.
                let Some(one) = one_of(&left)? else {
                    return Ok(None);
                };
                return Ok(match one_of(&right)? {
                    Some(other) if same_one(&one, &other) => Some(Conv::Equal),
                    _ => None,
                });
            }
            (Value::Rigid(..), other) | (other, Value::Rigid(..)) if fieldless(other)? => {
                let stuck = if matches!(left, Value::Rigid(..)) {
                    &left
                } else {
                    &right
                };
                return Ok(match one_of(stuck)? {
                    Some(one) if same_one(&one, other) => Some(Conv::Equal),
                    _ => None,
                });
            }
            _ => {}
        }
        if fieldless(&left)? || fieldless(&right)? {
            return Ok(None);
        }
        match (&left, &right) {
            (Value::Tuple(ty, fields), Value::Rigid(..)) => {
                let projected =
                    self.projections(&right, &self.tuple_names(*ty, fields.len(), at)?)?;
                self.args(
                    at,
                    here,
                    (fields, &projected),
                    Step::Field,
                    Declared::Tuple(*ty),
                )
                .map(Some)
            }
            (Value::Rigid(..), Value::Tuple(ty, fields)) => {
                let projected =
                    self.projections(&left, &self.tuple_names(*ty, fields.len(), at)?)?;
                self.args(
                    at,
                    here,
                    (&projected, fields),
                    Step::Field,
                    Declared::Tuple(*ty),
                )
                .map(Some)
            }
            (Value::Ctor(id, args, levels), Value::Rigid(..)) => match self.record(*id)? {
                Some((params, names)) => {
                    let mut projected = args.get(..params).unwrap_or_default().to_vec();
                    projected.extend(self.projections(&right, &names)?);
                    self.args(
                        at,
                        here,
                        (args, &projected),
                        Step::Argument,
                        Declared::Ctor(*id, *levels),
                    )
                    .map(Some)
                }
                None => Ok(None),
            },
            (Value::Rigid(..), Value::Ctor(id, args, levels)) => match self.record(*id)? {
                Some((params, names)) => {
                    let mut projected = args.get(..params).unwrap_or_default().to_vec();
                    projected.extend(self.projections(&left, &names)?);
                    self.args(
                        at,
                        here,
                        (&projected, args),
                        Step::Argument,
                        Declared::Ctor(*id, *levels),
                    )
                    .map(Some)
                }
                None => Ok(None),
            },
            _ => Ok(None),
        }
    }

    /// The names of the fields of the type a tuple was written with, for the
    /// projections eta writes; nameless where the type is no tuple type.
    fn tuple_names(&self, ty: Lazy<'r>, count: usize, at: At) -> Result<Vec<Name>, CoreError> {
        Ok(match force_at(self.cx, ty.get(self.cx, at.rec)?, at.rec)? {
            Value::TupleTy(closure, _) => self.telescope_names(closure.telescope),
            _ => nameless(index(count)),
        })
    }

    /// `value` read as the branch of the first `match` it waits on that is
    /// taken by its indices, with the rest of its spine run on that branch;
    /// `None` where it waits on no such `match`. A `match` on a value of a
    /// type of one constructor, where the value is a proof or the
    /// constructor has no field, is that constructor's branch once the
    /// indices of the type the scrutinee was checked at convert with those
    /// the constructor gives at the projections of the scrutinee (`lang.md`
    /// 1.5, 2.3). The indices are compared with nothing solved, so one that
    /// holds an unknown is not the constructor's and the `match` waits. What
    /// the comparison asked of the universe levels joins this run's, to
    /// reach the graph only if this run's answer is `Equal`.
    fn taken_by_its_indices(
        &mut self,
        at: At,
        value: &Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        // The values met here are compared as they are, so a `match` they
        // wait on is in their spine; one a call unfolds to is met where
        // conversion unfolds the call.
        let spine = match value {
            Value::Rigid(_, spine) | Value::Flex(_, spine) | Value::Unfold(_, spine, _) => *spine,
            _ => return Ok(None),
        };
        let elims = spine.as_slice();
        let region = self.cx.region();
        for (place, elim) in elims.iter().enumerate() {
            let Elim::Match(id, env) = elim else {
                continue;
            };
            let data = self.cx.store().match_data(*id).ok_or(CoreError::BadId)?;
            if data.of.is_none() {
                continue;
            }
            // The scrutinee is the value up to this `match`, read folded: its
            // projections are read for their indices only.
            let before = Spine::of(region, &elims[..place]);
            let scrutinee = match value {
                Value::Flex(meta, _) => Value::Flex(*meta, before),
                Value::Unfold(head, ..) => Value::Rigid(folded(*head), before),
                Value::Rigid(head, _) => Value::Rigid(*head, before),
                _ => return Ok(None),
            };
            let found = crate::eval::by_indices(self.cx, &data, scrutinee, env, at.rec)?;
            let Some(found) = found else {
                continue;
            };
            let mut all = true;
            for (written, held) in &found.pairs {
                if !self.converts(at, written, held)? {
                    all = false;
                    break;
                }
            }
            if !all {
                continue;
            }
            let taken = take_branch(self.cx, &data, Some(found.ctor), found.fields, env, at.rec)?;
            let rest = Spine::of(
                region,
                elims.get(place.saturating_add(1)..).unwrap_or_default(),
            );
            return apply_spine(self.cx, taken, rest, at.rec).map(Some);
        }
        Ok(None)
    }

    /// `value` read as the constructor of a branch, with the rest of its
    /// spine run on it, where it is stuck on the value of a binding that
    /// branch defined; `None` where it is not.
    fn read_bound(&mut self, at: At, value: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
        let forced = force_at(self.cx, *value, at.rec)?;
        let Value::Rigid(head, spine) = &forced else {
            return Ok(None);
        };
        // A comparison under no more binders than the binding stands at is
        // in a closed scope of its own, whose variables are not the
        // branch's.
        let bound: Vec<(Value<'r>, Value<'r>)> = self
            .cx
            .bound_values()
            .filter(|(level, _, _)| at.depth > *level)
            .map(|(_, bound, taken)| (*bound, *taken))
            .collect();
        let region = self.cx.region();
        for (bound, taken) in bound {
            let Value::Rigid(bound_head, bound_spine) = &bound else {
                continue;
            };
            let length = bound_spine.len();
            if length > spine.len() || !same_rigid_head(head, bound_head) {
                continue;
            }
            let elims = spine.as_slice();
            let start = Value::Rigid(*head, Spine::of(region, &elims[..length]));
            if self.is_bound_value(at, &start, &bound)? {
                let rest = Spine::of(region, &elims[length..]);
                return apply_spine(self.cx, taken, rest, at.rec).map(Some);
            }
        }
        Ok(None)
    }

    /// Whether `start` is `bound`, every value read as it is and nothing
    /// solved or recorded.
    fn is_bound_value(
        &mut self,
        at: At,
        start: &Value<'r>,
        bound: &Value<'r>,
    ) -> Result<bool, CoreError> {
        let mut none = NoSolving;
        let mut run = self.quiet(&mut none, true, IdMap::default());
        Ok(run.values(at, start, bound)?.is_equal())
    }

    /// [`Self::values`], with every value read as it is.
    fn values_as_they_are(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let at = at.deeper()?;
        if same_variable(left, right) {
            return Ok(Conv::Equal);
        }
        // One value, shared, is equal to itself: a long index that two
        // types share is not walked (`lang.md` 4.2).
        if let (Some(one), Some(other)) = (left.identity(), right.identity())
            && one == other
        {
            return Ok(Conv::Equal);
        }
        // A name the checker gave a value is given to an unknown as the
        // name: it is short where the value is long, and means the value
        // wherever it is in scope (`lang.md` 4.2).
        let name = |value: &Value<'r>| match value {
            Value::Rigid(Head::Var(level), spine) => spine.is_empty() && self.cx.is_name(*level),
            _ => false,
        };
        if name(left) || name(right) {
            let left_now = force_borrowed(self.cx, left, at.rec, Unfolding::No, false)?;
            let right_now = force_borrowed(self.cx, right, at.rec, Unfolding::No, false)?;
            match (&*left_now, &*right_now) {
                (Value::Flex(..), _) if name(right) => {
                    return self.flex_values(at, &left_now, right);
                }
                (_, Value::Flex(..)) if name(left) => {
                    return self.flex_values(at, left, &right_now);
                }
                _ => {}
            }
        }
        let left = force_borrowed(self.cx, left, at.rec, Unfolding::No, false)?;
        let right = force_borrowed(self.cx, right, at.rec, Unfolding::No, false)?;
        let (left, right): (&Value, &Value) = (&left, &right);

        // A meta is asked about before anything is unfolded, so that a handler
        // solves it with the call as it was written and not with its value:
        // a list given for an array with the proof of its length, which the
        // types that name the meta name too (`lang.md` 2.10).
        if matches!(left, Value::Flex(..)) || matches!(right, Value::Flex(..)) {
            return self.flex_values(at, left, right);
        }
        let left = force_borrowed(self.cx, left, at.rec, Unfolding::No, true)?;
        let right = force_borrowed(self.cx, right, at.rec, Unfolding::No, true)?;
        let (left, right): (&Value, &Value) = (&left, &right);
        if matches!(left, Value::Flex(..)) || matches!(right, Value::Flex(..)) {
            return self.flex_values(at, left, right);
        }
        // Two lambdas are compared by their binders and then their bodies
        // (`lang.md` 2.3): a binder carries its mark (1.1), so the lambdas of
        // `linear x: Natural` and of `free x: Natural` are two functions, which eta alone
        // would not see.
        if let (Value::Lam(left_closure), Value::Lam(right_closure)) = (left, right) {
            // Two functions are values, compared as they are.
            return self.plain(|run| run.closures(at, (left, right), left_closure, right_closure));
        }
        // Eta for functions. It comes before the glued rules because an
        // unapplied local function is a value that forcing leaves as it is:
        // only applying it makes the comparison move.
        if self.is_function(left) || self.is_function(right) {
            return self.eta(at, left, right);
        }
        // `contents` of the prelude is injective, so two calls of it are the
        // same list exactly when their arguments are the same (`lang.md`
        // 2.3). The arguments are compared where the calls stand, and an
        // unknown among them is found there: nothing is unfolded.
        if let (
            Value::Unfold(UnfoldHead::Global(left_id, ..), left_spine, _),
            Value::Unfold(UnfoldHead::Global(right_id, ..), right_spine, _),
        ) = (left, right)
            && left_id == right_id
            && Some(*left_id)
                == self
                    .cx
                    .signature()
                    .builtins()
                    .global(Known::PreludeContents)
        {
            return self.spines(at, (left, right), left_spine, right_spine);
        }
        // Two calls of `Filled` with an unknown among their arguments are
        // compared by their arguments, as the declaration of `Filled` was:
        // unfolding them runs into the unknown inside the layout, where the
        // equation can no longer wait for it (`lang.md` 2.3).
        if let (
            Value::Unfold(UnfoldHead::Global(left_id, ..), left_spine, _),
            Value::Unfold(UnfoldHead::Global(right_id, ..), right_spine, _),
        ) = (left, right)
            && left_id == right_id
            && Some(*left_id) == self.cx.signature().builtins().global(Known::PreludeFilled)
            && (holds_unknown(self.cx, left, 0)? || holds_unknown(self.cx, right, 0)?)
        {
            return self.spines(at, (left, right), left_spine, right_spine);
        }
        // Two repeats of closed counts are the same list when their counts
        // are, and then their type and, past a count of zero, their copy:
        // what `.Nil` and `.Prepend` would compare, read off the calls with
        // nothing unfolded (`lang.md` 2.11).
        if let Some((left_elem, left_count, left_item)) = repeat_of(self.cx, left, at.rec)?
            && let Some((right_elem, right_count, right_item)) = repeat_of(self.cx, right, at.rec)?
        {
            if left_count != right_count {
                return Ok(self.different(left, right));
            }
            let (mine, theirs) = match left_count == BigUint::ZERO {
                true => (vec![left_elem], vec![right_elem]),
                false => (vec![left_elem, left_item], vec![right_elem, right_item]),
            };
            return self.list(at, (left, right), (&mine, &theirs), Step::Argument);
        }
        // `contents(x)`, with `x` unknown, against a list whose cells are
        // all `.Initialized` gives `x` as the list of their values (`lang.md` 2.3).
        if let Some(items) = self.contents_of_an_unknown(at, left)?
            && let Some(values) = self.full_cells(at, right)?
        {
            return self.plain(|run| run.values(at, &items, &values));
        }
        if let Some(items) = self.contents_of_an_unknown(at, right)?
            && let Some(values) = self.full_cells(at, left)?
        {
            return self.plain(|run| run.values(at, &values, &items));
        }
        if matches!(left, Value::Unfold(..)) || matches!(right, Value::Unfold(..)) {
            return self.calls(at, left, right);
        }
        if self.cast_in_the_way(left) || self.cast_in_the_way(right) {
            return self.casts(at, left, right);
        }
        if let Some(answer) = self.equalities(at, left, right)? {
            return Ok(answer);
        }
        self.shapes(at, left, right)
    }

    /// The parts of an application of `Equal`: its type and its two sides.
    fn equality_parts(&self, value: &Value<'r>) -> Option<[Value<'r>; 3]> {
        let Value::TypeCon(id, args, ..) = value else {
            return None;
        };
        if self.cx.signature().builtins().type_con(Known::PreludeEqual) != Some(*id) {
            return None;
        }
        match args.as_slice() {
            [ty, left, right] => Some([*ty, *left, *right]),
            _ => None,
        }
    }

    /// Two values of which one at least is an `Equal`, compared by what the
    /// `Equal` computes to (`lang.md` 1.5): two of them by their arguments
    /// first, and then by what each computes to. `None` where neither side
    /// is an `Equal`, or no `Equal` computes and the arguments say the answer.
    fn equalities(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Option<Conv<'r>>, CoreError> {
        let (mine, theirs) = (self.equality_parts(left), self.equality_parts(right));
        if mine.is_none() && theirs.is_none() {
            return Ok(None);
        }
        // Two of them meet by their arguments, where an unknown among them is
        // solved as at any former. What both compute to is not compared: two
        // equalities of data compute field by field, as deep as the data,
        // and two claims of one type are compared as types only where a proof
        // of one is given for the other, which their arguments decide.
        let names = [Name(0); 4];
        if let (Some(one), Some(other)) = (mine, theirs) {
            // An equality of two words and one of two numbers meet as the
            // numbers do: the first is computed to the second's form, and
            // nothing else is (`lang.md` 1.5).
            let words = |run: &mut Self, ty: &Value<'r>| -> Result<bool, CoreError> {
                Ok(crate::integer::keys_at(run.cx, ty, at.rec)?.is_some())
            };
            let numbers = |run: &mut Self, ty: &Value<'r>| -> Result<bool, CoreError> {
                let builtins = *run.cx.signature().builtins();
                Ok(match crate::eval::force_at(run.cx, *ty, at.rec)? {
                    Value::TypeCon(id, ..) => {
                        builtins.type_con(Known::PreludeNatural) == Some(id)
                            || builtins.type_con(Known::PreludeInteger) == Some(id)
                    }
                    _ => false,
                })
            };
            let here = words(self, &one[0])? && numbers(self, &other[0])?;
            let there = words(self, &other[0])? && numbers(self, &one[0])?;
            if here == there {
                return Ok(None);
            }
            let side = if here { one } else { other };
            let [ty, a, b] = side;
            let Some(numbers) =
                crate::equality::unfold_eq(self.cx, at.depth, (&ty, &a, &b), names, at.rec)?
            else {
                return Ok(None);
            };
            let (left, right) = if here {
                (numbers, *right)
            } else {
                (*left, numbers)
            };
            return self
                .plain(|run| run.values(at.deeper()?, &left, &right))
                .map(Some);
        }
        let computed = |run: &mut Self, parts: Option<[Value<'r>; 3]>| match parts {
            Some([ty, one, other]) => {
                crate::equality::unfold_eq(run.cx, at.depth, (&ty, &one, &other), names, at.rec)
            }
            None => Ok(None),
        };
        let left_now = computed(self, mine)?;
        let right_now = computed(self, theirs)?;
        if left_now.is_none() && right_now.is_none() {
            return Ok(None);
        }
        let left = left_now.unwrap_or(*left);
        let right = right_now.unwrap_or(*right);
        self.plain(|run| run.values(at.deeper()?, &left, &right))
            .map(Some)
    }

    /// Whether a value is stuck on a cast, or on a `match` taken by its
    /// indices: what Cast-Reflexivity may take away (`lang.md` 1.5).
    fn cast_in_the_way(&self, value: &Value<'r>) -> bool {
        let Value::Rigid(head, spine) = value else {
            return false;
        };
        matches!(head, Head::Cast(_))
            || spine.iter().any(|elim| match elim {
                Elim::Match(id, _) => self
                    .cx
                    .store()
                    .match_data(*id)
                    .is_some_and(|data| data.of.is_some()),
                _ => false,
            })
    }

    /// Two values of which one at least is stuck on a cast or on a `match` on
    /// a proof. Conversion tries the congruence of two casts, then Cast-Reflexivity
    /// on the left and on the right, and takes the first that holds
    /// (`lang.md` 1.5): a cast whose two types convert is its value, and a
    /// `match` on a proof whose indices convert with its constructor's is
    /// its branch. Where none holds, the two are compared as they stand.
    fn casts(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let both = matches!(
            (left, right),
            (
                Value::Rigid(Head::Cast(_), _),
                Value::Rigid(Head::Cast(_), _)
            )
        );
        if both {
            let congruent = self.attempt(at, |run, at| run.shapes(at, left, right))?;
            if congruent.is_equal() {
                return Ok(congruent);
            }
        }
        if let Some(taken) = self.cast_refl(at, left)? {
            return self.values(at.deeper()?, &taken, right);
        }
        if let Some(taken) = self.cast_refl(at, right)? {
            return self.values(at.deeper()?, left, &taken);
        }
        self.shapes(at, left, right)
    }

    /// `value` with the first cast or `match` taken by its indices it is
    /// stuck on taken away by Cast-Reflexivity, and the rest of its spine run on what is
    /// left; `None` where that step does not hold.
    fn cast_refl(&mut self, at: At, value: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
        let Value::Rigid(head, spine) = value else {
            return Ok(None);
        };
        if let Head::Cast(cast) = head {
            let (from, to) = (cast.from, cast.to);
            // A cast to a proposition is its value, as any proof is (`lang.md`
            // 1.5). The type is read by its head: computing it may cost what
            // the comparison never needs.
            if crate::class::is_claim_by_head(self.cx, &to)? || self.converts(at, &from, &to)? {
                return apply_spine(self.cx, cast.value, *spine, at.rec).map(Some);
            }
            // A constructor cast between two applications of its `type` is
            // the constructor of its fields cast, where the indices it then
            // fixes convert with the target's (`lang.md` 1.5).
            if let Some(pushed) = self.pushed_through(at, cast)? {
                return apply_spine(self.cx, pushed, *spine, at.rec).map(Some);
            }
            return Ok(None);
        }
        self.taken_by_its_indices(at, value)
    }

    /// A constructor under a cast, pushed through it: the constructor at the
    /// target's parameters with its fields cast, where the indices it fixes
    /// there convert with the target's. `None` otherwise.
    fn pushed_through(
        &mut self,
        at: At,
        cast: &crate::value::CastValue<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let Value::Ctor(ctor, args, ..) = force_at(self.cx, cast.value, at.rec)? else {
            return Ok(None);
        };
        let from = force_at(self.cx, cast.from, at.rec)?;
        let to = force_at(self.cx, cast.to, at.rec)?;
        let pushed =
            crate::eval::cast_constructor(self.cx, (&from, &to), cast.eq, (ctor, &args), at.rec)?;
        let Some((pushed, fits)) = pushed else {
            return Ok(None);
        };
        if fits {
            return Ok(Some(pushed));
        }
        let (Value::Ctor(_, whole, ..), Value::TypeCon(id, theirs, levels)) = (&pushed, &to) else {
            return Ok(None);
        };
        let decl = self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
        let owner = self.cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
        let params = self.cx.store().telescope_len(owner.own_params) as usize;
        let under = crate::eval::former_env(self.cx, *id, *levels)
            .extend(self.cx.region(), whole.iter().cloned());
        let written = self.cx.store().terms(decl.own_result_indices).to_vec();
        for (term, index) in written.into_iter().zip(theirs.iter().skip(params)) {
            let fixed = eval_at(self.cx, &under, term, at.rec)?;
            if !self.converts(at, &fixed, index)? {
                return Ok(None);
            }
        }
        Ok(Some(pushed))
    }

    /// The pairs found different with nothing solved, taken to hand to a
    /// run with nothing solved that this run makes: its own where it solves
    /// nothing itself, and otherwise the ones its runs found before. Such a
    /// run is made at every level of a comparison, to compare two atoms or
    /// two calls by their arguments, and each would compare again what one
    /// below it found. Its answers read no handler, so they hold for the
    /// next while no solution changes ([`Seen::changes`]).
    fn take_quiet(&mut self) -> IdMap<Pair, Seen<'r>> {
        match self.quiet {
            true => std::mem::take(&mut self.apart),
            false => std::mem::take(&mut self.quiet_apart),
        }
    }

    /// Takes back what [`Conversion::take_quiet`] handed out, with what the
    /// run added.
    fn give_quiet(&mut self, apart: IdMap<Pair, Seen<'r>>) {
        match self.quiet {
            true => self.apart = apart,
            false => self.quiet_apart = apart,
        }
    }

    /// Whether two values convert, as the premise of a rule: a comparison
    /// in full, which unfolds what stands in the way and reads the bindings
    /// of the scope, and solves no unknown. Its level equalities join this
    /// run only where it holds.
    fn converts(&mut self, at: At, left: &Value<'r>, right: &Value<'r>) -> Result<bool, CoreError> {
        let apart = self.take_quiet();
        let mut none = NoSolving;
        let mut run = self.quiet(&mut none, self.reading_bound, apart);
        let full = At {
            mode: ConvMode::Full,
            ..at
        };
        let answer = run.values(full, left, right);
        let kept = std::mem::take(&mut run.apart);
        let pending = std::mem::take(&mut run.pending);
        self.give_quiet(kept);
        let answer = answer?;
        if !answer.is_equal() {
            return Ok(false);
        }
        self.pending.extend(pending);
        Ok(true)
    }

    /// Whether the place `place` of a list is declared at a type that is all
    /// there is of its values, a claim or a token (`lang.md` 1.5), reading
    /// the binders before it at the values `arguments` gives.
    fn irrelevant(
        &self,
        at: At,
        declared: Declared<'r>,
        args: &[Value<'r>],
        place: usize,
    ) -> Result<bool, CoreError> {
        let Some(ty) = self.declared_type(at, declared, args, place)? else {
            return Ok(false);
        };
        let cx: &Cx<'r> = self.cx;
        let lookup = |level: Lvl| self.local_type(level);
        let locals = crate::class::Locals::Lookup(at.depth, &lookup);
        crate::class::all_there_is(cx, locals, &ty)
    }

    /// Whether one of two values of one type is stuck at a type that is all
    /// there is of its values, a claim or a token (`lang.md` 1.5). The type
    /// is read off a stuck value's head and spine.
    ///
    /// # Cost
    ///
    /// Asked only at a place found different: one type read off a stuck
    /// value, and one walk of that type.
    fn one_proof(&self, at: At, left: &Value<'r>, right: &Value<'r>) -> Result<bool, CoreError> {
        let cx: &Cx<'r> = self.cx;
        let lookup = |level: Lvl| self.local_type(level);
        for side in [right, left] {
            let locals = crate::class::Locals::Lookup(at.depth, &lookup);
            if let Some(ty) = crate::class::type_of_stuck(cx, locals, side)? {
                let locals = crate::class::Locals::Lookup(at.depth, &lookup);
                return crate::class::all_there_is(cx, locals, &ty);
            }
        }
        Ok(false)
    }

    /// The type the place `place` of a list is declared at, read at the
    /// values before it.
    fn declared_type(
        &self,
        at: At,
        declared: Declared<'r>,
        args: &[Value<'r>],
        place: usize,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let signature = self.cx.signature();
        match declared {
            Declared::Nothing => Ok(None),
            Declared::Former(id, levels) => {
                let read = crate::eval::read_former(self.cx, id, levels)?;
                let params = self.cx.store().telescope_len(read.params) as usize;
                let (params_id, indices_id) = (read.params, read.indices);
                match place < params {
                    true => self.telescope_type(at, read.env, params_id, args, place),
                    false => {
                        let env = read
                            .env
                            .extend(self.cx.region(), args.iter().take(params).cloned());
                        let rest = args.get(params..).unwrap_or_default();
                        self.telescope_type(at, env, indices_id, rest, place - params)
                    }
                }
            }
            Declared::Ctor(id, levels) => {
                let read = crate::eval::read_ctor(self.cx, id, levels)?;
                let owner = signature.type_con(read.type_con).ok_or(CoreError::BadId)?;
                let params = self.cx.store().telescope_len(owner.own_params) as usize;
                let (params_id, fields_id) = (owner.own_params, read.fields);
                match place < params {
                    true => self.telescope_type(at, read.env, params_id, args, place),
                    false => {
                        let env = read
                            .env
                            .extend(self.cx.region(), args.iter().take(params).cloned());
                        let rest = args.get(params..).unwrap_or_default();
                        self.telescope_type(at, env, fields_id, rest, place - params)
                    }
                }
            }
            Declared::Callee(ty) => match force_at(self.cx, ty, at.rec)? {
                Value::Pi(closure, _) => {
                    self.telescope_type(at, closure.env, closure.telescope, args, place)
                }
                _ => Ok(None),
            },
            Declared::Tuple(ty) => match force_at(self.cx, ty.get(self.cx, at.rec)?, at.rec)? {
                Value::TupleTy(closure, _) => {
                    self.telescope_type(at, closure.env, closure.telescope, args, place)
                }
                _ => Ok(None),
            },
        }
    }

    /// The type of the binder at `place` of a telescope over `env`, with the
    /// binders before it at the values `arguments` gives.
    fn telescope_type(
        &self,
        at: At,
        env: Env<'r>,
        telescope: TelescopeId,
        args: &[Value<'r>],
        place: usize,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?;
        let Some(binder) = binders.get(place) else {
            return Ok(None);
        };
        let ty = binder.ty;
        let Some(before) = args.get(..place) else {
            return Ok(None);
        };
        let env = env.extend(self.cx.region(), before.iter().cloned());
        eval_at(self.cx, &env, ty, at.rec).map(Some)
    }

    /// The type of a global, where a spine on it is compared.
    fn callee_type(&self, value: &Value<'r>) -> Result<Declared<'r>, CoreError> {
        let id = match value {
            Value::Rigid(Head::Global(id, ..), _)
            | Value::Unfold(UnfoldHead::Global(id, ..), _, _) => *id,
            // A variable of the scope is read by its type, where the caller
            // knows it.
            Value::Rigid(Head::Var(level), _) => {
                return Ok(match self.local_type(*level) {
                    Some(ty) => Declared::Callee(ty),
                    None => Declared::Nothing,
                });
            }
            _ => return Ok(Declared::Nothing),
        };
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        Ok(Declared::Callee(eval_at(
            self.cx,
            &Env::empty(),
            decl.ty,
            0,
        )?))
    }

    /// Two values of which one at least is a call that may unfold, compared
    /// once in a run.
    ///
    /// A body may hold one call twice, as `bitwise` holds `rest` in
    /// `natural_sum(rest, rest)`: comparing two such bodies compares the two `rest`
    /// in the walk of the arguments and again in what `natural_sum` unfolds to, at
    /// every level, and that is `2^w` comparisons for `w` levels. So a pair
    /// of shared values found different is kept, and asked again it gives
    /// the same difference. It is kept only where the handler was not asked
    /// on the way, or solves nothing, and read only while no solution has
    /// changed since: then the comparison reads nothing that could answer
    /// otherwise.
    fn calls(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let pair = match (left.identity(), right.identity()) {
            (Some(one), Some(other)) => Some((one, other, at.depth, at.mode)),
            _ => None,
        };
        let changes = self.cx.metas().changes();
        if let Some(seen) = pair.and_then(|pair| self.apart.get(&pair))
            && seen.changes == changes
        {
            let mut path = self.path.clone();
            path.extend_from_slice(&seen.path);
            let mut under = self.under.clone();
            under.extend_from_slice(&seen.under);
            return Ok(Conv::Different {
                left: seen.left,
                right: seen.right,
                path,
                under,
            });
        }
        let (asked, steps, binders) = (self.asked, self.path.len(), self.under.len());
        let answer = self.unfolding(at, left, right)?;
        if let Some(pair) = pair
            && (self.quiet || self.asked == asked)
            && let Conv::Different {
                left: found_left,
                right: found_right,
                path,
                under,
            } = &answer
        {
            let seen = Seen {
                _compared: (*left, *right),
                left: *found_left,
                right: *found_right,
                path: path.get(steps..).unwrap_or_default().to_vec(),
                under: under.get(binders..).unwrap_or_default().to_vec(),
                changes,
            };
            self.apart.insert(pair, seen);
        }
        Ok(answer)
    }

    /// [`Conversion::calls`], with nothing kept: the two calls of one head
    /// by their arguments, and otherwise unfolded.
    fn unfolding(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        if let (Value::Unfold(left_head, left_spine, _), Value::Unfold(right_head, right_spine, _)) =
            (left, right)
            && same_head(left_head, right_head)
        {
            let attempt = self.attempt(at, |run, at| {
                run.glued(
                    at,
                    (left, right),
                    (left_head, left_spine),
                    (right_head, right_spine),
                )
            })?;
            if attempt.is_equal() {
                return Ok(Conv::Equal);
            }
            // Inside an attempt that is already speculative there is no second
            // one: this attempt fails and the caller that started it unfolds.
            if at.mode == ConvMode::Rigid {
                return Ok(attempt);
            }
            // Two calls of one constant are compared by their arguments
            // before either unfolds, each argument as far as it takes: an
            // argument that differs only by unfolding is unfolded there, and
            // a body that names its argument twice never doubles the work.
            // Where an unknown stands in them the arguments are not compared
            // so, since an equation solved there would hold whether the
            // calls are the same or not.
            let unknown =
                holds_unknown(self.cx, left, at.rec)? || holds_unknown(self.cx, right, at.rec)?;
            if !unknown {
                let mark = self.mark();
                let full = self.glued(
                    at,
                    (left, right),
                    (left_head, left_spine),
                    (right_head, right_spine),
                )?;
                if full.is_equal() {
                    return Ok(Conv::Equal);
                }
                self.take_back(mark);
            }
            let unfolded = self.unfolded_kept(at, left, right)?;
            // Where an unknown kept the arguments from being compared, they
            // are compared with nothing solved once unfolding finds the
            // calls different: two calls of equal arguments are one, as the
            // kernel finds them, and arithmetic may make arguments equal
            // that unfold apart (`lang.md` 1.5).
            if unknown && matches!(unfolded, Conv::Different { .. }) {
                let apart = self.take_quiet();
                let mut none = NoSolving;
                let mut run = self.quiet(&mut none, self.reading_bound, apart);
                let args = run.glued(
                    at,
                    (left, right),
                    (left_head, left_spine),
                    (right_head, right_spine),
                );
                let kept = std::mem::take(&mut run.apart);
                let pending = std::mem::take(&mut run.pending);
                self.give_quiet(kept);
                if args?.is_equal() {
                    self.pending.extend(pending);
                    return Ok(Conv::Equal);
                }
            }
            return Ok(unfolded);
        }
        if at.mode == ConvMode::Rigid {
            return Ok(self.different(left, right));
        }
        self.unfolded_kept(at, left, right)
    }

    /// The list `contents` is called with, when the value is that call and
    /// the list is an unknown: unfolding the call would wait on it.
    fn contents_of_an_unknown(
        &mut self,
        at: At,
        value: &Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let Value::Unfold(UnfoldHead::Global(id, ..), spine, _) = value else {
            return Ok(None);
        };
        if Some(*id)
            != self
                .cx
                .signature()
                .builtins()
                .global(Known::PreludeContents)
        {
            return Ok(None);
        }
        let [Elim::App(args)] = spine.as_slice() else {
            return Ok(None);
        };
        let [_, items] = args.as_ref() else {
            return Ok(None);
        };
        Ok(match force_at(self.cx, *items, at.rec)? {
            Value::Flex(..) => Some(*items),
            _ => None,
        })
    }

    /// The list of the values of a list of contents whose cells are all
    /// `.Initialized`, and `None` for any other list. `contents` is injective, so it
    /// is the one list whose `contents` the value is (`lang.md` 2.3). A tail
    /// that is itself a call of `contents` gives the list it is called with.
    fn full_cells(&mut self, at: At, list: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
        full_cells(self.cx, list, at.rec)
    }

    /// A speculative attempt, in `Rigid` mode. An answer that is not `Equal`
    /// is thrown away, so the level equalities the attempt gathered are taken
    /// back: they were the constraints of an answer that does not stand. The
    /// path is taken back by `step`, and a meta that a handler solved is not,
    /// which is why a handler must not solve in `Rigid` mode.
    fn attempt(
        &mut self,
        at: At,
        work: impl FnOnce(&mut Self, At) -> Result<Conv<'r>, CoreError>,
    ) -> Result<Conv<'r>, CoreError> {
        let mark = self.mark();
        let answer = work(self, at.rigid());
        if !matches!(answer, Ok(Conv::Equal)) {
            self.take_back(mark);
        }
        answer
    }

    /// How far the run has gathered level equalities and equal pairs.
    #[inline(always)]
    fn mark(&self) -> Mark {
        Mark {
            pending: self.pending.len(),
            found: self.found.len(),
        }
    }

    /// Takes back the level equalities gathered since `mark`, and the equal
    /// pairs found since, whose answers rest on those equalities.
    #[inline(always)]
    fn take_back(&mut self, mark: Mark) {
        self.pending.truncate(mark.pending);
        if self.found.len() > mark.found {
            for key in self.found.drain(mark.found..) {
                self.same.remove(&key);
            }
        }
    }

    /// Whether two mentions are of one global, with the levels at which
    /// their instances stand apart gathered by their variance (`lang.md`
    /// 1.4): two calls of one definition are compared by their arguments,
    /// and a recursion at a variable is never unfolded to tell two instances
    /// apart. `full` says both are calls that give every argument, where a
    /// `Binder` level is read nowhere; `fit` says the left one is to fit the
    /// right one, where a `Covariant` level is at most the other's.
    fn one_definition(
        &mut self,
        at: At,
        (left, left_levels): (GlobalId, &Levels<'r>),
        (right, right_levels): (GlobalId, &Levels<'r>),
        (full, fit): (bool, bool),
    ) -> bool {
        if left != right {
            return false;
        }
        let apart = crate::instance::apart(
            self.cx.signature().level_context(left),
            left_levels.as_slice(),
            right_levels.as_slice(),
        );
        let origin = at.origin;
        self.pending
            .extend(apart.into_iter().filter_map(|(one, other, variance)| {
                let gathered = by_variance(variance, full, fit)?;
                Some((one, other, origin, gathered))
            }));
        // The inner levels each reads are one where the two are one term.
        let scheme = self.cx.signature().level_context(left);
        if let Some(place) = scheme.and_then(|scheme| {
            scheme
                .mark
                .and_then(|mark| scheme.levels.binary_search(&mark).ok())
        }) && let (Some(&one), Some(&other)) = (
            left_levels.as_slice().get(place),
            right_levels.as_slice().get(place),
        ) && one != other
        {
            self.pending.push((one, other, origin, Gathered::Marks));
        }
        true
    }

    /// Two mentions of the former `id` are one type where its levels are
    /// compared by their variance (`lang.md` 1.4): an invariant level is
    /// equal, a covariant one at most the other's where the comparison is a
    /// fit, as two sorts are. A mention that writes no instance stands at
    /// the own levels of the former there.
    fn kept_levels(
        &mut self,
        at: At,
        id: lus_term::ids::TypeConId,
        (left, right): (Levels<'r>, Levels<'r>),
    ) {
        if left.is_empty() && right.is_empty() {
            return;
        }
        let Some(scheme) = self.cx.signature().former_context(id) else {
            return;
        };
        let fit = self.cumulative;
        let pairs: Vec<(LevelId, LevelId, Gathered)> = scheme
            .levels
            .iter()
            .enumerate()
            .filter_map(|(place, &own)| {
                let gathered = by_variance(scheme.variance_of(own)?, false, fit)?;
                let side = |levels: Levels<'r>| *levels.as_slice().get(place).unwrap_or(&own);
                Some((side(left), side(right), gathered))
            })
            .filter(|(one, other, _)| one != other)
            .collect();
        let origin = at.origin;
        self.pending.extend(
            pairs
                .into_iter()
                .map(|(one, other, gathered)| (one, other, origin, gathered)),
        );
        // The inner levels each reads are one where the two are one type.
        if let Some(place) = scheme
            .mark
            .and_then(|mark| scheme.levels.binary_search(&mark).ok())
            && let (Some(&one), Some(&other)) =
                (left.as_slice().get(place), right.as_slice().get(place))
            && one != other
        {
            self.pending.push((one, other, origin, Gathered::Marks));
        }
    }

    /// Writes every level equality the comparison gathered, in the order they
    /// were met. Only an answer of `Equal` does this.
    fn flush(&mut self) -> Result<(), CoreError> {
        for (left, right, origin, gathered) in std::mem::take(&mut self.pending) {
            if gathered == Gathered::Marks {
                self.levels.link_marks(self.cx, left, right, origin)?;
                continue;
            }
            // An inner level is a level of the graph once it is asked for.
            let left = self.levels.resolve(self.cx, left)?;
            let right = self.levels.resolve(self.cx, right)?;
            match gathered {
                Gathered::Below => self.levels.add_le(left, right, origin)?,
                _ => self.levels.add_eq(left, right, origin)?,
            }
        }
        Ok(())
    }

    /// [`Conversion::unfolded`], where two glued calls already found `Equal`
    /// by it, at this depth in this run, are not unfolded again. An
    /// environment is shared by every value made under it, so the calls it
    /// captured are met again: the stuck `match` of `natural_sum(f(n), x)`, with
    /// `f(n)` that unfolds to `natural_sum(f(n - 1), x)`, captured `f(n - 1)`, whose
    /// own stuck `match` captured `f(n - 2)`, and so on. Compared again at
    /// each level, the pairs cost `2^n`. So a pair compared as a captured
    /// value is kept. Any other pair is compared once in most runs, and is
    /// unfolded at once: this lies on the hottest path of conversion, and a
    /// key looked up there for nothing costs a short run more than it saves.
    #[inline(always)]
    fn unfolded_kept(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let captured = matches!(self.path.last(), Some(Step::Captured(_)));
        let glued = matches!((left, right), (Value::Unfold(..), Value::Unfold(..)));
        if !glued || (!captured && self.same.is_empty()) {
            return self.unfolded(at, left, right);
        }
        self.unfolded_remembered(at, captured, left, right)
    }

    /// [`Conversion::unfolded_kept`] where a pair may be kept or found.
    #[inline(never)]
    fn unfolded_remembered(
        &mut self,
        at: At,
        captured: bool,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let key = || {
            left.identity()
                .zip(right.identity())
                .map(|(one, other)| (one, other, at.depth))
        };
        if !self.same.is_empty() && key().is_some_and(|key| self.same.contains_key(&key)) {
            return Ok(Conv::Equal);
        }
        let answer = self.unfolded(at, left, right);
        if captured
            && matches!(answer, Ok(Conv::Equal))
            && let Some(key) = key()
        {
            self.same.insert(key, (*left, *right));
            self.found.push(key);
        }
        answer
    }

    /// The two values compared again with one side unfolded, and the other
    /// left as it was written.
    ///
    /// One side at a time, so that a meta one side unfolds to meets the other
    /// side as the call it was: a handler solves it with that call and not
    /// with what the call computes to. `append(nil, ?right)` against
    /// `replicate(n, uninit)` solves `?right` with `replicate(n, uninit)`.
    /// Unfolding both at once would give it the `match` that `replicate`
    /// unfolds to. The side that unfolds to a meta goes first; otherwise the
    /// left does, and the next call of `values` unfolds the right if it is
    /// still in the way.
    ///
    /// When both sides unfold to the same meta, the two forced sides are
    /// compared as they are: the meta against itself is decided by its
    /// arguments, and handing it the other side's call instead would ask a
    /// handler to solve a meta with a call that holds it.
    fn unfolded(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let left_glued = matches!(left, Value::Unfold(..));
        let right_glued = matches!(right, Value::Unfold(..));
        if left_glued && right_glued {
            let forced = force_at_with(self.cx, *left, at.rec, Unfolding::All)?;
            let other = force_at_with(self.cx, *right, at.rec, Unfolding::All)?;
            match (&forced, &other) {
                (Value::Flex(one, _), Value::Flex(two, _)) if one == two => {
                    return self.values(at, &forced, &other);
                }
                (Value::Flex(..), _) => return self.values(at, &forced, right),
                (_, Value::Flex(..)) => return self.values(at, left, &other),
                // The higher of two constants unfolds first: the lower may be
                // what the higher unfolds to, and is then met as it is. Two of
                // one height unfold one after the other, the left first.
                _ => match self.higher(left, right) {
                    Some(false) => return self.values(at, left, &other),
                    _ => return self.values(at, &forced, right),
                },
            }
        }
        if left_glued {
            let forced = force_at_with(self.cx, *left, at.rec, Unfolding::All)?;
            return self.values(at, &forced, right);
        }
        let forced = force_at_with(self.cx, *right, at.rec, Unfolding::All)?;
        self.values(at, left, &forced)
    }

    /// Which of two glued calls of two constants is the higher: `Some(true)`
    /// for the left, `Some(false)` for the right, `None` for one height or
    /// for a call that is no constant's.
    fn higher(&self, left: &Value<'r>, right: &Value<'r>) -> Option<bool> {
        let (
            Value::Unfold(UnfoldHead::Global(left_id, ..), _, _),
            Value::Unfold(UnfoldHead::Global(right_id, ..), _, _),
        ) = (left, right)
        else {
            return None;
        };
        let store = self.cx.store();
        let signature = self.cx.signature();
        let (left, right) = (
            signature.height(store, *left_id),
            signature.height(store, *right_id),
        );
        match left.cmp(&right) {
            std::cmp::Ordering::Greater => Some(true),
            std::cmp::Ordering::Less => Some(false),
            std::cmp::Ordering::Equal => None,
        }
    }

    /// Two glued calls of the same thing, compared without unfolding: what the
    /// head holds, then the spines.
    fn glued(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        left: (&UnfoldHead<'r>, &Spine<'r>),
        right: (&UnfoldHead<'r>, &Spine<'r>),
    ) -> Result<Conv<'r>, CoreError> {
        let mut places = Places::default();
        if let (UnfoldHead::Global(left_id, mine), UnfoldHead::Global(right_id, theirs)) =
            (left.0, right.0)
        {
            let full = full_calls(left.1, right.1);
            let fit = self.cumulative;
            self.one_definition(at, (*left_id, mine), (*right_id, theirs), (full, fit));
        }
        if let (UnfoldHead::Fix(left_id, left_env), UnfoldHead::Fix(right_id, right_env)) =
            (left.0, right.0)
        {
            let heads =
                self.local_functions(at, here, (*left_id, left_env), (*right_id, right_env))?;
            if let Some(settled) = places.add(heads) {
                return Ok(settled);
            }
        }
        let spines = self.spines(at, here, left.1, right.1)?;
        Ok(places.add(spines).unwrap_or_else(|| places.done()))
    }

    /// Two local functions. The same id is the cheap answer: the two are the
    /// same term, so only what they captured is left to compare. Two ids are
    /// not a difference, because `quote` gives a copy a new id, and a value
    /// has to be convertible with its own quotation.
    fn local_functions(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        left: (FixId, &Env<'r>),
        right: (FixId, &Env<'r>),
    ) -> Result<Conv<'r>, CoreError> {
        // A local function is a value, compared as it is.
        self.plain(|run| {
            if left.0 == right.0 {
                return run.envs(at, here, left.1, right.1);
            }
            run.fix_parts(at, here, left, right)
        })
    }

    /// Two local functions with different ids, compared by what they hold:
    /// the kind, whether they unfold, the telescope binder by binder, the
    /// result, and the body.
    ///
    /// The telescope and the result stand where the `Fix` does; the body
    /// stands under the binders and then the function itself. So
    /// both sides are opened under the same fresh variables, and the body
    /// under one more that stands for the function on both sides: that is
    /// what makes two recursive bodies comparable with nothing unfolded.
    /// Every part is evaluated under its own side's environment, so what the
    /// two captured is compared as far as the parts read it, and no further.
    fn fix_parts(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        left: (FixId, &Env<'r>),
        right: (FixId, &Env<'r>),
    ) -> Result<Conv<'r>, CoreError> {
        let left_data = self.cx.store().fix_data(left.0).ok_or(CoreError::BadId)?;
        let right_data = self.cx.store().fix_data(right.0).ok_or(CoreError::BadId)?;
        // The name is for printing, and no rule of the core reads one.
        if left_data.kind != right_data.kind || left_data.unfold != right_data.unfold {
            return Ok(self.different(here.0, here.1));
        }
        let left_closure = Closure {
            env: *left.1,
            telescope: left_data.telescope,
            body: left_data.body,
        };
        let right_closure = Closure {
            env: *right.1,
            telescope: right_data.telescope,
            body: right_data.body,
        };

        let mut places = Places::default();
        let binders = self.binders(at, here, &left_closure, &right_closure)?;
        if let Some(settled) = places.add(binders) {
            return Ok(settled);
        }

        let count = self.cx.store().telescope_len(left_data.telescope);
        let fresh = fresh_values(self.cx.region(), at.depth, count);
        let left_result = close_body(
            self.cx,
            &Closure {
                body: left_data.result,
                ..left_closure
            },
            &fresh,
            at.rec,
        )?;
        let right_result = close_body(
            self.cx,
            &Closure {
                body: right_data.result,
                ..right_closure
            },
            &fresh,
            at.rec,
        )?;
        let names = self.telescope_names(left_data.telescope);
        let types: Vec<Value<'r>> = open_telescope(self.cx, &left_closure, &fresh, at.rec)?
            .iter()
            .map(|binder| binder.ty)
            .collect();
        let result = self.typed(at.depth, &types, |run| {
            run.beneath(&names, |run| {
                run.step(Step::Result, |run| {
                    run.values(at.under(count), &left_result, &right_result)
                })
            })
        })?;
        if let Some(settled) = places.add(result) {
            return Ok(settled);
        }

        // One variable stands for the function on both sides, so a call of
        // itself on the left and one on the right are the same variable.
        let mut under = fresh.to_vec();
        under.push(Value::var(Lvl(at.depth.0.saturating_add(count))));
        let left_body = close_body(self.cx, &left_closure, &under, at.rec)?;
        let right_body = close_body(self.cx, &right_closure, &under, at.rec)?;
        // The body stands under the binders and then the function itself,
        // so its name comes last.
        let mut names = names;
        names.push(left_data.name);
        // The function itself is of its own type: its binders to its result.
        let mut types = types;
        types.push(Value::Pi(
            Closure {
                body: left_data.result,
                ..left_closure
            },
            lus_term::term::PiClass::Computed,
        ));
        let body = self.typed(at.depth, &types, |run| {
            run.beneath(&names, |run| {
                run.step(Step::Result, |run| {
                    run.values(at.under(count.saturating_add(1)), &left_body, &right_body)
                })
            })
        })?;
        Ok(places.add(body).unwrap_or_else(|| places.done()))
    }

    // ---- metavariables -----------------------------------------------------

    /// One side, or both, is an unsolved meta applied to a spine. The same
    /// meta on both sides is settled here; everything else goes to the
    /// handler, and `Stuck` is what a handler that declines gives.
    fn flex_values(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        // `?m sp` against `?m sp'`: convertible spines make them equal, but
        // they are not the only thing that does, so this is a speculative
        // attempt. Nothing it does may stand, or a handler would solve a meta
        // of `sp` on an equation that was never established.
        if let (Value::Flex(left_meta, left_spine), Value::Flex(right_meta, right_spine)) =
            (left, right)
            && left_meta == right_meta
        {
            // A meta that reads its own scope is compared with one that
            // reads another by the values of the two scopes.
            let (mine, theirs) = (
                with_scope(self.cx, *left_meta, left_spine, right_spine),
                with_scope(self.cx, *left_meta, right_spine, left_spine),
            );
            let attempt =
                self.attempt(at, |run, at| run.spines(at, (left, right), &mine, &theirs))?;
            if attempt.is_equal() {
                return Ok(Conv::Equal);
            }
            // One equation, one call: the handler hears about this meta once,
            // so that this pending attempt is reported once.
            self.asked = self.asked.saturating_add(1);
            let answer = self
                .flex
                .flex(self.cx, at.outer(), (*left_meta, left_spine), right)?;
            return Ok(answer.unwrap_or(Conv::Stuck(*left_meta)));
        }
        self.asked = self.asked.saturating_add(1);
        if let Value::Flex(meta, spine) = left
            && let Some(answer) = self.flex.flex(self.cx, at.outer(), (*meta, spine), right)?
        {
            return Ok(answer);
        }
        if let Value::Flex(meta, spine) = right
            && let Some(answer) = self.flex.flex(self.cx, at.outer(), (*meta, spine), left)?
        {
            return Ok(answer);
        }
        match (left, right) {
            (Value::Flex(meta, _), _) | (_, Value::Flex(meta, _)) => Ok(Conv::Stuck(*meta)),
            // `flex_values` is only called with a `Flex` on one side.
            _ => Ok(self.different(left, right)),
        }
    }

    // ---- functions ---------------------------------------------------------

    /// True for a value that is a function and has nothing applied to it: a
    /// `Lam`, or a local function waiting for its arguments.
    fn is_function(&self, value: &Value<'r>) -> bool {
        self.arity(value).is_some()
    }

    /// How many arguments such a function takes, and `None` for a value that
    /// is not one.
    fn arity(&self, value: &Value<'r>) -> Option<u32> {
        match value {
            Value::Lam(closure) => Some(self.cx.store().telescope_len(closure.telescope)),
            Value::Unfold(UnfoldHead::Fix(id, _), spine, _) if spine.is_empty() => {
                self.waiting_fix(*id)
            }
            Value::Rigid(Head::Fix(id, _), spine) if spine.is_empty() => self.waiting_fix(*id),
            // A cast between two function types of one count and one kind is
            // a function (`lang.md` 1.5).
            Value::Rigid(Head::Cast(cast), spine) if spine.is_empty() => {
                match (
                    force_at(self.cx, cast.from, 0).ok()?,
                    force_at(self.cx, cast.to, 0).ok()?,
                ) {
                    (Value::Pi(mine, one), Value::Pi(theirs, other)) if one == other => {
                        let count = self.cx.store().telescope_len(mine.telescope);
                        (count == self.cx.store().telescope_len(theirs.telescope)).then_some(count)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// How many binders a local function has, when it has any. One with none
    /// is a call and not a function value.
    fn waiting_fix(&self, id: FixId) -> Option<u32> {
        let data = self.cx.store().fix_data(id)?;
        let binders = self.cx.store().telescope_len(data.telescope);
        (binders > 0).then_some(binders)
    }

    /// Two functions that are not both lambdas, compared by applying both to
    /// the same fresh variables. A value that is not a function is applied the
    /// same way, which is eta for functions (`lang.md` 2.3); there is no such
    /// rule for tuples and records (2.10). A local function against a lambda
    /// comes here too: the rule on binders names two lambdas.
    fn eta(&mut self, at: At, left: &Value<'r>, right: &Value<'r>) -> Result<Conv<'r>, CoreError> {
        self.plain(|run| run.eta_plain(at, left, right))
    }

    /// [`Conversion::eta`], with the sorts it meets compared as one level.
    fn eta_plain(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let (left_arity, right_arity) = (self.arity(left), self.arity(right));
        if let (Some(left_arity), Some(right_arity)) = (left_arity, right_arity)
            && left_arity != right_arity
        {
            return Ok(self.different(left, right));
        }
        let Some(count) = left_arity.or(right_arity) else {
            return Ok(self.different(left, right));
        };
        // A glued call beside a function hides what it is. Two values of one
        // type take the same arguments, and whoever asks about two values of
        // two types is owed an answer: a call that computes to a function of
        // another count of binders, or to no function, is another value.
        for (own, other) in [(left_arity, left), (right_arity, right)] {
            if own.is_some() || !matches!(other, Value::Unfold(..)) {
                continue;
            }
            let computed = force_at_with(self.cx, *other, at.rec, Unfolding::All)?;
            let fits = match self.arity(&computed) {
                Some(found) => found == count,
                None => takes_arguments(&computed),
            };
            if !fits {
                return Ok(self.different(left, right));
            }
        }
        // A value that takes no argument is no function, whatever its type
        // says, and applying it would be an arity error and not an answer.
        if !takes_arguments(left) || !takes_arguments(right) {
            return Ok(self.different(left, right));
        }
        // The names of the side that is a function; the other one may be a
        // stuck value, which has none to give.
        let names = if left_arity.is_some() {
            self.names_of(left, count)
        } else {
            self.names_of(right, count)
        };
        let fresh = fresh_values(self.cx.region(), at.depth, count);
        let left = apply_at(self.cx, *left, fresh, at.rec)?;
        let right = apply_at(self.cx, *right, fresh, at.rec)?;
        self.beneath(&names, |run| {
            run.step(Step::Result, |run| {
                run.values(at.under(count), &left, &right)
            })
        })
    }

    /// The names of the binders of a function value. A value that has none to
    /// give answers `count` nameless ones, so that the list is always as long
    /// as the binders the comparison goes under.
    fn names_of(&self, value: &Value<'r>, count: u32) -> Vec<Name> {
        let telescope = match value {
            Value::Lam(closure) => Some(closure.telescope),
            Value::Unfold(UnfoldHead::Fix(id, _), _, _) | Value::Rigid(Head::Fix(id, _), _) => {
                self.cx.store().fix_data(*id).map(|data| data.telescope)
            }
            _ => None,
        };
        match telescope {
            Some(telescope) => self.telescope_names(telescope),
            None => nameless(count),
        }
    }

    // ---- the shapes that are left ------------------------------------------

    /// Two values that are neither glued nor functions nor metas: compared by
    /// what they are.
    /// Whether two function types written with two classes are of one kind
    /// (`lang.md` 2.5): one is written `ghost` and the other, with its class
    /// computed, is erased by its result and its binders. The kind is read
    /// with no type for the variables in scope, so a type variable counts as
    /// `linear` and leaves the function running: an answer of one kind holds
    /// whatever they stand for. An error in the reading is an answer of two.
    ///
    /// # Cost
    ///
    /// One [`crate::class::class_of`] of the function type whose class is
    /// computed: it opens its binders and reads its result.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::conv::one_kind`, two function types of one kind
    /// (`lang.md` 2.5).
    ///
    /// # Called by
    ///
    /// [`Conversion::shapes`].
    fn one_kind(
        &self,
        at: At,
        left: (&Value<'r>, lus_term::term::PiClass),
        right: (&Value<'r>, lus_term::term::PiClass),
    ) -> bool {
        use lus_term::term::PiClass;
        let computed = match (left.1, right.1) {
            (PiClass::Zero, PiClass::Computed) => right.0,
            (PiClass::Computed, PiClass::Zero) => left.0,
            _ => return false,
        };
        let none = |_: Lvl| None;
        let locals = crate::class::Locals::Lookup(at.depth, &none);
        matches!(
            crate::class::class_of(self.cx, locals, computed),
            Ok(crate::class::Class4::Zero)
        )
    }

    fn shapes(
        &mut self,
        at: At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        match (left, right) {
            // Two decided holes are the same when their goals are, whatever
            // each is applied to (`lang.md` 3.1).
            (
                Value::Rigid(Head::Decided(left_id, left_env), left_spine),
                Value::Rigid(Head::Decided(right_id, right_env), right_spine),
            ) if let (Some(left_goal), Some(right_goal)) = (
                decided_goal(self.cx, (*left_id, left_env), left_spine, at.rec)?,
                decided_goal(self.cx, (*right_id, right_env), right_spine, at.rec)?,
            ) =>
            {
                match self.plain(|run| run.values(at, &left_goal, &right_goal))? {
                    Conv::Different { .. } => Ok(self.different(left, right)),
                    answer => Ok(answer),
                }
            }
            (Value::Rigid(left_head, left_spine), Value::Rigid(right_head, right_spine)) => {
                // `lane` of a vector that is still an unknown may compute to
                // any other call once the vector is known (`lang.md` 2.10):
                // against another head it waits, and is no difference yet.
                let same_global = matches!(
                    (left_head, right_head),
                    (Head::Global(one, ..), Head::Global(other, ..)) if one == other
                );
                if !same_global
                    && let Some(meta) = self.lane_waits(left, at)?.or(self.lane_waits(right, at)?)
                {
                    return Ok(Conv::Stuck(meta));
                }
                // Two `match`es on proofs of one proposition are told apart
                // by their motives and branches alone: the two proofs are
                // one value (`lang.md` 1.5).
                if let (Some(one), Some(other)) = (
                    self.on_a_proof(at, left_spine)?,
                    self.on_a_proof(at, right_spine)?,
                ) && self.converts(at, &one.2, &other.2)?
                {
                    return self.match_elim(
                        at,
                        (left, right),
                        (one.0, &one.1),
                        (other.0, &other.1),
                    );
                }
                // A call of a definition is read at its head as the run
                // stands here: a fit fits the two heads (`lang.md` 1.4).
                let calls = (full_calls(left_spine, right_spine), self.cumulative);
                let heads = if left_spine.is_empty() && right_spine.is_empty() {
                    self.heads(at, left_head, right_head, calls)?
                } else {
                    self.step(Step::Scrutinee, |run| {
                        run.heads(at, left_head, right_head, calls)
                    })?
                };
                let mut places = Places::default();
                if let Some(settled) = places.add(heads) {
                    return Ok(settled);
                }
                let spines = self.spines(at, (left, right), left_spine, right_spine)?;
                Ok(places.add(spines).unwrap_or_else(|| places.done()))
            }
            // Levels are never a reason to fail: the equality is gathered and
            // the graph is checked once, at the end of the run. It
            // reaches the graph only if the whole comparison comes out
            // `Equal`, since it is a constraint that answer rests on.
            // The class of a sort is not compared: `X : c Type` is decided
            // by `class::fits`, never by conversion (`lang.md` 1.4).
            (Value::Sort(left_level, _), Value::Sort(right_level, _)) => {
                if left_level != right_level {
                    let gathered = match self.cumulative {
                        true => Gathered::Below,
                        false => Gathered::Equal,
                    };
                    let pair = (*left_level, *right_level, at.origin, gathered);
                    self.pending.push(pair);
                }
                Ok(Conv::Equal)
            }
            // A written `ghost function` is another type than the same function
            // type with its class computed, unless that one is erased too:
            // two function types are one when they are of one kind
            // (`lang.md` 2.5).
            (Value::Pi(left_closure, left_class), Value::Pi(right_closure, right_class)) => {
                if left_class != right_class
                    && !self.one_kind(at, (left, *left_class), (right, *right_class))
                {
                    return Ok(self.different(left, right));
                }
                self.closures(at, (left, right), left_closure, right_closure)
            }
            // A tuple type is its binders and the class written in front of
            // it: its closure has no body.
            (
                Value::TupleTy(left_closure, left_class),
                Value::TupleTy(right_closure, right_class),
            ) => {
                if left_class != right_class {
                    return Ok(self.different(left, right));
                }
                // A some-type is told by its field `self`, and is not a
                // record of the same fields and marks (`lang.md` 2.3).
                let some = |closure: &crate::value::Closure<'r>| {
                    let binders = self.cx.store().telescope(closure.telescope);
                    binders
                        .is_some_and(|binders| crate::check::tokens::is_some_type(self.cx, binders))
                };
                if some(left_closure) != some(right_closure) {
                    return Ok(self.different(left, right));
                }
                self.binders(at, (left, right), left_closure, right_closure)
            }
            // The type a tuple was written with is not compared, and it is
            // read only where two fields differ: a field it declares a claim
            // is equal whatever the two hold (`lang.md` 1.5).
            (Value::Tuple(ty, left_fields), Value::Tuple(_, right_fields)) => self.args(
                at,
                (left, right),
                (left_fields, right_fields),
                Step::Field,
                Declared::Tuple(*ty),
            ),
            (
                Value::TypeCon(left_id, left_args, left_levels),
                Value::TypeCon(right_id, right_args, right_levels),
            ) if left_id == right_id => {
                self.kept_levels(at, *left_id, (*left_levels, *right_levels));
                self.args(
                    at,
                    (left, right),
                    (left_args, right_args),
                    Step::Argument,
                    Declared::Former(*left_id, *left_levels),
                )
            }
            (
                Value::Ctor(left_id, left_args, left_levels),
                Value::Ctor(right_id, right_args, ..),
            ) if left_id == right_id => self.args(
                at,
                (left, right),
                (left_args, right_args),
                Step::Argument,
                Declared::Ctor(*left_id, *left_levels),
            ),
            (Value::Nat(left_number), Value::Nat(right_number)) => {
                Ok(self.answer(left_number == right_number, left, right))
            }
            // A closed number against the constructors it stands for
            // (`lang.md` 2.11), in both directions.
            (Value::Nat(number), Value::Ctor(id, args, ..)) => {
                self.number(at, (left, right), number, (*id, args), false)
            }
            (Value::Ctor(id, args, ..), Value::Nat(number)) => {
                self.number(at, (left, right), number, (*id, args), true)
            }
            // Two literals of one integer type are the same when their
            // bits are (`lang.md` 2.11).
            (Value::Integer(left_ty, left_bits), Value::Integer(right_ty, right_bits)) => {
                Ok(self.answer(left_ty == right_ty && left_bits == right_bits, left, right))
            }
            // Strings are interned, so equal bytes are equal ids.
            (Value::Str(left_id), Value::Str(right_id)) => {
                Ok(self.answer(left_id == right_id, left, right))
            }
            // `[T; n]` is the element type and the length, as `Array(T, n)`
            // writes them.
            (Value::Array(left_parts), Value::Array(right_parts)) => {
                let mine = [left_parts.0, left_parts.1];
                let theirs = [right_parts.0, right_parts.1];
                self.list(at, (left, right), (&mine, &theirs), Step::Argument)
            }
            _ => Ok(self.different(left, right)),
        }
    }

    /// The fields of a value that does not compute, one for each name, as
    /// projections of it.
    fn projections(&self, value: &Value<'r>, names: &[Name]) -> Result<Vec<Value<'r>>, CoreError> {
        let mut found = Vec::with_capacity(names.len());
        for (place, name) in names.iter().enumerate() {
            found.push(crate::eval::project(self.cx, *value, index(place), *name)?);
        }
        Ok(found)
    }

    /// How many parameters the type of a constructor takes, and the names of
    /// its fields, where eta reads the type: one constructor, and no index it
    /// refines. A path reads one that refines an index too, but eta does not
    /// (`lang.md` 1.5). `None` for any other.
    fn record(&self, id: CtorId) -> Result<Option<(usize, Vec<Name>)>, CoreError> {
        let ctor = self.cx.signature().ctor(id).ok_or(CoreError::BadId)?;
        if crate::class::only_constructor(self.cx, ctor.type_con)? != Some((id, false)) {
            return Ok(None);
        }
        let owner = self
            .cx
            .signature()
            .type_con(ctor.type_con)
            .ok_or(CoreError::BadId)?;
        let params = self.cx.store().telescope_len(owner.own_params) as usize;
        Ok(Some((params, self.telescope_names(ctor.own_fields))))
    }

    /// The unknown a call of `lane` waits on, when its vector is one.
    fn lane_waits(&self, value: &Value<'r>, at: At) -> Result<Option<MetaId>, CoreError> {
        let Value::Rigid(Head::Global(id, ..), spine) = value else {
            return Ok(None);
        };
        if self.cx.signature().builtins().global(Known::SimdLane) != Some(*id) {
            return Ok(None);
        }
        let Some(Elim::App(args)) = spine.first() else {
            return Ok(None);
        };
        let [.., vector, _] = &args[..] else {
            return Ok(None);
        };
        Ok(match force_at(self.cx, *vector, at.rec)? {
            Value::Flex(meta, _) => Some(meta),
            _ => None,
        })
    }

    /// What two stuck values are stuck on. A local function is the one head
    /// that carries values, so its environment is compared.
    fn heads(
        &mut self,
        at: At,
        left: &Head<'r>,
        right: &Head<'r>,
        calls: (bool, bool),
    ) -> Result<Conv<'r>, CoreError> {
        match (left, right) {
            (Head::Var(left_level), Head::Var(right_level)) if left_level == right_level => {
                Ok(Conv::Equal)
            }
            (Head::Global(left_id, mine), Head::Global(right_id, theirs))
                if self.one_definition(at, (*left_id, mine), (*right_id, theirs), calls) =>
            {
                Ok(Conv::Equal)
            }
            // Two decided holes that come here have something else than their
            // arguments waiting on them, and the goals were not read off them:
            // what waits on each is compared.
            (Head::Decided(..), Head::Decided(..)) => Ok(Conv::Equal),
            // Two casts are one where their types and their values are; the
            // proofs are not compared (`lang.md` 1.5).
            (Head::Cast(left_cast), Head::Cast(right_cast)) => {
                let mine = [left_cast.from, left_cast.to, left_cast.value];
                let theirs = [right_cast.from, right_cast.to, right_cast.value];
                let (bare_left, bare_right) = (bare(left), bare(right));
                self.list(
                    at,
                    (&bare_left, &bare_right),
                    (&mine, &theirs),
                    Step::Argument,
                )
            }
            // Two `ap`s are proofs of one claim where their families and
            // their arguments are one; the proofs they are made of are not
            // compared (`lang.md` 1.5).
            (Head::Ap(left_ap), Head::Ap(right_ap)) => {
                let mine = [left_ap.family, left_ap.left, left_ap.right];
                let theirs = [right_ap.family, right_ap.left, right_ap.right];
                let (bare_left, bare_right) = (bare(left), bare(right));
                self.list(
                    at,
                    (&bare_left, &bare_right),
                    (&mine, &theirs),
                    Step::Argument,
                )
            }
            (Head::Form(left_form), Head::Form(right_form)) => {
                let (bare_left, bare_right) = (bare(left), bare(right));
                self.forms(at, (&bare_left, &bare_right), left_form, right_form)
            }
            (Head::Fix(left_id, left_env), Head::Fix(right_id, right_env)) => {
                let (bare_left, bare_right) = (bare(left), bare(right));
                self.local_functions(
                    at,
                    (&bare_left, &bare_right),
                    (*left_id, left_env),
                    (*right_id, right_env),
                )
            }
            // What a binding with no definition names is one value only as
            // that binding, read under the same values. Two bindings are two
            // values, whatever they call (rule 6 of `lang.md` 1.3).
            (Head::Bound(left_id, left_env), Head::Bound(right_id, right_env))
                if left_id == right_id =>
            {
                let (bare_left, bare_right) = (bare(left), bare(right));
                self.envs(at, (&bare_left, &bare_right), left_env, right_env)
            }
            _ => {
                let (left, right) = (bare(left), bare(right));
                Ok(self.different(&left, &right))
            }
        }
    }

    /// Two built-in forms of memory: the same form of parts that convert. A
    /// part is a number in lowest terms, and two parts are one when they are
    /// the same number. The address of a field is the same field of the same
    /// address, and a literal is its id.
    fn forms(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        left: &FormValue<'r>,
        right: &FormValue<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let at = at.deeper()?;
        let same = match (left, right) {
            (FormValue::Bytes(mine), FormValue::Bytes(theirs))
            | (FormValue::Frozen(mine), FormValue::Frozen(theirs)) => mine == theirs,
            (FormValue::ConstantRef(mine), FormValue::ConstantRef(theirs))
            | (FormValue::ConstantFrozen(mine), FormValue::ConstantFrozen(theirs)) => {
                mine == theirs
            }
            (FormValue::Field(_, mine, _), FormValue::Field(_, theirs, _)) => mine == theirs,
            (FormValue::Arm(_, mine, one), FormValue::Arm(_, theirs, other)) => {
                mine == theirs && one == other
            }
            (FormValue::Begin(.., mine), FormValue::Begin(.., theirs)) => mine == theirs,
            (FormValue::Cell(_), FormValue::Cell(_))
            | (FormValue::Frame(_), FormValue::Frame(_))
            | (FormValue::End(..), FormValue::End(..))
            | (FormValue::Cut(_), FormValue::Cut(_))
            | (FormValue::Mend(..), FormValue::Mend(..))
            | (FormValue::Empty(..), FormValue::Empty(..))
            // The address of a closed value is one address for one value
            // (`lang.md` 2.15).
            | (FormValue::ValueRef(..), FormValue::ValueRef(..))
            | (FormValue::ValueFrozen(..), FormValue::ValueFrozen(..)) => true,
            _ => false,
        };
        let (mine, theirs) = (left.values(), right.values());
        if !same || mine.len() != theirs.len() {
            return Ok(self.different(here.0, here.1));
        }
        self.list(at, here, (&mine, &theirs), Step::Argument)
    }

    /// Two function types, or two lambdas: the binders first, and then what
    /// stands under them, the result or the body, under the same fresh
    /// variables. A difference in a binder is at that binder.
    fn closures(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        left: &Closure<'r>,
        right: &Closure<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let binders = self.binders(at, here, left, right)?;
        let mut places = Places::default();
        if let Some(settled) = places.add(binders) {
            return Ok(settled);
        }
        let count = self.cx.store().telescope_len(left.telescope);
        let names = self.telescope_names(left.telescope);
        let fresh = fresh_values(self.cx.region(), at.depth, count);
        let types: Vec<Value<'r>> = open_telescope(self.cx, left, &fresh, at.rec)?
            .iter()
            .map(|binder| binder.ty)
            .collect();
        let left_under = close_body(self.cx, left, &fresh, at.rec)?;
        let right_under = close_body(self.cx, right, &fresh, at.rec)?;
        let under = self.typed(at.depth, &types, |run| {
            run.beneath(&names, |run| {
                run.step(Step::Result, |run| {
                    run.values(at.under(count), &left_under, &right_under)
                })
            })
        })?;
        Ok(places.add(under).unwrap_or_else(|| places.done()))
    }

    /// The binders of two telescopes, under the same fresh variables. The
    /// written marks and the keys must be equal; the names, the implicit
    /// flags, the roles and the defaults are not compared. Which binders a
    /// call leaves out is read off the type the call goes through, and
    /// decides nothing that is erased (`lang.md` 2.3).
    fn binders(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        left: &Closure<'r>,
        right: &Closure<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let count = self.cx.store().telescope_len(left.telescope);
        if count != self.cx.store().telescope_len(right.telescope) {
            return Ok(self.different(here.0, here.1));
        }
        let fresh = fresh_values(self.cx.region(), at.depth, count);
        let left = open_telescope(self.cx, left, &fresh, at.rec)?;
        let right = open_telescope(self.cx, right, &fresh, at.rec)?;
        let mut places = Places::default();
        // The type of binder `i` stands under the binders before it, and
        // under those only, so they go on as the walk goes along and come off
        // again when the telescope is done.
        let mark = self.under.len();
        let mut settled = None;
        let types: Vec<Value<'r>> = left.iter().map(|binder| binder.ty).collect();
        for (place, (left, right)) in left.iter().zip(right.iter()).enumerate() {
            let place = index(place);
            let before = types.get(..place as usize).unwrap_or_default();
            let answer = self.typed(at.depth, before, |run| {
                run.step(Step::Binder(place), |run| {
                    run.binder(at.under(place), here, left, right)
                })
            })?;
            if let Some(found) = places.add(answer) {
                settled = Some(found);
                break;
            }
            self.under.push(left.name);
        }
        self.under.truncate(mark);
        Ok(settled.unwrap_or_else(|| places.done()))
    }

    /// One binder against another, or one field of a tuple type against
    /// another.
    fn binder(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        left: &OpenBinder<'r>,
        right: &OpenBinder<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        if left.written != right.written || left.key != right.key {
            return Ok(self.different(here.0, here.1));
        }
        self.values(at, &left.ty, &right.ty)
    }

    /// Every value of two lists, pairwise.
    fn list(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        values: (&[Value<'r>], &[Value<'r>]),
        step: fn(u32) -> Step,
    ) -> Result<Conv<'r>, CoreError> {
        self.args(at, here, values, step, Declared::Nothing)
    }

    /// Every value of two lists, pairwise, where a place whose declared type
    /// is all there is of its values is equal whatever the two hold
    /// (`lang.md` 1.5). The declared type is read only at a place that is
    /// not found equal.
    fn args(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        values: (&[Value<'r>], &[Value<'r>]),
        step: fn(u32) -> Step,
        declared: Declared<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        if values.0.len() != values.1.len() {
            return Ok(self.different(here.0, here.1));
        }
        let mut places = Places::default();
        for (place, (left, right)) in values.0.iter().zip(values.1.iter()).enumerate() {
            let mark = self.mark();
            let mut answer = self.step(step(index(place)), |run| run.values(at, left, right))?;
            // A place that waits on an unknown keeps waiting: the unknown is
            // solved where the two meet, whatever it stands for.
            if matches!(answer, Conv::Different { .. })
                && !matches!(declared, Declared::Nothing)
                && self.irrelevant(at, declared, values.0, place)?
            {
                self.take_back(mark);
                answer = Conv::Equal;
            }
            if let Some(settled) = places.add(answer) {
                return Ok(settled);
            }
        }
        Ok(places.done())
    }

    /// Every value of two environments, pairwise.
    fn envs(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        left: &Env<'r>,
        right: &Env<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        if left.len() != right.len() {
            return Ok(self.different(here.0, here.1));
        }
        let mut places = Places::default();
        for place in 0..left.len() {
            let (Some(left), Some(right)) = (left.lookup(Ix(place)), right.lookup(Ix(place)))
            else {
                // The length was read from the lists themselves.
                return Err(CoreError::BadId);
            };
            let (left, right) = (*left, *right);
            let mark = self.mark();
            let mut answer =
                self.step(Step::Captured(place), |run| run.values(at, &left, &right))?;
            // Two closures of one body capture values of one type at each
            // place: where it is all there is of its values, a proof, the two
            // are one value (`lang.md` 1.5). A body unfolded from a call
            // holds the proof the call was given.
            if matches!(answer, Conv::Different { .. }) && self.one_proof(at, &left, &right)? {
                self.take_back(mark);
                answer = Conv::Equal;
            }
            if let Some(settled) = places.add(answer) {
                return Ok(settled);
            }
        }
        Ok(places.done())
    }

    // ---- spines ------------------------------------------------------------

    /// The eliminations that wait on two stuck values: the same number of
    /// them, the same kind at each place, and their parts pairwise. The name
    /// of a projection is not compared.
    fn spines(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        left: &Spine<'r>,
        right: &Spine<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        if left.len() != right.len() {
            return Ok(self.different(here.0, here.1));
        }
        let mut places = Places::default();
        // The arguments of the first call are skipped by the binders of the
        // callee's type, where it is a global (`lang.md` 1.5).
        let mut declared = Some(self.callee_type(here.0)?);
        for (left, right) in left.iter().zip(right.iter()) {
            let answer = match (left, right) {
                (Elim::App(left), Elim::App(right)) => {
                    let declared = declared.take().unwrap_or(Declared::Nothing);
                    self.args(at, here, (left, right), Step::Argument, declared)?
                }
                (Elim::Scope(left), Elim::Scope(right)) => {
                    self.list(at, here, (left, right), Step::Argument)?
                }
                (Elim::Proj(left, _), Elim::Proj(right, _)) => {
                    self.answer(left == right, here.0, here.1)
                }
                (Elim::Match(left_id, left_env), Elim::Match(right_id, right_env)) => {
                    self.match_elim(at, here, (*left_id, left_env), (*right_id, right_env))?
                }
                _ => self.different(here.0, here.1),
            };
            if let Some(settled) = places.add(answer) {
                return Ok(settled);
            }
        }
        Ok(places.done())
    }

    /// The `match` a spine ends in, with its environment and the proposition
    /// its scrutinee proves, where that scrutinee is a proof: the `match`
    /// holds the type of a scrutinee that is one (`lang.md` 1.5).
    ///
    /// # Cost
    ///
    /// A look at the last elimination, and for a `match` on a proof one
    /// evaluation of the proposition.
    #[allow(clippy::type_complexity)]
    fn on_a_proof(
        &mut self,
        at: At,
        spine: &Spine<'r>,
    ) -> Result<Option<(MatchId, Env<'r>, Value<'r>)>, CoreError> {
        let Some(Elim::Match(id, env)) = spine.last() else {
            return Ok(None);
        };
        let data = self.cx.store().match_data(*id).ok_or(CoreError::BadId)?;
        let (Some(of), Some(type_con)) = (data.of, data.type_con) else {
            return Ok(None);
        };
        if !self
            .cx
            .signature()
            .type_con(type_con)
            .ok_or(CoreError::BadId)?
            .claim
        {
            return Ok(None);
        }
        let claim = eval_at(self.cx, env, of, at.rec)?;
        Ok(Some((*id, *env, claim)))
    }

    /// Two stuck `match` eliminations. The same `match` is compared by its
    /// environments and by nothing else: what the environments answer is the
    /// answer. Only what its motive and its branches read is compared:
    /// an environment holds every local in scope where the `match` was
    /// evaluated, and comparing the others, each computed, costs as much as
    /// the whole scope at each `match` met. Two `match`es of different ids,
    /// which is one term written twice or a quoted copy, are compared by
    /// their motive and their branches.
    ///
    /// The branches are not a second try for one `match`, because that never
    /// ends (found on `array_list.lus`): the branch of `cons` holds the
    /// same call on the tail, which unfolds to this very `match` again, under
    /// a fresh variable and with no progress made. It is the rule of Rocq,
    /// where a `fix` unfolds only on a constructor, and of Agda, where a call
    /// no clause matches is neutral and compared by its spine. What it loses
    /// is what they lose: two calls that differ only in something every branch
    /// throws away, when that is not a whole value no branch names or a field
    /// no branch takes.
    fn match_elim(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        left: (MatchId, &Env<'r>),
        right: (MatchId, &Env<'r>),
    ) -> Result<Conv<'r>, CoreError> {
        if left.0 == right.0 {
            return self.named_envs(at, here, left.0, (left.1, right.1));
        }
        self.match_bodies(at, here, left, right)
    }

    /// The entries of two environments of one `match` that its terms read,
    /// pairwise: an entry read whole is compared whole, and one read only
    /// through fields is compared at those fields (`lang.md` 2.3). Two calls
    /// that build a record anew around the one field their branches read
    /// are then the same call.
    fn named_envs(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        id: MatchId,
        (left, right): (&Env<'r>, &Env<'r>),
    ) -> Result<Conv<'r>, CoreError> {
        if left.len() != right.len() {
            return Ok(self.different(here.0, here.1));
        }
        let reads = crate::strict::match_reads(self.cx, id, left.level())?;
        let mut places = Places::default();
        for (&place, read) in reads.iter() {
            let (Some(left), Some(right)) = (left.lookup(Ix(place)), right.lookup(Ix(place)))
            else {
                // A term the `match` holds names a place its environment
                // does not have.
                return Err(CoreError::Malformed);
            };
            let pairs = match read {
                lus_term::store::Read::Whole => vec![(*left, *right)],
                lus_term::store::Read::Fields(paths) => {
                    let mut pairs = Vec::with_capacity(paths.len());
                    for path in paths {
                        let (mut left, mut right) = (*left, *right);
                        for &(field, name) in path {
                            left = crate::eval::project(self.cx, left, field, name)?;
                            right = crate::eval::project(self.cx, right, field, name)?;
                        }
                        pairs.push((left, right));
                    }
                    pairs
                }
            };
            for (left, right) in pairs {
                let mark = self.mark();
                let mut answer =
                    self.step(Step::Captured(place), |run| run.values(at, &left, &right))?;
                if matches!(answer, Conv::Different { .. }) && self.one_proof(at, &left, &right)? {
                    self.take_back(mark);
                    answer = Conv::Equal;
                }
                if let Some(settled) = places.add(answer) {
                    return Ok(settled);
                }
            }
        }
        Ok(places.done())
    }

    /// The motive, the branches and the catch-all of two `match`es, each under
    /// its own environment and fresh variables for what it binds. The name of
    /// the motive's binder and the names of the fields are not compared.
    fn match_bodies(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        left: (MatchId, &Env<'r>),
        right: (MatchId, &Env<'r>),
    ) -> Result<Conv<'r>, CoreError> {
        let left_data = self.cx.store().match_data(left.0).ok_or(CoreError::BadId)?;
        let right_data = self
            .cx
            .store()
            .match_data(right.0)
            .ok_or(CoreError::BadId)?;

        // The motive stands under one binder: the scrutinee.
        let left_motive = eval_at(
            self.cx,
            &left.1.push(self.cx.region(), Value::var(at.depth)),
            left_data.motive,
            at.rec,
        )?;
        let right_motive = eval_at(
            self.cx,
            &right.1.push(self.cx.region(), Value::var(at.depth)),
            right_data.motive,
            at.rec,
        )?;
        let motive = self.beneath(&[left_data.motive_name], |run| {
            run.step(Step::Motive, |run| {
                run.values(at.under(1), &left_motive, &right_motive)
            })
        })?;
        let mut places = Places::default();
        if let Some(settled) = places.add(motive) {
            return Ok(settled);
        }

        let left_branches = self.cx.store().branches(left_data.branches).to_vec();
        let right_branches = self.cx.store().branches(right_data.branches).to_vec();
        if left_branches.len() != right_branches.len() {
            return Ok(self.different(here.0, here.1));
        }
        for (place, (left_branch, right_branch)) in
            left_branches.iter().zip(right_branches.iter()).enumerate()
        {
            let fields = branch_fields(self.cx.store(), self.cx.signature(), left_branch)?;
            if left_branch.ctor != right_branch.ctor
                || fields != branch_fields(self.cx.store(), self.cx.signature(), right_branch)?
            {
                return Ok(self.different(here.0, here.1));
            }
            // The body stands under the hypotheses of its branch after the
            // fields (`lang.md` 2.6): one more variable for each. Their types
            // are erased and settled by the branch, so only the count is read.
            let hypotheses = self.cx.store().telescope_len(left_branch.hypotheses);
            if hypotheses != self.cx.store().telescope_len(right_branch.hypotheses) {
                return Ok(self.different(here.0, here.1));
            }
            let bound = fields.saturating_add(hypotheses);
            let fresh = fresh_values(self.cx.region(), at.depth, bound);
            let (own, proofs) = fresh.split_at((fields as usize).min(fresh.len()));
            let left_env = left.1.extend(self.cx.region(), own.iter().cloned());
            let right_env = right.1.extend(self.cx.region(), own.iter().cloned());
            let left_body = eval_at(
                self.cx,
                &left_env.extend(self.cx.region(), proofs.iter().cloned()),
                left_branch.body,
                at.rec,
            )?;
            let right_body = eval_at(
                self.cx,
                &right_env.extend(self.cx.region(), proofs.iter().cloned()),
                right_branch.body,
                at.rec,
            )?;
            // A branch body stands under the fields it binds and its
            // hypotheses, and under the motive's binder it does not: that one
            // is the scrutinee, which this branch took apart.
            let mut names = self.field_names(left_branch, fields);
            names.extend(self.telescope_names(left_branch.hypotheses));
            let answer = self.beneath(&names, |run| {
                run.step(Step::Branch(index(place)), |run| {
                    run.values(at.under(bound), &left_body, &right_body)
                })
            })?;
            if let Some(settled) = places.add(answer) {
                return Ok(settled);
            }
        }

        // A catch-all stands under no binder: its name is the scrutinee.
        let default = match (left_data.default, right_data.default) {
            (None, None) => Conv::Equal,
            (Some(left_body), Some(right_body)) => {
                let left_body = eval_at(self.cx, left.1, left_body, at.rec)?;
                let right_body = eval_at(self.cx, right.1, right_body, at.rec)?;
                self.step(Step::Default, |run| run.values(at, &left_body, &right_body))?
            }
            _ => self.different(here.0, here.1),
        };
        Ok(places.add(default).unwrap_or_else(|| places.done()))
    }

    /// The name a branch gives each of the `fields` it binds: the pattern's
    /// names, and the ones the constructor declares where the pattern wrote
    /// fewer.
    fn field_names(&self, branch: &BranchData, fields: u32) -> Vec<Name> {
        let mut names: Vec<Name> = self.cx.store().names(branch.names).to_vec();
        if names.len() < fields as usize {
            let declared = match branch.ctor {
                Some(ctor) => match self.cx.signature().ctor(ctor) {
                    Some(decl) => self.telescope_names(decl.own_fields),
                    None => Vec::new(),
                },
                None => Vec::new(),
            };
            for place in names.len()..fields as usize {
                names.push(declared.get(place).copied().unwrap_or(NO_NAME));
            }
        }
        names.truncate(fields as usize);
        names
    }

    // ---- closed numbers ----------------------------------------------------

    /// A closed number against a constructor application. `Natural(0)` is `zero`
    /// and `Natural(n + 1)` is `successor` of `Natural(n)`; `swapped` says that the
    /// constructor was the left side, so that the path and the answer keep the
    /// order the caller gave.
    fn number(
        &mut self,
        at: At,
        here: (&Value<'r>, &Value<'r>),
        number: &BigUint,
        ctor: (CtorId, &Args<'r>),
        swapped: bool,
    ) -> Result<Conv<'r>, CoreError> {
        let builtins = self.cx.signature().builtins();
        let (zero, succ) = (
            builtins.ctor(Known::PreludeNaturalZero),
            builtins.ctor(Known::PreludeNaturalSuccessor),
        );
        if zero == Some(ctor.0) && ctor.1.is_empty() {
            return Ok(self.answer(*number == BigUint::ZERO, here.0, here.1));
        }
        if succ == Some(ctor.0)
            && let [field] = ctor.1.as_ref()
            && let Some(before) = nat::pred(number)
        {
            let before = Value::Nat(self.cx.region().nat(before));
            let (left, right) = if swapped {
                (*field, before)
            } else {
                (before, *field)
            };
            return self.step(Step::Argument(0), |run| run.values(at, &left, &right));
        }
        Ok(self.different(here.0, here.1))
    }

    // ---- the path ----------------------------------------------------------

    /// Runs `work` one step deeper in the path. The step is taken back
    /// whatever the answer, so a failed attempt leaves nothing behind.
    fn step<T>(&mut self, step: Step, work: impl FnOnce(&mut Self) -> T) -> T {
        self.path.push(step);
        // Only the result of a function type keeps the comparison
        // cumulative, as Rocq's `CUMUL` goes down the codomain of a product
        // alone: a binder, an argument or a field is compared as it is.
        let was = self.cumulative;
        self.cumulative &= step == Step::Result;
        let answer = work(self);
        self.cumulative = was;
        self.path.pop();
        answer
    }

    /// Runs `work` with every sort it meets compared as one level: two
    /// values met as parts of the two sides, where no step says so.
    fn plain<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
        let was = std::mem::replace(&mut self.cumulative, false);
        let answer = work(self);
        self.cumulative = was;
        answer
    }

    /// Runs `work` under `names`, the binders it goes beneath. They are taken
    /// back afterwards, as a step is; a `Different` made inside has copied
    /// them already.
    /// Runs `work` with the binders from level `from` on known at `types`,
    /// one for each, and forgets them after (`lang.md` 1.5).
    fn typed<T>(&mut self, from: Lvl, types: &[Value<'r>], work: impl FnOnce(&mut Self) -> T) -> T {
        let Some(start) = from.0.checked_sub(self.top.0) else {
            return work(self);
        };
        let start = start as usize;
        let mark = self.opened.len();
        if self.opened.len() < start {
            self.opened.resize(start, None);
        }
        self.opened.truncate(start);
        self.opened.extend(types.iter().copied().map(Some));
        let answer = work(self);
        self.opened.truncate(start.min(mark));
        answer
    }

    /// The type of the variable at `level`, where the comparison knows it:
    /// of the scope, as the caller gave it, or of a binder it opened.
    fn local_type(&self, level: Lvl) -> Option<Value<'r>> {
        match level.0.checked_sub(self.top.0) {
            None => self.cx.local_type(level),
            Some(place) => self.opened.get(place as usize).copied().flatten(),
        }
    }

    fn beneath<T>(&mut self, names: &[Name], work: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.under.len();
        self.under.extend_from_slice(names);
        let answer = work(self);
        self.under.truncate(mark);
        answer
    }

    /// The names of the binders of a telescope, for what goes under them.
    fn telescope_names(&self, telescope: TelescopeId) -> Vec<Name> {
        match self.cx.store().telescope(telescope) {
            Some(binders) => binders.iter().map(|binder| binder.name).collect(),
            None => Vec::new(),
        }
    }

    /// `Equal`, or a difference at the place the path points at.
    fn answer(&self, equal: bool, left: &Value<'r>, right: &Value<'r>) -> Conv<'r> {
        if equal {
            Conv::Equal
        } else {
            self.different(left, right)
        }
    }

    /// A difference at the place the path points at, with the binders that
    /// stand over it.
    fn different(&self, left: &Value<'r>, right: &Value<'r>) -> Conv<'r> {
        Conv::Different {
            left: *left,
            right: *right,
            path: self.path.clone(),
            under: self.under.clone(),
        }
    }
}

/// The answer of a comparison that has several places: a list of arguments,
/// a spine, a telescope, the branches of two `match`es. A `Different` ends it
/// and wins over a `Stuck`, so an equation that cannot hold is an error now
/// and not one the elaborator postpones and reports late. With a solving
/// handler this also lets a later place solve a meta that an earlier one was
/// stuck on.
#[derive(Default)]
struct Places {
    /// The first meta a place was stuck on.
    stuck: Option<MetaId>,
}

impl Places {
    /// Takes the answer of one place. `Some` means the whole comparison is
    /// settled there and the places after it are not looked at.
    fn add<'r>(&mut self, answer: Conv<'r>) -> Option<Conv<'r>> {
        match answer {
            Conv::Equal => None,
            Conv::Stuck(meta) => {
                self.stuck = self.stuck.or(Some(meta));
                None
            }
            different => Some(different),
        }
    }

    /// The answer when every place was looked at and none was `Different`.
    fn done<'r>(self) -> Conv<'r> {
        match self.stuck {
            Some(meta) => Conv::Stuck(meta),
            None => Conv::Equal,
        }
    }
}

/// The goal of a decided hole at what it is applied to: what the term
/// proves there (`lang.md` 3.1). A hole decided under no binder has its goal
/// as it stands, and one decided under binders has the result of its `Pi` at
/// the arguments. `None` when something else waits on the hole, or when the
/// arguments are not those of its binders.
///
/// # Cost
///
/// Evaluates the stored goal of the hole from the empty environment on every
/// call ([`eval_at`]), with no cache. Given arguments, it forces the result to
/// a `Pi` and closes its body over them: one [`force_at`] and one
/// [`close_body`], with the cost of that evaluation.
///
/// # Called by
///
/// [`crate::index_unify::occurs`], `crate::conv::Conversion::shapes`.
pub fn decided_goal<'r>(
    cx: &Cx<'r>,
    (id, env): (DecidedId, &Env<'r>),
    spine: &[Elim<'r>],
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let data = cx.store().decided(id).ok_or(CoreError::BadId)?;
    // The goal names no variable, and its levels are those the hole was
    // read at (`lang.md` 1.4).
    let goal = eval_at(cx, env, data.goal, depth)?;
    match spine {
        [] => Ok(Some(goal)),
        [Elim::App(args)] => {
            let Value::Pi(closure, _) = force_at(cx, goal, depth)? else {
                return Ok(None);
            };
            if cx.store().telescope_len(closure.telescope) as usize != args.len() {
                return Ok(None);
            }
            Ok(Some(close_body(cx, &closure, args, depth)?))
        }
        _ => Ok(None),
    }
}

/// One variable with nothing applied is the same value as itself, whatever
/// it is defined as. Forcing it first would compare its definition with
/// itself, and a definition holds a `match` whose environment is compared
/// entry by entry: where that environment holds the variable itself, the
/// comparison would never end.
fn same_variable<'r>(left: &Value<'r>, right: &Value<'r>) -> bool {
    matches!(
        (left, right),
        (Value::Rigid(Head::Var(one), one_spine), Value::Rigid(Head::Var(two), two_spine))
            if one == two && one_spine.is_empty() && two_spine.is_empty()
    )
}

/// Whether two stuck values wait on one variable or one global.
fn same_rigid_head<'r>(left: &Head<'r>, right: &Head<'r>) -> bool {
    match (left, right) {
        (Head::Var(one), Head::Var(other)) => one == other,
        (Head::Global(one, ..), Head::Global(other, ..)) => one == other,
        _ => false,
    }
}

/// True when two glued calls may be compared without unfolding. Two calls of
/// one definition are, at the levels that make them one (`lang.md` 1.4); so
/// are two calls of local functions, whether or not they
/// are the same one, because a local function is compared by what it holds and
/// an id is only a shortcut for "the same term". What the head holds is
/// compared apart, as part of the attempt.
fn same_head<'r>(left: &UnfoldHead<'r>, right: &UnfoldHead<'r>) -> bool {
    match (left, right) {
        (UnfoldHead::Global(left, ..), UnfoldHead::Global(right, ..)) => left == right,
        (UnfoldHead::Fix(..), UnfoldHead::Fix(..)) => true,
        _ => false,
    }
}

/// True for a value that `apply` puts arguments on. Eta applies both sides, so
/// it is only for these; anything else against a function is `Different`.
fn takes_arguments<'r>(value: &Value<'r>) -> bool {
    matches!(
        value,
        Value::Lam(_) | Value::Rigid(..) | Value::Unfold(..) | Value::Flex(..)
    )
}

/// The name a binder carries when the comparison has none to give. It is the
/// one a binding the checker made carries, which prints as `_`.
const NO_NAME: Name = Name(0);

/// `count` binders with no name.
fn nameless(count: u32) -> Vec<Name> {
    vec![NO_NAME; count as usize]
}

/// The head of a stuck value on its own, which is what a difference between
/// two heads shows.
fn bare<'r>(head: &Head<'r>) -> Value<'r> {
    Value::Rigid(*head, Spine::new())
}

/// The head an unfolding value stands on, read folded: the global, the
/// local function or the binding it would unfold.
fn folded<'r>(head: UnfoldHead<'r>) -> Head<'r> {
    match head {
        UnfoldHead::Global(id, levels) => Head::Global(id, levels),
        UnfoldHead::Fix(id, env) => Head::Fix(id, env),
        UnfoldHead::Local(level) => Head::Var(level),
    }
}

/// `count` fresh variables, the first one at `depth`.
fn fresh_values<'r>(region: &'r Region, depth: Lvl, count: u32) -> Args<'r> {
    let values: Vec<Value> = (0..count)
        .map(|step| Value::var(Lvl(depth.0.saturating_add(step))))
        .collect();
    region.run(values)
}

/// A place in a list as a `u32`. A run never makes more of anything than that.
fn index(place: usize) -> u32 {
    u32::try_from(place).unwrap_or(u32::MAX)
}

/// The list of the values of a list of contents whose cells are all
/// `.Initialized`, and `None` for any other list. `contents` is injective, so it
/// is the one list whose `contents` the value is (`lang.md` 2.3). A tail
/// that is itself a call of `contents` gives the list it is called with.
///
/// # Cost
///
/// Walks the list cell by cell: two [`force_at`] for each cell (the cell and
/// its content), and clones the head and the value of each. At the end it
/// builds the whole list of values again as new constructor nodes. Linear in
/// the length of the list, on every call. A comparison asks it of one side
/// whenever the other is `contents` of an unknown.
///
/// # Called by
///
/// `lus_elab::holes::Decide::under_contents`.
pub fn full_cells<'r>(
    cx: &Cx<'r>,
    list: &Value<'r>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(nil), Some(cons), Some(init)) = (
        builtins.ctor(Known::PreludeListNil),
        builtins.ctor(Known::PreludeListPrepend),
        builtins.ctor(Known::PreludeContentInitialized),
    ) else {
        return Ok(None);
    };
    let mut heads: Vec<(Value, Value)> = Vec::new();
    let mut rest = *list;
    let mut end = loop {
        if let Value::Unfold(UnfoldHead::Global(id, ..), spine, _) = &rest
            && Some(*id) == builtins.global(Known::PreludeContents)
            && let [Elim::App(args)] = spine.as_slice()
            && let [_, items] = args.as_ref()
        {
            break *items;
        }
        match force_at(cx, rest, rec)? {
            Value::Ctor(id, args, ..) if id == nil => {
                let [content] = args.as_ref() else {
                    return Ok(None);
                };
                // The cells are of `Content(T)`, and the values of `T`.
                let Value::TypeCon(former, of, ..) = force_at(cx, *content, rec)? else {
                    return Ok(None);
                };
                let [elem] = of.as_ref() else {
                    return Ok(None);
                };
                if Some(former) != builtins.type_con(Known::PreludeContent) {
                    return Ok(None);
                }
                break crate::make::ctor_value(cx, nil, cx.region().run([*elem]));
            }
            Value::Ctor(id, args, ..) if id == cons => {
                let [_, head, tail] = args.as_ref() else {
                    return Ok(None);
                };
                let Value::Ctor(full, cell, ..) = force_at(cx, *head, rec)? else {
                    return Ok(None);
                };
                let [elem, value] = cell.as_ref() else {
                    return Ok(None);
                };
                if full != init {
                    return Ok(None);
                }
                heads.push((*elem, *value));
                rest = *tail;
            }
            _ => return Ok(None),
        }
    };
    for (elem, value) in heads.into_iter().rev() {
        end = crate::make::ctor_value(cx, cons, cx.region().run([elem, value, end]));
    }
    Ok(Some(end))
}

/// Whether a value holds an unknown the elaborator has not solved, as far
/// as its calls, constructors and tuples are written.
fn holds_unknown<'r>(cx: &Cx<'r>, value: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
    if rec >= 64 {
        return Ok(false);
    }
    let next = rec.saturating_add(1);
    let spine_holds = |spine: &crate::value::Spine<'r>| -> Result<bool, CoreError> {
        for elim in spine.iter() {
            if let Elim::App(args) = elim {
                for arg in args.iter() {
                    if holds_unknown(cx, arg, next)? {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    };
    Ok(match force_at_with(cx, *value, rec, Unfolding::No)? {
        Value::Flex(..) => true,
        Value::Rigid(_, spine) | Value::Unfold(_, spine, _) => spine_holds(&spine)?,
        Value::Ctor(_, args, ..) | Value::TypeCon(_, args, ..) | Value::Tuple(_, args) => {
            let mut found = false;
            for arg in args.iter() {
                found = found || holds_unknown(cx, arg, next)?;
            }
            found
        }
        _ => false,
    })
}

/// The spine of a meta with the values of its scope written out, where
/// `other`, the spine of the same meta on the other side, has them and it
/// does not: each level a solution may name stands for itself (`lang.md`
/// 2.3). Otherwise the spine as it is.
///
/// # Cost
///
/// Constant, or one value for each level a solution may name where the
/// values are written out.
fn with_scope<'r>(cx: &Cx<'r>, meta: MetaId, spine: &Spine<'r>, other: &Spine<'r>) -> Spine<'r> {
    let scoped = |spine: &Spine<'r>| matches!(spine.first(), Some(Elim::Scope(_)));
    if scoped(spine) || !scoped(other) {
        return *spine;
    }
    let kept = cx.metas().kept(meta);
    let args: Vec<Value> = kept.iter().map(|level| Value::var(*level)).collect();
    let mut elims = vec![Elim::Scope(cx.region().run(args))];
    elims.extend(spine.iter().cloned());
    Spine::of(cx.region(), &elims)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_term::ids::StrId;
    use lus_term::integer::IntegerType;
    use lus_term::term::SortClass;

    /// A comparison at the top of an empty context, made by the checker.
    fn top() -> ConvAt {
        ConvAt {
            depth: Lvl(0),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        }
    }

    /// The comparison of two values that need no context.
    fn compare<'r>(
        region: &'r Region,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
        let mut cx = Cx::empty(region);
        let mut levels = LevelGraph::new();
        convert(&mut cx, &mut levels, top(), left, right, &mut NoSolving)
    }

    #[test]
    fn a_string_is_compared_by_its_id() {
        let region = Region::new();
        let left = Value::Str(StrId::new(0));
        let right = Value::Str(StrId::new(1));
        assert!(matches!(compare(&region, &left, &left), Ok(Conv::Equal)));
        assert!(matches!(
            compare(&region, &left, &right),
            Ok(Conv::Different { .. })
        ));
    }

    #[test]
    fn a_meta_with_no_handler_is_stuck() {
        let region = Region::new();
        let meta = Value::Flex(MetaId::new(3), Spine::new());
        let answer = compare(&region, &meta, &Value::integer(IntegerType::U64, 1));
        assert!(matches!(answer, Ok(Conv::Stuck(_))));
    }

    #[test]
    fn two_sorts_record_their_equality_with_the_origin_of_the_use() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        let mut levels = LevelGraph::new();
        let (left, right) = (levels.fresh(), levels.fresh());
        let at = ConvAt {
            origin: Origin(7),
            ..top()
        };
        let answer = convert(
            &mut cx,
            &mut levels,
            at,
            &Value::Sort(left, SortClass::Any),
            &Value::Sort(right, SortClass::Many),
            &mut NoSolving,
        );
        assert!(matches!(answer, Ok(Conv::Equal)));
        // `a = b` is the two edges `a <= b` and `b <= a`, and a cycle through
        // one of them says which use made the step (`lang.md` section 8).
        assert_eq!(levels.edge_count(), 2);
        assert!(
            levels.edges().iter().all(|edge| edge.origin == Origin(7)),
            "{:?}",
            levels.edges()
        );
    }

    #[test]
    fn a_sort_where_one_is_expected_is_at_most_its_level() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        let mut levels = LevelGraph::new();
        let (found, expected) = (levels.fresh(), levels.fresh());
        let answer = convert_against(
            &mut cx,
            &mut levels,
            top(),
            None,
            (
                &Value::Sort(found, SortClass::Any),
                &Value::Sort(expected, SortClass::Any),
            ),
            &mut NoSolving,
        );
        assert!(matches!(answer, Ok(Conv::Equal)));
        // A type at one level is a type at every level above (`lang.md` 1.4):
        // the one edge `found <= expected`, where conversion makes two.
        let edges: Vec<_> = levels
            .edges()
            .iter()
            .map(|edge| (edge.from, edge.to, edge.steps))
            .collect();
        assert_eq!(edges, vec![(found, expected, 0)]);
    }

    #[test]
    fn a_sort_against_itself_records_nothing() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        let mut levels = LevelGraph::new();
        let level = levels.fresh();
        let answer = convert(
            &mut cx,
            &mut levels,
            top(),
            &Value::Sort(level, SortClass::Any),
            &Value::Sort(level, SortClass::Any),
            &mut NoSolving,
        );
        assert!(matches!(answer, Ok(Conv::Equal)));
        assert_eq!(levels.edge_count(), 0);
    }

    #[test]
    fn nothing_compares_past_the_depth_limit() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        let mut levels = LevelGraph::new();
        // The entry that goes on from a caller's count, at the limit.
        let answer = convert_at(
            &mut cx,
            &mut levels,
            top(),
            &Value::integer(IntegerType::U64, 1),
            &Value::integer(IntegerType::U64, 1),
            &mut NoSolving,
            MAX_DEPTH,
        );
        assert_eq!(answer.err(), Some(CoreError::TooDeep));
    }

    /// A local defined as a `match` that is stuck, whose environment holds
    /// the local itself, as a value evaluated under its own binding does. It
    /// is the same as itself with no look at its definition: comparing the
    /// definitions would compare the environments, and so the local again,
    /// with no end.
    #[test]
    fn a_local_whose_definition_holds_itself_is_the_same_as_itself() {
        let region = crate::region::Region::new();
        let mut cx = Cx::empty(&region);
        let mut levels = LevelGraph::new();
        let env = Env::empty().push(&region, Value::var(Lvl(0)));
        let stuck = Value::Rigid(
            Head::Var(Lvl(1)),
            Spine::of(&region, &[Elim::Match(MatchId::new(0), env)]),
        );
        cx.push_def(Lvl(0), stuck);
        let at = ConvAt {
            depth: Lvl(2),
            ..top()
        };
        let local = Value::var(Lvl(0));
        let answer = convert(&mut cx, &mut levels, at, &local, &local, &mut NoSolving);
        assert!(matches!(answer, Ok(Conv::Equal)), "{answer:?}");
    }

    #[test]
    fn a_list_of_places_with_no_difference_keeps_the_first_stuck() {
        let mut places = Places::default();
        assert!(places.add(Conv::Equal).is_none());
        assert!(places.add(Conv::Stuck(MetaId::new(1))).is_none());
        assert!(places.add(Conv::Stuck(MetaId::new(2))).is_none());
        assert!(matches!(places.done(), Conv::Stuck(meta) if meta == MetaId::new(1)));
        assert!(matches!(Places::default().done(), Conv::Equal));
    }

    #[test]
    fn every_step_says_something() {
        for step in [
            Step::Argument(0),
            Step::Field(1),
            Step::Result,
            Step::Binder(2),
            Step::Motive,
            Step::Branch(3),
            Step::Default,
            Step::Scrutinee,
            Step::Captured(4),
        ] {
            assert!(!step.to_string().is_empty());
        }
    }
}
