//! The translation from a goal and the hypotheses in scope to a problem of
//! linear arithmetic (`lang.md` 3.1).
//!
//! The problem is the hypotheses **and the negated goal**, so a certificate
//! that refutes it is what proves the goal. Nothing here searches: it only
//! reads types and terms as inequalities between unknown numbers, natural
//! numbers for a term of type `Natural`, integers for a term of type `Integer` and
//! rationals for a term of type `Part`.
//!
//! This is part of the trusted checker (`lang.md` section 0): a reading that
//! says more than the source does would let a false goal be proved. So every
//! step below is either exact or weaker than the truth. A term that is not
//! interpreted becomes a fresh unknown, which says only that it is a natural
//! number, or an integer for a term of type `Integer`; a hypothesis that is not
//! of a goal form is dropped. Both leave the
//! problem easier to satisfy and so harder to refute, which can lose a proof
//! but never make one up.
//!
//! **What the heads are read as.** `NaturalLessOrEqual(a, b)` is `b - a >= 0`. It is a definition
//! by recursion on `a` and `b`, so it is read where its call stands, before
//! anything unfolds it: unfolded at an open `a` it is a `match` that names
//! nothing. `NaturalLess(a, b)` is a definition whose body is
//! `NaturalLessOrEqual(successor(a), b)`, so one step of unfolding reaches the call.
//! `natural_minimum(a, b)` and `natural_maximum(a, b)` are definitions by cases too, read
//! where their call stands: each is one unknown, with two guarded facts that
//! say it is `a` on one side of the order and `b` on the other.
//! `Equal(Natural, a, b)` is two facts. `Not(P)` is a definition whose body is a
//! function type, so it has to be seen before anything is unfolded, exactly as
//! `lang.md` 3.1 lists it.
//!
//! **What an integer is.** `FixedIntegerLessOrEqual(x, y)` is `y - x >= 0` and `FixedIntegerLess(x, y)` is
//! `y - x - 1 >= 0`. `Equal(Integer, x, y)` is two facts. A term of type `Integer` is
//! read as one of type `Natural` is, with no "at least zero". An unknown of the
//! integer sort stands for a natural number, so a term of type `Integer` that no
//! rule interprets is the difference of two unknowns, which is any integer
//! and says no more. `integer(x)` of an `x` of a signed type of `w` bits is one
//! unknown less `power_of_two(w - 1)`: the unknown is at least zero, which is the
//! lowest value of the type, and its bound is the highest. `integer(x)` of an
//! `x` of an unsigned type is the unknown of `natural(x)`, at any width.
//!
//! **What a part is.** `PartLessOrEqual(p, q)` is `q - p >= 0` and `PartLess(p, q)` is
//! `q - p > 0`, strict: between two rationals there is no next one. `Equal(Part,
//! p, q)` is two facts. A term of type `Part` is a sum of unknowns with
//! fractions as coefficients, and a statement over parts is multiplied by the
//! least common multiple of its denominators before it is stated, so that a
//! problem holds whole numbers only. An unknown that stands for a part is
//! above zero, and that is a strict fact of the problem, not a thing the
//! unknown carries.
//!
//! **What a meta is.** The goal is decided last, after unification has fixed
//! the expected type (`lang.md` 3.1, "When"), and nothing here solves
//! anything. A metavariable that is still unsolved therefore stands for a
//! number nobody knows yet, which is an atom like any other.

use crate::region::Region;
use std::collections::{BTreeMap, BTreeSet};

use crate::arith::certificate::{Certificate, EndAt, FactRef};
use crate::arith::linear::{BigInt, Linear, Unknown, gcd};
use crate::arith::problem::{Guarded, Problem};
use crate::arith::rational::Rational;
use crate::conv::converts_unsolved;
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{
    Cx, Decisions, Unfolding, apply_at, close_body, force_at, force_at_with, global_value,
    open_telescope,
};
use crate::ids::{GlobalId, IdMap, Lvl, TermId};
use crate::integer::{IntegerType, Sign, Width, nat_at, sign_at, width_at};
use crate::level::LevelGraph;
use crate::library::Known;
use crate::nat::BigUint;
use crate::quote::{QuoteMode, quote};
use crate::signature::Builtins;
use crate::strict::variables_named;
use crate::value::{Args, Elim, Head, Identity, UnfoldHead, Value};

/// A goal and its hypotheses read as a problem, with what the reading stands
/// for.
///
/// # Invariants
///
/// `unknowns` and `kinds` have one entry for each unknown of `problem`, in its
/// order. `facts` has one entry for each fact of `problem.facts`, `differ_from`
/// one for each of `problem.differ` and `guarded_from` one for each of
/// `problem.guarded`. Every index in `goal` is a fact of `problem`. The problem
/// has been through [`Problem::check`].
#[derive(Clone, Debug)]
pub struct Translated<'r> {
    /// The hypotheses and the negated goal.
    pub problem: Problem,
    /// The value `Unknown(i)` stands for: an atom, or the `truncated_difference`, the `half`
    /// or the `part_product` call the unknown names.
    pub unknowns: Vec<Value<'r>>,
    /// Which rule made each unknown, in the same order. A counterexample is
    /// read out as one line for each atom, so what is an atom is said here
    /// and not worked out again outside.
    pub kinds: Vec<Kind>,
    /// For each fact of `problem.facts`, the hypothesis it came from.
    /// `None` for a fact of the negated goal, and for a fact that only says
    /// what an interpreted head or a `natural` atom means.
    pub facts: Vec<Option<u32>>,
    /// The same for each of `problem.differ`, which is where a
    /// `Not(Equal(Natural, a, b))` went.
    ///
    pub differ_from: Vec<Option<u32>>,
    /// The same for each of `problem.guarded`: the hypothesis of function
    /// type it is the reading of, and `None` for one that says what a
    /// truncated `truncated_difference` or a quotient means.
    pub guarded_from: Vec<Option<u32>>,
    /// The facts of `problem.facts` that the negated goal left, with what
    /// the heads it names mean. A search reads their component first
    /// (`lang.md` 3.1). A fact that says what a head of a hypothesis means
    /// is not one: it would pull a component that shares no atom with the
    /// goal in front of the goal's own.
    pub goal: Vec<u32>,
}

impl<'r> Translated<'r> {
    /// The hypotheses a certificate names: those that stated a fact or a
    /// difference a step or an end of it reads, each by its place in the list
    /// the problem was read from (`lang.md` 3.1).
    ///
    /// # Cost
    ///
    /// One pass over the certificate, each step once, on a stack of its own.
    /// Each fact a step names is one lookup in `facts`, and the answer is a
    /// set.
    ///
    /// # Called by
    ///
    /// `lus_elab::holes::Decide::refute_with`.
    pub fn named_by(&self, certificate: &Certificate) -> BTreeSet<u32> {
        let mut found = BTreeSet::new();
        let fact = |named: &FactRef, found: &mut BTreeSet<u32>| {
            if let FactRef::Problem(at) = named
                && let Some(Some(from)) = self.facts.get(*at as usize)
            {
                found.insert(*from);
            }
        };
        let mut todo = vec![certificate];
        while let Some(step) = todo.pop() {
            match step {
                Certificate::Add { parts, then } => {
                    parts.iter().for_each(|(named, _)| fact(named, &mut found));
                    todo.push(then);
                }
                Certificate::AddRational { parts, then } => {
                    parts.iter().for_each(|(named, _)| fact(named, &mut found));
                    todo.push(then);
                }
                Certificate::Divide {
                    fact: named, then, ..
                } => {
                    fact(named, &mut found);
                    todo.push(then);
                }
                Certificate::Use {
                    guarded,
                    guard,
                    then,
                } => {
                    // A guarded fact that is the reading of a hypothesis rests
                    // on it.
                    if let Some(Some(from)) = self.guarded_from.get(*guarded as usize) {
                        found.insert(*from);
                    }
                    fact(guard, &mut found);
                    todo.push(then);
                }
                Certificate::Split { low, high, .. }
                | Certificate::SplitRational { low, high, .. } => {
                    todo.push(low);
                    todo.push(high);
                }
                Certificate::End(EndAt::Negative(named) | EndAt::NotPositive(named)) => {
                    fact(named, &mut found);
                }
                Certificate::End(EndAt::Differ { differ, up, down }) => {
                    if let Some(Some(from)) = self.differ_from.get(*differ as usize) {
                        found.insert(*from);
                    }
                    fact(up, &mut found);
                    fact(down, &mut found);
                }
            }
        }
        found
    }

    /// The number a model gives the value `unknowns[at]` stands for, when
    /// that value is one a reader wrote: an atom, a part or a product of two
    /// parts. `None` for an unknown the reading made, and for a model that
    /// gives it no number.
    ///
    /// An atom of type `Integer` is read as more than its own unknown, so its
    /// number is not the number of that unknown.
    ///
    /// # Cost
    ///
    /// One lookup of the kind and at most one addition and one shift: constant,
    /// apart from the exact arithmetic on the value.
    pub fn value_of(&self, at: usize, values: &[Rational]) -> Option<Rational> {
        let own = values.get(at)?;
        match self.kinds.get(at)? {
            Kind::Atom | Kind::Part | Kind::Product => Some(own.clone()),
            Kind::Int => {
                let below = values.get(at.checked_add(1)?)?;
                Some(own.add(&below.negate()))
            }
            Kind::IntOf(width) => {
                let lowest = BigInt::from(1u8) << (width.bits() - 1);
                Some(own.add(&Rational::from(-lowest)))
            }
            Kind::Sub
            | Kind::Half
            | Kind::Quotient
            | Kind::Floor
            | Kind::Towards
            | Kind::Below
            | Kind::Max
            | Kind::Min => None,
        }
    }
}

/// The goal was not of a goal form (`lang.md` 3.1), with why. Only a goal is
/// ever reported: a hypothesis that is not of a goal form is skipped, because
/// the scope of a hole holds whatever the definition bound.
///
/// The reason says the shape and not the type itself: `lus_core` holds no
/// table of names, so a type printed here would have a number in the place of
/// every name. Whoever reports the error holds the names and writes the type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NotInFragment {
    /// The goal, which is an error: there is nothing else to prove it with.
    Goal(String),
}

/// A goal and the hypotheses in scope as a problem whose refutation proves the
/// goal.
///
/// Every value stands under `depth` binders, the ones the goal was found
/// under. A hypothesis is a proof term and the type it has; the term rides
/// along so that the caller can name what a fact came from.
///
/// `levels` takes the universe constraints that comparing two atoms records,
/// so they reach the one cycle check of the run (`lang.md` 1.4). They are the
/// caller's, because a graph of its own would hold none of the levels the
/// values name and every comparison that met a `Sort` would fail.
///
/// # Cost
///
/// [`translate_kept`] with nothing kept: every hypothesis and the goal are
/// read.
///
/// # Mirrors
///
/// `lus_kernel::arith::problem_of` checks this again: a goal read as a problem
/// under the facts in scope (`lang.md` 3.1).
///
/// # Called by
///
/// `lus_elab::holes::translate_goal`.
pub fn translate<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    goal: &Value<'r>,
    hypotheses: &[(TermId, Value<'r>)],
) -> Result<Result<Translated<'r>, NotInFragment>, CoreError> {
    translate_kept(
        cx,
        levels,
        depth,
        goal,
        hypotheses,
        (&mut Kept::default(), 0),
    )
}

/// [`translate`], going on from the reading `kept` holds of the first
/// hypotheses, and leaving in it the reading of the first `keep` of them.
///
/// The caller vouches that `kept` was read from the first `kept.read()`
/// hypotheses of this list, the same values, and that no unknown in them
/// was solved since. A reading made at another depth is dropped, and so is
/// what it holds past `keep`. The problem is the one [`translate`] reads:
/// the kept reading is where reading the same hypotheses again would come
/// to, so each hypothesis is read once (`lang.md` 3.1).
///
/// # Cost
///
/// Each hypothesis the kept reading does not hold is read once, in the order of
/// the scope. [`Translation::read_prop`] forces the type, and each side of the
/// proposition is walked once by [`Translation::term`], on a stack. A term no
/// rule interprets is named by [`Translation::name`], which compares it by
/// conversion, [`converts_unsolved`], with every earlier unknown of its kind:
/// quadratic in the unknowns, one conversion for each pair.
///
/// It then copies the whole reading so far into `kept`, [`Translation::kept`],
/// which clones every list of the reading: linear in what the first `keep`
/// hypotheses read, once for each call. The rest of the hypotheses and the goal
/// are read after it. [`Translation::state_built_in`] and
/// [`Translation::finish`] end it with one pass over the unknowns and one
/// [`Problem::check`] over the whole problem. A `kept` that holds the
/// hypotheses saves reading them again, and not the copy or the final check.
///
/// # Invariants
///
/// Takes `kept` and leaves in it the reading of the first `keep` hypotheses, at
/// this depth. A kept reading at another depth is dropped, and so is what it
/// holds past `keep`.
///
/// # Called by
///
/// [`translate`], `lus_elab::holes::translate_goal`.
pub fn translate_kept<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    goal: &Value<'r>,
    hypotheses: &[(TermId, Value<'r>)],
    (kept, keep): (&mut Kept<'r>, usize),
) -> Result<Result<Translated<'r>, NotInFragment>, CoreError> {
    let mut run = Translation::resume(cx, levels, depth, kept, keep);
    // The hypotheses come first so that the facts of the problem are read in
    // the order the scope was written, and the negated goal is what is left.
    run.read_hypotheses(cx, hypotheses, keep)?;
    *kept = run.kept();
    run.read_hypotheses(cx, hypotheses, hypotheses.len())?;
    let first = count(run.facts.len())?;
    let Some(read) = run.read_prop(cx, goal)? else {
        return Ok(Err(NotInFragment::Goal(why_not(cx, &run.builtins, goal)?)));
    };
    run.assert(cx, &read.negated())?;
    let last = count(run.facts.len())?;
    run.state_built_in(cx)?;
    let mut translated = run.finish()?;
    translated.goal = (first..last).collect();
    Ok(Ok(translated))
}

/// The hypotheses in scope as a problem whose refutation proves the goal
/// `Empty`. `Empty` has no atom and nothing to negate, so the problem is the
/// hypotheses alone and the bound of each atom, and a certificate of it says
/// that they contradict each other (`lang.md` 3.1).
///
/// Everything else is as [`translate`] reads it, so the facts are numbered as
/// they would be under any goal, without the facts of a negated one.
///
/// # Cost
///
/// [`translate_empty_kept`] with nothing kept: every hypothesis is read.
pub fn translate_empty<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    hypotheses: &[(TermId, Value<'r>)],
) -> Result<Translated<'r>, CoreError> {
    translate_empty_kept(cx, levels, depth, hypotheses, (&mut Kept::default(), 0))
}

/// [`translate_empty`], going on from a kept reading of the first
/// hypotheses as [`translate_kept`] does.
///
/// # Cost
///
/// As [`translate_kept`] for the hypotheses, with the same copy into `kept`,
/// and no goal: [`Translation::state_built_in`] and [`Translation::finish`]
/// follow the last hypothesis.
///
/// # Called by
///
/// [`translate_empty`], `lus_elab::holes::translate_goal`.
pub fn translate_empty_kept<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    hypotheses: &[(TermId, Value<'r>)],
    (kept, keep): (&mut Kept<'r>, usize),
) -> Result<Translated<'r>, CoreError> {
    let mut run = Translation::resume(cx, levels, depth, kept, keep);
    run.read_hypotheses(cx, hypotheses, keep)?;
    *kept = run.kept();
    run.read_hypotheses(cx, hypotheses, hypotheses.len())?;
    run.state_built_in(cx)?;
    run.finish()
}

/// The reading of the first hypotheses of a list, kept so that a goal read
/// under the same hypotheses, or under those and more after them, reads only
/// what is new. It is the state of the reading once those hypotheses are
/// read, with what each of them added, so that it can be cut back to fewer.
///
/// # Invariants
///
/// `marks` has one entry for each hypothesis read, and each records how long
/// every list was before that hypothesis, so that cutting back to `count`
/// hypotheses with [`Kept::truncate`] leaves exactly what reading those alone
/// gives. `narrowed` holds the bounds that a later hypothesis changed, in the
/// order of the changes, so that a cut can put them back. `facts` and
/// `from_each` are as long as each other, and so are `differ` and
/// `differ_from`.
#[derive(Clone, Default)]
pub struct Kept<'r> {
    /// How many binders every value stands under, once something is read.
    depth: Option<Lvl>,
    named: Vec<Named<'r>>,
    facts: Vec<Linear>,
    strict: BTreeSet<u32>,
    from_each: Vec<Option<u32>>,
    differ: Vec<Linear>,
    differ_from: Vec<Option<u32>>,
    guarded: Vec<Guarded>,
    guarded_from: BTreeMap<u32, u32>,
    /// For each hypothesis read, how long each list was before it.
    marks: Vec<Mark>,
    /// The bound an unknown had before a later hypothesis met it again and
    /// narrowed it, in the order of the changes.
    narrowed: Vec<(usize, Option<Width>)>,
}

/// How long each list of a reading was before one hypothesis was read.
#[derive(Clone, Copy, Default)]
struct Mark {
    named: usize,
    facts: usize,
    differ: usize,
    guarded: usize,
    narrowed: usize,
}

impl<'r> Kept<'r> {
    /// How many hypotheses it read.
    pub fn read(&self) -> usize {
        self.marks.len()
    }

    /// Cuts the reading back to its first `count` hypotheses: what is left
    /// is what reading those alone gives.
    ///
    /// # Cost
    ///
    /// Puts back the narrowed bounds past the cut, newest first, truncates each
    /// list, and filters `strict` and the guarded places with `retain`: linear
    /// in what is cut and in the size of those two sets.
    pub fn truncate(&mut self, count: usize) {
        let Some(mark) = self.marks.get(count).copied() else {
            return;
        };
        let undone: Vec<(usize, Option<Width>)> = self.narrowed.drain(mark.narrowed..).collect();
        for (at, was) in undone.into_iter().rev() {
            if let Some(named) = self.named.get_mut(at) {
                named.bounded = was;
            }
        }
        self.named.truncate(mark.named);
        self.facts.truncate(mark.facts);
        self.from_each.truncate(mark.facts);
        self.strict.retain(|at| (*at as usize) < mark.facts);
        self.differ.truncate(mark.differ);
        self.differ_from.truncate(mark.differ);
        self.guarded.truncate(mark.guarded);
        self.guarded_from
            .retain(|at, _| (*at as usize) < mark.guarded);
        self.marks.truncate(count);
    }
}

/// The hypotheses in scope as a problem, with terms read after them: each
/// term is given as the proposition `Equal(T, t, t)` at its own type of numbers,
/// and what comes back is how `t` reads, which is how a goal that names `t`
/// reads it. The problem holds the hypotheses, what the heads of the terms
/// mean and the bound of each atom, and no fact of the terms themselves.
///
/// A model of that problem gives each term a number. A goal `Equal(T, a, b)`
/// over two of the terms, read under the same hypotheses, is a problem whose
/// every fact but the negated goal is one of this one, so where the model
/// gives `a` and `b` two numbers, that model satisfies the negated goal too,
/// and the goal is not proved.
///
/// `None` when one of them is no such proposition.
///
/// # Cost
///
/// The hypotheses as [`translate_kept`] reads them, with nothing kept. Then
/// each of `terms` is read as a proposition with [`Translation::read_prop`] and
/// its side walked once. [`Translation::state_built_in`] and
/// [`Translation::finish`] end it, so one [`Problem::check`] over the whole
/// problem.
///
/// # Called by
///
/// `lus_elab::holes::Decide::leaves_read`.
pub fn translate_terms<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    hypotheses: &[(TermId, Value<'r>)],
    terms: &[Value<'r>],
) -> Result<Option<(Translated<'r>, Vec<Reading>)>, CoreError> {
    let mut run = Translation::new(cx, levels, depth);
    run.read_hypotheses(cx, hypotheses, hypotheses.len())?;
    let mut readings = Vec::with_capacity(terms.len());
    for prop in terms {
        let Some(read) = run.read_prop(cx, prop)? else {
            return Ok(None);
        };
        let reading = match (&read.prop, read.negated) {
            (Prop::Eq(term, _), false) => Mix::of(&run.term(cx, term)?),
            (Prop::IntEq(term, _), false) => Mix::of(&run.int_term(cx, term)?),
            (Prop::PartEq(term, _), false) => run.part_term(cx, term)?,
            _ => return Ok(None),
        };
        readings.push(Reading(reading));
    }
    run.state_built_in(cx)?;
    Ok(Some((run.finish()?, readings)))
}

/// How a term of a type of numbers reads: a constant and a coefficient for
/// each unknown, as fractions.
#[derive(Clone, Debug)]
pub struct Reading(Mix);

impl Reading {
    /// The number the term is under an assignment, or `None` when the
    /// assignment gives one of its unknowns none.
    ///
    /// # Cost
    ///
    /// One [`Rational::times`] and one [`Rational::add`] for each unknown the
    /// term mentions.
    pub fn at(&self, values: &[Rational]) -> Option<Rational> {
        let mut total = self.0.constant.clone();
        for (Unknown(unknown), coefficient) in &self.0.terms {
            let value = values.get(*unknown as usize)?;
            total = total.add(&value.times(coefficient));
        }
        Some(total)
    }

    /// `self - other` with whole coefficients: a difference of the problem
    /// says the two terms are not one number.
    ///
    /// # Cost
    ///
    /// Copies the terms of both readings, one [`Rational::add`] for each
    /// unknown, then makes every coefficient whole by the common multiple of
    /// the denominators.
    pub fn minus(&self, other: &Reading) -> Linear {
        self.0.minus(&other.0).whole()
    }
}

// ---- propositions -----------------------------------------------------------

/// What a proposition of the fragment compares, and whether a `Not` stands in
/// front of it.
#[derive(Clone, Debug)]
struct Read<'r> {
    /// The two terms and how they are compared.
    prop: Prop<'r>,
    /// True when the source wrote `Not` around it.
    negated: bool,
}

/// How two terms of type `Natural`, two of type `Integer` or two of type `Part` are
/// compared.
#[derive(Clone, Debug)]
enum Prop<'r> {
    /// `NaturalLessOrEqual(a, b)`, which is `a <= b`.
    Le(Value<'r>, Value<'r>),
    /// `Equal(Natural, a, b)`.
    Eq(Value<'r>, Value<'r>),
    /// `FixedIntegerLessOrEqual(x, y)`, which is `x <= y` between two integers.
    IntLe(Value<'r>, Value<'r>),
    /// `FixedIntegerLess(x, y)`, which is `x < y` between two integers.
    IntLt(Value<'r>, Value<'r>),
    /// `Equal(Integer, x, y)`.
    IntEq(Value<'r>, Value<'r>),
    /// `PartLessOrEqual(p, q)`, which is `p <= q`.
    PartLe(Value<'r>, Value<'r>),
    /// `PartLess(p, q)`, which is `p < q`.
    PartLt(Value<'r>, Value<'r>),
    /// `Equal(Part, p, q)`.
    PartEq(Value<'r>, Value<'r>),
}

impl<'r> Read<'r> {
    /// The proposition with the `Not` put on or taken off. This is what makes
    /// the problem hold the negated goal.
    fn negated(&self) -> Read<'r> {
        Read {
            prop: self.prop.clone(),
            negated: !self.negated,
        }
    }
}

// ---- the run ----------------------------------------------------------------

/// What kind of thing an unknown names. Two unknowns of different kinds are
/// never the same, whatever their values.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Kind {
    /// A term of type `Natural` that no rule interprets: what a counterexample
    /// gives a number to.
    Atom,
    /// A truncated `truncated_difference(a, b)`, which the guarded facts of the problem
    /// describe.
    Sub,
    /// A `half(t)`, which two plain facts describe.
    Half,
    /// The quotient of a `natural_total_quotient(a, k)` by a literal, which two plain facts
    /// describe. A `natural_total_remainder(a, k)` is read through it.
    Quotient,
    /// A term of type `Integer` that no rule interprets: what a counterexample
    /// gives an integer to. It is this unknown less the next one, a
    /// [`Kind::Below`], because an unknown of the integer sort is never
    /// below zero.
    Int,
    /// What is taken from the unknown before it, so that the two together
    /// stand for an integer of either sign.
    Below,
    /// `integer(x)` of an `x` of a signed type of this width, above its lowest
    /// value: the unknown is `integer(x) + power_of_two(bits - 1)`.
    IntOf(Width),
    /// The quotient of an `floored_quotient(x, m)` by a literal, rounded down,
    /// which two plain facts describe. It is this unknown less the next one.
    /// An `modulo(x, m)` is read through it.
    Floor,
    /// The quotient of an `integer_total_quotient(x, k)` by a literal, rounded towards
    /// zero, which two guarded facts describe. It is this unknown less the
    /// next one. An `integer_total_remainder(x, k)` is read through it.
    Towards,
    /// A term of type `Part` that no rule interprets: an unknown of the
    /// rational sort, above zero, that a counterexample gives a part to.
    Part,
    /// A `part_product(p, q)` of two parts that are not literals: one unknown of
    /// the rational sort, above zero. The problem says nothing of what it is
    /// a product of.
    Product,
    /// The larger of two terms, which the guarded facts of the problem
    /// describe: how `depth(P)` is read where `P` reaches more than one
    /// bound (`lang.md` 3.6), and how `natural_maximum(a, b)` is read
    /// (`lang.md` 3.1).
    Max,
    /// The smaller of two terms, which the guarded facts of the problem
    /// describe: how `natural_minimum(a, b)` is read (`lang.md` 3.1).
    Min,
}

impl Kind {
    /// True when an unknown of this kind is of the rational sort
    /// (`lang.md` 3.1).
    pub fn is_rational(self) -> bool {
        matches!(self, Kind::Part | Kind::Product)
    }
}

/// One unknown: what it names, and what says two of them are the same.
#[derive(Clone)]
struct Named<'r> {
    /// Which rule made it.
    kind: Kind,
    /// The arguments compared to decide that two of them are one. For an
    /// atom it is the atom itself.
    args: Vec<Value<'r>>,
    /// The value the unknown stands for, as it was written.
    value: Value<'r>,
    /// The [`print_of`] of each argument, which tells most arguments that
    /// cannot convert apart without comparing them.
    prints: Prints,
    /// The width of the type of `x` when one of the values this unknown
    /// stands for is a `natural(x)`, so that it carries the bound of `lang.md`
    /// 3.1, "Built in". Two values that merged into one unknown are
    /// convertible, so the bound of either one holds for both, and the
    /// narrower is kept.
    bounded: Option<Width>,
}

/// The fact "Built in" of one unknown (`lang.md` 3.1).
#[derive(Clone, Copy)]
enum Bound<'r> {
    /// An unknown of the rational sort: above zero.
    Above,
    /// The bound of an integer type of a closed width.
    Closed(Width),
    /// The bound of an integer type of this sign whose width, this value, is
    /// not closed.
    Open(Sign, Value<'r>),
}

/// The problem as it is being built.
struct Translation<'a, 'r> {
    /// How many binders every value stands under.
    depth: Lvl,
    /// The names the checker knows (`lang.md` 2.11).
    builtins: Builtins,
    /// The unknowns, in the order they were first met.
    named: Vec<Named<'r>>,
    /// The facts so far.
    facts: Vec<Linear>,
    /// The facts that are strict, each by its index in `facts`.
    strict: BTreeSet<u32>,
    /// Where each fact came from.
    from_each: Vec<Option<u32>>,
    /// The differences so far.
    differ: Vec<Linear>,
    /// Where each difference came from.
    differ_from: Vec<Option<u32>>,
    /// The guarded facts so far.
    guarded: Vec<Guarded>,
    /// The hypothesis each guarded fact is the reading of, for the ones
    /// that are: the others are found by their place in `guarded`.
    guarded_from: BTreeMap<u32, u32>,
    /// Which hypothesis is being read, and `None` for the goal.
    from: Option<u32>,
    /// The levels of the run, where comparing two atoms records what its
    /// answer rests on.
    levels: &'a mut LevelGraph,
    /// For each hypothesis read, how long each list was before it.
    marks: Vec<Mark>,
    /// The bound an unknown had before a later hypothesis narrowed it.
    narrowed: Vec<(usize, Option<Width>)>,
    /// The first unknown of each kind and each list of arguments, by the
    /// identities of the arguments. The values are those `named` keeps.
    by_identity: IdMap<(Kind, Vec<Identity>), usize>,
}

impl<'a, 'r> Translation<'a, 'r> {
    fn new(cx: &Cx<'r>, levels: &'a mut LevelGraph, depth: Lvl) -> Translation<'a, 'r> {
        Translation {
            depth,
            builtins: *cx.signature().builtins(),
            named: Vec::new(),
            facts: Vec::new(),
            strict: BTreeSet::new(),
            from_each: Vec::new(),
            differ: Vec::new(),
            differ_from: Vec::new(),
            guarded: Vec::new(),
            guarded_from: BTreeMap::new(),
            from: None,
            levels,
            marks: Vec::new(),
            narrowed: Vec::new(),
            by_identity: IdMap::default(),
        }
    }

    /// A reading that goes on from a kept one, which it takes. A reading
    /// at another depth is not taken, and nothing past `keep` hypotheses is.
    fn resume(
        cx: &Cx<'r>,
        levels: &'a mut LevelGraph,
        depth: Lvl,
        kept: &mut Kept<'r>,
        keep: usize,
    ) -> Translation<'a, 'r> {
        let mut run = Translation::new(cx, levels, depth);
        let mut kept = std::mem::take(kept);
        if kept.depth != Some(depth) {
            return run;
        }
        kept.truncate(keep);
        run.named = kept.named;
        run.facts = kept.facts;
        run.strict = kept.strict;
        run.from_each = kept.from_each;
        run.differ = kept.differ;
        run.differ_from = kept.differ_from;
        run.guarded = kept.guarded;
        run.guarded_from = kept.guarded_from;
        run.marks = kept.marks;
        run.narrowed = kept.narrowed;
        for at in 0..run.named.len() {
            run.know(at);
        }
        run
    }

    /// Enters the unknown at `at` in [`Translation::by_identity`], where no
    /// unknown before it holds its key.
    ///
    /// # Cost
    ///
    /// Constant: one read of the identity of each argument and one hash.
    fn know(&mut self, at: usize) {
        let Some(named) = self.named.get(at) else {
            return;
        };
        if let Some(key) = identities(&named.args) {
            self.by_identity.entry((named.kind, key)).or_insert(at);
        }
    }

    /// The reading so far, to go on from.
    fn kept(&self) -> Kept<'r> {
        Kept {
            depth: Some(self.depth),
            named: self.named.clone(),
            facts: self.facts.clone(),
            strict: self.strict.clone(),
            from_each: self.from_each.clone(),
            differ: self.differ.clone(),
            differ_from: self.differ_from.clone(),
            guarded: self.guarded.clone(),
            guarded_from: self.guarded_from.clone(),
            marks: self.marks.clone(),
            narrowed: self.narrowed.clone(),
        }
    }

    /// The problem, with what each unknown stands for.
    ///
    /// The problem is put through `Problem::check` here, so that nothing
    /// outside has to: a term out of normal form, or one over an unknown the
    /// problem does not have, could only be a defect of the reading above,
    /// and is a failure of the checker and not a problem to search.
    fn finish(self) -> Result<Translated<'r>, CoreError> {
        let unknowns = u32::try_from(self.named.len()).map_err(|_| CoreError::TooDeep)?;
        let mut rational = BTreeSet::new();
        for (at, named) in self.named.iter().enumerate() {
            if named.kind.is_rational() {
                rational.insert(Unknown(count(at)?));
            }
        }
        let mut guarded_from = Vec::with_capacity(self.guarded.len());
        for at in 0..self.guarded.len() {
            guarded_from.push(self.guarded_from.get(&count(at)?).copied());
        }
        let problem = Problem {
            unknowns,
            rational,
            facts: self.facts,
            strict: self.strict,
            differ: self.differ,
            guarded: self.guarded,
        };
        // A statement over both sorts is refused here too. Well typed terms
        // give none: a term of type `Natural` is never read as a part.
        problem.check().map_err(|_| CoreError::Malformed)?;
        let mut values = Vec::with_capacity(self.named.len());
        let mut kinds = Vec::with_capacity(self.named.len());
        for named in self.named {
            values.push(named.value);
            kinds.push(named.kind);
        }
        Ok(Translated {
            problem,
            unknowns: values,
            kinds,
            facts: self.from_each,
            differ_from: self.differ_from,
            guarded_from,
            goal: Vec::new(),
        })
    }

    /// States every hypothesis of a goal form that is not read yet, up to
    /// the first `upto`, in the order of the scope, each fact marked with
    /// the hypothesis it came from.
    fn read_hypotheses(
        &mut self,
        cx: &mut Cx<'r>,
        hypotheses: &[(TermId, Value<'r>)],
        upto: usize,
    ) -> Result<(), CoreError> {
        let from = self.marks.len();
        for (at, (_, ty)) in hypotheses.iter().enumerate().take(upto).skip(from) {
            self.marks.push(Mark {
                named: self.named.len(),
                facts: self.facts.len(),
                differ: self.differ.len(),
                guarded: self.guarded.len(),
                narrowed: self.narrowed.len(),
            });
            let at = u32::try_from(at).map_err(|_| CoreError::TooDeep)?;
            Decisions::one(&cx.decisions().hypotheses_read);
            let Some(read) = self.read_prop(cx, ty)? else {
                // A function type from one goal form to another is a
                // guarded fact (`lang.md` 3.1). A local of any other type
                // says nothing about numbers and is passed over.
                self.from = Some(at);
                self.read_guarded(cx, ty, at)?;
                continue;
            };
            self.from = Some(at);
            self.assert(cx, &read)?;
        }
        self.from = None;
        Ok(())
    }

    /// A hypothesis `function (g: G) -> R` as a guarded fact
    /// (`lang.md` 3.1): one parameter, `G` an order over `Natural` or `Integer`,
    /// `R` an order or an equation over `Natural` or `Integer` that does not mention
    /// `g`. The unknowns of `G` are made first, then those of `R`, and the
    /// guarded fact takes the next number of its list after what a `truncated_difference` or
    /// a quotient met on the way stated. Any other type states nothing.
    fn read_guarded(
        &mut self,
        cx: &mut Cx<'r>,
        ty: &Value<'r>,
        from: u32,
    ) -> Result<(), CoreError> {
        let Value::Pi(closure, _) = force_at(cx, *ty, 0)? else {
            return Ok(());
        };
        if cx.store().telescope_len(closure.telescope) != 1 {
            return Ok(());
        }
        let proof = [Value::var(self.depth)];
        let binders = open_telescope(cx, &closure, &proof, 0)?;
        let Some(guard) = binders.first().map(|binder| binder.ty) else {
            return Ok(());
        };
        let result = close_body(cx, &closure, &proof, 0)?;
        // The result is read under the parameter, and says nothing of it.
        let under = Lvl(self.depth.0.checked_add(1).ok_or(CoreError::TooDeep)?);
        let written = quote(cx, under, &result, QuoteMode::Folded)?;
        if variables_named(cx, written, under)?.contains(&0) {
            return Ok(());
        }
        let (Some(guard), Some(result)) =
            (self.read_prop(cx, &guard)?, self.read_prop(cx, &result)?)
        else {
            return Ok(());
        };
        if guard.negated || result.negated {
            return Ok(());
        }
        // Both are known to be of the integer sort before an unknown is
        // made: a type that is no guarded fact makes none.
        if !matches!(guard.prop, Prop::Le(..) | Prop::IntLe(..) | Prop::IntLt(..))
            || matches!(
                result.prop,
                Prop::PartLe(..) | Prop::PartLt(..) | Prop::PartEq(..)
            )
        {
            return Ok(());
        }
        // The guard is the order said as "at least zero".
        let guard = match &guard.prop {
            Prop::Le(left, right) => {
                let (left, right) = self.two(cx, left, right)?;
                minus(&right, &left)
            }
            Prop::IntLe(left, right) => {
                let (left, right) = self.two_ints(cx, left, right)?;
                minus(&right, &left)
            }
            Prop::IntLt(left, right) => {
                let (left, right) = self.two_ints(cx, left, right)?;
                shifted(&minus(&right, &left), -1)
            }
            Prop::Eq(..)
            | Prop::IntEq(..)
            | Prop::PartLe(..)
            | Prop::PartLt(..)
            | Prop::PartEq(..) => {
                return Ok(());
            }
        };
        let then = match &result.prop {
            Prop::Le(left, right) => {
                let (left, right) = self.two(cx, left, right)?;
                vec![minus(&right, &left)]
            }
            Prop::IntLe(left, right) => {
                let (left, right) = self.two_ints(cx, left, right)?;
                vec![minus(&right, &left)]
            }
            Prop::IntLt(left, right) => {
                let (left, right) = self.two_ints(cx, left, right)?;
                vec![shifted(&minus(&right, &left), -1)]
            }
            Prop::Eq(left, right) => {
                let (left, right) = self.two(cx, left, right)?;
                vec![minus(&left, &right), minus(&right, &left)]
            }
            Prop::IntEq(left, right) => {
                let (left, right) = self.two_ints(cx, left, right)?;
                vec![minus(&left, &right), minus(&right, &left)]
            }
            Prop::PartLe(..) | Prop::PartLt(..) | Prop::PartEq(..) => return Ok(()),
        };
        let at = count(self.guarded.len())?;
        self.guarded.push(Guarded { guard, then });
        self.guarded_from.insert(at, from);
        Ok(())
    }

    /// The proposition a type states, or `None` when it is not of a goal form.
    ///
    /// The head is read twice, as `lang.md` 3.1 states the forms: `Not` is a
    /// definition whose body is a function type, so it is gone once anything
    /// is unfolded, and so are the orders, which are definitions by cases or
    /// by recursion and are read one call at a time; while `Equal` is a
    /// definition whose body is the type former, so only the forced head
    /// names it.
    fn read_prop(
        &mut self,
        cx: &mut Cx<'r>,
        ty: &Value<'r>,
    ) -> Result<Option<Read<'r>>, CoreError> {
        // `Not(Not(P))` is read as `P`: every proposition read here is
        // decidable, so the two say the same (`lang.md` 3.1). A `Not` is found
        // through the calls that compute to it ([`negated_of`]).
        let mut negated = false;
        let mut inner = *ty;
        for _ in 0..MAX_DEPTH {
            match negated_of(cx, &self.builtins, &inner)? {
                Some(only) => {
                    negated = !negated;
                    inner = only;
                }
                None => break,
            }
        }
        // `NaturalLessOrEqual` is a definition by recursion on its arguments,
        // so it is read before anything unfolds it (`lang.md` 2.11).
        if let Some((left, right)) = nat_order(cx, &inner)? {
            let prop = Prop::Le(left, right);
            return Ok(Some(Read { prop, negated }));
        }
        // The orders of `Integer` are definitions by cases on their arguments,
        // so they are read before anything unfolds them.
        if let Some((strict, left, right)) = int_order(cx, &inner)? {
            let prop = match strict {
                true => Prop::IntLt(left, right),
                false => Prop::IntLe(left, right),
            };
            return Ok(Some(Read { prop, negated }));
        }
        // The orders of parts are definitions by cross products, so they
        // are read before anything unfolds them, wherever a call unfolds to
        // one.
        if let Some((strict, left, right)) = part_order(cx, &inner)? {
            let prop = match strict {
                true => Prop::PartLt(left, right),
                false => Prop::PartLe(left, right),
            };
            return Ok(Some(Read { prop, negated }));
        }
        let forced = force_at(cx, inner, 0)?;
        let Value::TypeCon(id, args) = forced else {
            return Ok(None);
        };
        if self.builtins.type_con(Known::PreludeEqual) == Some(id)
            && let [ty, left, right] = args.as_ref()
        {
            if is_nat(cx, &self.builtins, ty)? {
                let prop = Prop::Eq(*left, *right);
                return Ok(Some(Read { prop, negated }));
            }
            if is_int(cx, &self.builtins, ty)? {
                let prop = Prop::IntEq(*left, *right);
                return Ok(Some(Read { prop, negated }));
            }
            if is_part(cx, &self.builtins, ty)? {
                let prop = Prop::PartEq(*left, *right);
                return Ok(Some(Read { prop, negated }));
            }
        }
        Ok(None)
    }

    /// Puts what the proposition says into the problem.
    ///
    /// `NaturalLessOrEqual(a, b)` is `b - a >= 0` and its `Not` is `a - b - 1 >= 0`, because
    /// an unknown is a natural number and "not less or equal" is "greater",
    /// which on whole numbers is "greater by at least one". `Equal(Natural, a, b)`
    /// is `a - b >= 0` and `b - a >= 0`, and its `Not` is `a - b != 0`.
    ///
    /// Over `Integer` the orders are read the same way, on whole numbers of
    /// either sign: `FixedIntegerLess(x, y)` is `y - x - 1 >= 0`.
    ///
    /// Over parts nothing is added to turn an order around: the `Not` of
    /// `PartLessOrEqual(p, q)` is `p - q > 0`, and `PartLess(p, q)` is `q - p > 0`.
    fn assert(&mut self, cx: &mut Cx<'r>, read: &Read<'r>) -> Result<(), CoreError> {
        match (&read.prop, read.negated) {
            (Prop::Le(left, right), false) => {
                let (left, right) = self.two(cx, left, right)?;
                self.fact(minus(&right, &left));
            }
            (Prop::Le(left, right), true) => {
                let (left, right) = self.two(cx, left, right)?;
                self.fact(shifted(&minus(&left, &right), -1));
            }
            (Prop::Eq(left, right), false) => {
                let (left, right) = self.two(cx, left, right)?;
                self.fact(minus(&left, &right));
                self.fact(minus(&right, &left));
            }
            (Prop::Eq(left, right), true) => {
                let (left, right) = self.two(cx, left, right)?;
                self.differ.push(minus(&left, &right));
                self.differ_from.push(self.from);
            }
            (Prop::IntLe(left, right), false) => {
                let (left, right) = self.two_ints(cx, left, right)?;
                self.fact(minus(&right, &left));
            }
            (Prop::IntLe(left, right), true) => {
                let (left, right) = self.two_ints(cx, left, right)?;
                self.fact(shifted(&minus(&left, &right), -1));
            }
            (Prop::IntLt(left, right), false) => {
                let (left, right) = self.two_ints(cx, left, right)?;
                self.fact(shifted(&minus(&right, &left), -1));
            }
            (Prop::IntLt(left, right), true) => {
                let (left, right) = self.two_ints(cx, left, right)?;
                self.fact(minus(&left, &right));
            }
            (Prop::IntEq(left, right), false) => {
                let (left, right) = self.two_ints(cx, left, right)?;
                self.fact(minus(&left, &right));
                self.fact(minus(&right, &left));
            }
            (Prop::IntEq(left, right), true) => {
                let (left, right) = self.two_ints(cx, left, right)?;
                self.differ.push(minus(&left, &right));
                self.differ_from.push(self.from);
            }
            (Prop::PartLe(left, right), false) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                self.fact(right.minus(&left).whole());
            }
            (Prop::PartLe(left, right), true) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                self.strict_fact(left.minus(&right).whole())?;
            }
            (Prop::PartLt(left, right), false) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                self.strict_fact(right.minus(&left).whole())?;
            }
            (Prop::PartLt(left, right), true) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                self.fact(left.minus(&right).whole());
            }
            (Prop::PartEq(left, right), false) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                let difference = left.minus(&right).whole();
                self.fact(difference.clone());
                self.fact(difference.negate());
            }
            (Prop::PartEq(left, right), true) => {
                let (left, right) = self.two_parts(cx, left, right)?;
                self.differ.push(left.minus(&right).whole());
                self.differ_from.push(self.from);
            }
        }
        Ok(())
    }

    /// Both sides of a proposition, read as linear terms.
    fn two(
        &mut self,
        cx: &mut Cx<'r>,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<(Linear, Linear), CoreError> {
        let left = self.term(cx, left)?;
        let right = self.term(cx, right)?;
        Ok((left, right))
    }

    /// Both sides of a proposition over `Integer`, read as linear terms.
    fn two_ints(
        &mut self,
        cx: &mut Cx<'r>,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<(Linear, Linear), CoreError> {
        let left = self.int_term(cx, left)?;
        let right = self.int_term(cx, right)?;
        Ok((left, right))
    }

    /// Both sides of a proposition over parts, the left one read first.
    fn two_parts(
        &mut self,
        cx: &mut Cx<'r>,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<(Mix, Mix), CoreError> {
        let left = self.part_term(cx, left)?;
        let right = self.part_term(cx, right)?;
        Ok((left, right))
    }

    /// A strict fact of whatever is being read now: `term > 0`.
    fn strict_fact(&mut self, term: Linear) -> Result<(), CoreError> {
        self.strict.insert(count(self.facts.len())?);
        self.fact(term);
        Ok(())
    }

    /// A fact of whatever is being read now.
    fn fact(&mut self, term: Linear) {
        self.facts.push(term);
        self.from_each.push(self.from);
    }

    /// A fact that only says what an interpreted head means. It holds
    /// whatever the hypotheses are, so it names none of them.
    fn given_fact(&mut self, term: Linear) {
        self.facts.push(term);
        self.from_each.push(None);
    }

    /// A term of type `Natural` as a linear term.
    ///
    /// The walk is a stack and not a recursion, so a term that is nested
    /// deeper than the checker allows gives `CoreError::TooDeep` and never
    /// runs the machine out of stack. How far the walk has come is no part of
    /// how far evaluation may go: the reading of a subterm is the same
    /// wherever it stands.
    fn term(&mut self, cx: &mut Cx<'r>, value: &Value<'r>) -> Result<Linear, CoreError> {
        self.walk(cx, Job::Read(*value))
    }

    /// A term of type `Integer` as a linear term (`lang.md` 3.1).
    fn int_term(&mut self, cx: &mut Cx<'r>, value: &Value<'r>) -> Result<Linear, CoreError> {
        self.walk(cx, Job::ReadInt(*value))
    }

    /// The one walk over terms of both types: a term of type `Integer` holds
    /// terms of type `Natural`, as `.NonNegative(n)` does, and the other way round,
    /// as `modulo(x, m)` does.
    fn walk(&mut self, cx: &mut Cx<'r>, first: Job<'r>) -> Result<Linear, CoreError> {
        let mut jobs = vec![first];
        let mut done: Vec<Linear> = Vec::new();
        while let Some(job) = jobs.pop() {
            // How wide the walk is allowed to get. Evaluating one subterm has
            // a budget of its own: a term deep in a chain is forced with as
            // many steps as the same term written at the top.
            if jobs.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
            match job {
                Job::Read(value) => match shape_of(cx, &self.builtins, &value)? {
                    Shape::Number(number) => done.push(Linear::constant(BigInt::from(number))),
                    // A chain of `.Successor` is one constant added, read in a
                    // loop: a closed length of a long list is a chain as
                    // long as the list.
                    Shape::Succ(inner) => {
                        let mut count = 1u64;
                        let mut inner = inner;
                        while let Shape::Succ(next) = shape_of(cx, &self.builtins, &inner)? {
                            count = count.saturating_add(1);
                            inner = next;
                        }
                        jobs.push(Job::Succ(count));
                        jobs.push(Job::Read(inner));
                    }
                    Shape::Add(left, right) => {
                        jobs.push(Job::Add);
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Sub(left, right) => {
                        let args = vec![left, right];
                        jobs.push(Job::Sub(value, args));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Half(inner) => {
                        let args = vec![inner];
                        jobs.push(Job::Half(value, args));
                        jobs.push(Job::Read(inner));
                    }
                    Shape::Sized(call, elem, length) => {
                        let size = self
                            .builtins
                            .global(Known::MemorySize)
                            .ok_or(CoreError::Malformed)?;
                        let of_one = apply_at(
                            cx,
                            global_value(cx, size, crate::value::Levels::empty())?,
                            cx.region().run([elem]),
                            0,
                        )?;
                        jobs.push(Job::Sized(call));
                        jobs.push(Job::Read(length));
                        jobs.push(Job::Read(of_one));
                    }
                    Shape::Scaled(by, inner) => {
                        jobs.push(Job::Scale(BigInt::from(by)));
                        jobs.push(Job::Read(inner));
                    }
                    Shape::Div(call, of, by) => {
                        let args = vec![of, Value::Nat(cx.region().nat(by.clone()))];
                        jobs.push(Job::Div(call, args, by, Which::Quotient));
                        jobs.push(Job::Read(of));
                    }
                    Shape::Rem(call, of, by) => {
                        let args = vec![of, Value::Nat(cx.region().nat(by.clone()))];
                        jobs.push(Job::Div(call, args, by, Which::Remainder));
                        jobs.push(Job::Read(of));
                    }
                    Shape::IntMod(call, of, by) => {
                        let args = vec![of, Value::Nat(cx.region().nat(by.clone()))];
                        jobs.push(Job::Floor(call, args, by, Which::Remainder));
                        jobs.push(Job::ReadInt(of));
                    }
                    Shape::Extreme(call, left, right, larger) => {
                        jobs.push(Job::Extreme(call, vec![left, right], larger));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Atom(atom) => match self.depth_bounds(cx, &atom)? {
                        // `depth(P)` is the largest bound `P` reaches, and
                        // `ghost` where it reaches none (`lang.md` 3.6).
                        Some(bounds) if bounds.is_empty() => {
                            done.push(Linear::constant(BigInt::ZERO));
                        }
                        Some(bounds) => {
                            jobs.push(Job::Max(atom, bounds.clone()));
                            for bound in bounds.into_iter().rev() {
                                jobs.push(Job::Read(bound));
                            }
                        }
                        None => {
                            let args = vec![atom];
                            let (unknown, _) = self.name(cx, Kind::Atom, &args, atom)?;
                            done.push(Linear::unknown(unknown));
                        }
                    },
                },
                Job::ReadInt(value) => match int_shape(cx, &self.builtins, &value)? {
                    IntShape::NonNeg(inner) => jobs.push(Job::Read(inner)),
                    IntShape::Neg(pred) => {
                        // `.Negative(predecessor)` is `-(predecessor + 1)` (`lang.md` 2.11).
                        jobs.push(Job::Scale(BigInt::from(-1)));
                        jobs.push(Job::Succ(1));
                        jobs.push(Job::Read(pred));
                    }
                    IntShape::Diff(left, right) => {
                        jobs.push(Job::Minus);
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    IntShape::Add(left, right) => {
                        jobs.push(Job::Add);
                        jobs.push(Job::ReadInt(right));
                        jobs.push(Job::ReadInt(left));
                    }
                    IntShape::Scaled(by, inner) => {
                        jobs.push(Job::Scale(by));
                        jobs.push(Job::ReadInt(inner));
                    }
                    IntShape::Floor(call, of, by) => {
                        let args = vec![of, Value::Nat(cx.region().nat(by.clone()))];
                        jobs.push(Job::Floor(call, args, by, Which::Quotient));
                        jobs.push(Job::ReadInt(of));
                    }
                    IntShape::Div(call, of, by) => {
                        let args = vec![of, Value::Nat(cx.region().nat(by.magnitude().clone()))];
                        jobs.push(Job::Towards(call, args, by, Which::Quotient));
                        jobs.push(Job::ReadInt(of));
                    }
                    IntShape::Rem(call, of, by) => {
                        let args = vec![of, Value::Nat(cx.region().nat(by.magnitude().clone()))];
                        jobs.push(Job::Towards(call, args, by, Which::Remainder));
                        jobs.push(Job::ReadInt(of));
                    }
                    IntShape::Of(call, width) => {
                        let ty = IntegerType {
                            sign: Sign::Signed,
                            width,
                        };
                        let args = vec![call];
                        let (unknown, _) = self.name(cx, Kind::IntOf(width), &args, call)?;
                        let lowest = BigInt::from(ty.below_zero());
                        done.push(Linear::new(-lowest, vec![(unknown, BigInt::from(1))]));
                    }
                    IntShape::Atom(atom) => {
                        done.push(self.free_atom(cx, atom)?);
                    }
                },
                Job::Minus => {
                    let right = done.pop().ok_or(CoreError::Malformed)?;
                    let left = done.pop().ok_or(CoreError::Malformed)?;
                    done.push(minus(&left, &right));
                }
                Job::Scale(by) => {
                    let inner = done.pop().ok_or(CoreError::Malformed)?;
                    done.push(times(&inner, &by));
                }
                Job::Div(call, args, by, part) => {
                    let of = done.pop().ok_or(CoreError::Malformed)?;
                    let (unknown, fresh) = self.name(cx, Kind::Quotient, &args, call)?;
                    let quotient = Linear::unknown(unknown);
                    if fresh {
                        self.divided(&quotient, &of, &by);
                    }
                    done.push(part.of(&of, &quotient, &BigInt::from(by)));
                }
                Job::Floor(call, args, by, part) => {
                    let of = done.pop().ok_or(CoreError::Malformed)?;
                    let (quotient, fresh) = self.free(cx, Kind::Floor, &args, call)?;
                    if fresh {
                        self.divided(&quotient, &of, &by);
                    }
                    done.push(part.of(&of, &quotient, &BigInt::from(by)));
                }
                Job::Towards(call, args, by, part) => {
                    let of = done.pop().ok_or(CoreError::Malformed)?;
                    let (quotient, fresh) = self.free(cx, Kind::Towards, &args, call)?;
                    if fresh {
                        self.towards_zero(&quotient, &of, by.magnitude());
                    }
                    // The unknown is the quotient by the distance of `by`
                    // from zero. By a number below zero the quotient has the
                    // other sign and the remainder is the same.
                    let whole = BigInt::from(by.magnitude().clone());
                    done.push(match part {
                        Which::Quotient if by < BigInt::ZERO => quotient.negate(),
                        Which::Quotient => quotient,
                        Which::Remainder => part.of(&of, &quotient, &whole),
                    });
                }
                Job::Sized(call) => {
                    let length = done.pop().ok_or(CoreError::Malformed)?;
                    let of_one = done.pop().ok_or(CoreError::Malformed)?;
                    let args = vec![call];
                    let (unknown, fresh) = self.name(cx, Kind::Atom, &args, call)?;
                    if fresh {
                        self.sized(unknown, &length, &of_one);
                    }
                    done.push(Linear::unknown(unknown));
                }
                Job::Succ(count) => {
                    let inner = done.pop().ok_or(CoreError::Malformed)?;
                    done.push(inner.add(&Linear::constant(BigInt::from(count))));
                }
                Job::Add => {
                    let right = done.pop().ok_or(CoreError::Malformed)?;
                    let left = done.pop().ok_or(CoreError::Malformed)?;
                    done.push(left.add(&right));
                }
                Job::Sub(call, args) => {
                    let right = done.pop().ok_or(CoreError::Malformed)?;
                    let left = done.pop().ok_or(CoreError::Malformed)?;
                    let (unknown, fresh) = self.name(cx, Kind::Sub, &args, call)?;
                    if fresh {
                        self.truncated(unknown, &left, &right);
                    }
                    done.push(Linear::unknown(unknown));
                }
                Job::Max(call, bounds) => {
                    let at = done
                        .len()
                        .checked_sub(bounds.len())
                        .ok_or(CoreError::Malformed)?;
                    let terms = done.split_off(at);
                    let mut terms = terms.into_iter();
                    let mut larger = terms.next().ok_or(CoreError::Malformed)?;
                    // The larger of the first `k` bounds is one unknown, named
                    // by those bounds, so that two calls of `depth` on types
                    // that reach the same bounds read as one.
                    for (k, term) in (2..).zip(terms) {
                        let args = bounds.get(..k).ok_or(CoreError::Malformed)?.to_vec();
                        let (unknown, fresh) = self.name(cx, Kind::Max, &args, call)?;
                        if fresh {
                            self.larger(unknown, &larger, &term);
                        }
                        larger = Linear::unknown(unknown);
                    }
                    done.push(larger);
                }
                Job::Extreme(call, args, larger) => {
                    let right = done.pop().ok_or(CoreError::Malformed)?;
                    let left = done.pop().ok_or(CoreError::Malformed)?;
                    let kind = match larger {
                        true => Kind::Max,
                        false => Kind::Min,
                    };
                    let (unknown, fresh) = self.name(cx, kind, &args, call)?;
                    if fresh {
                        match larger {
                            true => self.larger(unknown, &left, &right),
                            false => self.smaller(unknown, &left, &right),
                        }
                    }
                    done.push(Linear::unknown(unknown));
                }
                Job::Half(call, args) => {
                    let inner = done.pop().ok_or(CoreError::Malformed)?;
                    let (unknown, fresh) = self.name(cx, Kind::Half, &args, call)?;
                    if fresh {
                        self.halved(unknown, &inner);
                    }
                    done.push(Linear::unknown(unknown));
                }
            }
        }
        done.pop().ok_or(CoreError::Malformed)
    }

    /// What `truncated_difference(a, b)` means: it is `a - b` when `a` is at least `b`, and
    /// zero otherwise (`lang.md` 3.1). Neither case is a fact on its own, so
    /// each one is a guard with what holds under it.
    fn truncated(&mut self, unknown: Unknown, left: &Linear, right: &Linear) {
        let difference = minus(left, right);
        let named = Linear::unknown(unknown);
        self.guarded.push(Guarded {
            guard: difference.clone(),
            then: vec![minus(&named, &difference), minus(&difference, &named)],
        });
        self.guarded.push(Guarded {
            guard: shifted(&minus(right, left), -1),
            then: vec![named.clone(), named.negate()],
        });
    }

    /// What the larger `m` of `a` and `b` means: it is `a` when `a` is at
    /// least `b`, and `b` otherwise. Neither case is a fact on its own, so
    /// each one is a guard with what holds under it, as for `truncated_difference`.
    fn larger(&mut self, unknown: Unknown, left: &Linear, right: &Linear) {
        let named = Linear::unknown(unknown);
        self.guarded.push(Guarded {
            guard: minus(left, right),
            then: vec![minus(&named, left), minus(left, &named)],
        });
        self.guarded.push(Guarded {
            guard: shifted(&minus(right, left), -1),
            then: vec![minus(&named, right), minus(right, &named)],
        });
    }

    /// What the smaller `m` of `a` and `b` means: it is `a` when `a` is at
    /// most `b`, and `b` otherwise. Each case is a guard with what holds
    /// under it, as for [`Translation::larger`]: together they say `m <= a`,
    /// `m <= b`, and that `m` is one of the two.
    fn smaller(&mut self, unknown: Unknown, left: &Linear, right: &Linear) {
        let named = Linear::unknown(unknown);
        self.guarded.push(Guarded {
            guard: minus(right, left),
            then: vec![minus(&named, left), minus(left, &named)],
        });
        self.guarded.push(Guarded {
            guard: shifted(&minus(left, right), -1),
            then: vec![minus(&named, right), minus(right, &named)],
        });
    }

    /// The bounds a `depth(P)` is the largest of, read off `P` as `lang.md`
    /// 3.6 computes them, in the order the type gives. `None` where the value
    /// is no call of `depth`, and where `depth(P)` is an atom: `P` is a part
    /// that nothing computes, or a bound is a binder inside `P`, which no
    /// level is above.
    fn depth_bounds(
        &mut self,
        cx: &mut Cx<'r>,
        value: &Value<'r>,
    ) -> Result<Option<Vec<Value<'r>>>, CoreError> {
        let Some(of) = crate::depth::depth_of(cx, value, 0)? else {
            return Ok(None);
        };
        let none = |_: Lvl| None;
        let locals = crate::class::Locals::Lookup(self.depth, &none);
        // A fact on a depth is read by the hole of a depth only (`lang.md`
        // 3.6); here `depth(P)` is computed from `P` alone.
        let (found, _) = crate::depth::reaches(cx, self.levels, locals, &of, &[])?;
        // A bound may stand under the fields before its own, as in a tuple
        // type; one that names any of them is a binder inside `P`.
        for reach in &found {
            let inner = count(reach.under.len())?;
            if inner == 0 {
                continue;
            }
            let under = Lvl(self.depth.0.saturating_add(inner));
            let term = quote(cx, under, &reach.bound, QuoteMode::Folded)?;
            if variables_named(cx, term, under)?
                .iter()
                .any(|ix| *ix < inner)
            {
                return Ok(None);
            }
        }
        if let [only] = found.as_slice()
            && !only.computed
            && self.convertible(cx, &only.ty, &of)?
        {
            return Ok(None);
        }
        Ok(Some(found.into_iter().map(|reach| reach.bound).collect()))
    }

    /// What the quotient `q` of `t` by a literal `k` above zero, rounded
    /// down, means: `k * q <= t <= k * q + k - 1` (`lang.md` 3.1). Both hold
    /// whatever `t` is, so neither needs a guard.
    fn divided(&mut self, quotient: &Linear, of: &Linear, by: &BigUint) {
        let multiple = quotient.scale(by);
        let most = BigInt::from(by.clone()) - 1;
        self.given_fact(minus(of, &multiple));
        self.given_fact(minus(&multiple, of).add(&Linear::constant(most)));
    }

    /// What the quotient `q` of `t` by a literal `k` above zero, rounded
    /// towards zero, means (`lang.md` 2.11). When `t` is at least zero it is
    /// rounded down, `k * q <= t <= k * q + k - 1`, and when `t` is below
    /// zero it is rounded up, `k * q - (k - 1) <= t <= k * q`. Each case is
    /// a guard with what holds under it, as the two cases of a `truncated_difference` are.
    fn towards_zero(&mut self, quotient: &Linear, of: &Linear, by: &BigUint) {
        let multiple = quotient.scale(by);
        let most = Linear::constant(BigInt::from(by.clone()) - 1);
        self.guarded.push(Guarded {
            guard: of.clone(),
            then: vec![minus(of, &multiple), minus(&multiple, of).add(&most)],
        });
        self.guarded.push(Guarded {
            guard: shifted(&of.negate(), -1),
            then: vec![minus(&multiple, of), minus(of, &multiple).add(&most)],
        });
    }

    /// What the size `s` of an `Array(T, n)` is known to be, with `e` the size
    /// of `T`: above zero exactly when `n` and `e` are (`lang.md` 3.1). When
    /// `s >= 1`, then `n >= 1` and `e >= 1`. When `n >= 1`, then `s >= e`:
    /// an array of one cell or more is at least as large as one cell, so it
    /// has a size when its cell has one. Each is a guard with what holds
    /// under it, as the two cases of a `truncated_difference` are.
    fn sized(&mut self, unknown: Unknown, length: &Linear, of_one: &Linear) {
        let size = Linear::unknown(unknown);
        self.guarded.push(Guarded {
            guard: shifted(&size, -1),
            then: vec![shifted(length, -1), shifted(of_one, -1)],
        });
        self.guarded.push(Guarded {
            guard: shifted(length, -1),
            then: vec![minus(&size, of_one)],
        });
    }

    /// A term of type `Part` as a sum of unknowns with fractions as
    /// coefficients (`lang.md` 3.1). The walk is a stack, as the walk over a
    /// term of type `Natural` is.
    fn part_term(&mut self, cx: &mut Cx<'r>, value: &Value<'r>) -> Result<Mix, CoreError> {
        let mut jobs = vec![PartJob::Read(*value)];
        let mut done: Vec<Mix> = Vec::new();
        while let Some(job) = jobs.pop() {
            if jobs.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
            match job {
                PartJob::Read(value) => match part_shape(cx, &self.builtins, &value)? {
                    PartShape::Literal(part) => done.push(Mix::constant(part)),
                    PartShape::Sum(left, right) => {
                        jobs.push(PartJob::Sum);
                        jobs.push(PartJob::Read(right));
                        jobs.push(PartJob::Read(left));
                    }
                    PartShape::Scaled(by, inner) => {
                        jobs.push(PartJob::Scale(by));
                        jobs.push(PartJob::Read(inner));
                    }
                    PartShape::Product(call, left, right) => {
                        // The two parts are compared and not read: the
                        // problem says nothing of what the product is of.
                        let args = vec![left, right];
                        let (unknown, _) = self.name(cx, Kind::Product, &args, call)?;
                        done.push(Mix::unknown(unknown));
                    }
                    PartShape::Atom(atom) => {
                        let args = vec![atom];
                        let (unknown, _) = self.name(cx, Kind::Part, &args, atom)?;
                        done.push(Mix::unknown(unknown));
                    }
                },
                PartJob::Sum => {
                    let right = done.pop().ok_or(CoreError::Malformed)?;
                    let left = done.pop().ok_or(CoreError::Malformed)?;
                    done.push(left.add(&right));
                }
                PartJob::Scale(by) => {
                    let inner = done.pop().ok_or(CoreError::Malformed)?;
                    done.push(inner.scale(&by));
                }
            }
        }
        done.pop().ok_or(CoreError::Malformed)
    }

    /// What `half(t)` means: `2h <= t <= 2h + 1` (`lang.md` 3.1). Both hold
    /// whatever `t` is, so neither needs a guard and `half` costs no case.
    fn halved(&mut self, unknown: Unknown, inner: &Linear) {
        let twice = Linear::unknown(unknown).scale(&BigUint::from(2u32));
        self.given_fact(minus(inner, &twice));
        self.given_fact(shifted(&minus(&twice, inner), 1));
    }

    /// Whether two lists of arguments are convertible place by place.
    fn all_convertible(
        &mut self,
        cx: &mut Cx<'r>,
        ours: &[Value<'r>],
        theirs: &[Value<'r>],
    ) -> Result<bool, CoreError> {
        for (one, other) in ours.iter().zip(theirs.iter()) {
            if !self.convertible(cx, one, other)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The unknown for this value, and whether it is a new one. An atom, a
    /// `truncated_difference` or a `half` whose arguments are convertible to those of one
    /// already named is that same unknown (`lang.md` 3.1).
    fn name(
        &mut self,
        cx: &mut Cx<'r>,
        kind: Kind,
        args: &[Value<'r>],
        value: Value<'r>,
    ) -> Result<(Unknown, bool), CoreError> {
        let prints = prints_of(cx, args);
        let Some(at) = self.named_before(cx, kind, args, &prints)? else {
            let at = self.named.len();
            let bounded = match kind {
                Kind::Atom => self.nat_width(cx, &value)?,
                _ => None,
            };
            self.named.push(Named {
                kind,
                args: args.to_vec(),
                value,
                prints,
                bounded,
            });
            self.know(at);
            let at = u32::try_from(at).map_err(|_| CoreError::TooDeep)?;
            return Ok((Unknown(at), true));
        };
        let bounded = match kind {
            Kind::Atom => self.nat_width(cx, &value)?,
            _ => None,
        };
        if let Some(named) = self.named.get_mut(at) {
            self.narrowed.push((at, named.bounded));
            named.bounded = match (named.bounded, bounded) {
                (Some(one), Some(other)) => Some(one.min(other)),
                (one, other) => one.or(other),
            };
        }
        let at = u32::try_from(at).map_err(|_| CoreError::TooDeep)?;
        Ok((Unknown(at), false))
    }

    /// The first unknown of this kind whose arguments are convertible to
    /// `arguments`. Arguments that are the very values of one named before are
    /// found by their identities; only a list the table does not hold is
    /// compared with each unknown before it, and only where `prints`, the
    /// [`print_of`] of each argument, does not tell the two apart.
    ///
    /// # Cost
    ///
    /// One hash where the table finds the arguments. Otherwise a look at the
    /// prints of each unknown of the same kind and length, and one
    /// conversion of the arguments with those of each one the prints do not
    /// tell apart, two for a product.
    ///
    /// # Invariants
    ///
    /// An unknown the table gives is the one the comparisons would give: an
    /// unknown is only named where no unknown before it converts with it, so
    /// none before the one with the same values does.
    ///
    /// # Called by
    ///
    /// [`Translation::name`].
    fn named_before(
        &mut self,
        cx: &mut Cx<'r>,
        kind: Kind,
        args: &[Value<'r>],
        prints: &Prints,
    ) -> Result<Option<usize>, CoreError> {
        if let Some(mut key) = identities(args) {
            if let Some(at) = self.by_identity.get(&(kind, key.clone())) {
                return Ok(Some(*at));
            }
            // A product does not depend on the order of its two parts
            // (`lang.md` 3.1).
            if kind == Kind::Product {
                key.reverse();
                if let Some(at) = self.by_identity.get(&(kind, key)) {
                    return Ok(Some(*at));
                }
            }
        }
        for at in 0..self.named.len() {
            let Some(named) = self.named.get(at) else {
                break;
            };
            if named.kind != kind || named.args.len() != args.len() {
                continue;
            }
            // `part_product(p, q)` and `part_product(q, p)` are one unknown
            // (`lang.md` 3.1), so a product is apart only in both orders.
            let apart = prints_apart(prints, &named.prints)
                && (kind != Kind::Product || prints_apart(prints, &swapped(&named.prints)));
            if apart {
                continue;
            }
            let mut theirs = named.args.clone();
            Decisions::one(&cx.decisions().atoms_compared);
            let mut same = self.all_convertible(cx, args, &theirs)?;
            // `part_product(p, q)` and `part_product(q, p)` are one unknown
            // (`lang.md` 3.1).
            if !same && kind == Kind::Product {
                theirs.reverse();
                same = self.all_convertible(cx, args, &theirs)?;
            }
            if same {
                return Ok(Some(at));
            }
        }
        Ok(None)
    }

    /// The term for a value that stands for an integer of either sign, and
    /// whether it is a new one: the unknown [`Translation::name`] gives it,
    /// less the unknown that follows, which is made with it and named by
    /// nothing else. Each of the two is at least zero, so the difference is
    /// any integer, and that is all it says (`lang.md` 3.1).
    fn free(
        &mut self,
        cx: &mut Cx<'r>,
        kind: Kind,
        args: &[Value<'r>],
        value: Value<'r>,
    ) -> Result<(Linear, bool), CoreError> {
        let (above, fresh) = self.name(cx, kind, args, value)?;
        if fresh {
            self.named.push(Named {
                kind: Kind::Below,
                args: Vec::new(),
                value,
                prints: [None; 2],
                bounded: None,
            });
        }
        let below = Unknown(above.0.checked_add(1).ok_or(CoreError::TooDeep)?);
        let term = vec![(above, BigInt::from(1)), (below, BigInt::from(-1))];
        Ok((Linear::new(BigInt::ZERO, term), fresh))
    }

    /// The term for a term of type `Integer` that no rule interprets.
    fn free_atom(&mut self, cx: &mut Cx<'r>, atom: Value<'r>) -> Result<Linear, CoreError> {
        let args = vec![atom];
        Ok(self.free(cx, Kind::Int, &args, atom)?.0)
    }

    /// The width of the type of `x` when the value is `natural(x)` of
    /// `fixed_integers.lus`, which is what carries the built-in bound of `lang.md`
    /// 3.1, read off the width `natural` takes before `x`. `None` for any other
    /// value, and for a `natural` at a width that is not closed.
    ///
    /// The head is read in normal form, the very form that says two atoms are
    /// one unknown: a definition whose body is `natural(x)` is `natural(x)` and is
    /// bounded like it. `natural` is an axiom, so no unfolding loses it.
    fn nat_width(&self, cx: &Cx<'r>, value: &Value<'r>) -> Result<Option<Width>, CoreError> {
        let forced = force_at(cx, *value, 0)?;
        let Some((id, args)) = global_call(cx.region(), &forced) else {
            return Ok(None);
        };
        if self.builtins.global(Known::FixedIntegersNatural) != Some(id) {
            return Ok(None);
        }
        match args.as_ref() {
            [width, _] => width_at(cx, width, 0),
            _ => Ok(None),
        }
    }

    /// Whether two values are the same with nothing solved (`lang.md` 3.1
    /// reads two convertible atoms as one unknown).
    ///
    /// A comparison that cannot be made is read as "not the same", which only
    /// splits one unknown in two: the problem then says less and is harder to
    /// refute, so a goal may be lost but none is invented. Running out of
    /// depth is still reported, because that is a term the checker refuses.
    fn convertible(
        &mut self,
        cx: &mut Cx<'r>,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<bool, CoreError> {
        converts_unsolved(cx, self.levels, self.depth, left, right)
    }

    /// What `lang.md` 3.1 lists under "Built in", stated in the order of the
    /// unknowns, in one pass.
    ///
    /// For an atom `natural(x)` of an `x` of `w` bits it is `NaturalLess(natural(x), power_of_two(w))`,
    /// which `fixed_integers.lus` proves as `unsigned_value_is_below_power_of_two`: the fact is `natural(x) <=
    /// 2^w - 1`. For an `integer(x)` of a signed `x` of `w` bits the unknown is
    /// `integer(x) + 2^(w - 1)`. That it is at least zero is `integer_range_low`,
    /// and the fact stated here, the same `u <= 2^w - 1`, is
    /// `integer_range_high`.
    ///
    /// At a width `width` that is not closed the bound is the same with the
    /// number of bits not known: `natural(x) <= power_of_two(bits(width)) -
    /// 1`, and for a signed `x`, whose `integer(x)` is an atom `u - v`, the
    /// two facts `u - v + h >= 0` and `h - 1 - (u - v) >= 0` with `h` the term
    /// of `power_of_two(truncated_difference(bits(width), 1))`. That term is
    /// an atom, read here, and numbered after every unknown before it where
    /// no earlier one converts with it.
    ///
    /// For a `Part` atom and for a product of two parts it is the strict fact
    /// `p > 0`: an unknown of the rational sort carries nothing, and a part is
    /// above zero.
    fn state_built_in(&mut self, cx: &mut Cx<'r>) -> Result<(), CoreError> {
        let mut stated: Vec<(Unknown, Bound<'r>)> = Vec::new();
        for (at, named) in self.named.iter().enumerate() {
            let unknown = Unknown(count(at)?);
            match (named.kind, named.bounded) {
                (kind, _) if kind.is_rational() => stated.push((unknown, Bound::Above)),
                (Kind::Atom, Some(width)) => stated.push((unknown, Bound::Closed(width))),
                (Kind::IntOf(width), _) => stated.push((unknown, Bound::Closed(width))),
                (Kind::Atom | Kind::Int, None) => {
                    if let Some((sign, width)) = self.open_width(cx, &named.value)?
                        && (sign == Sign::Signed) == (named.kind == Kind::Int)
                    {
                        stated.push((unknown, Bound::Open(sign, width)));
                    }
                }
                _ => {}
            }
        }
        for (unknown, bound) in stated {
            match bound {
                Bound::Above => {
                    self.strict.insert(count(self.facts.len())?);
                    self.given_fact(Linear::unknown(unknown));
                }
                Bound::Closed(width) => {
                    let largest = (BigInt::from(1u8) << width.bits()) - 1;
                    self.given_fact(Linear::new(largest, vec![(unknown, BigInt::from(-1))]));
                }
                Bound::Open(sign, width) => {
                    let Some(top) = self.top_of_width(cx, sign, width)? else {
                        continue;
                    };
                    let top = self.term(cx, &top)?;
                    if sign == Sign::Unsigned {
                        let value = Linear::unknown(unknown);
                        self.given_fact(minus(&shifted(&top, -1), &value));
                    } else {
                        let below = Unknown(unknown.0.checked_add(1).ok_or(CoreError::TooDeep)?);
                        let value = minus(&Linear::unknown(unknown), &Linear::unknown(below));
                        self.given_fact(value.add(&top));
                        self.given_fact(minus(&shifted(&top, -1), &value));
                    }
                }
            }
        }
        Ok(())
    }

    /// The sign and the width of the type of `x` where `value` is
    /// `natural(x)` or `integer(x)` of `fixed_integers.lus`, read in normal form as
    /// [`Translation::nat_width`] reads it, and the width is not closed. The
    /// sign of `integer(x)` has to be closed and signed: of an unsigned `x`
    /// it is read as `natural(x)` (`lang.md` 3.1).
    fn open_width(
        &self,
        cx: &Cx<'r>,
        value: &Value<'r>,
    ) -> Result<Option<(Sign, Value<'r>)>, CoreError> {
        let forced = force_at(cx, *value, 0)?;
        let Some((id, args)) = global_call(cx.region(), &forced) else {
            return Ok(None);
        };
        let builtins = self.builtins;
        let (sign, width) = match args.as_ref() {
            [width, _] if builtins.global(Known::FixedIntegersNatural) == Some(id) => {
                (Sign::Unsigned, *width)
            }
            [sign, width, _] if builtins.global(Known::FixedIntegersInteger) == Some(id) => {
                if sign_at(cx, sign, 0)? != Some(Sign::Signed) {
                    return Ok(None);
                }
                (Sign::Signed, *width)
            }
            _ => return Ok(None),
        };
        if width_at(cx, &width, 0)?.is_some() {
            return Ok(None);
        }
        Ok(Some((sign, width)))
    }

    /// One past the highest value of the type of `x` at a width that is not
    /// closed, as a value: `power_of_two(bits(width))` of an unsigned type, and
    /// `power_of_two(truncated_difference(bits(width), 1))` of a signed one,
    /// the bounds `range_high` of `fixed_integers.lus` gives (`lang.md` 3.1). `None`
    /// where the library does not name the functions.
    fn top_of_width(
        &self,
        cx: &Cx<'r>,
        sign: Sign,
        width: Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let builtins = self.builtins;
        let (Some(power), Some(bits), Some(difference)) = (
            builtins.global(Known::PreludePowerOfTwo),
            builtins.global(Known::FixedIntegersBits),
            builtins.global(Known::PreludeTruncatedDifference),
        ) else {
            return Ok(None);
        };
        let region = cx.region();
        let mut count = apply_at(
            cx,
            global_value(cx, bits, crate::value::Levels::empty())?,
            region.run([width]),
            0,
        )?;
        if sign == Sign::Signed {
            let one = Value::Nat(region.nat(BigUint::from(1u32)));
            count = apply_at(
                cx,
                global_value(cx, difference, crate::value::Levels::empty())?,
                region.run([count, one]),
                0,
            )?;
        }
        Ok(Some(apply_at(
            cx,
            global_value(cx, power, crate::value::Levels::empty())?,
            region.run([count]),
            0,
        )?))
    }
}

// ---- reading one term -------------------------------------------------------

/// Which of the two results of a division a term is.
#[derive(Clone, Copy)]
enum Which {
    /// The quotient.
    Quotient,
    /// The remainder that goes with it.
    Remainder,
}

impl Which {
    /// The term, given what is divided, the quotient and the divisor: the
    /// quotient, or `of - by * quotient`.
    fn of(self, of: &Linear, quotient: &Linear, by: &BigInt) -> Linear {
        match self {
            Which::Quotient => quotient.clone(),
            Which::Remainder => minus(of, &times(quotient, by)),
        }
    }
}

/// One step of the walk over a term of type `Natural` or of type `Integer`.
enum Job<'r> {
    /// Read this value of type `Natural` and leave what it stands for.
    Read(Value<'r>),
    /// Read this value of type `Integer` and leave what it stands for.
    ReadInt(Value<'r>),
    /// Take two terms and leave the first less the second, not truncated.
    Minus,
    /// Take one term and multiply it by this number.
    Scale(BigInt),
    /// Take what this `natural_total_quotient` or `natural_total_remainder` call divides, name the quotient by
    /// this literal above zero, and leave that part of the division.
    Div(Value<'r>, Vec<Value<'r>>, BigUint, Which),
    /// The same for an `floored_quotient` or an `modulo` call.
    Floor(Value<'r>, Vec<Value<'r>>, BigUint, Which),
    /// The same for an `integer_total_quotient` or an `integer_total_remainder` call, by a literal that is
    /// not zero.
    Towards(Value<'r>, Vec<Value<'r>>, BigInt, Which),
    /// Take one term and add this many ones.
    Succ(u64),
    /// Take two terms and add them.
    Add,
    /// Take the two arguments of this `truncated_difference` call and name its result.
    Sub(Value<'r>, Vec<Value<'r>>),
    /// Take the argument of this `half` call and name its result.
    Half(Value<'r>, Vec<Value<'r>>),
    /// Take the terms of the bounds this `depth` call is the largest of,
    /// and leave the larger of them.
    Max(Value<'r>, Vec<Value<'r>>),
    /// Take the two arguments of this `natural_maximum` call, with true, or
    /// of this `natural_minimum` call, and name its result.
    Extreme(Value<'r>, Vec<Value<'r>>, bool),
    /// Take the size of a cell and the length of the array this `size` call
    /// is of, and name its result.
    Sized(Value<'r>),
}

/// One step of the walk over a term of type `Part`.
enum PartJob<'r> {
    /// Read this value and leave what it stands for.
    Read(Value<'r>),
    /// Take two terms and add them.
    Sum,
    /// Take one term and multiply it by this number.
    Scale(Rational),
}

/// What a term of type `Part` is, by the table of interpreted heads
/// (`lang.md` 3.1).
enum PartShape<'r> {
    /// A literal, `1` or `m/n`.
    Literal(Rational),
    /// `part_sum(p, q)`.
    Sum(Value<'r>, Value<'r>),
    /// `part_half(p)`, or `part_product` with a literal on one side: the other
    /// side times a number.
    Scaled(Rational, Value<'r>),
    /// `part_product(p, q)` of two parts that are not literals: the call, and its
    /// two arguments.
    Product(Value<'r>, Value<'r>, Value<'r>),
    /// Anything else, which is one unknown.
    Atom(Value<'r>),
}

/// Which row of the table a term of type `Part` falls in.
///
/// A literal is looked for with the term unfolded, since a name can hide
/// one, as for a term of type `Natural`, and a call of the functions of parts on
/// literals computes to one (`lang.md` 2.10). Any other call is read as it
/// was written, before its body unfolds.
fn part_shape<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<PartShape<'r>, CoreError> {
    let folded = force_at_with(cx, *value, 0, Unfolding::No)?;
    if let Some(part) = crate::part::value(cx, &folded, 0)? {
        return Ok(PartShape::Literal(part));
    }
    if let Some((id, args)) = global_call(cx.region(), &folded) {
        if builtins.global(Known::MemoryPartSum) == Some(id)
            && let [left, right] = args.as_ref()
        {
            return Ok(PartShape::Sum(*left, *right));
        }
        if builtins.global(Known::MemoryPartHalf) == Some(id)
            && let [only] = args.as_ref()
        {
            let half =
                Rational::new(BigInt::from(1), BigInt::from(2)).ok_or(CoreError::Malformed)?;
            return Ok(PartShape::Scaled(half, *only));
        }
        if builtins.global(Known::MemoryPartProduct) == Some(id)
            && let [left, right] = args.as_ref()
        {
            if let Some(by) = crate::part::value(cx, left, 0)? {
                return Ok(PartShape::Scaled(by, *right));
            }
            if let Some(by) = crate::part::value(cx, right, 0)? {
                return Ok(PartShape::Scaled(by, *left));
            }
            return Ok(PartShape::Product(folded, *left, *right));
        }
    }
    // The atom is kept as it was written, so that a counterexample shows the
    // name the source gave the part.
    Ok(PartShape::Atom(folded))
}

/// A term of type `Part` as it is being read: a constant and a coefficient
/// for each unknown, all fractions. No coefficient is zero.
#[derive(Clone, Debug)]
struct Mix {
    constant: Rational,
    terms: BTreeMap<Unknown, Rational>,
}

impl Mix {
    /// A linear term, which has whole coefficients.
    fn of(term: &Linear) -> Mix {
        Mix {
            constant: Rational::from(term.constant.clone()),
            terms: term
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, Rational::from(coefficient.clone())))
                .collect(),
        }
    }

    /// A number.
    fn constant(constant: Rational) -> Mix {
        Mix {
            constant,
            terms: BTreeMap::new(),
        }
    }

    /// One unknown.
    fn unknown(unknown: Unknown) -> Mix {
        Mix {
            constant: Rational::zero(),
            terms: BTreeMap::from([(unknown, Rational::one())]),
        }
    }

    /// `self + other`.
    fn add(&self, other: &Mix) -> Mix {
        let mut terms = self.terms.clone();
        for (unknown, coefficient) in &other.terms {
            let sum = terms.entry(*unknown).or_insert_with(Rational::zero);
            *sum = sum.add(coefficient);
        }
        terms.retain(|_, coefficient| !coefficient.is_zero());
        Mix {
            constant: self.constant.add(&other.constant),
            terms,
        }
    }

    /// `self * by`.
    fn scale(&self, by: &Rational) -> Mix {
        let mut terms: BTreeMap<Unknown, Rational> = self
            .terms
            .iter()
            .map(|(unknown, coefficient)| (*unknown, coefficient.times(by)))
            .collect();
        terms.retain(|_, coefficient| !coefficient.is_zero());
        Mix {
            constant: self.constant.times(by),
            terms,
        }
    }

    /// `self - other`.
    fn minus(&self, other: &Mix) -> Mix {
        self.add(&other.scale(&Rational::one().negate()))
    }

    /// The term brought to whole coefficients: multiplied by the least
    /// common multiple of the denominators of its coefficients and of its
    /// constant, and by nothing else (`lang.md` 3.1). The factor is above
    /// zero, so a fact keeps its direction and a difference stays one.
    fn whole(&self) -> Linear {
        let mut factor = self.constant.denominator().clone();
        for coefficient in self.terms.values() {
            let below = coefficient.denominator();
            factor = &factor / gcd(&factor, below) * below;
        }
        let times =
            |number: &Rational| number.numerator() * BigInt::from(&factor / number.denominator());
        Linear::new(
            times(&self.constant),
            self.terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, times(coefficient)))
                .collect(),
        )
    }
}

/// What a term of type `Natural` is, by the table of interpreted heads
/// (`lang.md` 3.1).
enum Shape<'r> {
    /// A closed number.
    Number(BigUint),
    /// `successor(t)`.
    Succ(Value<'r>),
    /// `natural_sum(a, b)`.
    Add(Value<'r>, Value<'r>),
    /// `truncated_difference(a, b)`, which truncates at zero.
    Sub(Value<'r>, Value<'r>),
    /// `half(t)`.
    Half(Value<'r>),
    /// `size(Array(T, n))`: the call, then `T` and `n`.
    Sized(Value<'r>, Value<'r>, Value<'r>),
    /// `natural_product` with a literal on one side: the literal and the other side.
    /// It is also what a term that is another term unchanged is read as.
    Scaled(BigUint, Value<'r>),
    /// `natural_total_quotient(a, k)` by a literal above zero: the call, `a` and `k`.
    Div(Value<'r>, Value<'r>, BigUint),
    /// `natural_total_remainder(a, k)` by a literal above zero: the call, `a` and `k`.
    Rem(Value<'r>, Value<'r>, BigUint),
    /// `modulo(x, m)` by a literal above zero: the call, `x` and `m`.
    IntMod(Value<'r>, Value<'r>, BigUint),
    /// `natural_maximum(a, b)`, with true, or `natural_minimum(a, b)`: the
    /// call, `a` and `b`.
    Extreme(Value<'r>, Value<'r>, Value<'r>, bool),
    /// Anything else, which is one unknown.
    Atom(Value<'r>),
}

/// What a term of type `Integer` is, by the table of interpreted heads
/// (`lang.md` 3.1).
enum IntShape<'r> {
    /// `.NonNegative(n)`: the `Natural` it holds. It is also what a term of type
    /// `Integer` that is a term of type `Natural` unchanged is read as.
    NonNeg(Value<'r>),
    /// `.Negative(predecessor)`, which is `-(predecessor + 1)`.
    Neg(Value<'r>),
    /// `signed_difference(a, b)` of two `Natural`.
    Diff(Value<'r>, Value<'r>),
    /// `integer_sum(x, y)`.
    Add(Value<'r>, Value<'r>),
    /// `integer_negation(x)`, or `integer_product` with a literal on one side: the literal
    /// and the other side.
    Scaled(BigInt, Value<'r>),
    /// `floored_quotient(x, m)` by a literal above zero: the call, `x` and `m`.
    Floor(Value<'r>, Value<'r>, BigUint),
    /// `integer_total_quotient(x, k)` by a literal that is not zero: the call, `x` and `k`.
    Div(Value<'r>, Value<'r>, BigInt),
    /// `integer_total_remainder(x, k)` by a literal that is not zero: the call, `x` and `k`.
    Rem(Value<'r>, Value<'r>, BigInt),
    /// `integer(x)` of an `x` of a signed type of a closed width: the call and
    /// the width.
    Of(Value<'r>, Width),
    /// Anything else, which is one integer of either sign.
    Atom(Value<'r>),
}

/// A term as it was written, with no glued call unfolded, or the body of
/// the call when its head is one the table reads through its body:
/// `natural_operation` and `integer_operation` of `fixed_integers.lus`, a `match` on an `operation` written at
/// each use, are the function that `operation` names, `natural_sum(a, b)` for `.Sum`, and
/// `integer_difference` of the prelude is a sum (`lang.md` 2.11). A call whose body is
/// no call of a global, at an `operation` that is not closed, stays as it was. A
/// body that is one of them in turn, `integer_operation` at `.Difference`, is read through
/// as well.
fn through_body<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<Value<'r>, CoreError> {
    let read = [
        builtins.global(Known::FixedIntegersNaturalOperation),
        builtins.global(Known::FixedIntegersIntegerOperation),
        builtins.global(Known::PreludeIntegerDifference),
    ];
    let mut folded = force_at_with(cx, *value, 0, Unfolding::No)?;
    // Each step goes through one of them, so a longer chain is a cycle.
    for _ in 0..read.len() {
        let Value::Unfold(UnfoldHead::Global(id, ..), _, work) = &folded else {
            break;
        };
        if !read.contains(&Some(*id)) {
            break;
        }
        let named = force_at_with(cx, work.get(cx, 0)?, 0, Unfolding::No)?;
        if global_call(cx.region(), &named).is_none() {
            break;
        }
        folded = named;
    }
    Ok(folded)
}

/// The term computed by one step: the body of the glued call at its head,
/// with no solved meta or defined variable in the way. `None` when the head
/// is no call that unfolds: a declared function, a `match` on what is not a
/// constructor, a variable.
///
/// A call of a function `lang.md` 3.1 names that no row read is read
/// through its definition where conversion reduces it, and is an atom only
/// where it is stuck: `floored_quotient(.NonNegative(y), 0)` is `.NonNegative(natural_total_quotient(y, 0))`,
/// and `natural_product(a, b)` of two terms that are not literals stays the call. So
/// its body is the step only when it is no `match` that waits. `bitwise`
/// is never computed: it is an atom wherever it is not closed.
fn unfolded_once<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<Option<Value<'r>>, CoreError> {
    if let Some((id, _)) = global_call(cx.region(), value)
        && named_in_the_table(builtins, id)
    {
        if builtins.global(Known::PreludeBitwise) == Some(id) {
            return Ok(None);
        }
        let Value::Unfold(_, _, work) = force_at_with(cx, *value, 0, Unfolding::No)? else {
            return Ok(None);
        };
        let body = force_at_with(cx, work.get(cx, 0)?, 0, Unfolding::No)?;
        return Ok((!is_stuck(&body)).then_some(body));
    }
    match force_at_with(cx, *value, 0, Unfolding::No)? {
        Value::Unfold(_, _, work) => {
            let body = work.get(cx, 0)?;
            Ok(Some(force_at_with(cx, body, 0, Unfolding::No)?))
        }
        _ => Ok(None),
    }
}

/// Whether one step of computation left a value that waits: a `match` on
/// what is no constructor, or an unknown. Conversion reduces such a value no
/// further.
fn is_stuck<'r>(value: &Value<'r>) -> bool {
    match value {
        Value::Rigid(_, spine) => spine.iter().any(|elim| matches!(elim, Elim::Match(..))),
        Value::Flex(..) => true,
        _ => false,
    }
}

/// True for a function the table of `lang.md` 3.1 names: a call of one is
/// read by its rule, or through its definition where no rule fits it.
fn named_in_the_table(builtins: &Builtins, id: GlobalId) -> bool {
    [
        builtins.global(Known::PreludeNaturalSum),
        builtins.global(Known::PreludeTruncatedDifference),
        builtins.global(Known::PreludeHalf),
        builtins.global(Known::PreludePowerOfTwo),
        builtins.global(Known::PreludeNaturalProduct),
        builtins.global(Known::PreludeNaturalTotalQuotient),
        builtins.global(Known::PreludeNaturalTotalRemainder),
        builtins.global(Known::PreludeBitwise),
        builtins.global(Known::FixedIntegersNaturalOperation),
        builtins.global(Known::FixedIntegersNatural),
        builtins.global(Known::PreludeSignedDifference),
        builtins.global(Known::FixedIntegersInteger),
        builtins.global(Known::FixedIntegersIntegerOperation),
        builtins.global(Known::PreludeIntegerNegation),
        builtins.global(Known::PreludeIntegerSum),
        builtins.global(Known::PreludeIntegerDifference),
        builtins.global(Known::PreludeIntegerProduct),
        builtins.global(Known::PreludeIntegerTotalQuotient),
        builtins.global(Known::PreludeIntegerTotalRemainder),
        builtins.global(Known::PreludeFlooredQuotient),
        builtins.global(Known::PreludeModulo),
        builtins.global(Known::MemorySize),
        builtins.global(Known::MemoryAlign),
    ]
    .contains(&Some(id))
}

/// Which row of the table a term falls in.
///
/// The head is read as it was written first: `natural_sum`, `truncated_difference` and `half` are
/// definitions, so unfolding them would leave a `match` on a variable and the
/// rule would be lost. Only when no row fires is the term computed, one
/// unfolding at a time, and each step read again: a name can hide a number,
/// as `pow2_64` of `fixed_integers.lus` hides `2^64`, and a call of a function the
/// table names, as `pattern(x)` of a signed `x` is `modulo(integer(x),
/// pow2(bits(width)))` (`lang.md` 2.11 and 3.1). A term that computes to
/// neither is an atom, kept as it was written.
fn shape_of<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<Shape<'r>, CoreError> {
    let written = shape_written(cx, builtins, value)?;
    let Shape::Atom(atom) = written else {
        return Ok(written);
    };
    let mut at = atom;
    for _ in 0..MAX_DEPTH {
        let Some(body) = one_step(cx, &at)? else {
            break;
        };
        match shape_written(cx, builtins, &body)? {
            Shape::Atom(next) => at = next,
            found => return Ok(found),
        }
    }
    Ok(Shape::Atom(atom))
}

/// A call of a definition computed one step: its body at its arguments, as
/// it is written. `None` for anything else.
///
/// A term no row reads is computed, and the result is read when it is a
/// literal, a constructor or a call of a function the rows name (`lang.md`
/// 3.1): `double(a)` of a program whose body is `natural_sum(n, n)` is `natural_sum(a, a)`.
/// Otherwise the term stays the atom it was written as.
fn one_step<'r>(cx: &Cx<'r>, value: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
    let folded = force_at_with(cx, *value, 0, Unfolding::No)?;
    let Value::Unfold(UnfoldHead::Global(id, ..), _, work) = &folded else {
        return Ok(None);
    };
    // A function the table names, and `length`, was read through already
    // where conversion reduces it (`lang.md` 3.1): a call of one that is
    // left is stuck, or a `bitwise`, and is the atom it was written as.
    let builtins = cx.signature().builtins();
    let named = [
        builtins.global(Known::PreludeNaturalSum),
        builtins.global(Known::PreludeTruncatedDifference),
        builtins.global(Known::PreludeHalf),
        builtins.global(Known::PreludePowerOfTwo),
        builtins.global(Known::PreludeNaturalProduct),
        builtins.global(Known::PreludeNaturalTotalQuotient),
        builtins.global(Known::PreludeNaturalTotalRemainder),
        builtins.global(Known::PreludeBitwise),
        builtins.global(Known::PreludeLength),
        builtins.global(Known::MemorySize),
        builtins.global(Known::MemoryAlign),
        builtins.global(Known::FixedIntegersNatural),
        builtins.global(Known::FixedIntegersNaturalOperation),
        builtins.global(Known::FixedIntegersInteger),
        builtins.global(Known::FixedIntegersIntegerOperation),
        builtins.global(Known::PreludeSignedDifference),
        builtins.global(Known::PreludeIntegerNegation),
        builtins.global(Known::PreludeIntegerSum),
        builtins.global(Known::PreludeIntegerDifference),
        builtins.global(Known::PreludeIntegerProduct),
        builtins.global(Known::PreludeIntegerTotalQuotient),
        builtins.global(Known::PreludeIntegerTotalRemainder),
        builtins.global(Known::PreludeFlooredQuotient),
        builtins.global(Known::PreludeModulo),
    ];
    if named.contains(&Some(*id)) {
        return Ok(None);
    }
    Ok(Some(force_at_with(cx, work.get(cx, 0)?, 0, Unfolding::No)?))
}

/// The row of the table a term falls in as it is written, or an atom.
fn shape_written<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<Shape<'r>, CoreError> {
    let folded = through_body(cx, builtins, value)?;
    let mut current = folded;
    for _ in 0..MAX_DEPTH {
        if let Some(shape) = shape_by_head(cx, builtins, &current)? {
            return Ok(shape);
        }
        match unfolded_once(cx, builtins, &current)? {
            Some(next) => current = through_body(cx, builtins, &next)?,
            None => break,
        }
    }
    // A call stuck on a builtin computes once what it waits on is known.
    if let Some(shape) = number_shape(builtins, &force_at(cx, current, 0)?) {
        return Ok(shape);
    }
    // The atom is kept as it was written, so that whoever reports a
    // counterexample shows `length(items)` and not what it computes to.
    Ok(Shape::Atom(folded))
}

/// The row of the table the head of a term falls in as it stands, or `None`
/// when no row fires on it.
fn shape_by_head<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    folded: &Value<'r>,
) -> Result<Option<Shape<'r>>, CoreError> {
    if let Some(shape) = number_shape(builtins, folded) {
        return Ok(Some(shape));
    }
    // The size and the alignment of a closed type are the numbers its
    // layout gives (`lang.md` 2.10 and 3.1).
    if let Some((id, _)) = global_call(cx.region(), folded)
        && (builtins.global(Known::MemorySize) == Some(id)
            || builtins.global(Known::MemoryAlign) == Some(id))
        && let Value::Nat(number) = force_at(cx, *folded, 0)?
    {
        return Ok(Some(Shape::Number((*number).clone())));
    }
    // A call of closed numbers is the number it computes to, before any
    // rule below reads it (`lang.md` 3.1): `truncated_difference(3, 5)` is `0` and no
    // unknown, and `natural_total_quotient(7, 2)` is `3` and no quotient.
    if of_closed_numbers(cx, builtins, folded)?
        && let Some(number) = closed_nat(cx, builtins, folded)?
    {
        return Ok(Some(Shape::Number(number)));
    }
    if let Some((id, args)) = global_call(cx.region(), folded) {
        if builtins.global(Known::PreludeNaturalSum) == Some(id)
            && let [left, right] = args.as_ref()
        {
            return Ok(Some(Shape::Add(*left, *right)));
        }
        if builtins.global(Known::PreludeTruncatedDifference) == Some(id)
            && let [left, right] = args.as_ref()
        {
            return Ok(Some(Shape::Sub(*left, *right)));
        }
        if builtins.global(Known::PreludeHalf) == Some(id)
            && let [only] = args.as_ref()
        {
            return Ok(Some(Shape::Half(*only)));
        }
        // The smaller and the larger of two numbers are definitions by
        // cases, read where their call stands (`lang.md` 3.1).
        if let [left, right] = args.as_ref() {
            if builtins.global(Known::PreludeNaturalMinimum) == Some(id) {
                return Ok(Some(Shape::Extreme(*folded, *left, *right, false)));
            }
            if builtins.global(Known::PreludeNaturalMaximum) == Some(id) {
                return Ok(Some(Shape::Extreme(*folded, *left, *right, true)));
            }
        }
        // A product by a literal is a multiple. A product of two terms that
        // are not literals is an atom (`lang.md` 3.1).
        if builtins.global(Known::PreludeNaturalProduct) == Some(id)
            && let [left, right] = args.as_ref()
        {
            if let Some(by) = closed_nat(cx, builtins, left)? {
                return Ok(Some(Shape::Scaled(by, *right)));
            }
            if let Some(by) = closed_nat(cx, builtins, right)? {
                return Ok(Some(Shape::Scaled(by, *left)));
            }
        }
        // A division by a literal. Both functions are total: `natural_total_quotient(a, 0)` is
        // `0` and `natural_total_remainder(a, 0)` is `a` (`lang.md` 2.11).
        if (builtins.global(Known::PreludeNaturalTotalQuotient) == Some(id)
            || builtins.global(Known::PreludeNaturalTotalRemainder) == Some(id))
            && let [of, by] = args.as_ref()
            && let Some(by) = closed_nat(cx, builtins, by)?
        {
            let quotient = builtins.global(Known::PreludeNaturalTotalQuotient) == Some(id);
            return Ok(Some(match (quotient, by == BigUint::ZERO) {
                (true, true) => Shape::Number(BigUint::ZERO),
                (false, true) => Shape::Scaled(BigUint::from(1u8), *of),
                (true, false) => Shape::Div(*folded, *of, by),
                (false, false) => Shape::Rem(*folded, *of, by),
            }));
        }
        // By zero `modulo` is not what is left of `floored_quotient`, so no row
        // reads it there: it is read through its definition, and is an atom
        // where that is stuck.
        if builtins.global(Known::PreludeModulo) == Some(id)
            && let [of, by] = args.as_ref()
            && let Some(by) = closed_nat(cx, builtins, by)?
            && by != BigUint::ZERO
        {
            return Ok(Some(Shape::IntMod(*folded, *of, by)));
        }
        // The size of an array whose element has a closed size is that size
        // times the length (section 5). The size of any other array that is
        // not closed is an atom that two guarded facts speak of (`lang.md`
        // 3.1). The size of any other type is an atom and no more.
        if builtins.global(Known::MemorySize) == Some(id)
            && let [ty] = args.as_ref()
            && let Some((elem, length)) = array_parts(cx, builtins, ty)?
        {
            let forced = crate::eval::force_at_with(cx, elem, 0, crate::eval::Unfolding::Yes)?;
            if let Some(laid) = crate::layout::closed_laid(cx, &forced)? {
                return Ok(Some(Shape::Scaled(laid.size(), length)));
            }
            return Ok(Some(Shape::Sized(*folded, elem, length)));
        }
    }
    Ok(None)
}

/// Which row of the table a term of type `Integer` falls in.
///
/// The head is read as it was written first, as for a term of type `Natural`:
/// the functions of `Integer` are definitions by cases, so unfolding one would
/// leave a `match` on a variable. Only when no row fires is the term
/// computed, one unfolding at a time, as [`shape_of`] computes a term of
/// type `Natural`: a name can hide a number, as `integer_low(.Bits8)` of `fixed_integers.lus`
/// hides `-128`, or a call of a function the table names.
fn int_shape<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<IntShape<'r>, CoreError> {
    let written = int_shape_written(cx, builtins, value)?;
    let IntShape::Atom(atom) = written else {
        return Ok(written);
    };
    let mut at = atom;
    for _ in 0..MAX_DEPTH {
        let Some(body) = one_step(cx, &at)? else {
            break;
        };
        match int_shape_written(cx, builtins, &body)? {
            IntShape::Atom(next) => at = next,
            found => return Ok(found),
        }
    }
    Ok(IntShape::Atom(atom))
}

/// The row of the table of `Integer` a term falls in as it is written, or an
/// atom.
fn int_shape_written<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<IntShape<'r>, CoreError> {
    let folded = through_body(cx, builtins, value)?;
    let mut current = folded;
    for _ in 0..MAX_DEPTH {
        if let Some(shape) = int_shape_by_head(cx, builtins, &current)? {
            return Ok(shape);
        }
        match unfolded_once(cx, builtins, &current)? {
            Some(next) => current = through_body(cx, builtins, &next)?,
            None => break,
        }
    }
    if let Some(shape) = int_literal_shape(builtins, &force_at(cx, current, 0)?) {
        return Ok(shape);
    }
    // The atom is kept as it was written, as one of type `Natural` is.
    Ok(IntShape::Atom(folded))
}

/// The row of the table the head of a term of type `Integer` falls in as it
/// stands, or `None` when no row fires on it.
fn int_shape_by_head<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    folded: &Value<'r>,
) -> Result<Option<IntShape<'r>>, CoreError> {
    if let Some(shape) = int_literal_shape(builtins, folded) {
        return Ok(Some(shape));
    }
    // A call of closed numbers is the number it computes to, before any
    // rule below reads it (`lang.md` 3.1): `floored_quotient(5, 0)` is the number
    // the function gives, and no atom.
    if of_closed_numbers(cx, builtins, folded)? {
        let forced = force_at(cx, *folded, 0)?;
        if closed_int(cx, builtins, &forced)?.is_some()
            && let Some(shape) = int_literal_shape(builtins, &forced)
        {
            return Ok(Some(shape));
        }
    }
    if let Some((id, args)) = global_call(cx.region(), folded) {
        if let [left, right] = args.as_ref() {
            if builtins.global(Known::PreludeSignedDifference) == Some(id) {
                return Ok(Some(IntShape::Diff(*left, *right)));
            }
            if builtins.global(Known::PreludeIntegerSum) == Some(id) {
                return Ok(Some(IntShape::Add(*left, *right)));
            }
            // A product by a literal is a multiple, and a product of two
            // terms that are not literals is an atom.
            if builtins.global(Known::PreludeIntegerProduct) == Some(id) {
                if let Some(by) = closed_int(cx, builtins, left)? {
                    return Ok(Some(IntShape::Scaled(by, *right)));
                }
                if let Some(by) = closed_int(cx, builtins, right)? {
                    return Ok(Some(IntShape::Scaled(by, *left)));
                }
            }
            // By zero the quotient is `0`, and what was divided is not read.
            // The remainder is what was divided. Both are as `natural_total_quotient` and `natural_total_remainder`
            // are (`lang.md` 3.1).
            if (builtins.global(Known::PreludeIntegerTotalQuotient) == Some(id)
                || builtins.global(Known::PreludeIntegerTotalRemainder) == Some(id))
                && let Some(by) = closed_int(cx, builtins, right)?
            {
                let quotient = builtins.global(Known::PreludeIntegerTotalQuotient) == Some(id);
                return Ok(Some(match (quotient, by == BigInt::ZERO) {
                    (true, true) => IntShape::NonNeg(Value::Nat(cx.region().nat(BigUint::ZERO))),
                    (false, true) => IntShape::Scaled(BigInt::from(1), *left),
                    (true, false) => IntShape::Div(*folded, *left, by),
                    (false, false) => IntShape::Rem(*folded, *left, by),
                }));
            }
            // By zero `floored_quotient` of a number below zero is `-1`, which is
            // no quotient, so no row reads it there: it is read through its
            // definition, and is an atom where that is stuck.
            if builtins.global(Known::PreludeFlooredQuotient) == Some(id)
                && let Some(by) = closed_nat(cx, builtins, right)?
                && by != BigUint::ZERO
            {
                return Ok(Some(IntShape::Floor(*folded, *left, by)));
            }
        }
        if builtins.global(Known::PreludeIntegerNegation) == Some(id)
            && let [only] = args.as_ref()
        {
            return Ok(Some(IntShape::Scaled(BigInt::from(-1), *only)));
        }
        // `integer(x)` is read by the keys of the type of `x` (`lang.md` 3.1).
        // At an unsigned sign it is the term of `natural(x)`, whether the width
        // is closed or not. At a signed sign and a closed width it is one
        // unknown above the lowest value of the type. With a sign that is
        // not closed, and at a signed sign with a width that is not, it is
        // an atom. On a literal it reduces to that literal, which is read
        // below.
        if builtins.global(Known::FixedIntegersInteger) == Some(id)
            && int_literal_shape(builtins, &force_at(cx, *folded, 0)?).is_none()
            && let [sign, width, of] = args.as_ref()
            && let Some(sign) = sign_at(cx, sign, 0)?
        {
            let closed = width_at(cx, width, 0)?;
            match (sign, closed) {
                (Sign::Unsigned, _) => {
                    if let Some(number) = nat_of_unsigned(cx, builtins, closed, width, of)? {
                        return Ok(Some(IntShape::NonNeg(number)));
                    }
                }
                (Sign::Signed, Some(width)) => {
                    return Ok(Some(IntShape::Of(*folded, width)));
                }
                (Sign::Signed, None) => {}
            }
        }
    }
    Ok(None)
}

/// `natural(x)` of an `x` of an unsigned type, as a value: what `integer(x)` of that
/// `x` is the term of (`lang.md` 3.1). At a closed width it is the call
/// `natural` of the library takes for that type. At a width that is not closed
/// it is `natural(width, x)` with the width as it was written, which has no
/// bound. `None` where the library has no such `natural`.
fn nat_of_unsigned<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    closed: Option<Width>,
    width: &Value<'r>,
    of: &Value<'r>,
) -> Result<Option<Value<'r>>, CoreError> {
    if let Some(width) = closed {
        let ty = IntegerType {
            sign: Sign::Unsigned,
            width,
        };
        return nat_at(cx, ty, of, 0);
    }
    let Some(nat) = builtins.global(Known::FixedIntegersNatural) else {
        return Ok(None);
    };
    let args = cx.region().run([*width, *of]);
    Ok(Some(apply_at(
        cx,
        global_value(cx, nat, crate::value::Levels::empty())?,
        args,
        0,
    )?))
}

/// True when the value is a call and every argument of it computes to a
/// closed number, of type `Natural` or of type `Integer`.
fn of_closed_numbers<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<bool, CoreError> {
    let Some((_, args)) = global_call(cx.region(), value) else {
        return Ok(false);
    };
    if args.is_empty() {
        return Ok(false);
    }
    for arg in args.iter() {
        if closed_nat(cx, builtins, arg)?.is_none() && closed_int(cx, builtins, arg)?.is_none() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// One of the two constructors of `Integer` applied to its `Natural`, and `None` for
/// the rest. A closed integer is one of the two with a closed number.
fn int_literal_shape<'r>(builtins: &Builtins, value: &Value<'r>) -> Option<IntShape<'r>> {
    let Value::Ctor(id, args) = value else {
        return None;
    };
    let [only] = args.as_ref() else {
        return None;
    };
    if builtins.ctor(Known::PreludeIntegerNonNegative) == Some(*id) {
        return Some(IntShape::NonNeg(*only));
    }
    if builtins.ctor(Known::PreludeIntegerNegative) == Some(*id) {
        return Some(IntShape::Neg(*only));
    }
    None
}

/// The number a term of type `Natural` computes to, when it is closed.
fn closed_nat<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<Option<BigUint>, CoreError> {
    closed_nat_at(cx, builtins, value, 0)
}

fn closed_nat_at<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
    rec: u32,
) -> Result<Option<BigUint>, CoreError> {
    if rec >= MAX_DEPTH {
        return Ok(None);
    }
    let next = rec.saturating_add(1);
    let forced = force_at(cx, *value, 0)?;
    match &forced {
        Value::Nat(number) => return Ok(Some((**number).clone())),
        Value::Ctor(id, args)
            if builtins.ctor(Known::PreludeNaturalZero) == Some(*id) && args.is_empty() =>
        {
            return Ok(Some(BigUint::ZERO));
        }
        Value::Ctor(id, args) if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(*id) => {
            let [pred] = args.as_ref() else {
                return Ok(None);
            };
            return Ok(closed_nat_at(cx, builtins, pred, next)?.map(|pred| pred + 1u32));
        }
        _ => {}
    }
    // A function of numbers on closed numbers is the number it computes to:
    // `natural_total_remainder(a, align(u64))` is a remainder by 8.
    let Some((id, args)) = global_call(cx.region(), &forced) else {
        return Ok(None);
    };
    let id = Some(id);
    let mut numbers = Vec::with_capacity(args.len());
    for arg in args.iter() {
        match closed_nat_at(cx, builtins, arg, next)? {
            Some(number) => numbers.push(number),
            None => return Ok(None),
        }
    }
    Ok(match numbers.as_slice() {
        [a, b] if id == builtins.global(Known::PreludeNaturalSum) => Some(crate::nat::add(a, b)),
        [a, b] if id == builtins.global(Known::PreludeTruncatedDifference) => {
            Some(crate::nat::sub(a, b))
        }
        [a, b] if id == builtins.global(Known::PreludeNaturalProduct) => Some(a * b),
        [a, b] if id == builtins.global(Known::PreludeNaturalTotalQuotient) => {
            Some(crate::nat::div(a, b))
        }
        [a, b] if id == builtins.global(Known::PreludeNaturalTotalRemainder) => {
            Some(crate::nat::rem(a, b))
        }
        [a] if id == builtins.global(Known::PreludeHalf) => Some(crate::nat::half(a)),
        [a] if id == builtins.global(Known::PreludePowerOfTwo) => crate::nat::pow2(a),
        _ => None,
    })
}

/// The number a term of type `Integer` computes to, when it is closed:
/// `.NonNegative(n)` is `n` and `.Negative(predecessor)` is `-(predecessor + 1)`.
fn closed_int<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<Option<BigInt>, CoreError> {
    let Value::Ctor(id, args) = force_at(cx, *value, 0)? else {
        return Ok(None);
    };
    let [only] = args.as_ref() else {
        return Ok(None);
    };
    let Some(number) = closed_nat(cx, builtins, only)? else {
        return Ok(None);
    };
    if builtins.ctor(Known::PreludeIntegerNonNegative) == Some(id) {
        return Ok(Some(BigInt::from(number)));
    }
    if builtins.ctor(Known::PreludeIntegerNegative) == Some(id) {
        return Ok(Some(-(BigInt::from(number) + BigInt::from(1))));
    }
    Ok(None)
}

/// A closed number, `zero` or `successor` of something, and `None` for the rest.
///
/// With the builtins set, evaluation already turns `zero` and `successor` of a
/// closed number into a binary number (`lang.md` 2.11); the constructors are
/// read here as well, for a value that was built without going through it.
fn number_shape<'r>(builtins: &Builtins, value: &Value<'r>) -> Option<Shape<'r>> {
    match value {
        Value::Nat(number) => Some(Shape::Number((**number).clone())),
        Value::Ctor(id, args)
            if builtins.ctor(Known::PreludeNaturalZero) == Some(*id) && args.is_empty() =>
        {
            Some(Shape::Number(BigUint::ZERO))
        }
        Value::Ctor(id, args) if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(*id) => {
            match args.as_ref() {
                [only] => Some(Shape::Succ(*only)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// True when this type is `Natural`. `Equal` at anything else is not read here:
/// `lang.md` 3.1 gives it to decided equality instead.
fn is_nat<'r>(cx: &Cx<'r>, builtins: &Builtins, ty: &Value<'r>) -> Result<bool, CoreError> {
    Ok(match force_at(cx, *ty, 0)? {
        Value::TypeCon(id, args) => {
            builtins.type_con(Known::PreludeNatural) == Some(id) && args.is_empty()
        }
        _ => false,
    })
}

/// The two sides of `NaturalLessOrEqual(a, b)`, when the type is that call or a
/// call that unfolds to it. `None` for any other type.
///
/// `NaturalLessOrEqual` is a definition by recursion on `a`, then on `b` (`lang.md`
/// 2.11), so a forced one at an open `a` is a `match` that names nothing, and
/// one at closed numbers is `Unit` or `Empty`. The call is read where it
/// stands instead. `NaturalLess(a, b)` is read by its own head as
/// `NaturalLessOrEqual(.Successor(a), b)`, which is what one step of it gives: at two
/// closed numbers that step computes the order itself, to `Unit` or
/// `Empty`, and would leave no call to read (`lang.md` 2.11).
/// `FixedIntegerLess(sign, width, x, y)` of `fixed_integers.lus` at an unsigned type reaches
/// one of the two in a few steps.
///
/// # Cost
///
/// As [`int_order`]: at most `MAX_DEPTH` calls unfolded one at a time.
///
/// # Called by
///
/// [`Translation::read_prop`], `lus_elab::holes::goal_kind`,
/// `lus_elab::holes::shape_of`, and the readers of the elaborator that look
/// for a bound of a natural number.
pub fn nat_order<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
) -> Result<Option<(Value<'r>, Value<'r>)>, CoreError> {
    let builtins = *cx.signature().builtins();
    let orders = (
        builtins.global(Known::PreludeNaturalLessOrEqual),
        builtins.global(Known::PreludeNaturalLess),
    );
    let Some((strict, left, right)) = order_call(cx, ty, orders)? else {
        return Ok(None);
    };
    if !strict {
        return Ok(Some((left, right)));
    }
    let Some(successor) = builtins.ctor(Known::PreludeNaturalSuccessor) else {
        return Ok(None);
    };
    let after = Value::Ctor(successor, cx.region().run(vec![left]));
    Ok(Some((after, right)))
}

/// The two sides of `FixedIntegerLessOrEqual(x, y)` or `FixedIntegerLess(x, y)`, with true for the strict
/// one, when the type is one of the two or is a call that unfolds to one.
/// `None` for any other type.
///
/// Both are definitions by cases on `x` and `y` (`lang.md` 2.11), so a
/// forced one is a `match` on a variable and names neither. The type is
/// unfolded one call at a time instead, until the call is one of the two:
/// `FixedIntegerLess(sign, width, a, b)` of `fixed_integers.lus` at a signed type is
/// `FixedIntegerLess(integer(a), integer(b))` after one step.
///
/// # Cost
///
/// One [`force_at_with`] without unfolding. Then it unfolds one call at a time,
/// one more [`force_at_with`] each, until the call is `FixedIntegerLessOrEqual` or `FixedIntegerLess` or the
/// type stops unfolding: at most `MAX_DEPTH` steps, past which it gives
/// `TooDeep`.
///
/// # Called by
///
/// [`Translation::read_prop`], `lus_elab::holes::shape_of`.
pub fn int_order<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
) -> Result<Option<(bool, Value<'r>, Value<'r>)>, CoreError> {
    let builtins = *cx.signature().builtins();
    let orders = (
        builtins.global(Known::PreludeIntegerLessOrEqual),
        builtins.global(Known::PreludeIntegerLess),
    );
    order_call(cx, ty, orders)
}

/// The two sides of `PartLessOrEqual(p, q)` or `PartLess(p, q)`, with true for the
/// strict one, when the type is one of the two or is a call that unfolds to
/// one: the order of parts is read where its call stands, before it unfolds
/// to its cross products (`lang.md` 3.1). `rules.Invariant(.Some(value = 1))`,
/// whose field is a function that gives `PartLessOrEqual(p, 1)` on `.Some(value =
/// p)`, is `PartLessOrEqual(1, 1)` after the steps that apply it.
///
/// # Cost
///
/// As [`int_order`]: at most `MAX_DEPTH` calls unfolded one at a time.
///
/// # Called by
///
/// [`Translation::read_prop`].
pub fn part_order<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
) -> Result<Option<(bool, Value<'r>, Value<'r>)>, CoreError> {
    let builtins = *cx.signature().builtins();
    let orders = (
        builtins.global(Known::MemoryPartLessOrEqual),
        builtins.global(Known::MemoryPartLess),
    );
    order_call(cx, ty, orders)
}

/// The two sides of a call of `less_or_equal` or of `less`, with true for `less`, when the
/// type unfolds to one, one call at a time.
///
/// # Cost
///
/// One [`force_at_with`] without unfolding, then one more for each call
/// unfolded: at most `MAX_DEPTH`, past which it gives `TooDeep`.
///
/// Another order of the table is where the walk stops: unfolding it only
/// leads into its own cases, and `NaturalLessOrEqual` of two closed numbers would
/// recurse once for each unit of the smaller.
///
/// # Called by
///
/// [`nat_order`], [`int_order`], [`part_order`].
fn order_call<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    (le, lt): (Option<GlobalId>, Option<GlobalId>),
) -> Result<Option<(bool, Value<'r>, Value<'r>)>, CoreError> {
    if le.is_none() && lt.is_none() {
        return Ok(None);
    }
    let builtins = *cx.signature().builtins();
    let others = [
        builtins.global(Known::PreludeNaturalLessOrEqual),
        builtins.global(Known::PreludeIntegerLessOrEqual),
        builtins.global(Known::PreludeIntegerLess),
        builtins.global(Known::MemoryPartLessOrEqual),
        builtins.global(Known::MemoryPartLess),
    ];
    let mut at = force_at_with(cx, *ty, 0, Unfolding::No)?;
    for _ in 0..MAX_DEPTH {
        if let Some((id, args)) = global_call(cx.region(), &at) {
            if let [left, right] = args.as_ref() {
                if le == Some(id) {
                    return Ok(Some((false, *left, *right)));
                }
                if lt == Some(id) {
                    return Ok(Some((true, *left, *right)));
                }
            }
            if others.contains(&Some(id)) {
                return Ok(None);
            }
        }
        let Value::Unfold(_, _, work) = &at else {
            return Ok(None);
        };
        at = force_at_with(cx, work.get(cx, 0)?, 0, Unfolding::No)?;
    }
    Err(CoreError::TooDeep)
}

/// The `P` of a type that is `Not(P)` as written, or a call that computes
/// to `Not(P)`: a proposition whose head is no goal form is computed one
/// call at a time, and read as soon as its head is one (`lang.md` 3.1). So
/// the `Misses(.Sum, a, b)` an `.Error` of `checked_sum` carries is
/// `Not(Fits(.Sum, a, b))` on an unsigned type. A call of an order of `Integer`
/// or of parts is a goal form where it stands, and is read there as no
/// `Not`. `None` where no `Not` stands.
///
/// # Cost
///
/// As [`order_call`]: one [`force_at_with`] without unfolding, then one more
/// for each call unfolded, at most `MAX_DEPTH`, past which it gives
/// `TooDeep`.
///
/// # Called by
///
/// [`Translation::read_prop`], `why_not`.
fn negated_of<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    ty: &Value<'r>,
) -> Result<Option<Value<'r>>, CoreError> {
    let Some(not) = builtins.global(Known::PreludeNot) else {
        return Ok(None);
    };
    let orders = [
        builtins.global(Known::PreludeIntegerLessOrEqual),
        builtins.global(Known::PreludeIntegerLess),
        builtins.global(Known::MemoryPartLessOrEqual),
        builtins.global(Known::MemoryPartLess),
    ];
    let mut at = force_at_with(cx, *ty, 0, Unfolding::No)?;
    for _ in 0..MAX_DEPTH {
        if let Some((id, args)) = global_call(cx.region(), &at) {
            if id == not {
                return Ok(match args.as_ref() {
                    [only] => Some(*only),
                    _ => None,
                });
            }
            if orders.contains(&Some(id)) {
                return Ok(None);
            }
        }
        let Value::Unfold(_, _, work) = &at else {
            return Ok(None);
        };
        at = force_at_with(cx, work.get(cx, 0)?, 0, Unfolding::No)?;
    }
    Err(CoreError::TooDeep)
}

/// True when this type is `Integer` of the prelude, whose equations decided
/// arithmetic reads (`lang.md` 3.1).
///
/// # Cost
///
/// One [`force_at`] of the type.
///
/// # Called by
///
/// [`Translation::read_prop`], `lus_elab::holes::shape_of`.
pub fn is_int<'r>(cx: &Cx<'r>, builtins: &Builtins, ty: &Value<'r>) -> Result<bool, CoreError> {
    Ok(match force_at(cx, *ty, 0)? {
        Value::TypeCon(id, args) => {
            builtins.type_con(Known::PreludeInteger) == Some(id) && args.is_empty()
        }
        _ => false,
    })
}

/// True when this type is `Part` of `memory.lus`, the type whose terms are
/// read as rationals above zero (`lang.md` 3.1).
///
/// # Cost
///
/// One [`force_at`] of the type.
///
/// # Called by
///
/// [`Translation::read_prop`], `lus_elab::holes::shape_of`.
pub fn is_part<'r>(cx: &Cx<'r>, builtins: &Builtins, ty: &Value<'r>) -> Result<bool, CoreError> {
    Ok(match force_at(cx, *ty, 0)? {
        Value::TypeCon(id, args) => {
            builtins.type_con(Known::MemoryPart) == Some(id) && args.is_empty()
        }
        _ => false,
    })
}

/// The type of the cells and the length of an array type, in either of the
/// two forms it has: the form `[T; n]` and the former `Array` applied.
fn array_parts<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    ty: &Value<'r>,
) -> Result<Option<(Value<'r>, Value<'r>)>, CoreError> {
    Ok(match force_at(cx, *ty, 0)? {
        Value::Array(parts) => Some((parts.0, parts.1)),
        Value::Rigid(Head::Global(former, ..), spine)
            if builtins.global(Known::PreludeArray) == Some(former) =>
        {
            match spine.as_slice() {
                [Elim::App(parts)] => match parts.as_ref() {
                    [elem, length] => Some((*elem, *length)),
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    })
}

/// A global applied to its arguments, whether it has a body to unfold or not.
/// A global applied to nothing gives an empty list.
fn global_call<'r>(region: &'r Region, value: &Value<'r>) -> Option<(GlobalId, Args<'r>)> {
    let (id, spine) = match value {
        Value::Rigid(Head::Global(id, ..), spine) => (*id, spine),
        Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => (*id, spine),
        _ => return None,
    };
    let args = match spine.as_slice() {
        [] => region.run(Vec::new()),
        [Elim::App(args)] => Args::clone(args),
        // A projection or a `match` on the result is another term, and the
        // rule is about the call alone.
        _ => return None,
    };
    Some((id, args))
}

/// Why a type is not of a goal form, in a sentence that needs no name.
fn why_not<'r>(cx: &mut Cx<'r>, builtins: &Builtins, ty: &Value<'r>) -> Result<String, CoreError> {
    let (negated, inner) = match negated_of(cx, builtins, ty)? {
        Some(only) => (true, only),
        None => (false, *ty),
    };
    let forced = force_at(cx, inner, 0)?;
    let at_another_type = matches!(
        &forced,
        Value::TypeCon(id, args) if builtins.type_con(Known::PreludeEqual) == Some(*id) && args.len() == 3
    );
    let forms = "`NaturalLessOrEqual`, `NaturalLess`, `IntegerLessOrEqual`, `IntegerLess`, `PartLessOrEqual`, `PartLess`, an `Equal` over `Natural`, \
                 `Integer` or `Part`, or `Not` of one of those";
    let types = "`Natural`, `Integer` or `Part`";
    Ok(match (negated, at_another_type) {
        (false, true) => format!("an `Equal` at a type that is not {types}"),
        (true, true) => format!("`Not` of an `Equal` at a type that is not {types}"),
        (false, false) => format!("not {forms}"),
        (true, false) => format!("`Not` of a proposition that is not {forms}"),
    })
}

// ---- linear terms -----------------------------------------------------------

/// `left - right`.
fn minus(left: &Linear, right: &Linear) -> Linear {
    left.add(&right.negate())
}

/// `term * by`, by a number of either sign.
fn times(term: &Linear, by: &BigInt) -> Linear {
    let scaled = term.scale(by.magnitude());
    if *by < BigInt::ZERO {
        scaled.negate()
    } else {
        scaled
    }
}

/// `term + by`.
fn shifted(term: &Linear, by: i64) -> Linear {
    term.add(&Linear::constant(BigInt::from(by)))
}

/// An index of the problem as a number.
fn count(index: usize) -> Result<u32, CoreError> {
    u32::try_from(index).map_err(|_| CoreError::TooDeep)
}

/// The [`print_of`] of the first two arguments of an unknown. An unknown
/// with more has none: nothing tells it apart without a comparison.
type Prints = [Option<u64>; 2];

/// How many forms one [`print_of`] reads at most, so that a print costs at
/// most a few steps whatever the value is.
const PRINT_FORMS: u32 = 16;

/// The [`print_of`] of each of `arguments`, when they are at most two.
///
/// # Cost
///
/// Two [`print_of`] at most.
fn prints_of<'r>(cx: &Cx<'r>, args: &[Value<'r>]) -> Prints {
    match args {
        [one] => [print_of(cx, one), None],
        [one, other] => [print_of(cx, one), print_of(cx, other)],
        _ => [None; 2],
    }
}

/// Whether two lists of prints tell their arguments apart: in one place
/// both are given and differ.
fn prints_apart(ours: &Prints, theirs: &Prints) -> bool {
    ours.iter()
        .zip(theirs)
        .any(|(one, other)| matches!((one, other), (Some(one), Some(other)) if one != other))
}

/// The two prints of a product in the other order.
fn swapped(prints: &Prints) -> Prints {
    [prints[1], prints[0]]
}

/// A hash of what any value that converts with `value` unfolds to as well,
/// with every definition unfolded: a number, a constructor, a type or an
/// array type with the prints of its arguments, or a local or a global that
/// no longer unfolds, with the
/// fields projected from it and the prints of the arguments it is applied
/// to. Conversion compares two
/// such forms by their heads, the length of their spines, the kind of each
/// elimination, the fields and each argument in place, and with no eta for
/// what is not a function (`crate::conv`): two values whose prints are given
/// and differ do not convert. A constructor of `Natural`, which converts with a
/// number, a call that linear arithmetic reads and a value stuck on a `match`,
/// which may be such a call unfolded, and any other form, as a metavariable,
/// has no print, and nor has a value that fails to unfold or reads more than
/// [`PRINT_FORMS`] forms: it is compared.
///
/// # Cost
///
/// One [`force_at`] of each form read, at most [`PRINT_FORMS`] of them.
fn print_of<'r>(cx: &Cx<'r>, value: &Value<'r>) -> Option<u64> {
    let mut left = PRINT_FORMS;
    let mut hasher = crate::ids::IdHasher::default();
    print_into(cx, value, &mut left, &mut hasher)?;
    Some(std::hash::Hasher::finish(&hasher))
}

/// [`print_of`], into `hasher`, with `left` forms still to read.
///
/// # Cost
///
/// One [`force_at`] of `value` and of each argument it prints, while `left`
/// lasts.
fn print_into<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    left: &mut u32,
    hasher: &mut crate::ids::IdHasher,
) -> Option<()> {
    use std::hash::Hasher;
    *left = left.checked_sub(1)?;
    // A call that the arithmetic of conversion reads converts with what its
    // linear form is, `p * 1` with `p` (`lang.md` 1.5): it has no print.
    let written = crate::eval::force_at_with(cx, *value, 0, crate::eval::Unfolding::No).ok()?;
    if written
        .call()
        .is_some_and(|(id, _)| crate::conv::reads_call(cx, id))
    {
        return None;
    }
    let forced = force_at(cx, *value, 0).ok()?;
    let (head, spine) = match &forced {
        Value::Nat(number) => {
            hasher.write_u64(0);
            for digit in number.iter_u64_digits() {
                hasher.write_u64(digit);
            }
            return Some(());
        }
        // A constructor of `Natural` converts with a number, and has no print.
        Value::Ctor(id, args) => {
            let builtins = cx.signature().builtins();
            if [Known::PreludeNaturalZero, Known::PreludeNaturalSuccessor]
                .into_iter()
                .any(|known| builtins.ctor(known) == Some(*id))
            {
                return None;
            }
            hasher.write_u64(5);
            hasher.write_u64(id.index() as u64);
            hasher.write_usize(args.len());
            for arg in args.iter() {
                print_into(cx, arg, left, hasher)?;
            }
            return Some(());
        }
        Value::TypeCon(id, args) => {
            hasher.write_u64(7);
            hasher.write_u64(id.index() as u64);
            hasher.write_usize(args.len());
            for arg in args.iter() {
                print_into(cx, arg, left, hasher)?;
            }
            return Some(());
        }
        Value::Array(parts) => {
            hasher.write_u64(8);
            print_into(cx, &parts.0, left, hasher)?;
            print_into(cx, &parts.1, left, hasher)?;
            return Some(());
        }
        Value::Rigid(Head::Var(level), spine) => ((1, u64::from(level.0)), spine),
        Value::Rigid(Head::Global(id, ..), spine) => ((2, id.index() as u64), spine),
        _ => return None,
    };
    hasher.write_u64(head.0);
    hasher.write_u64(head.1);
    hasher.write_usize(spine.len());
    for elim in spine.iter() {
        match elim {
            Elim::Proj(field, _) => {
                hasher.write_u64(3);
                hasher.write_u32(*field);
            }
            Elim::App(args) => {
                hasher.write_u64(4);
                hasher.write_usize(args.len());
                for arg in args.iter() {
                    print_into(cx, arg, left, hasher)?;
                }
            }
            // A value stuck on a `match` may be a call that arithmetic
            // reads, unfolded, and that converts with a form of any shape
            // (`lang.md` 1.5): it has no print.
            Elim::Match(..) => return None,
            Elim::Scope(_) => return None,
        }
    }
    Some(())
}

/// The identities of a list of arguments, each the identity of its value or,
/// for a variable, a global or a constructor alone, what it is: `None`
/// where one argument has neither, and is compared by conversion.
///
/// # Cost
///
/// Constant for each argument: it reads its tag and its shared parts one
/// level down.
///
/// # Called by
///
/// `Translation::know`, `Translation::named_before`.
fn identities<'r>(args: &[Value<'r>]) -> Option<Vec<Identity>> {
    args.iter()
        .map(|arg| {
            arg.identity().or(match arg {
                Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                    Some([usize::MAX, level.0 as usize, 0, 0, 0, 0])
                }
                Value::Rigid(Head::Global(id, ..), spine) if spine.is_empty() => {
                    Some([usize::MAX - 1, id.index() as usize, 0, 0, 0, 0])
                }
                Value::Ctor(id, args) if args.is_empty() => {
                    Some([usize::MAX - 2, id.index() as usize, 0, 0, 0, 0])
                }
                _ => None,
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_under_hypotheses_of_no_goal_form_is_a_problem_of_no_fact() {
        // `Empty` states nothing of its own, and a hypothesis of no goal form
        // states nothing either (`lang.md` 3.1).
        let region = Region::new();
        let mut cx = Cx::empty(&region);
        let mut levels = LevelGraph::new();
        let hypotheses = [(TermId::new(0), Value::integer(IntegerType::U64, 1))];
        let translated = translate_empty(&mut cx, &mut levels, Lvl(0), &hypotheses);
        let Ok(translated) = translated else {
            panic!("the reading failed: {translated:?}");
        };
        assert_eq!(translated.problem.unknowns, 0);
        assert!(translated.problem.facts.is_empty());
        assert!(translated.problem.differ.is_empty());
        assert!(translated.facts.is_empty());
    }

    /// A context over the fixture of the prelude, with `Natural` known by name.
    fn prelude_cx(region: &Region) -> (Cx<'_>, crate::testing::Prelude) {
        let prelude = crate::testing::Prelude::new(true);
        let cx = Cx::new(
            region,
            prelude.b.store.clone(),
            prelude.b.signature.clone(),
            crate::meta::MetaStore::new(),
        );
        (cx, prelude)
    }

    fn local<'r>(level: u32) -> Value<'r> {
        Value::Rigid(Head::Var(Lvl(level)), crate::value::Spine::new())
    }

    #[test]
    fn two_locals_are_told_apart_and_one_local_is_not_told_from_itself() {
        let region = Region::new();
        let (cx, _) = prelude_cx(&region);
        let (one, other) = (print_of(&cx, &local(0)), print_of(&cx, &local(1)));
        assert!(one.is_some() && other.is_some());
        assert!(prints_apart(&[one, None], &[other, None]));
        assert!(!prints_apart(
            &[one, None],
            &[print_of(&cx, &local(0)), None]
        ));
    }

    #[test]
    fn a_number_is_never_told_apart_from_the_constructors_of_nat_it_converts_with() {
        let region = Region::new();
        let (mut cx, prelude) = prelude_cx(&region);
        let one = Value::Nat(region.nat(BigUint::from(1u32)));
        let zero = Value::Nat(region.nat(BigUint::ZERO));
        let written = Value::Ctor(prelude.succ, region.run(vec![zero]));
        let mut levels = LevelGraph::new();
        assert_eq!(
            converts_unsolved(&mut cx, &mut levels, Lvl(0), &one, &written),
            Ok(true)
        );
        let prints = (print_of(&cx, &one), print_of(&cx, &written));
        assert!(!prints_apart(&[prints.0, None], &[prints.1, None]));
    }
}
