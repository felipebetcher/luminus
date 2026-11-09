//! The reading of a goal and the hypotheses in scope as arithmetic
//! (`lang.md` 3.1), written as a certificate holds it (`compiler.md` 3.5).
//!
//! The reading is what the kernel checks. Each hypothesis, and the goal, is
//! read as a *reading*: a term over atoms, written in the heads 3.1
//! interprets. An atom is a term no rule interprets, `length(items)` or
//! `natural(i)`, or an unknown a rule makes, as the call `truncated_difference(a, b)`
//! over the readings of `a` and `b`. The kernel's fold
//! ([`lus_kernel::read_form`]) turns the readings into the facts of a
//! problem, and the search runs on that problem: so the problem searched is
//! the problem the kernel checks, by construction.
//!
//! Nothing here searches. A reading says no more than its source: a term
//! that no rule interprets is an atom, which says only that it is a number
//! of its sort, and a hypothesis that is not of a goal form is read as
//! nothing. Each reading converts with its source, and the kernel checks
//! that it does; what does not convert is refused there, never believed.
//!
//! **The heads.** `NaturalLessOrEqual(a, b)` and `NaturalLess(a, b)` are read
//! where their call stands, before anything unfolds them, and so are the
//! orders of `Integer` and of `Part`, `Equal` over the three, and `Not`. A
//! reading holds the head the source holds, so that it converts with it.
//!
//! **What a meta is.** The goal is decided last, after unification has fixed
//! the expected type (`lang.md` 3.1, "When"), and nothing here solves
//! anything. A metavariable that is still unsolved therefore stands for a
//! number nobody knows yet, which is an atom like any other.

use std::collections::{BTreeMap, BTreeSet};

use crate::arith::goal::{Head as GoalHead, Order, goal_head};
use crate::conv::converts_unsolved;
use crate::eval::{
    Cx, Decisions, Unfolding, apply_at, close_body, eval_at, force_at, force_at_with,
    open_telescope,
};
use crate::integer::sign_at;
use crate::level::LevelGraph;
use crate::nat::BigUint;
use crate::quote::{QuoteMode, quote};
use crate::strict::variables_named;
use crate::value::{Elim, Env, Head, Identity, UnfoldHead, Value};
use lus_kernel::read_form::{Folded, Poly, Table, fold};
use lus_term::arith::certificate::{Certificate, EndAt, FactRef};
use lus_term::arith::linear::{BigInt, Linear, Unknown};
use lus_term::arith::problem::Problem;
use lus_term::arith::rational::Rational;
use lus_term::arith::read::{Atom, Made, Refutation, Sort, Source};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, IdMap, Ix, Lvl, Origin, TermId};
use lus_term::integer::Sign;
use lus_term::library::Known;
use lus_term::signature::Builtins;
use lus_term::term::Term;

/// A goal and its hypotheses read as a problem, with what the reading stands
/// for.
///
/// # Invariants
///
/// `unknowns` and `kinds` have one entry for each unknown of `problem`, in
/// its order. `facts` has one entry for each fact of `problem.facts`,
/// `differ_from` one for each of `problem.differ` and `guarded_from` one for
/// each of `problem.guarded`: the hypothesis it was read from, numbered in
/// the list the reading was given and then in `made`. Every index in `goal`
/// is a fact of `problem`. The problem is the fold of the reading's sources.
#[derive(Clone, Debug)]
pub struct Translated<'r> {
    /// The hypotheses and the negated goal.
    pub problem: Problem,
    /// The value each unknown stands for: an atom as it was written, or the
    /// call an unknown a rule made is.
    pub unknowns: Vec<Value<'r>>,
    /// Which rule made each unknown, in the same order. A counterexample is
    /// read out as one line for each atom, so what is an atom is said here
    /// and not worked out again outside.
    pub kinds: Vec<Kind>,
    /// For each fact of `problem.facts`, the hypothesis it came from.
    /// `None` for a fact of the negated goal, and for a fact that only says
    /// what an interpreted head means.
    pub facts: Vec<Option<u32>>,
    /// The same for each of `problem.differ`.
    pub differ_from: Vec<Option<u32>>,
    /// The same for each of `problem.guarded`.
    pub guarded_from: Vec<Option<u32>>,
    /// The facts of `problem.facts` that the negated goal left. A search
    /// reads their component first (`lang.md` 3.1).
    pub goal: Vec<u32>,
    /// The hypotheses the reading made, with their types: the bound of the
    /// type of each integer it read (`lang.md` 3.1, "Built in"). They are
    /// numbered after the hypotheses it was given.
    pub made: Vec<(TermId, Value<'r>)>,
    /// What the problem was folded from.
    reading: Folding<'r>,
}

impl<'r> Translated<'r> {
    /// The hypotheses a certificate names: those whose reading stated a
    /// fact, a difference or a guarded fact that a step or an end of it
    /// reads, each by its number (`lang.md` 3.1).
    ///
    /// # Cost
    ///
    /// One pass over the certificate, each step once, on a stack of its own.
    pub fn named_by(&self, certificate: &Certificate) -> BTreeSet<u32> {
        let named = named_statements(certificate);
        let mut found = BTreeSet::new();
        let mut take = |from: Option<&Option<u32>>| {
            if let Some(Some(at)) = from {
                found.insert(*at);
            }
        };
        for at in &named.facts {
            take(self.facts.get(*at as usize));
        }
        for at in &named.differ {
            take(self.differ_from.get(*at as usize));
        }
        for at in &named.guarded {
            take(self.guarded_from.get(*at as usize));
        }
        found
    }

    /// The number a model gives the value `unknowns[at]` stands for, when
    /// that value is one a reader wrote: an atom, a part or a product. `None`
    /// for an unknown a rule made, and for a model that gives it no number.
    ///
    /// An atom of type `Integer` is read as more than its own unknown, so its
    /// number is not the number of that unknown.
    ///
    /// # Cost
    ///
    /// Constant time: one or two reads of `values` and at most one sum.
    pub fn value_of(&self, at: usize, values: &[Rational]) -> Option<Rational> {
        let own = values.get(at)?;
        match self.kinds.get(at)? {
            Kind::Atom | Kind::Part | Kind::Product => Some(own.clone()),
            Kind::Int => {
                let below = values.get(at.checked_add(1)?)?;
                Some(own.add(&below.negate()))
            }
            _ => None,
        }
    }

    /// The hypotheses of the numbers `kept`, as [`Translated::refutation`]
    /// gives them: one of the first `held.len()` is that one of `held`, and
    /// one past those the reading was given is one it made.
    ///
    /// # Cost
    ///
    /// One lookup for each number of `kept`: linear in `kept`.
    pub fn held(&self, kept: &[u32], held: &[(TermId, Value<'r>)]) -> Vec<(TermId, Value<'r>)> {
        kept.iter()
            .filter_map(|at| {
                let at = *at as usize;
                match held.get(at) {
                    Some(found) => Some(*found),
                    None => self
                        .made
                        .get(at.checked_sub(self.reading.given as usize)?)
                        .copied(),
                }
            })
            .collect()
    }

    /// The certificate as a decided term holds it, cut to what `certificate`
    /// reads: its atoms, the sources it names and the steps, numbered again
    /// over those alone (`lang.md` 3.1, `compiler.md` 3.5). `held` is how many
    /// of the hypotheses the reading was given the decided term holds; the
    /// rest are the parameters of its goal, which it does not hold. Also
    /// gives the hypotheses the term holds, each by its number in the list
    /// the reading was given and then in `made`, in the order the term holds
    /// them: those given first. With `whole`, the term holds every one of
    /// the `held` given, named or not, and they keep their numbers: the list
    /// several certificates of one term share.
    ///
    /// The steps are checked on the problem the cut sources fold into, by
    /// the kernel's checker of certificates, before the term is made.
    ///
    /// # Cost
    ///
    /// One pass over the certificate to find what it names, one over the
    /// sources and the atoms they name, one writing of the readings of the
    /// sources kept, one fold, one pass to number the steps again, and one
    /// [`lus_kernel::certificate::check`].
    pub fn refutation(
        &self,
        cx: &mut Cx<'r>,
        certificate: &Certificate,
        (held, whole): (u32, bool),
    ) -> Result<(Refutation, Vec<u32>), CoreError> {
        self.reading.cut(cx, certificate, (held, whole))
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
/// so they reach the one cycle check of the run (`lang.md` 1.4).
///
/// # Cost
///
/// [`translate_kept`] with nothing kept: every hypothesis and the goal are
/// read.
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
/// was solved since. A reading made deeper than `depth` is dropped, and so is
/// what it holds past `keep`.
///
/// # Cost
///
/// Each hypothesis the kept reading does not hold is read once, in the order
/// of the scope. [`Translation::read_prop`] forces the type, and each side of
/// the proposition is walked once on a stack. A term no rule interprets is
/// named by [`Translation::name`], which compares it by conversion,
/// [`converts_unsolved`], with every earlier atom of its kind that its
/// identity and its print do not settle.
///
/// It then copies the reading so far into `kept`, linear in what the first
/// `keep` hypotheses read. The rest of the hypotheses and the goal are read
/// after it. [`Translation::finish`] makes the bound of each integer read,
/// writes the readings and folds them, linear in their size.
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
    run.read_hypotheses(cx, hypotheses, keep)?;
    *kept = run.kept();
    run.read_hypotheses(cx, hypotheses, hypotheses.len())?;
    let Some(read) = run.read_prop(cx, goal)? else {
        return Ok(Err(NotInFragment::Goal(why_not(cx, &run.builtins, goal)?)));
    };
    let form = run.prop_form(cx, &read)?;
    run.sources.push(Read {
        from: From::Goal,
        form: SourceForm::Goal(form),
    });
    Ok(Ok(run.finish(cx, hypotheses)?))
}

/// The hypotheses in scope as a problem whose refutation proves the goal
/// `Empty`. `Empty` has no atom and nothing to negate, so the problem is the
/// hypotheses alone, and a certificate of it says that they contradict each
/// other (`lang.md` 3.1).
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
/// As [`translate_kept`], with no goal.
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
    run.finish(cx, hypotheses)
}

/// The reading of the first hypotheses of a list, kept so that a goal read
/// under the same hypotheses, or under those and more after them, reads only
/// what is new. It is the state of the reading once those hypotheses are
/// read, with how long each list was before each of them, so that it can be
/// cut back to fewer.
#[derive(Clone, Default)]
pub struct Kept<'r> {
    /// How many binders every value stands under, once something is read.
    depth: Option<Lvl>,
    named: Vec<Named<'r>>,
    nodes: Vec<Node>,
    atoms: Vec<Draft<'r>>,
    sources: Vec<Read>,
    table: Table,
    /// For each hypothesis read, how long each list was before it.
    marks: Vec<Mark>,
}

/// How long each list of a reading was before one hypothesis was read.
#[derive(Clone, Copy, Default)]
struct Mark {
    named: usize,
    nodes: usize,
    sources: usize,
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
    /// Truncates each list, and the table of atoms with them: linear in what
    /// is cut.
    pub fn truncate(&mut self, count: usize) {
        let Some(mark) = self.marks.get(count).copied() else {
            return;
        };
        self.named.truncate(mark.named);
        self.atoms.truncate(mark.named);
        self.table.truncate(mark.named);
        self.nodes.truncate(mark.nodes);
        self.sources.truncate(mark.sources);
        self.marks.truncate(count);
    }
}

/// The hypotheses in scope as a problem, with terms read after them: each
/// term is given as the proposition `Equal(T, t, t)` at its own type of
/// numbers, and what comes back is how `t` reads, which is how a goal that
/// names `t` reads it. The problem holds the hypotheses and what the heads of
/// the terms mean, and no fact of the terms themselves.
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
/// each of `terms` is read with [`Translation::read_prop`] and its side
/// walked once, and [`Translation::finish`] ends it. Each reading of a term is
/// then written and folded once more, alone.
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
    let mut sides = Vec::with_capacity(terms.len());
    for prop in terms {
        let Some(read) = run.read_prop(cx, prop)? else {
            return Ok(None);
        };
        let side = match (&read.prop, read.nots) {
            (Prop::Eq(term, _), 0) => (run.term(cx, term)?, Sort::Natural),
            (Prop::IntEq(term, _), 0) => (run.int_term(cx, term)?, Sort::Integer),
            (Prop::PartEq(term, _), 0) => (run.part_term(cx, term)?, Sort::Part),
            _ => return Ok(None),
        };
        sides.push(side);
    }
    let translated = run.finish(cx, hypotheses)?;
    let reading = &translated.reading;
    let mut readings = Vec::with_capacity(sides.len());
    let atoms = reading.atoms.len();
    let mut written = Writer::new(atoms);
    for (node, sort) in sides {
        let term = written.node(cx, &reading.nodes, &reading.renumbered_none(), node)?;
        let table = &reading.table;
        let builtins = *cx.signature().builtins();
        let read = lus_kernel::read_form::Reader::new(cx.store(), &builtins, table)
            .number(term, sort, atoms)
            .ok_or(CoreError::Malformed)?;
        readings.push(Reading(read));
    }
    Ok(Some((translated, readings)))
}

/// How a term of a type of numbers reads: a constant and a coefficient for
/// each unknown, as fractions.
#[derive(Clone, Debug)]
pub struct Reading(Poly);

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
        let mut terms: BTreeMap<Unknown, Rational> = self.0.terms.clone();
        for (unknown, coefficient) in &other.0.terms {
            let next = match terms.get(unknown) {
                Some(have) => have.add(&coefficient.negate()),
                None => coefficient.negate(),
            };
            if next.is_zero() {
                terms.remove(unknown);
            } else {
                terms.insert(*unknown, next);
            }
        }
        let constant = self.0.constant.add(&other.0.constant.negate());
        let mut multiple = BigUint::from(1u8);
        for value in terms.values().chain(std::iter::once(&constant)) {
            let bottom = value.denominator();
            let common = lus_term::arith::linear::gcd(&multiple, bottom);
            multiple = (&multiple * bottom) / common;
        }
        let by = Rational::from(multiple);
        let whole = |value: &Rational| value.times(&by).numerator().clone();
        Linear::new(
            whole(&constant),
            terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, whole(coefficient)))
                .collect(),
        )
    }
}

// ---- the reading --------------------------------------------------------------

/// One node of a reading, after its children: the readings are written in
/// an arena, children first, so writing them is one pass and never recurses.
#[derive(Clone, Debug)]
enum Node {
    /// The atom of this number.
    Atom(u32),
    /// A closed `Natural`.
    Nat(BigUint),
    /// A closed `Part`, its numerator and its denominator, both above zero.
    Part(BigUint, BigUint),
    /// A call of a global the fold reads.
    Global(GlobalId, Vec<u32>),
    /// A constructor the fold reads, with its fields.
    Ctor(CtorId, Vec<u32>),
    /// `Equal` at the type of this sort.
    Equal(Sort, u32, u32),
}

/// An atom as the checker builds it: what the format holds, with nodes in
/// the place of readings.
#[derive(Clone, Debug)]
enum Draft<'r> {
    /// A term under the binders of the hole, as a value: it is quoted when
    /// the certificate is written, at the depth of the hole then, so a
    /// reading made at one depth serves a hole deeper in the same scope.
    Term { value: Value<'r>, sort: Sort },
    /// A rule over the readings of its arguments, with its proof as a value.
    Made {
        rule: Made,
        args: Vec<u32>,
        proof: Option<Value<'r>>,
    },
    /// A product of unknowns of the table.
    Product(Vec<Unknown>),
}

/// What a source was read from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum From {
    /// The hypothesis of this number: those given, then those made.
    Hypothesis(u32),
    /// The goal.
    Goal,
    /// The rule of an atom.
    Defines,
}

/// A source as the checker builds it.
#[derive(Clone, Debug)]
enum SourceForm {
    Prop(u32),
    Guarded(Vec<u32>, u32),
    Goal(u32),
    Defines(u32),
}

/// One source and what it was read from.
#[derive(Clone, Debug)]
struct Read {
    from: From,
    form: SourceForm,
}

/// What the problem of a reading was folded from.
#[derive(Clone, Debug)]
struct Folding<'r> {
    /// The depth the atoms are quoted at.
    depth: Lvl,
    nodes: Vec<Node>,
    atoms: Vec<Draft<'r>>,
    sources: Vec<Read>,
    table: Table,
    folded: Folded,
    /// How many hypotheses the reading was given.
    given: u32,
}

/// The statements of a problem a certificate reads.
#[derive(Default)]
struct Cited {
    facts: BTreeSet<u32>,
    differ: BTreeSet<u32>,
    guarded: BTreeSet<u32>,
    unknowns: BTreeSet<Unknown>,
}

/// What `certificate` reads of its problem: the facts, the differences and
/// the guarded facts it names, and the unknowns it names in a split or by
/// the `x >= 0` they carry.
fn named_statements(certificate: &Certificate) -> Cited {
    let mut named = Cited::default();
    let fact = |at: &FactRef, named: &mut Cited| match at {
        FactRef::Problem(at) => {
            named.facts.insert(*at);
        }
        FactRef::NonNegative(unknown) => {
            named.unknowns.insert(*unknown);
        }
        FactRef::Derived(_) => {}
    };
    let mut todo = vec![certificate];
    while let Some(step) = todo.pop() {
        match step {
            Certificate::Add { parts, then } => {
                parts.iter().for_each(|(at, _)| fact(at, &mut named));
                todo.push(then);
            }
            Certificate::AddRational { parts, then } => {
                parts.iter().for_each(|(at, _)| fact(at, &mut named));
                todo.push(then);
            }
            Certificate::Divide { fact: at, then, .. } => {
                fact(at, &mut named);
                todo.push(then);
            }
            Certificate::Multiply { left, right, then } => {
                fact(left, &mut named);
                fact(right, &mut named);
                todo.push(then);
            }
            Certificate::Use {
                guarded,
                guards,
                then,
            } => {
                named.guarded.insert(*guarded);
                for guard in guards {
                    fact(guard, &mut named);
                }
                todo.push(then);
            }
            Certificate::Split {
                term, low, high, ..
            }
            | Certificate::SplitRational {
                term, low, high, ..
            } => {
                named
                    .unknowns
                    .extend(term.terms.iter().map(|(unknown, _)| *unknown));
                todo.push(low);
                todo.push(high);
            }
            Certificate::End(EndAt::Negative(at) | EndAt::NotPositive(at)) => fact(at, &mut named),
            Certificate::End(EndAt::Differ { differ, up, down }) => {
                named.differ.insert(*differ);
                fact(up, &mut named);
                fact(down, &mut named);
            }
        }
    }
    named
}

/// Writes nodes as terms over the atoms, each node once.
struct Writer {
    /// How many atoms the terms stand under.
    atoms: usize,
    written: Vec<Option<TermId>>,
}

impl Writer {
    fn new(atoms: usize) -> Writer {
        Writer {
            atoms,
            written: Vec::new(),
        }
    }

    /// The term of node `at`, with each atom by its new number in `place`.
    /// Every node it reads is written first, in the order of the arena.
    fn node(
        &mut self,
        cx: &mut Cx<'_>,
        nodes: &[Node],
        place: &[Option<u32>],
        at: u32,
    ) -> Result<TermId, CoreError> {
        let at = at as usize;
        if self.written.len() <= at {
            self.written.resize(at + 1, None);
        }
        if let Some(Some(done)) = self.written.get(at) {
            return Ok(*done);
        }
        // The children of a node come before it, so a pass from the first
        // node not written yet up to `at` writes every child first.
        let start = self.written.iter().position(Option::is_none).unwrap_or(at);
        for here in start..=at {
            if self.written.get(here).is_some_and(Option::is_some) {
                continue;
            }
            let term = self.one(cx, nodes, place, here)?;
            if let Some(slot) = self.written.get_mut(here) {
                *slot = term;
            }
        }
        self.written
            .get(at)
            .copied()
            .flatten()
            .ok_or(CoreError::Malformed)
    }

    /// One node, its children written. `None` where it names an atom that
    /// has no place, or a child that has none.
    fn one(
        &self,
        cx: &mut Cx<'_>,
        nodes: &[Node],
        place: &[Option<u32>],
        at: usize,
    ) -> Result<Option<TermId>, CoreError> {
        let child = |child: &u32| self.written.get(*child as usize).copied().flatten();
        let builtins = *cx.signature().builtins();
        Ok(Some(match nodes.get(at).ok_or(CoreError::Malformed)? {
            Node::Atom(number) => {
                let Some(Some(new)) = place.get(*number as usize) else {
                    return Ok(None);
                };
                let ix = (self.atoms as u32)
                    .checked_sub(new.saturating_add(1))
                    .ok_or(CoreError::Malformed)?;
                cx.store_mut().add(Term::Var(Ix(ix)), Origin::CHECKER)
            }
            Node::Nat(number) => {
                let id = cx.store_mut().add_nat(number.clone());
                cx.store_mut().add(Term::Nat(id), Origin::CHECKER)
            }
            Node::Part(top, bottom) => {
                crate::part::literal(cx.store_mut(), &builtins, top, bottom, Origin::CHECKER)
                    .ok_or(CoreError::Malformed)?
            }
            Node::Global(_, args) | Node::Ctor(_, args)
                if args.iter().any(|a| child(a).is_none()) =>
            {
                return Ok(None);
            }
            Node::Global(id, args) => {
                let args: Vec<TermId> = args.iter().filter_map(child).collect();
                let head = crate::make::add_global(cx, *id, Origin::CHECKER);
                applied(cx, head, &args)
            }
            Node::Ctor(id, args) => {
                let args: Vec<TermId> = args.iter().filter_map(child).collect();
                let head = crate::make::add_ctor(cx, *id, Origin::CHECKER);
                applied(cx, head, &args)
            }
            Node::Equal(sort, a, b) => {
                let (Some(a), Some(b)) = (child(a), child(b)) else {
                    return Ok(None);
                };
                let known = match sort {
                    Sort::Natural => Known::PreludeNatural,
                    Sort::Integer => Known::PreludeInteger,
                    Sort::Part => Known::MemoryPart,
                    Sort::Rational => Known::RationalsRational,
                };
                let (Some(equal), Some(of)) = (
                    builtins.type_con(Known::PreludeEqual),
                    builtins.type_con(known),
                ) else {
                    return Err(CoreError::Malformed);
                };
                let ty = crate::make::add_type_con(cx, of, Origin::CHECKER);
                let head = crate::make::add_type_con(cx, equal, Origin::CHECKER);
                applied(cx, head, &[ty, a, b])
            }
        }))
    }
}

/// `head` applied to `args`, or `head` alone with none.
fn applied(cx: &mut Cx<'_>, head: TermId, args: &[TermId]) -> TermId {
    if args.is_empty() {
        return head;
    }
    let range = cx.store_mut().add_terms(args);
    cx.store_mut().add(Term::App(head, range), Origin::CHECKER)
}

impl<'r> Folding<'r> {
    /// Every atom and every source written and folded, each at its own
    /// number.
    fn folded_whole(&self, cx: &mut Cx<'r>) -> Result<Folded, CoreError> {
        let place = self.renumbered_none();
        let keep_atoms = vec![true; self.atoms.len()];
        let keep_sources = vec![true; self.sources.len()];
        let numbered = |at: u32| Some(at);
        let (atoms, sources) = self.written(cx, (&keep_atoms, &keep_sources), &place, &numbered)?;
        let builtins = *cx.signature().builtins();
        fold(cx.store(), &builtins, &atoms, &sources).map_err(|_| CoreError::Malformed)
    }

    /// Each atom at its own number.
    fn renumbered_none(&self) -> Vec<Option<u32>> {
        (0..self.atoms.len())
            .map(|at| Some(count(at).unwrap_or(u32::MAX)))
            .collect()
    }

    /// The atoms with their readings written, each over the atoms in
    /// `keep` before it and numbered by `place`, and the sources in `keep`
    /// with theirs, numbered by `hypothesis`.
    fn written(
        &self,
        cx: &mut Cx<'r>,
        keep: (&[bool], &[bool]),
        place: &[Option<u32>],
        hypothesis: &dyn Fn(u32) -> Option<u32>,
    ) -> Result<(Vec<Atom>, Vec<Source>), CoreError> {
        let (keep_atoms, keep_sources) = keep;
        let mut atoms = Vec::new();
        for (at, draft) in self.atoms.iter().enumerate() {
            if !keep_atoms.get(at).copied().unwrap_or(false) {
                continue;
            }
            atoms.push(match draft {
                Draft::Term { value, sort } => Atom::Term {
                    term: quote(cx, self.depth, value, QuoteMode::Folded)?,
                    sort: *sort,
                },
                Draft::Made { rule, args, proof } => {
                    // The arguments stand over the atoms before this one.
                    let mut writer = Writer::new(atoms.len());
                    let mut read = Vec::with_capacity(args.len());
                    for arg in args {
                        read.push(writer.node(cx, &self.nodes, place, *arg)?);
                    }
                    let rule = match rule {
                        Made::Remainder(of) => Made::Remainder(moved(place, *of)?),
                        Made::Modulo(of) => Made::Modulo(moved(place, *of)?),
                        Made::TowardsRemainder(of) => Made::TowardsRemainder(moved(place, *of)?),
                        other => *other,
                    };
                    let proof = match proof {
                        Some(proof) => Some(quote(cx, self.depth, proof, QuoteMode::Folded)?),
                        None => None,
                    };
                    Atom::Made {
                        rule,
                        args: read,
                        proof,
                    }
                }
                Draft::Product(factors) => {
                    let mut new = Vec::with_capacity(factors.len());
                    for factor in factors {
                        new.push(self.moved_unknown(place, *factor)?);
                    }
                    Atom::Product(new)
                }
            });
        }
        let mut writer = Writer::new(atoms.len());
        let mut sources = Vec::new();
        for (at, read) in self.sources.iter().enumerate() {
            if !keep_sources.get(at).copied().unwrap_or(false) {
                continue;
            }
            let number = |from: From| match from {
                From::Hypothesis(at) => hypothesis(at).ok_or(CoreError::Malformed),
                From::Goal | From::Defines => Err(CoreError::Malformed),
            };
            sources.push(match &read.form {
                SourceForm::Prop(node) => Source::Hypothesis {
                    at: number(read.from)?,
                    read: writer.node(cx, &self.nodes, place, *node)?,
                },
                SourceForm::Guarded(guards, result) => {
                    let mut written = Vec::with_capacity(guards.len());
                    for guard in guards {
                        written.push(writer.node(cx, &self.nodes, place, *guard)?);
                    }
                    Source::Guarded {
                        at: number(read.from)?,
                        guards: written,
                        result: writer.node(cx, &self.nodes, place, *result)?,
                    }
                }
                SourceForm::Goal(node) => Source::Goal {
                    read: writer.node(cx, &self.nodes, place, *node)?,
                },
                SourceForm::Defines(atom) => Source::Defines {
                    atom: moved(place, *atom)?,
                },
            });
        }
        Ok((atoms, sources))
    }

    /// The unknown `unknown` of the table, numbered over the atoms `place`
    /// keeps.
    fn moved_unknown(&self, place: &[Option<u32>], unknown: Unknown) -> Result<Unknown, CoreError> {
        let first = self.table.first();
        // The atom it is an unknown of, and how far into that atom it is.
        let atom = first.partition_point(|start| *start <= unknown.0);
        let atom = atom.checked_sub(1).ok_or(CoreError::Malformed)?;
        let offset = unknown.0 - first.get(atom).copied().ok_or(CoreError::Malformed)?;
        let new_atom = moved(place, count(atom)?)?;
        // The unknowns of the kept atoms, numbered again in their order.
        let mut start = 0u32;
        for (at, kept) in place.iter().enumerate() {
            if kept.is_none() {
                continue;
            }
            if *kept == Some(new_atom) {
                return Ok(Unknown(start + offset));
            }
            start += self.unknowns_of(at);
        }
        Err(CoreError::Malformed)
    }

    /// How many unknowns atom `at` has.
    fn unknowns_of(&self, at: usize) -> u32 {
        let first = self.table.first();
        let start = first.get(at).copied().unwrap_or(0);
        let end = first.get(at + 1).copied().unwrap_or(self.table.unknowns());
        end - start
    }

    /// The atom of an unknown of the table.
    fn atom_of(&self, unknown: Unknown) -> Option<usize> {
        let first = self.table.first();
        first
            .partition_point(|start| *start <= unknown.0)
            .checked_sub(1)
    }

    /// The cut of [`Translated::refutation`].
    fn cut(
        &self,
        cx: &mut Cx<'r>,
        certificate: &Certificate,
        (held, whole): (u32, bool),
    ) -> Result<(Refutation, Vec<u32>), CoreError> {
        let named = named_statements(certificate);
        // The sources the certificate reads.
        let mut keep_sources = vec![false; self.sources.len()];
        let mut mark = |source: Option<&u32>| {
            if let Some(slot) = source.and_then(|at| keep_sources.get_mut(*at as usize)) {
                *slot = true;
            }
        };
        named
            .facts
            .iter()
            .for_each(|at| mark(self.folded.facts.get(*at as usize)));
        named
            .differ
            .iter()
            .for_each(|at| mark(self.folded.differ.get(*at as usize)));
        named
            .guarded
            .iter()
            .for_each(|at| mark(self.folded.guarded.get(*at as usize)));
        // The atoms they name, and every atom those name in turn.
        let mut keep_atoms = vec![false; self.atoms.len()];
        let mut todo: Vec<usize> = Vec::new();
        for unknown in &named.unknowns {
            todo.extend(self.atom_of(*unknown));
        }
        for (at, read) in self.sources.iter().enumerate() {
            if !keep_sources.get(at).copied().unwrap_or(false) {
                continue;
            }
            match &read.form {
                SourceForm::Prop(node) | SourceForm::Goal(node) => {
                    self.atoms_in(*node, &mut todo);
                }
                SourceForm::Guarded(guards, result) => {
                    for guard in guards {
                        self.atoms_in(*guard, &mut todo);
                    }
                    self.atoms_in(*result, &mut todo);
                }
                SourceForm::Defines(atom) => todo.push(*atom as usize),
            }
        }
        while let Some(at) = todo.pop() {
            let Some(slot) = keep_atoms.get_mut(at) else {
                return Err(CoreError::Malformed);
            };
            if *slot {
                continue;
            }
            *slot = true;
            match self.atoms.get(at) {
                Some(Draft::Made { rule, args, .. }) => {
                    for arg in args {
                        self.atoms_in(*arg, &mut todo);
                    }
                    if let Made::Remainder(of) | Made::Modulo(of) | Made::TowardsRemainder(of) =
                        rule
                    {
                        todo.push(*of as usize);
                    }
                }
                Some(Draft::Product(factors)) => {
                    todo.extend(factors.iter().filter_map(|factor| self.atom_of(*factor)));
                }
                _ => {}
            }
        }
        // A product the readings kept read is one of their factors: each
        // product whose factors are all kept is kept, since a reading names a
        // product by its factors and not as a variable.
        for (at, draft) in self.atoms.iter().enumerate() {
            if let Draft::Product(factors) = draft
                && factors.iter().all(|factor| {
                    self.atom_of(*factor)
                        .and_then(|of| keep_atoms.get(of).copied())
                        .unwrap_or(false)
                })
                && let Some(slot) = keep_atoms.get_mut(at)
            {
                *slot = true;
            }
        }
        // The new number of each atom kept.
        let mut place = vec![None; self.atoms.len()];
        let mut next = 0u32;
        for (at, kept) in keep_atoms.iter().enumerate() {
            if *kept {
                if let Some(slot) = place.get_mut(at) {
                    *slot = Some(next);
                }
                next += 1;
            }
        }
        // The hypotheses kept: the given ones the term holds, then the made
        // ones, then the parameters, which the term does not hold.
        let mut named_hypotheses = BTreeSet::new();
        for (at, read) in self.sources.iter().enumerate() {
            if let (true, From::Hypothesis(number)) =
                (keep_sources.get(at).copied().unwrap_or(false), read.from)
            {
                named_hypotheses.insert(number);
            }
        }
        let held_given: Vec<u32> = match whole {
            true => (0..held).collect(),
            false => named_hypotheses
                .iter()
                .copied()
                .filter(|at| *at < held)
                .collect(),
        };
        let made: Vec<u32> = named_hypotheses
            .iter()
            .copied()
            .filter(|at| *at >= self.given)
            .collect();
        let kept_count = count(held_given.len() + made.len())?;
        let hypothesis = |at: u32| -> Option<u32> {
            if at < held {
                held_given
                    .iter()
                    .position(|kept| *kept == at)
                    .map(|p| p as u32)
            } else if at < self.given {
                Some(kept_count + (at - held))
            } else {
                made.iter()
                    .position(|kept| *kept == at)
                    .map(|p| (held_given.len() + p) as u32)
            }
        };
        let (atoms, sources) =
            self.written(cx, (&keep_atoms, &keep_sources), &place, &hypothesis)?;
        let builtins = *cx.signature().builtins();
        let refolded =
            fold(cx.store(), &builtins, &atoms, &sources).map_err(|_| CoreError::Malformed)?;
        // Each statement of a kept source keeps its place within the source.
        let moved_list = |old: &[u32], new: &[u32]| -> Vec<Option<u32>> {
            let mut seen: BTreeMap<u32, u32> = BTreeMap::new();
            let mut starts: BTreeMap<u32, u32> = BTreeMap::new();
            for (at, source) in new.iter().enumerate() {
                starts.entry(*source).or_insert(at as u32);
            }
            let mut kept_index = 0u32;
            let mut old_to_new_source: BTreeMap<u32, u32> = BTreeMap::new();
            for (at, kept) in keep_sources.iter().enumerate() {
                if *kept {
                    old_to_new_source.insert(at as u32, kept_index);
                    kept_index += 1;
                }
            }
            old.iter()
                .map(|source| {
                    let new_source = old_to_new_source.get(source)?;
                    let offset = seen.entry(*source).or_insert(0);
                    let place = starts.get(new_source).map(|start| start + *offset);
                    *offset += 1;
                    place
                })
                .collect()
        };
        let facts = moved_list(&self.folded.facts, &refolded.facts);
        let differ = moved_list(&self.folded.differ, &refolded.differ);
        let guarded = moved_list(&self.folded.guarded, &refolded.guarded);
        let unknown = |unknown: Unknown| self.moved_unknown(&place, unknown);
        let steps = renumbered(certificate, &facts, &differ, &guarded, &unknown)?;
        if lus_kernel::certificate::check(&refolded.problem, &steps).is_err() {
            return Err(CoreError::Malformed);
        }
        let mut kept = held_given;
        kept.extend(made);
        Ok((
            Refutation {
                atoms,
                sources,
                certificate: steps,
            },
            kept,
        ))
    }

    /// Pushes the number of each atom the reading at `node` names.
    fn atoms_in(&self, node: u32, found: &mut Vec<usize>) {
        let mut todo = vec![node];
        while let Some(at) = todo.pop() {
            match self.nodes.get(at as usize) {
                Some(Node::Atom(number)) => found.push(*number as usize),
                Some(Node::Global(_, args) | Node::Ctor(_, args)) => {
                    todo.extend(args.iter().copied())
                }
                Some(Node::Equal(_, a, b)) => todo.extend([*a, *b]),
                _ => {}
            }
        }
    }
}

/// The products of unknowns that rule (a) of the facts of products
/// multiplies into and the problem has not (`lang.md` 3.1): each unknown of
/// a fact that names a factor or a product, times each proper divisor of a
/// product of the integer sort, up to the largest degree a product of the
/// problem has. Each is given by its factors, in order, once.
fn crossed_products(problem: &Problem) -> Vec<Vec<Unknown>> {
    use lus_term::arith::problem::Sort as Kind;
    let integer: Vec<&lus_term::arith::problem::Product> = problem
        .products
        .iter()
        .filter(|product| problem.sort(product.unknown) == Kind::Integer)
        .collect();
    let Some(most) = integer.iter().map(|product| product.factors.len()).max() else {
        return Vec::new();
    };
    let factors: BTreeMap<Unknown, &[Unknown]> = problem
        .products
        .iter()
        .map(|product| (product.unknown, product.factors.as_slice()))
        .collect();
    let known: BTreeSet<&[Unknown]> = problem
        .products
        .iter()
        .map(|product| product.factors.as_slice())
        .collect();
    let of = |unknown: Unknown| -> Vec<Unknown> {
        factors
            .get(&unknown)
            .map_or_else(|| vec![unknown], |found| found.to_vec())
    };
    let mut named: BTreeSet<Unknown> = BTreeSet::new();
    let mut divisors: BTreeSet<Vec<Unknown>> = BTreeSet::new();
    for product in &integer {
        named.insert(product.unknown);
        named.extend(product.factors.iter().copied());
        let count = product.factors.len().min(16);
        for mask in 1u32..(1u32 << count) - 1 {
            let picked: Vec<Unknown> = (0..count)
                .filter(|at| mask & (1 << at) != 0)
                .filter_map(|at| product.factors.get(at).copied())
                .collect();
            if picked.len() == 1 || known.contains(picked.as_slice()) {
                divisors.insert(picked);
            }
        }
    }
    // What a fact or a guard names, times each divisor: the guards of a
    // guarded fact are multiplied too (`lang.md` 3.1).
    let mut found: BTreeSet<Vec<Unknown>> = BTreeSet::new();
    let strict = |at: usize| problem.strict.contains(&count(at).unwrap_or(u32::MAX));
    let mut terms: Vec<&Linear> = problem
        .facts
        .iter()
        .enumerate()
        .filter(|(at, _)| !strict(*at))
        .map(|(_, fact)| fact)
        .collect();
    terms.extend(
        problem
            .guarded
            .iter()
            .flat_map(|guarded| guarded.guards.iter()),
    );
    for term in terms {
        if problem.names(term, Kind::Rational)
            || !term
                .terms
                .iter()
                .any(|(unknown, _)| named.contains(unknown))
        {
            continue;
        }
        for (unknown, _) in &term.terms {
            for divisor in &divisors {
                let mut key = of(*unknown);
                key.extend(divisor.iter().copied());
                key.sort();
                if key.len() <= most && !known.contains(key.as_slice()) {
                    found.insert(key);
                }
            }
        }
    }
    found.into_iter().collect()
}

/// The new number of atom `at`.
fn moved(place: &[Option<u32>], at: u32) -> Result<u32, CoreError> {
    place
        .get(at as usize)
        .copied()
        .flatten()
        .ok_or(CoreError::Malformed)
}

/// `certificate` with every fact, difference, guarded fact and unknown it
/// names numbered again.
fn renumbered(
    certificate: &Certificate,
    facts: &[Option<u32>],
    differ: &[Option<u32>],
    guarded: &[Option<u32>],
    unknown: &dyn Fn(Unknown) -> Result<Unknown, CoreError>,
) -> Result<Certificate, CoreError> {
    let at = |list: &[Option<u32>], at: u32| -> Result<u32, CoreError> {
        list.get(at as usize)
            .copied()
            .flatten()
            .ok_or(CoreError::Malformed)
    };
    let fact = |reference: &FactRef| -> Result<FactRef, CoreError> {
        Ok(match reference {
            FactRef::Problem(number) => FactRef::Problem(at(facts, *number)?),
            FactRef::NonNegative(of) => FactRef::NonNegative(unknown(*of)?),
            FactRef::Derived(number) => FactRef::Derived(*number),
        })
    };
    let term = |term: &Linear| -> Result<Linear, CoreError> {
        let mut terms = Vec::with_capacity(term.terms.len());
        for (of, coefficient) in &term.terms {
            terms.push((unknown(*of)?, coefficient.clone()));
        }
        Ok(Linear::new(term.constant.clone(), terms))
    };
    // The tree is rebuilt bottom up: each step is visited, then built once
    // every child it holds is built.
    enum Job<'c> {
        Visit(&'c Certificate),
        Build(&'c Certificate),
    }
    let mut jobs = vec![Job::Visit(certificate)];
    let mut built: Vec<Certificate> = Vec::new();
    while let Some(job) = jobs.pop() {
        if jobs.len() > MAX_DEPTH as usize {
            return Err(CoreError::TooDeep);
        }
        match job {
            Job::Visit(step) => {
                jobs.push(Job::Build(step));
                match step {
                    Certificate::Add { then, .. }
                    | Certificate::AddRational { then, .. }
                    | Certificate::Divide { then, .. }
                    | Certificate::Multiply { then, .. }
                    | Certificate::Use { then, .. } => jobs.push(Job::Visit(then)),
                    Certificate::Split { low, high, .. }
                    | Certificate::SplitRational { low, high, .. } => {
                        jobs.push(Job::Visit(high));
                        jobs.push(Job::Visit(low));
                    }
                    Certificate::End(_) => {}
                }
            }
            Job::Build(step) => {
                let mut child = || built.pop().map(Box::new).ok_or(CoreError::Malformed);
                let made = match step {
                    Certificate::Add { parts, .. } => Certificate::Add {
                        parts: parts
                            .iter()
                            .map(|(at, by)| Ok((fact(at)?, by.clone())))
                            .collect::<Result<_, CoreError>>()?,
                        then: child()?,
                    },
                    Certificate::AddRational { parts, .. } => Certificate::AddRational {
                        parts: parts
                            .iter()
                            .map(|(at, by)| Ok((fact(at)?, by.clone())))
                            .collect::<Result<_, CoreError>>()?,
                        then: child()?,
                    },
                    Certificate::Multiply { left, right, .. } => Certificate::Multiply {
                        left: fact(left)?,
                        right: fact(right)?,
                        then: child()?,
                    },
                    Certificate::Divide { fact: of, by, .. } => Certificate::Divide {
                        fact: fact(of)?,
                        by: by.clone(),
                        then: child()?,
                    },
                    Certificate::Use {
                        guarded: of,
                        guards,
                        ..
                    } => Certificate::Use {
                        guarded: at(guarded, *of)?,
                        guards: guards.iter().map(&fact).collect::<Result<_, _>>()?,
                        then: child()?,
                    },
                    Certificate::Split { term: t, at: c, .. } => {
                        let high = child()?;
                        let low = child()?;
                        Certificate::Split {
                            term: term(t)?,
                            at: c.clone(),
                            low,
                            high,
                        }
                    }
                    Certificate::SplitRational { term: t, at: c, .. } => {
                        let high = child()?;
                        let low = child()?;
                        Certificate::SplitRational {
                            term: term(t)?,
                            at: c.clone(),
                            low,
                            high,
                        }
                    }
                    Certificate::End(EndAt::Negative(of)) => {
                        Certificate::End(EndAt::Negative(fact(of)?))
                    }
                    Certificate::End(EndAt::NotPositive(of)) => {
                        Certificate::End(EndAt::NotPositive(fact(of)?))
                    }
                    Certificate::End(EndAt::Differ {
                        differ: of,
                        up,
                        down,
                    }) => Certificate::End(EndAt::Differ {
                        differ: at(differ, *of)?,
                        up: fact(up)?,
                        down: fact(down)?,
                    }),
                };
                built.push(made);
            }
        }
    }
    built.pop().ok_or(CoreError::Malformed)
}

// ---- propositions -----------------------------------------------------------

/// What a proposition of the fragment compares, and how many `Not` stand in
/// front of it as it is written.
#[derive(Clone, Debug)]
struct ReadProp<'r> {
    /// The two terms and how they are compared.
    prop: Prop<'r>,
    /// How many `Not` the source wrote around it.
    nots: u32,
}

/// How two terms of type `Natural`, two of type `Integer` or two of type `Part` are
/// compared.
#[derive(Clone, Debug)]
enum Prop<'r> {
    /// `NaturalLessOrEqual(a, b)`.
    Le(Value<'r>, Value<'r>),
    /// `NaturalLess(a, b)`.
    Lt(Value<'r>, Value<'r>),
    /// `Equal(Natural, a, b)`.
    Eq(Value<'r>, Value<'r>),
    /// `IntegerLessOrEqual(x, y)`.
    IntLe(Value<'r>, Value<'r>),
    /// `IntegerLess(x, y)`.
    IntLt(Value<'r>, Value<'r>),
    /// `Equal(Integer, x, y)`.
    IntEq(Value<'r>, Value<'r>),
    /// `PartLessOrEqual(p, q)`.
    PartLe(Value<'r>, Value<'r>),
    /// `PartLess(p, q)`.
    PartLt(Value<'r>, Value<'r>),
    /// `Equal(Part, p, q)`.
    PartEq(Value<'r>, Value<'r>),
    /// `RationalLessOrEqual(x, y)`.
    RatLe(Value<'r>, Value<'r>),
    /// `RationalLess(x, y)`.
    RatLt(Value<'r>, Value<'r>),
    /// `Equal(Rational, x, y)`.
    RatEq(Value<'r>, Value<'r>),
}

// ---- the run ----------------------------------------------------------------

/// What kind of thing an unknown names. Two atoms of different kinds are
/// never one, whatever their values.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Kind {
    /// A term of type `Natural` that no rule interprets: what a counterexample
    /// gives a number to.
    Atom,
    /// A `natural_difference(a, b, fits)`.
    Difference,
    /// A truncated `truncated_difference(a, b)`.
    Sub,
    /// A `half(t)`.
    Half,
    /// The quotient of a `natural_total_quotient(a, k)` by a literal.
    Quotient,
    /// A `natural_total_remainder(a, k)` by a literal.
    Remainder,
    /// A term of type `Integer` that no rule interprets: what a counterexample
    /// gives an integer to. It is this unknown less the next one, a
    /// [`Kind::Below`], because an unknown of the integer sort is never
    /// below zero.
    Int,
    /// What is taken from the unknown before it, so that the two together
    /// stand for an integer of either sign.
    Below,
    /// The quotient of a `floored_quotient(x, m)` by a literal, rounded down.
    Floor,
    /// A `modulo(x, m)` by a literal.
    Modulo,
    /// The quotient of an `integer_total_quotient(x, k)` by a literal.
    Towards,
    /// An `integer_total_remainder(x, k)` by a literal.
    TowardsRemainder,
    /// A term of type `Part` that no rule interprets: an unknown of the
    /// rational sort, above zero, that a counterexample gives a part to.
    Part,
    /// A term of type `Rational` that no rule interprets: an unknown of the
    /// rational sort, of either sign.
    Rational,
    /// A product of unknowns that a reading met.
    Product,
    /// A product of unknowns that no reading met, which the facts of
    /// products multiply into: no counterexample shows it.
    Crossed,
    /// The larger of two terms: how `natural_maximum(a, b)` is read.
    Max,
    /// The smaller of two terms: how `natural_minimum(a, b)` is read.
    Min,
    /// The smaller of two integers: how `integer_minimum(x, y)` is read.
    IntMin,
    /// The larger of two integers: how `integer_maximum(x, y)` is read.
    IntMax,
    /// A `depth(P)` whose bounds `P` gives: the largest of them.
    Depth,
}

impl Kind {
    /// True when an unknown of this kind is of the rational sort
    /// (`lang.md` 3.1).
    pub fn is_rational(self) -> bool {
        matches!(self, Kind::Part | Kind::Rational)
    }

    /// The kind of the value of a made atom of `rule`.
    fn of_made(rule: Made) -> Kind {
        match rule {
            Made::Difference => Kind::Difference,
            Made::Truncated => Kind::Sub,
            Made::Half => Kind::Half,
            Made::Minimum => Kind::Min,
            Made::Maximum => Kind::Max,
            Made::Quotient => Kind::Quotient,
            Made::Remainder(_) => Kind::Remainder,
            Made::Floored => Kind::Floor,
            Made::Modulo(_) => Kind::Modulo,
            Made::Towards => Kind::Towards,
            Made::TowardsRemainder(_) => Kind::TowardsRemainder,
            Made::Depth => Kind::Depth,
            Made::IntMinimum => Kind::IntMin,
            Made::IntMaximum => Kind::IntMax,
        }
    }
}

/// One atom: what it names, and what says two of them are the same.
#[derive(Clone)]
struct Named<'r> {
    /// Which rule made it.
    kind: Kind,
    /// The arguments compared to decide that two of them are one. For an
    /// atom it is the atom itself.
    args: Vec<Value<'r>>,
    /// The value the atom stands for, as it was written.
    value: Value<'r>,
    /// The [`print_of`] of each argument, which tells most arguments that
    /// cannot convert apart without comparing them.
    prints: Prints,
}

/// The reading as it is being built.
struct Translation<'a, 'r> {
    /// How many binders every value stands under.
    depth: Lvl,
    /// The names the checker knows (`lang.md` 2.11).
    builtins: Builtins,
    /// The atoms, in the order they were first met.
    named: Vec<Named<'r>>,
    /// The readings, children first.
    nodes: Vec<Node>,
    /// The atoms as the format holds them, one for each of `named`.
    atoms: Vec<Draft<'r>>,
    /// The unknowns of the atoms.
    table: Table,
    /// The sources so far.
    sources: Vec<Read>,
    /// The levels of the run, where comparing two atoms records what its
    /// answer rests on.
    levels: &'a mut LevelGraph,
    /// For each hypothesis read, how long each list was before it.
    marks: Vec<Mark>,
    /// The first atom of each kind and each list of arguments, by the
    /// identities of the arguments.
    by_identity: IdMap<(Kind, Vec<Identity>), usize>,
}

impl<'a, 'r> Translation<'a, 'r> {
    fn new(cx: &Cx<'r>, levels: &'a mut LevelGraph, depth: Lvl) -> Translation<'a, 'r> {
        Translation {
            depth,
            builtins: *cx.signature().builtins(),
            named: Vec::new(),
            nodes: Vec::new(),
            atoms: Vec::new(),
            table: Table::default(),
            sources: Vec::new(),
            levels,
            marks: Vec::new(),
            by_identity: IdMap::default(),
        }
    }

    /// A reading that goes on from a kept one, which it takes. A reading
    /// deeper than `depth` is not taken, and nothing past `keep` hypotheses is.
    fn resume(
        cx: &Cx<'r>,
        levels: &'a mut LevelGraph,
        depth: Lvl,
        kept: &mut Kept<'r>,
        keep: usize,
    ) -> Translation<'a, 'r> {
        let mut run = Translation::new(cx, levels, depth);
        let mut kept = std::mem::take(kept);
        // Values name variables by level, so a reading made under fewer
        // binders holds under more: what depends on the depth is quoted
        // when the certificate is written.
        if kept.depth.is_none_or(|kept| kept.0 > depth.0) {
            return run;
        }
        kept.truncate(keep);
        run.named = kept.named;
        run.nodes = kept.nodes;
        run.atoms = kept.atoms;
        run.table = kept.table;
        run.sources = kept.sources;
        run.marks = kept.marks;
        for at in 0..run.named.len() {
            run.know(at);
        }
        run
    }

    /// Enters the atom at `at` in [`Translation::by_identity`], where no
    /// atom before it holds its key.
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
            nodes: self.nodes.clone(),
            atoms: self.atoms.clone(),
            sources: self.sources.clone(),
            table: self.table.clone(),
            marks: self.marks.clone(),
        }
    }

    /// The problem, with what each unknown stands for. The reading ends with
    /// the hypotheses it makes, the bound of each integer read, then what
    /// each rule and each part states; then it is written and folded.
    fn finish(
        mut self,
        cx: &mut Cx<'r>,
        hypotheses: &[(TermId, Value<'r>)],
    ) -> Result<Translated<'r>, CoreError> {
        let given = hypotheses.len();
        let made = self.state_built_in(cx, hypotheses)?;
        for at in 0..self.atoms.len() {
            let defines = match self.atoms.get(at) {
                Some(Draft::Term {
                    sort: Sort::Part, ..
                }) => true,
                Some(Draft::Product(factors)) => factors
                    .first()
                    .is_some_and(|first| self.kind_of_unknown(*first) == Some(Kind::Part)),
                _ => false,
            };
            if defines {
                self.sources.push(Read {
                    from: From::Defines,
                    form: SourceForm::Defines(count(at)?),
                });
            }
        }
        let mut reading = Folding {
            depth: self.depth,
            nodes: self.nodes,
            atoms: self.atoms,
            sources: self.sources,
            table: self.table,
            folded: Folded::default(),
            given: count(given)?,
        };
        let mut folded = reading.folded_whole(cx)?;
        // The products the facts of products multiply into are unknowns of
        // the table too, so that a certificate can name them (`lang.md` 3.1).
        let crossed = crossed_products(&folded.problem);
        if !crossed.is_empty() {
            for factors in crossed {
                let value = reading
                    .atom_of(factors.first().copied().unwrap_or(Unknown(0)))
                    .and_then(|at| self.named.get(at))
                    .map(|named| named.value)
                    .ok_or(CoreError::Malformed)?;
                self.named.push(Named {
                    kind: Kind::Crossed,
                    args: Vec::new(),
                    value,
                    prints: [None; 2],
                });
                let atom = Atom::Product(factors.clone());
                reading.table.push(&atom).ok_or(CoreError::Malformed)?;
                reading.atoms.push(Draft::Product(factors));
            }
            folded = reading.folded_whole(cx)?;
        }
        let from = |source: &u32| match reading.sources.get(*source as usize).map(|read| read.from)
        {
            Some(From::Hypothesis(at)) => Some(at),
            _ => None,
        };
        let facts: Vec<Option<u32>> = folded.facts.iter().map(from).collect();
        let differ_from: Vec<Option<u32>> = folded.differ.iter().map(from).collect();
        let guarded_from: Vec<Option<u32>> = folded.guarded.iter().map(from).collect();
        let goal: Vec<u32> = folded
            .facts
            .iter()
            .enumerate()
            .filter(|(_, source)| {
                reading.sources.get(**source as usize).map(|read| read.from) == Some(From::Goal)
            })
            .map(|(at, _)| count(at))
            .collect::<Result<_, _>>()?;
        let mut unknowns = Vec::with_capacity(folded.problem.unknowns as usize);
        let mut kinds = Vec::with_capacity(folded.problem.unknowns as usize);
        for (at, named) in self.named.iter().enumerate() {
            let two = reading.unknowns_of(at) == 2;
            unknowns.push(named.value);
            kinds.push(named.kind);
            if two {
                unknowns.push(named.value);
                kinds.push(Kind::Below);
            }
        }
        let problem = folded.problem.clone();
        Ok(Translated {
            problem,
            unknowns,
            kinds,
            facts,
            differ_from,
            guarded_from,
            goal,
            made,
            reading: Folding { folded, ..reading },
        })
    }

    /// The kind of the atom an unknown is of.
    fn kind_of_unknown(&self, unknown: Unknown) -> Option<Kind> {
        let first = self.table.first();
        let at = first
            .partition_point(|start| *start <= unknown.0)
            .checked_sub(1)?;
        self.named.get(at).map(|named| named.kind)
    }

    /// Reads every hypothesis of a goal form that is not read yet, up to
    /// the first `upto`, in the order of the scope.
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
                nodes: self.nodes.len(),
                sources: self.sources.len(),
            });
            Decisions::one(&cx.decisions().hypotheses_read);
            self.read_hypothesis(cx, ty, count(at)?)?;
        }
        Ok(())
    }

    /// Reads one hypothesis, of this number.
    fn read_hypothesis(
        &mut self,
        cx: &mut Cx<'r>,
        ty: &Value<'r>,
        at: u32,
    ) -> Result<(), CoreError> {
        let Some(read) = self.read_prop(cx, ty)? else {
            // A function type from one goal form to another is a guarded
            // fact (`lang.md` 3.1). A local of any other type says nothing
            // about numbers and is passed over.
            return self.read_guarded(cx, ty, at);
        };
        let form = self.prop_form(cx, &read)?;
        self.sources.push(Read {
            from: From::Hypothesis(at),
            form: SourceForm::Prop(form),
        });
        Ok(())
    }

    /// A hypothesis `function (g1: G1, .., gk: Gk) -> R` as a guarded fact
    /// (`lang.md` 3.1): one parameter or more, each `G` an order or an
    /// equation over `Natural` or `Integer` that names no parameter, and `R`
    /// an order or an equation over `Natural` or `Integer` that names none.
    /// Any other type states nothing.
    fn read_guarded(
        &mut self,
        cx: &mut Cx<'r>,
        ty: &Value<'r>,
        from: u32,
    ) -> Result<(), CoreError> {
        let Value::Pi(closure, _) = force_at(cx, *ty, 0)? else {
            return Ok(());
        };
        let count = cx.store().telescope_len(closure.telescope);
        if count == 0 {
            return Ok(());
        }
        let proofs: Vec<Value<'r>> = (0..count)
            .map(|at| Value::var(Lvl(self.depth.0.saturating_add(at))))
            .collect();
        let binders = open_telescope(cx, &closure, &proofs, 0)?;
        let result = close_body(cx, &closure, &proofs, 0)?;
        // Neither a premise nor the result says anything of a parameter, so
        // each is read where the hypothesis is.
        let under = Lvl(self.depth.0.checked_add(count).ok_or(CoreError::TooDeep)?);
        let names_a_parameter = |cx: &mut Cx<'r>, value: &Value<'r>| -> Result<bool, CoreError> {
            let written = quote(cx, under, value, QuoteMode::Folded)?;
            Ok(variables_named(cx, written, under)?
                .iter()
                .any(|ix| *ix < count))
        };
        let mut premises = Vec::with_capacity(binders.len());
        for binder in &binders {
            if names_a_parameter(cx, &binder.ty)? {
                return Ok(());
            }
            let Some(premise) = self.read_prop(cx, &binder.ty)? else {
                return Ok(());
            };
            // Each premise is of the integer sort and says facts that are
            // not strict, which are the guards, before an atom is made: a
            // type that is no guarded fact makes none.
            if premise.nots != 0
                || !matches!(
                    premise.prop,
                    Prop::Le(..)
                        | Prop::Lt(..)
                        | Prop::IntLe(..)
                        | Prop::IntLt(..)
                        | Prop::Eq(..)
                        | Prop::IntEq(..)
                )
            {
                return Ok(());
            }
            premises.push(premise);
        }
        if names_a_parameter(cx, &result)? {
            return Ok(());
        }
        let Some(result) = self.read_prop(cx, &result)? else {
            return Ok(());
        };
        if result.nots != 0
            || matches!(
                result.prop,
                Prop::PartLe(..)
                    | Prop::PartLt(..)
                    | Prop::PartEq(..)
                    | Prop::RatLe(..)
                    | Prop::RatLt(..)
                    | Prop::RatEq(..)
            )
        {
            return Ok(());
        }
        let mut guards = Vec::with_capacity(premises.len());
        for premise in &premises {
            guards.push(self.prop_form(cx, premise)?);
        }
        let result = self.prop_form(cx, &result)?;
        self.sources.push(Read {
            from: From::Hypothesis(from),
            form: SourceForm::Guarded(guards, result),
        });
        Ok(())
    }

    /// The proposition a type states, or `None` when it is not of a goal form.
    /// Its head is read as [`goal_head`] reads it, before each step of
    /// computing it (`lang.md` 3.1).
    fn read_prop(
        &mut self,
        cx: &mut Cx<'r>,
        ty: &Value<'r>,
    ) -> Result<Option<ReadProp<'r>>, CoreError> {
        // `Not(Not(P))` is read as `P`: every proposition read here is
        // decidable, so the two say the same (`lang.md` 3.1). The reading
        // writes each `Not`, so that it converts with its source.
        let mut nots = 0u32;
        let mut inner = goal_head(cx, ty)?;
        for _ in 0..MAX_DEPTH {
            let GoalHead::Not(only) = inner else {
                break;
            };
            nots += 1;
            inner = goal_head(cx, &only)?;
        }
        let prop = match inner {
            GoalHead::Order(order, left, right) => match order {
                Order::NaturalLessOrEqual => Prop::Le(left, right),
                Order::NaturalLess => Prop::Lt(left, right),
                Order::IntegerLessOrEqual => Prop::IntLe(left, right),
                Order::IntegerLess => Prop::IntLt(left, right),
                Order::PartLessOrEqual => Prop::PartLe(left, right),
                Order::PartLess => Prop::PartLt(left, right),
                Order::RationalLessOrEqual => Prop::RatLe(left, right),
                Order::RationalLess => Prop::RatLt(left, right),
            },
            GoalHead::Computed(Value::TypeCon(id, args, ..))
                if self.builtins.type_con(Known::PreludeEqual) == Some(id) =>
            {
                let [ty, left, right] = args.as_ref() else {
                    return Ok(None);
                };
                let (left, right) = (*left, *right);
                if is_nat(cx, &self.builtins, ty)? {
                    Prop::Eq(left, right)
                } else if is_int(cx, &self.builtins, ty)? {
                    Prop::IntEq(left, right)
                } else if is_part(cx, &self.builtins, ty)? {
                    Prop::PartEq(left, right)
                } else if is_rational(cx, &self.builtins, ty)? {
                    Prop::RatEq(left, right)
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(ReadProp { prop, nots }))
    }

    /// The reading of a proposition: its head on the readings of its two
    /// sides, the left one read first, inside each `Not` the source wrote.
    fn prop_form(&mut self, cx: &mut Cx<'r>, read: &ReadProp<'r>) -> Result<u32, CoreError> {
        let order =
            |known: Known, this: &Self| this.builtins.global(known).ok_or(CoreError::Malformed);
        let mut node = match &read.prop {
            Prop::Le(a, b) => {
                let (a, b) = (self.term(cx, a)?, self.term(cx, b)?);
                let head = order(Known::PreludeNaturalLessOrEqual, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::Lt(a, b) => {
                let (a, b) = (self.term(cx, a)?, self.term(cx, b)?);
                let head = order(Known::PreludeNaturalLess, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::IntLe(a, b) => {
                let (a, b) = (self.int_term(cx, a)?, self.int_term(cx, b)?);
                let head = order(Known::PreludeIntegerLessOrEqual, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::IntLt(a, b) => {
                let (a, b) = (self.int_term(cx, a)?, self.int_term(cx, b)?);
                let head = order(Known::PreludeIntegerLess, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::PartLe(a, b) => {
                let (a, b) = (self.part_term(cx, a)?, self.part_term(cx, b)?);
                let head = order(Known::MemoryPartLessOrEqual, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::PartLt(a, b) => {
                let (a, b) = (self.part_term(cx, a)?, self.part_term(cx, b)?);
                let head = order(Known::MemoryPartLess, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::Eq(a, b) => {
                let (a, b) = (self.term(cx, a)?, self.term(cx, b)?);
                self.node(Node::Equal(Sort::Natural, a, b))
            }
            Prop::IntEq(a, b) => {
                let (a, b) = (self.int_term(cx, a)?, self.int_term(cx, b)?);
                self.node(Node::Equal(Sort::Integer, a, b))
            }
            Prop::PartEq(a, b) => {
                let (a, b) = (self.part_term(cx, a)?, self.part_term(cx, b)?);
                self.node(Node::Equal(Sort::Part, a, b))
            }
            Prop::RatLe(a, b) => {
                let (a, b) = (self.rational_term(cx, a)?, self.rational_term(cx, b)?);
                let head = order(Known::RationalsRationalLessOrEqual, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::RatLt(a, b) => {
                let (a, b) = (self.rational_term(cx, a)?, self.rational_term(cx, b)?);
                let head = order(Known::RationalsRationalLess, self)?;
                self.node(Node::Global(head, vec![a, b]))
            }
            Prop::RatEq(a, b) => {
                let (a, b) = (self.rational_term(cx, a)?, self.rational_term(cx, b)?);
                self.node(Node::Equal(Sort::Rational, a, b))
            }
        };
        if read.nots > 0 {
            let not = self
                .builtins
                .global(Known::PreludeNot)
                .ok_or(CoreError::Malformed)?;
            for _ in 0..read.nots {
                node = self.node(Node::Global(not, vec![node]));
            }
        }
        Ok(node)
    }

    /// Adds a node and gives its number.
    fn node(&mut self, node: Node) -> u32 {
        let at = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.nodes.push(node);
        at
    }

    /// A call of a global the table names, as a node.
    fn call(&mut self, known: Known, args: Vec<u32>) -> Result<u32, CoreError> {
        let head = self.builtins.global(known).ok_or(CoreError::Malformed)?;
        Ok(self.node(Node::Global(head, args)))
    }

    /// A constructor the table names, as a node.
    fn ctor(&mut self, known: Known, args: Vec<u32>) -> Result<u32, CoreError> {
        let head = self.builtins.ctor(known).ok_or(CoreError::Malformed)?;
        Ok(self.node(Node::Ctor(head, args)))
    }

    /// A closed number, as a node.
    fn nat(&mut self, number: BigUint) -> u32 {
        self.node(Node::Nat(number))
    }

    /// A closed integer, as a node: `.NonNegative(n)` or `.Negative(p)`.
    fn int(&mut self, number: &BigInt) -> Result<u32, CoreError> {
        if *number >= BigInt::ZERO {
            let n = self.nat(number.magnitude().clone());
            return self.ctor(Known::PreludeIntegerNonNegative, vec![n]);
        }
        let p = self.nat(number.magnitude() - BigUint::from(1u8));
        self.ctor(Known::PreludeIntegerNegative, vec![p])
    }

    /// A term of type `Natural` as a reading.
    fn term(&mut self, cx: &mut Cx<'r>, value: &Value<'r>) -> Result<u32, CoreError> {
        self.walk(cx, Job::Read(*value))
    }

    /// A term of type `Integer` as a reading (`lang.md` 3.1).
    fn int_term(&mut self, cx: &mut Cx<'r>, value: &Value<'r>) -> Result<u32, CoreError> {
        self.walk(cx, Job::ReadInt(*value))
    }

    /// The one walk over terms of both types: a term of type `Integer` holds
    /// terms of type `Natural`, as `.NonNegative(n)` does, and the other way
    /// round, as `modulo(x, m)` does. The walk is a stack and not a
    /// recursion, so a term nested deeper than the checker allows gives
    /// `CoreError::TooDeep` and never runs the machine out of stack.
    fn walk(&mut self, cx: &mut Cx<'r>, first: Job<'r>) -> Result<u32, CoreError> {
        let mut jobs = vec![first];
        let mut done: Vec<u32> = Vec::new();
        let pop = |done: &mut Vec<u32>| done.pop().ok_or(CoreError::Malformed);
        while let Some(job) = jobs.pop() {
            if jobs.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
            match job {
                Job::Read(value) => match shape_of(cx, &self.builtins, &value)? {
                    Shape::Number(number) => {
                        let node = self.nat(number);
                        done.push(node);
                    }
                    // A chain of `.Successor` is one constant added, read in a
                    // loop: a closed length of a long list is a chain as
                    // long as the list. `natural_sum` counts down its first
                    // operand, so `natural_sum(k, t)` computes to the chain.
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
                        jobs.push(Job::Call(Known::PreludeNaturalSum, 2));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Sub(left, right) => {
                        jobs.push(Job::Made(Made::Truncated, value, vec![left, right], None));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Exact(left, right, fits) => {
                        jobs.push(Job::Made(
                            Made::Difference,
                            value,
                            vec![left, right],
                            Some(fits),
                        ));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Half(inner) => {
                        jobs.push(Job::Made(Made::Half, value, vec![inner], None));
                        jobs.push(Job::Read(inner));
                    }
                    Shape::Scaled(by, inner, side) => {
                        jobs.push(Job::Scaled(by, side));
                        jobs.push(Job::Read(inner));
                    }
                    Shape::Product(left, right) => {
                        jobs.push(Job::Product(
                            Known::PreludeNaturalProduct,
                            Sort::Natural,
                            value,
                        ));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    Shape::Div(call, of, by) => {
                        let k = Value::Nat(cx.region().nat(by.clone()));
                        jobs.push(Job::Made(Made::Quotient, call, vec![of, k], None));
                        jobs.push(Job::Number(by));
                        jobs.push(Job::Read(of));
                    }
                    Shape::Rem(call, of, by) => {
                        let k = Value::Nat(cx.region().nat(by.clone()));
                        jobs.push(Job::Made(Made::Remainder(0), call, vec![of, k], None));
                        jobs.push(Job::Number(by));
                        jobs.push(Job::Read(of));
                    }
                    Shape::DivBy(call, of, by) => {
                        jobs.push(Job::Made(Made::Quotient, call, vec![of, by], None));
                        jobs.push(Job::Read(by));
                        jobs.push(Job::Read(of));
                    }
                    Shape::RemBy(call, of, by) => {
                        jobs.push(Job::Made(Made::Remainder(0), call, vec![of, by], None));
                        jobs.push(Job::Read(by));
                        jobs.push(Job::Read(of));
                    }
                    Shape::IntMod(call, of, by) => {
                        let m = Value::Nat(cx.region().nat(by.clone()));
                        jobs.push(Job::Made(Made::Modulo(0), call, vec![of, m], None));
                        jobs.push(Job::Number(by));
                        jobs.push(Job::ReadInt(of));
                    }
                    Shape::Extreme(call, left, right, larger) => {
                        let rule = if larger { Made::Maximum } else { Made::Minimum };
                        jobs.push(Job::Made(rule, call, vec![left, right], None));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    // The size of an array is its length times the size of
                    // one cell, as its layout computes it (`lang.md` 3.1,
                    // section 5).
                    Shape::Sized(elem, length) => {
                        let call = value;
                        let size = self
                            .builtins
                            .global(Known::MemorySize)
                            .ok_or(CoreError::Malformed)?;
                        let of_one = apply_at(
                            cx,
                            crate::make::global_value(cx, size)?,
                            cx.region().run([elem]),
                            0,
                        )?;
                        jobs.push(Job::Product(
                            Known::PreludeNaturalProduct,
                            Sort::Natural,
                            call,
                        ));
                        jobs.push(Job::Read(of_one));
                        jobs.push(Job::Read(length));
                    }
                    // A call a rule of computation reads is read as what the
                    // rule gives, and read again (`lang.md` 1.5, 3.1).
                    Shape::Atom(atom) => match self.depth_bounds(cx, &atom)? {
                        // `depth(P)` is the largest bound `P` reaches, and
                        // `0` where it reaches none (`lang.md` 3.6).
                        Some((of, bounds)) => {
                            jobs.push(Job::Depth(atom, of, bounds.clone()));
                            for bound in bounds.into_iter().rev() {
                                jobs.push(Job::Read(bound));
                            }
                        }
                        // A call a rule of computation reads is read as what
                        // the rule gives, and read again (`lang.md` 1.5, 3.1).
                        None => {
                            match crate::conv::read_by_rule(cx, self.levels, self.depth, &atom)? {
                                Some(read) => jobs.push(Job::Read(read)),
                                None => {
                                    let node = self.atom(cx, Kind::Atom, atom, Sort::Natural)?;
                                    done.push(node);
                                }
                            }
                        }
                    },
                },
                Job::ReadInt(value) => match int_shape(cx, &self.builtins, &value)? {
                    IntShape::NonNeg(inner) => {
                        jobs.push(Job::Ctor(Known::PreludeIntegerNonNegative));
                        jobs.push(Job::Read(inner));
                    }
                    IntShape::Neg(pred) => {
                        jobs.push(Job::Ctor(Known::PreludeIntegerNegative));
                        jobs.push(Job::Read(pred));
                    }
                    IntShape::Diff(left, right) => {
                        jobs.push(Job::Call(Known::PreludeSignedDifference, 2));
                        jobs.push(Job::Read(right));
                        jobs.push(Job::Read(left));
                    }
                    IntShape::Add(left, right) => {
                        jobs.push(Job::Call(Known::PreludeIntegerSum, 2));
                        jobs.push(Job::ReadInt(right));
                        jobs.push(Job::ReadInt(left));
                    }
                    IntShape::Negated(inner) => {
                        jobs.push(Job::Call(Known::PreludeIntegerNegation, 1));
                        jobs.push(Job::ReadInt(inner));
                    }
                    IntShape::Scaled(by, inner, side) => {
                        jobs.push(Job::IntScaled(by, side));
                        jobs.push(Job::ReadInt(inner));
                    }
                    IntShape::Product(left, right) => {
                        jobs.push(Job::Product(
                            Known::PreludeIntegerProduct,
                            Sort::Integer,
                            value,
                        ));
                        jobs.push(Job::ReadInt(right));
                        jobs.push(Job::ReadInt(left));
                    }
                    IntShape::Floor(call, of, by) => {
                        let m = Value::Nat(cx.region().nat(by.clone()));
                        jobs.push(Job::Made(Made::Floored, call, vec![of, m], None));
                        jobs.push(Job::Number(by));
                        jobs.push(Job::ReadInt(of));
                    }
                    IntShape::Div(call, of, by) => {
                        let k = int_value(cx, &self.builtins, &by)?;
                        jobs.push(Job::Made(Made::Towards, call, vec![of, k], None));
                        jobs.push(Job::IntNumber(by));
                        jobs.push(Job::ReadInt(of));
                    }
                    IntShape::Rem(call, of, by) => {
                        let k = int_value(cx, &self.builtins, &by)?;
                        jobs.push(Job::Made(
                            Made::TowardsRemainder(0),
                            call,
                            vec![of, k],
                            None,
                        ));
                        jobs.push(Job::IntNumber(by));
                        jobs.push(Job::ReadInt(of));
                    }
                    IntShape::Extreme(call, left, right, larger) => {
                        let rule = if larger {
                            Made::IntMaximum
                        } else {
                            Made::IntMinimum
                        };
                        jobs.push(Job::Made(rule, call, vec![left, right], None));
                        jobs.push(Job::ReadInt(right));
                        jobs.push(Job::ReadInt(left));
                    }
                    IntShape::Atom(atom) => {
                        match crate::conv::read_by_rule(cx, self.levels, self.depth, &atom)? {
                            Some(read) => jobs.push(Job::ReadInt(read)),
                            None => {
                                let node = self.atom(cx, Kind::Int, atom, Sort::Integer)?;
                                done.push(node);
                            }
                        }
                    }
                },
                Job::Number(number) => {
                    let node = self.nat(number);
                    done.push(node);
                }
                Job::IntNumber(number) => {
                    let node = self.int(&number)?;
                    done.push(node);
                }
                Job::Succ(count) => {
                    let mut node = pop(&mut done)?;
                    if self.builtins.global(Known::PreludeNaturalSum).is_some() {
                        let k = self.nat(BigUint::from(count));
                        node = self.call(Known::PreludeNaturalSum, vec![k, node])?;
                    } else {
                        // Without `natural_sum` the chain is written as it
                        // stands.
                        for _ in 0..count {
                            node = self.ctor(Known::PreludeNaturalSuccessor, vec![node])?;
                        }
                    }
                    done.push(node);
                }
                Job::Call(known, arity) => {
                    let at = done.len().checked_sub(arity).ok_or(CoreError::Malformed)?;
                    let args = done.split_off(at);
                    let node = self.call(known, args)?;
                    done.push(node);
                }
                Job::Ctor(known) => {
                    let inner = pop(&mut done)?;
                    let node = self.ctor(known, vec![inner])?;
                    done.push(node);
                }
                Job::Scaled(by, side) => {
                    let inner = pop(&mut done)?;
                    let node = match side {
                        Side::Same => inner,
                        Side::Left => {
                            let k = self.nat(by);
                            self.call(Known::PreludeNaturalProduct, vec![k, inner])?
                        }
                        Side::Right => {
                            let k = self.nat(by);
                            self.call(Known::PreludeNaturalProduct, vec![inner, k])?
                        }
                    };
                    done.push(node);
                }
                Job::IntScaled(by, side) => {
                    let inner = pop(&mut done)?;
                    let node = match side {
                        Side::Same => inner,
                        Side::Left => {
                            let k = self.int(&by)?;
                            self.call(Known::PreludeIntegerProduct, vec![k, inner])?
                        }
                        Side::Right => {
                            let k = self.int(&by)?;
                            self.call(Known::PreludeIntegerProduct, vec![inner, k])?
                        }
                    };
                    done.push(node);
                }
                Job::Product(known, sort, call) => {
                    let right = pop(&mut done)?;
                    let left = pop(&mut done)?;
                    self.monomials(cx, (left, right), sort, call)?;
                    let node = self.call(known, vec![left, right])?;
                    done.push(node);
                }
                Job::Depth(call, of, bounds) => {
                    let at = done
                        .len()
                        .checked_sub(bounds.len())
                        .ok_or(CoreError::Malformed)?;
                    let read = done.split_off(at);
                    let node = self.depth_atom(cx, call, of, (bounds, read))?;
                    done.push(node);
                }
                Job::Made(rule, call, args, proof) => {
                    let at = done
                        .len()
                        .checked_sub(args.len())
                        .ok_or(CoreError::Malformed)?;
                    let read = done.split_off(at);
                    let node = self.made(cx, rule, call, (args, read), proof)?;
                    done.push(node);
                }
            }
        }
        let read = pop(&mut done)?;
        if !done.is_empty() {
            return Err(CoreError::Malformed);
        }
        Ok(read)
    }

    /// The node of the atom a rule makes of `call`, with `args` its
    /// arguments compared and `read` their readings. A remainder is made
    /// with its quotient, which it names (`lang.md` 3.1).
    fn made(
        &mut self,
        cx: &mut Cx<'r>,
        rule: Made,
        call: Value<'r>,
        (args, read): (Vec<Value<'r>>, Vec<u32>),
        proof: Option<Value<'r>>,
    ) -> Result<u32, CoreError> {
        let quotient = match rule {
            Made::Remainder(_) => Some(Made::Quotient),
            Made::Modulo(_) => Some(Made::Floored),
            Made::TowardsRemainder(_) => Some(Made::Towards),
            _ => None,
        };
        let rule = match quotient {
            // The quotient of the same arguments, named as a quotient is.
            Some(of) => {
                let quotient_call = self.quotient_call(cx, of, &args)?;
                let (at, fresh) =
                    self.name_made(cx, of, quotient_call, &args, read.clone(), None)?;
                if fresh && of == Made::Quotient {
                    self.divisor_products(cx, &read, at, quotient_call)?;
                }
                match rule {
                    Made::Remainder(_) => Made::Remainder(at),
                    Made::Modulo(_) => Made::Modulo(at),
                    _ => Made::TowardsRemainder(at),
                }
            }
            None => rule,
        };
        let (at, fresh) = self.name_made(cx, rule, call, &args, read.clone(), proof)?;
        if fresh && rule == Made::Quotient {
            self.divisor_products(cx, &read, at, call)?;
        }
        Ok(self.node(Node::Atom(at)))
    }

    /// The products of the divisor with the quotient `at` makes, in the
    /// table: the facts of a quotient by a term that is not a literal name
    /// them. A literal divisor makes none.
    fn divisor_products(
        &mut self,
        cx: &mut Cx<'r>,
        read: &[u32],
        at: u32,
        call: Value<'r>,
    ) -> Result<(), CoreError> {
        let Some(&by) = read.get(1) else {
            return Err(CoreError::Malformed);
        };
        let quotient = self.node(Node::Atom(at));
        self.monomials(cx, (by, quotient), Sort::Natural, call)
    }

    /// The atom of `call`, a `depth(P)` with `of` its `P`, whose bounds are
    /// `bounds`, read as `read`: the largest of them is a chain of
    /// `natural_maximum` over the bounds in their order, each link a made
    /// atom, and the depth is a made atom whose arguments are that largest
    /// and the bounds (`lang.md` 3.6).
    fn depth_atom(
        &mut self,
        cx: &mut Cx<'r>,
        call: Value<'r>,
        of: Value<'r>,
        (bounds, read): (Vec<Value<'r>>, Vec<u32>),
    ) -> Result<u32, CoreError> {
        let largest = match (bounds.split_first(), read.split_first()) {
            (Some((first, rest)), Some((&first_read, rest_read))) => {
                let maximum = self
                    .builtins
                    .global(Known::PreludeNaturalMaximum)
                    .ok_or(CoreError::Malformed)?;
                let (mut value, mut node) = (*first, first_read);
                for (bound, &bound_read) in rest.iter().zip(rest_read) {
                    let args = vec![value, *bound];
                    let fun = crate::make::global_value(cx, maximum)?;
                    let made = apply_at(cx, fun, cx.region().run(args.iter().copied()), 0)?;
                    let (at, _) = self.name_made(
                        cx,
                        Made::Maximum,
                        made,
                        &args,
                        vec![node, bound_read],
                        None,
                    )?;
                    value = made;
                    node = self.node(Node::Atom(at));
                }
                node
            }
            _ => self.nat(BigUint::ZERO),
        };
        let proof = of;
        let mut args = Vec::with_capacity(read.len() + 1);
        args.push(largest);
        args.extend(read);
        let (at, _) = self.name_made(cx, Made::Depth, call, &[call], args, Some(proof))?;
        Ok(self.node(Node::Atom(at)))
    }

    /// The bounds a `depth(P)` is the largest of, read off `P` as `lang.md`
    /// 3.6 computes them, in the order the type gives, with `P`. `None`
    /// where the value is no call of `depth`, and where `depth(P)` is an
    /// atom: `P` is a part that nothing computes, or a bound is a binder
    /// inside `P`.
    fn depth_bounds(
        &mut self,
        cx: &mut Cx<'r>,
        value: &Value<'r>,
    ) -> Result<Option<(Value<'r>, Vec<Value<'r>>)>, CoreError> {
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
        Ok(Some((
            of,
            found.into_iter().map(|reach| reach.bound).collect(),
        )))
    }

    /// The call of the quotient `rule` on `args`, as a value.
    fn quotient_call(
        &self,
        cx: &Cx<'r>,
        rule: Made,
        args: &[Value<'r>],
    ) -> Result<Value<'r>, CoreError> {
        let head =
            lus_kernel::read_form::made_head(&self.builtins, rule).ok_or(CoreError::Malformed)?;
        let fun = crate::make::global_value(cx, head)?;
        apply_at(cx, fun, cx.region().run(args.iter().copied()), 0)
    }

    /// The atom a rule makes, named as [`Translation::name`] names an atom:
    /// one already made of the same rule with convertible arguments is that
    /// one.
    fn name_made(
        &mut self,
        cx: &mut Cx<'r>,
        rule: Made,
        call: Value<'r>,
        args: &[Value<'r>],
        read: Vec<u32>,
        proof: Option<Value<'r>>,
    ) -> Result<(u32, bool), CoreError> {
        let kind = Kind::of_made(rule);
        let (at, fresh) = self.name(cx, kind, args, call)?;
        if fresh {
            self.push_atom(Draft::Made {
                rule,
                args: read,
                proof,
            })?;
        }
        Ok((at, fresh))
    }

    /// The node of an atom that is a term, of sort `sort`.
    fn atom(
        &mut self,
        cx: &mut Cx<'r>,
        kind: Kind,
        value: Value<'r>,
        sort: Sort,
    ) -> Result<u32, CoreError> {
        let args = vec![value];
        let (at, fresh) = self.name(cx, kind, &args, value)?;
        if fresh {
            self.push_atom(Draft::Term { value, sort })?;
        }
        Ok(self.node(Node::Atom(at)))
    }

    /// Enters the format's side of the atom just named.
    fn push_atom(&mut self, draft: Draft<'r>) -> Result<(), CoreError> {
        let atom = match &draft {
            Draft::Term { sort, .. } => Atom::Term {
                term: TermId::new(0),
                sort: *sort,
            },
            Draft::Made { rule, .. } => Atom::Made {
                rule: *rule,
                args: Vec::new(),
                proof: None,
            },
            Draft::Product(factors) => Atom::Product(factors.clone()),
        };
        self.table.push(&atom).ok_or(CoreError::Malformed)?;
        let made = matches!(draft, Draft::Made { .. });
        self.atoms.push(draft);
        // What a rule says of the unknown it makes is stated where it is
        // made, before the facts of what is being read.
        if made {
            let at = count(self.atoms.len() - 1)?;
            self.sources.push(Read {
                from: From::Defines,
                form: SourceForm::Defines(at),
            });
        }
        Ok(())
    }

    /// A term of type `Rational` as a reading (`lang.md` 3.1): its
    /// constructors, around the reading of a part, and `rational_sum`,
    /// `rational_difference`, `rational_negation` and `rational_product`.
    /// Anything else is an atom of the rational sort, of either sign.
    fn rational_term(&mut self, cx: &mut Cx<'r>, value: &Value<'r>) -> Result<u32, CoreError> {
        let mut jobs = vec![RationalJob::Read(*value)];
        let mut done: Vec<u32> = Vec::new();
        let pop = |done: &mut Vec<u32>| done.pop().ok_or(CoreError::Malformed);
        while let Some(job) = jobs.pop() {
            if jobs.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
            match job {
                RationalJob::Read(value) => match rational_shape(cx, &self.builtins, &value)? {
                    RationalShape::Zero => {
                        let node = self.ctor(Known::RationalsRationalZero, Vec::new())?;
                        done.push(node);
                    }
                    RationalShape::Signed(known, part) => {
                        let part = self.part_term(cx, &part)?;
                        let node = self.ctor(known, vec![part])?;
                        done.push(node);
                    }
                    RationalShape::Call(known, args) => {
                        jobs.push(RationalJob::Call(known, args.len()));
                        for arg in args.into_iter().rev() {
                            jobs.push(RationalJob::Read(arg));
                        }
                    }
                    RationalShape::Product(left, right) => {
                        jobs.push(RationalJob::Product(value));
                        jobs.push(RationalJob::Read(right));
                        jobs.push(RationalJob::Read(left));
                    }
                    RationalShape::Atom(atom) => {
                        match crate::conv::read_by_rule(cx, self.levels, self.depth, &atom)? {
                            Some(read) => jobs.push(RationalJob::Read(read)),
                            None => {
                                let node = self.atom(cx, Kind::Rational, atom, Sort::Rational)?;
                                done.push(node);
                            }
                        }
                    }
                },
                RationalJob::Call(known, arity) => {
                    let at = done.len().checked_sub(arity).ok_or(CoreError::Malformed)?;
                    let args = done.split_off(at);
                    let node = self.call(known, args)?;
                    done.push(node);
                }
                RationalJob::Product(call) => {
                    let right = pop(&mut done)?;
                    let left = pop(&mut done)?;
                    self.monomials(cx, (left, right), Sort::Rational, call)?;
                    let node = self.call(Known::RationalsRationalProduct, vec![left, right])?;
                    done.push(node);
                }
            }
        }
        let read = pop(&mut done)?;
        if !done.is_empty() {
            return Err(CoreError::Malformed);
        }
        Ok(read)
    }

    /// A term of type `Part` as a reading (`lang.md` 3.1).
    fn part_term(&mut self, cx: &mut Cx<'r>, value: &Value<'r>) -> Result<u32, CoreError> {
        let mut jobs = vec![PartJob::Read(*value)];
        let mut done: Vec<u32> = Vec::new();
        let pop = |done: &mut Vec<u32>| done.pop().ok_or(CoreError::Malformed);
        while let Some(job) = jobs.pop() {
            if jobs.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
            match job {
                PartJob::Read(value) => match part_shape(cx, &self.builtins, &value)? {
                    PartShape::Literal(part) => {
                        let top = part.numerator().magnitude().clone();
                        let bottom = part.denominator().clone();
                        let node = self.node(Node::Part(top, bottom));
                        done.push(node);
                    }
                    PartShape::Sum(left, right) => {
                        jobs.push(PartJob::Call(Known::MemoryPartSum, 2));
                        jobs.push(PartJob::Read(right));
                        jobs.push(PartJob::Read(left));
                    }
                    PartShape::Half(inner) => {
                        jobs.push(PartJob::Call(Known::MemoryPartHalf, 1));
                        jobs.push(PartJob::Read(inner));
                    }
                    PartShape::Product(left, right) => {
                        jobs.push(PartJob::Product(value));
                        jobs.push(PartJob::Read(right));
                        jobs.push(PartJob::Read(left));
                    }
                    // As a term of type `Natural` is: read through its
                    // definition where conversion reduces it (`lang.md` 3.1).
                    PartShape::Atom(atom) => {
                        match crate::conv::read_by_rule(cx, self.levels, self.depth, &atom)? {
                            Some(read) => jobs.push(PartJob::Read(read)),
                            None => {
                                let node = self.atom(cx, Kind::Part, atom, Sort::Part)?;
                                done.push(node);
                            }
                        }
                    }
                },
                PartJob::Call(known, arity) => {
                    let at = done.len().checked_sub(arity).ok_or(CoreError::Malformed)?;
                    let args = done.split_off(at);
                    let node = self.call(known, args)?;
                    done.push(node);
                }
                PartJob::Product(call) => {
                    let right = pop(&mut done)?;
                    let left = pop(&mut done)?;
                    self.monomials(cx, (left, right), Sort::Part, call)?;
                    let node = self.call(Known::MemoryPartProduct, vec![left, right])?;
                    done.push(node);
                }
            }
        }
        let read = pop(&mut done)?;
        if !done.is_empty() {
            return Err(CoreError::Malformed);
        }
        Ok(read)
    }

    /// Adds to the table each product of unknowns that the product of the
    /// readings `left` and `right` names (`lang.md` 3.1), each standing for
    /// `call`, the product whose reading made it, in a counterexample.
    fn monomials(
        &mut self,
        cx: &mut Cx<'r>,
        (left, right): (u32, u32),
        sort: Sort,
        call: Value<'r>,
    ) -> Result<(), CoreError> {
        let atoms = self.atoms.len();
        let place: Vec<Option<u32>> = (0..atoms)
            .map(|at| Some(count(at).unwrap_or(u32::MAX)))
            .collect();
        let mut writer = Writer::new(atoms);
        let left = writer.node(cx, &self.nodes, &place, left)?;
        let right = writer.node(cx, &self.nodes, &place, right)?;
        let builtins = self.builtins;
        let missing = {
            let reader = lus_kernel::read_form::Reader::new(cx.store(), &builtins, &self.table);
            let (Some(left), Some(right)) = (
                reader.number(left, sort, atoms),
                reader.number(right, sort, atoms),
            ) else {
                return Err(CoreError::Malformed);
            };
            self.table.missing_monomials(&left, &right)
        };
        for factors in missing {
            self.named.push(Named {
                kind: Kind::Product,
                args: Vec::new(),
                value: call,
                prints: [None; 2],
            });
            self.push_atom(Draft::Product(factors))?;
        }
        Ok(())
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

    /// The atom for this value, and whether it is a new one. An atom whose
    /// arguments are convertible to those of one already named is that same
    /// atom (`lang.md` 3.1). A new one is entered in `named`; the caller
    /// enters its side of the format.
    fn name(
        &mut self,
        cx: &mut Cx<'r>,
        kind: Kind,
        args: &[Value<'r>],
        value: Value<'r>,
    ) -> Result<(u32, bool), CoreError> {
        let prints = prints_of(cx, args);
        if let Some(at) = self.named_before(cx, kind, args, &prints)? {
            return Ok((count(at)?, false));
        }
        let at = self.named.len();
        self.named.push(Named {
            kind,
            args: args.to_vec(),
            value,
            prints,
        });
        self.know(at);
        Ok((count(at)?, true))
    }

    /// The first atom of this kind whose arguments are convertible to
    /// `arguments`. Arguments that are the very values of one named before are
    /// found by their identities; only a list the table does not hold is
    /// compared with each atom before it, and only where `prints` does not
    /// tell the two apart.
    ///
    /// # Cost
    ///
    /// One hash where the table finds the arguments. Otherwise a look at the
    /// prints of each atom of the same kind and length, and one conversion
    /// of the arguments with those of each one the prints do not tell apart.
    fn named_before(
        &mut self,
        cx: &mut Cx<'r>,
        kind: Kind,
        args: &[Value<'r>],
        prints: &Prints,
    ) -> Result<Option<usize>, CoreError> {
        if let Some(key) = identities(args)
            && let Some(at) = self.by_identity.get(&(kind, key))
        {
            return Ok(Some(*at));
        }
        for at in 0..self.named.len() {
            let Some(named) = self.named.get(at) else {
                break;
            };
            if named.kind != kind || named.args.len() != args.len() || args.is_empty() {
                continue;
            }
            if prints_apart(prints, &named.prints) {
                continue;
            }
            let theirs = named.args.clone();
            Decisions::one(&cx.decisions().atoms_compared);
            if self.all_convertible(cx, args, &theirs)? {
                return Ok(Some(at));
            }
        }
        Ok(None)
    }

    /// Whether two values are the same with nothing solved (`lang.md` 3.1
    /// reads two convertible atoms as one).
    ///
    /// A comparison that cannot be made is read as "not the same", which only
    /// splits one atom in two: the problem then says less and is harder to
    /// refute, so a goal may be lost but none is invented. A comparison that
    /// runs past the depth of the checker is one that cannot be made: the
    /// atoms are terms the program wrote, and only their comparison is deep.
    fn convertible(
        &mut self,
        cx: &mut Cx<'r>,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<bool, CoreError> {
        match converts_unsolved(cx, self.levels, self.depth, left, right) {
            Err(CoreError::TooDeep) => Ok(false),
            answer => answer,
        }
    }

    /// The hypotheses `lang.md` 3.1 lists under "Built in", made for every
    /// atom that is an integer of a fixed-width type, and read: for each
    /// `natural(x)`, `unsigned_value_is_below_power_of_two(x)`; for each
    /// `integer(x)` of a signed `x`, `integer_range_low(x)` and
    /// `integer_range_high(x)`; and for each `integer(x)` of an unsigned `x`,
    /// `integer_natural(x)`. Each is the lemma of `fixed_integers.lus` applied
    /// to the keys and to `x`, and is numbered after the `given` hypotheses.
    /// Reading one may make atoms, the power of two of a width that is not
    /// closed among them; those are no integers of a fixed width.
    fn state_built_in(
        &mut self,
        cx: &mut Cx<'r>,
        hypotheses: &[(TermId, Value<'r>)],
    ) -> Result<Vec<(TermId, Value<'r>)>, CoreError> {
        let given = hypotheses.len();
        let mut made = Vec::new();
        let mut at = 0;
        while at < self.named.len() {
            let Some(named) = self.named.get(at).cloned() else {
                break;
            };
            at += 1;
            let lemmas = match named.kind {
                Kind::Atom => self.unsigned_bound(cx, &named.value)?,
                Kind::Int => self.integer_bounds(cx, &named.value)?,
                _ => Vec::new(),
            };
            for (term, ty) in lemmas {
                // A bound given already, as a hypothesis of a list read
                // again, is read where it was given.
                if hypotheses.iter().any(|(given, _)| *given == term) {
                    continue;
                }
                let number = count(given + made.len())?;
                made.push((term, ty));
                self.read_hypothesis(cx, &ty, number)?;
            }
        }
        Ok(made)
    }

    /// The bound of `value` when it is `natural(x)`, read in normal form: a
    /// definition whose body is `natural(x)` is `natural(x)` and is bounded
    /// like it.
    fn unsigned_bound(
        &mut self,
        cx: &mut Cx<'r>,
        value: &Value<'r>,
    ) -> Result<Vec<(TermId, Value<'r>)>, CoreError> {
        let forced = force_at(cx, *value, 0)?;
        let Some((id, args)) = forced.applied() else {
            return Ok(Vec::new());
        };
        if self.builtins.global(Known::FixedIntegersNatural) != Some(id) || args.len() != 2 {
            return Ok(Vec::new());
        }
        let args = args.to_vec();
        Ok(self
            .lemma(
                cx,
                Known::FixedIntegersUnsignedValueIsBelowPowerOfTwo,
                &args,
            )?
            .into_iter()
            .collect())
    }

    /// The bounds of `value` when it is `integer(x)`: the range of a signed
    /// type, or the value of an unsigned one.
    fn integer_bounds(
        &mut self,
        cx: &mut Cx<'r>,
        value: &Value<'r>,
    ) -> Result<Vec<(TermId, Value<'r>)>, CoreError> {
        let forced = force_at(cx, *value, 0)?;
        let Some((id, args)) = forced.applied() else {
            return Ok(Vec::new());
        };
        if self.builtins.global(Known::FixedIntegersInteger) != Some(id) {
            return Ok(Vec::new());
        }
        let [sign, width, of] = args else {
            return Ok(Vec::new());
        };
        let (sign, width, of) = (*sign, *width, *of);
        let mut found = Vec::new();
        match sign_at(cx, &sign, 0)? {
            Some(Sign::Signed) => {
                for known in [
                    Known::FixedIntegersIntegerRangeLow,
                    Known::FixedIntegersIntegerRangeHigh,
                ] {
                    found.extend(self.lemma(cx, known, &[sign, width, of])?);
                }
            }
            Some(Sign::Unsigned) => {
                found.extend(self.lemma(cx, Known::FixedIntegersIntegerNatural, &[width, of])?);
            }
            None => {}
        }
        Ok(found)
    }

    /// The lemma `known` applied to `args`, and its type there. `None` where
    /// the library does not declare it.
    fn lemma(
        &mut self,
        cx: &mut Cx<'r>,
        known: Known,
        args: &[Value<'r>],
    ) -> Result<Option<(TermId, Value<'r>)>, CoreError> {
        let Some(id) = self.builtins.global(known) else {
            return Ok(None);
        };
        let declared = cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
        let ty = eval_at(cx, &Env::empty(), declared, 0)?;
        let Value::Pi(closure, _) = force_at(cx, ty, 0)? else {
            return Ok(None);
        };
        if cx.store().telescope_len(closure.telescope) as usize != args.len() {
            return Ok(None);
        }
        let result = close_body(cx, &closure, args, 0)?;
        let mut written = Vec::with_capacity(args.len());
        for arg in args {
            written.push(quote(cx, self.depth, arg, QuoteMode::Folded)?);
        }
        let head = crate::make::add_global(cx, id, Origin::CHECKER);
        let term = applied(cx, head, &written);
        Ok(Some((term, result)))
    }
}

/// A closed integer as a value: `.NonNegative(n)` or `.Negative(p)`.
fn int_value<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    number: &BigInt,
) -> Result<Value<'r>, CoreError> {
    let (ctor, n) = if *number >= BigInt::ZERO {
        (Known::PreludeIntegerNonNegative, number.magnitude().clone())
    } else {
        (
            Known::PreludeIntegerNegative,
            number.magnitude() - BigUint::from(1u8),
        )
    };
    let ctor = builtins.ctor(ctor).ok_or(CoreError::Malformed)?;
    let n = Value::Nat(cx.region().nat(n));
    Ok(crate::make::ctor_value(cx, ctor, cx.region().run([n])))
}

// ---- reading one term -------------------------------------------------------

/// Where the literal of a product by a literal stands.
#[derive(Clone, Copy, Debug)]
enum Side {
    /// On the left: `product(k, t)`.
    Left,
    /// On the right: `product(t, k)`.
    Right,
    /// There is no product: the term is the other one unchanged, as the
    /// remainder by zero is what it divides.
    Same,
}

/// One step of the walk over a term of type `Natural` or of type `Integer`.
enum Job<'r> {
    /// Read this value of type `Natural` and leave its reading.
    Read(Value<'r>),
    /// Read this value of type `Integer` and leave its reading.
    ReadInt(Value<'r>),
    /// Leave this closed number.
    Number(BigUint),
    /// Leave this closed integer.
    IntNumber(BigInt),
    /// Take one reading and add this many ones.
    Succ(u64),
    /// Take this many readings and leave the call of this global on them.
    Call(Known, usize),
    /// Take one reading and leave this constructor of `Integer` on it.
    Ctor(Known),
    /// Take one reading and leave its product by this number.
    Scaled(BigUint, Side),
    /// The same over `Integer`.
    IntScaled(BigInt, Side),
    /// Take two readings of this sort and leave the call of this product on
    /// them, with each product of unknowns it names in the table: the
    /// reading of this call.
    Product(Known, Sort, Value<'r>),
    /// Take the readings of the arguments of this call, compared as these
    /// values, and leave the atom the rule makes of it, with the proof it
    /// takes.
    Made(Made, Value<'r>, Vec<Value<'r>>, Option<Value<'r>>),
    /// Take the readings of these bounds of the type of this `depth` call,
    /// and leave the atom of the call.
    Depth(Value<'r>, Value<'r>, Vec<Value<'r>>),
}

/// One step of the walk over a term of type `Part`.
enum RationalJob<'r> {
    /// Read this value and leave its reading.
    Read(Value<'r>),
    /// Take this many readings and leave the call of this global on them.
    Call(Known, usize),
    /// Take two readings and leave their product, this call.
    Product(Value<'r>),
}

/// What a term of type `Rational` is, by the table of interpreted heads
/// (`lang.md` 3.1).
enum RationalShape<'r> {
    /// `.Zero`.
    Zero,
    /// `.Positive(p)` or `.Negative(p)`: the constructor and the part.
    Signed(Known, Value<'r>),
    /// `rational_sum`, `rational_difference` or `rational_negation` on these.
    Call(Known, Vec<Value<'r>>),
    /// `rational_product(x, y)`.
    Product(Value<'r>, Value<'r>),
    /// Anything else, which is one unknown of either sign.
    Atom(Value<'r>),
}

/// Which row of the table a term of type `Rational` falls in: its head as
/// written, and where none fits, the term computed one unfolding at a time,
/// as a term of type `Natural` is (`lang.md` 3.1).
fn rational_shape<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<RationalShape<'r>, CoreError> {
    let written = rational_shape_written(cx, builtins, value)?;
    let RationalShape::Atom(atom) = written else {
        return Ok(written);
    };
    let mut at = atom;
    for _ in 0..MAX_DEPTH {
        let Some(body) = one_step(cx, &at)? else {
            break;
        };
        match rational_shape_written(cx, builtins, &body)? {
            RationalShape::Atom(next) => at = next,
            found => return Ok(found),
        }
    }
    Ok(RationalShape::Atom(atom))
}

/// The row of the table of `Rational` a term falls in as it is written, or
/// an atom.
fn rational_shape_written<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<RationalShape<'r>, CoreError> {
    let folded = force_at_with(cx, *value, 0, Unfolding::No)?;
    if let Value::Ctor(id, args, ..) = &folded {
        let args: Vec<Value<'r>> = args.iter().copied().collect();
        for (known, signed) in [
            (Known::RationalsRationalPositive, true),
            (Known::RationalsRationalNegative, true),
            (Known::RationalsRationalZero, false),
        ] {
            if builtins.ctor(known) != Some(*id) {
                continue;
            }
            return Ok(match (signed, args.as_slice()) {
                (false, []) => RationalShape::Zero,
                (true, [part]) => RationalShape::Signed(known, *part),
                _ => RationalShape::Atom(folded),
            });
        }
    }
    if let Some((id, args)) = folded.applied() {
        for (known, arity) in [
            (Known::RationalsRationalSum, 2),
            (Known::RationalsRationalDifference, 2),
            (Known::RationalsRationalNegation, 1),
        ] {
            if builtins.global(known) == Some(id) && args.len() == arity {
                return Ok(RationalShape::Call(known, args.to_vec()));
            }
        }
        if builtins.global(Known::RationalsRationalProduct) == Some(id)
            && let [left, right] = args
        {
            return Ok(RationalShape::Product(*left, *right));
        }
    }
    Ok(RationalShape::Atom(folded))
}

enum PartJob<'r> {
    /// Read this value and leave its reading.
    Read(Value<'r>),
    /// Take this many readings and leave the call of this global on them.
    Call(Known, usize),
    /// Take two readings and leave their product, this call.
    Product(Value<'r>),
}

/// What a term of type `Part` is, by the table of interpreted heads
/// (`lang.md` 3.1).
enum PartShape<'r> {
    /// A literal, `1` or `m/n`.
    Literal(Rational),
    /// `part_sum(p, q)`.
    Sum(Value<'r>, Value<'r>),
    /// `part_half(p)`.
    Half(Value<'r>),
    /// `part_product(p, q)`.
    Product(Value<'r>, Value<'r>),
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
    let written = part_shape_written(cx, builtins, value)?;
    let PartShape::Atom(atom) = written else {
        return Ok(written);
    };
    // As a term of type `Natural` is, a term no row reads is computed one
    // unfolding at a time: `joins.join(1, q)` of a `joins` that is
    // `.Joins(part_sum, ..)` is `part_sum(1, q)` (`lang.md` 3.1).
    let mut at = atom;
    for _ in 0..MAX_DEPTH {
        let Some(body) = one_step(cx, &at)? else {
            break;
        };
        match part_shape_written(cx, builtins, &body)? {
            PartShape::Atom(next) => at = next,
            found => return Ok(found),
        }
    }
    Ok(PartShape::Atom(atom))
}

/// The row of the table of `Part` a term falls in as it is written, or an
/// atom.
fn part_shape_written<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<PartShape<'r>, CoreError> {
    let folded = force_at_with(cx, *value, 0, Unfolding::No)?;
    if let Some(part) = crate::part::value(cx, &folded, 0)? {
        return Ok(PartShape::Literal(part));
    }
    if let Some((id, args)) = folded.applied() {
        if builtins.global(Known::MemoryPartSum) == Some(id)
            && let [left, right] = args
        {
            return Ok(PartShape::Sum(*left, *right));
        }
        if builtins.global(Known::MemoryPartHalf) == Some(id)
            && let [only] = args
        {
            return Ok(PartShape::Half(*only));
        }
        if builtins.global(Known::MemoryPartProduct) == Some(id)
            && let [left, right] = args
        {
            return Ok(PartShape::Product(*left, *right));
        }
    }
    // The atom is kept as it was written, so that a counterexample shows the
    // name the source gave the part.
    Ok(PartShape::Atom(folded))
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
    /// `natural_difference(a, b, fits)`, which is `a - b` exactly: `fits`
    /// says `b <= a`.
    Exact(Value<'r>, Value<'r>, Value<'r>),
    /// `half(t)`.
    Half(Value<'r>),
    /// `size(Array(T, n))` whose `T` has no closed size: `T` and `n`.
    Sized(Value<'r>, Value<'r>),
    /// `natural_product(a, b)` of two terms that are not literals: their
    /// product, expanded (`lang.md` 3.1).
    Product(Value<'r>, Value<'r>),
    /// `natural_product` with a literal on one side: the literal and the other side.
    /// It is also what a term that is another term unchanged is read as.
    Scaled(BigUint, Value<'r>, Side),
    /// `natural_total_quotient(a, k)` by a literal above zero: the call, `a` and `k`.
    Div(Value<'r>, Value<'r>, BigUint),
    /// `natural_total_remainder(a, k)` by a literal above zero: the call, `a` and `k`.
    Rem(Value<'r>, Value<'r>, BigUint),
    /// `natural_total_quotient(a, n)` by a term that is not a literal: the
    /// call, `a` and `n`.
    DivBy(Value<'r>, Value<'r>, Value<'r>),
    /// `natural_total_remainder(a, n)` by a term that is not a literal.
    RemBy(Value<'r>, Value<'r>, Value<'r>),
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
    /// `integer_negation(x)`.
    Negated(Value<'r>),
    /// `integer_product(x, y)` of two terms that are not literals.
    Product(Value<'r>, Value<'r>),
    /// `integer_product` with a literal on one side: the literal, the other
    /// side and where the literal stands.
    Scaled(BigInt, Value<'r>, Side),
    /// `floored_quotient(x, m)` by a literal above zero: the call, `x` and `m`.
    Floor(Value<'r>, Value<'r>, BigUint),
    /// `integer_total_quotient(x, k)` by a literal that is not zero: the call, `x` and `k`.
    Div(Value<'r>, Value<'r>, BigInt),
    /// `integer_total_remainder(x, k)` by a literal that is not zero: the call, `x` and `k`.
    Rem(Value<'r>, Value<'r>, BigInt),
    /// `integer_maximum(x, y)`, with true, or `integer_minimum(x, y)`: the
    /// call, `x` and `y`.
    Extreme(Value<'r>, Value<'r>, Value<'r>, bool),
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
        if named.applied().is_none() {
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
    if let Some((id, _)) = value.applied()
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
        builtins.global(Known::PreludeNaturalDifference),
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
        builtins.global(Known::PreludeNaturalDifference),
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
    if let Some((id, _)) = folded.applied()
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
    if let Some((id, args)) = folded.applied() {
        if builtins.global(Known::PreludeNaturalSum) == Some(id)
            && let [left, right] = args
        {
            return Ok(Some(Shape::Add(*left, *right)));
        }
        if builtins.global(Known::PreludeTruncatedDifference) == Some(id)
            && let [left, right] = args
        {
            // A successor less a literal above zero computes, one successor
            // at a time, to what it is: `truncated_difference(.Successor(n),
            // 1)` is `n` (`lang.md` 3.1). It is read through its definition.
            if let Some(mut by) = closed_nat(cx, builtins, right)? {
                let mut of = *left;
                let mut peeled = false;
                while by > BigUint::ZERO {
                    let Value::Ctor(ctor, fields, ..) = force_at(cx, of, 0)? else {
                        break;
                    };
                    let ([inner], true) = (
                        fields.as_ref(),
                        builtins.ctor(Known::PreludeNaturalSuccessor) == Some(ctor),
                    ) else {
                        break;
                    };
                    of = *inner;
                    by -= 1u32;
                    peeled = true;
                }
                if peeled {
                    return Ok(Some(match by == BigUint::ZERO {
                        true => Shape::Scaled(BigUint::from(1u8), of, Side::Same),
                        false => Shape::Sub(of, Value::Nat(cx.region().nat(by))),
                    }));
                }
            }
            return Ok(Some(Shape::Sub(*left, *right)));
        }
        if builtins.global(Known::PreludeNaturalDifference) == Some(id)
            && let [left, right, fits] = args
        {
            // Of two closed numbers it is the number it computes to, and
            // states nothing: the proof is no number of the call.
            if let (Some(a), Some(b)) = (
                closed_nat(cx, builtins, left)?,
                closed_nat(cx, builtins, right)?,
            ) {
                return Ok(Some(Shape::Number(crate::nat::sub(&a, &b))));
            }
            return Ok(Some(Shape::Exact(*left, *right, *fits)));
        }
        if builtins.global(Known::PreludeHalf) == Some(id)
            && let [only] = args
        {
            return Ok(Some(Shape::Half(*only)));
        }
        // The smaller and the larger of two numbers are definitions by
        // cases, read where their call stands (`lang.md` 3.1).
        if let [left, right] = args {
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
            && let [left, right] = args
        {
            if let Some(by) = closed_nat(cx, builtins, left)? {
                return Ok(Some(Shape::Scaled(by, *right, Side::Left)));
            }
            if let Some(by) = closed_nat(cx, builtins, right)? {
                return Ok(Some(Shape::Scaled(by, *left, Side::Right)));
            }
            return Ok(Some(Shape::Product(*left, *right)));
        }
        // A division by a literal. Both functions are total: `natural_total_quotient(a, 0)` is
        // `0` and `natural_total_remainder(a, 0)` is `a` (`lang.md` 2.11).
        if (builtins.global(Known::PreludeNaturalTotalQuotient) == Some(id)
            || builtins.global(Known::PreludeNaturalTotalRemainder) == Some(id))
            && let [of, by] = args
            && let Some(by) = closed_nat(cx, builtins, by)?
        {
            let quotient = builtins.global(Known::PreludeNaturalTotalQuotient) == Some(id);
            return Ok(Some(match (quotient, by == BigUint::ZERO) {
                (true, true) => Shape::Number(BigUint::ZERO),
                (false, true) => Shape::Scaled(BigUint::from(1u8), *of, Side::Same),
                (true, false) => Shape::Div(*folded, *of, by),
                (false, false) => Shape::Rem(*folded, *of, by),
            }));
        }
        // A division by a term that is not a literal is one quotient too,
        // with the product of the divisor and the quotient (`lang.md` 3.1).
        if let [of, by] = args {
            if builtins.global(Known::PreludeNaturalTotalQuotient) == Some(id) {
                return Ok(Some(Shape::DivBy(*folded, *of, *by)));
            }
            if builtins.global(Known::PreludeNaturalTotalRemainder) == Some(id) {
                return Ok(Some(Shape::RemBy(*folded, *of, *by)));
            }
        }
        // By zero `modulo` is what was divided at or above zero and `0`
        // below, as the prelude says, which its rule states.
        if builtins.global(Known::PreludeModulo) == Some(id)
            && let [of, by] = args
            && let Some(by) = closed_nat(cx, builtins, by)?
        {
            return Ok(Some(Shape::IntMod(*folded, *of, by)));
        }
        // The size of an array is its length times the size of a cell
        // (section 5): a multiple where the cell has a closed size, and a
        // product of two terms where it has not (`lang.md` 3.1). The size of
        // any other type is an atom and no more.
        if builtins.global(Known::MemorySize) == Some(id)
            && let [ty] = args
            && let Some((elem, length)) = array_parts(cx, builtins, ty)?
        {
            let forced = crate::eval::force_at_with(cx, elem, 0, crate::eval::Unfolding::Yes)?;
            if let Some(laid) = crate::layout::closed_laid(cx, &forced)? {
                return Ok(Some(Shape::Scaled(laid.size(), length, Side::Right)));
            }
            return Ok(Some(Shape::Sized(elem, length)));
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
    if let Some((id, args)) = folded.applied() {
        // The smaller and the larger of two integers are read where their
        // call stands, as those of two numbers are (`lang.md` 3.1).
        if let [left, right] = args {
            if builtins.global(Known::PreludeIntegerMinimum) == Some(id) {
                return Ok(Some(IntShape::Extreme(*folded, *left, *right, false)));
            }
            if builtins.global(Known::PreludeIntegerMaximum) == Some(id) {
                return Ok(Some(IntShape::Extreme(*folded, *left, *right, true)));
            }
        }
        if let [left, right] = args {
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
                    return Ok(Some(IntShape::Scaled(by, *right, Side::Left)));
                }
                if let Some(by) = closed_int(cx, builtins, right)? {
                    return Ok(Some(IntShape::Scaled(by, *left, Side::Right)));
                }
                return Ok(Some(IntShape::Product(*left, *right)));
            }
            // By zero the quotient is `0` and the remainder what was divided,
            // as the prelude says; each is a made unknown, so that whoever
            // checks a certificate reads the call and not a number it does not
            // compute to (`lang.md` 3.1).
            if (builtins.global(Known::PreludeIntegerTotalQuotient) == Some(id)
                || builtins.global(Known::PreludeIntegerTotalRemainder) == Some(id))
                && let Some(by) = closed_int(cx, builtins, right)?
            {
                let quotient = builtins.global(Known::PreludeIntegerTotalQuotient) == Some(id);
                return Ok(Some(match quotient {
                    true => IntShape::Div(*folded, *left, by),
                    false => IntShape::Rem(*folded, *left, by),
                }));
            }
            // By zero `floored_quotient` is `0` at or above zero and `-1`
            // below, as the prelude says, which its rule states.
            if builtins.global(Known::PreludeFlooredQuotient) == Some(id)
                && let Some(by) = closed_nat(cx, builtins, right)?
            {
                return Ok(Some(IntShape::Floor(*folded, *left, by)));
            }
        }
        if builtins.global(Known::PreludeIntegerNegation) == Some(id)
            && let [only] = args
        {
            return Ok(Some(IntShape::Negated(*only)));
        }
    }
    Ok(None)
}

/// True when the value is a call and every argument of it computes to a
/// closed number, of type `Natural` or of type `Integer`.
fn of_closed_numbers<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    value: &Value<'r>,
) -> Result<bool, CoreError> {
    let Some((_, args)) = value.applied() else {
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
    let Value::Ctor(id, args, ..) = value else {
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
        Value::Ctor(id, args, ..)
            if builtins.ctor(Known::PreludeNaturalZero) == Some(*id) && args.is_empty() =>
        {
            return Ok(Some(BigUint::ZERO));
        }
        Value::Ctor(id, args, ..) if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(*id) => {
            let [pred] = args.as_ref() else {
                return Ok(None);
            };
            return Ok(closed_nat_at(cx, builtins, pred, next)?.map(|pred| pred + 1u32));
        }
        _ => {}
    }
    // A function of numbers on closed numbers is the number it computes to:
    // `natural_total_remainder(a, align(u64))` is a remainder by 8.
    let Some((id, args)) = forced.applied() else {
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
    let Value::Ctor(id, args, ..) = force_at(cx, *value, 0)? else {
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
        Value::Ctor(id, args, ..)
            if builtins.ctor(Known::PreludeNaturalZero) == Some(*id) && args.is_empty() =>
        {
            Some(Shape::Number(BigUint::ZERO))
        }
        Value::Ctor(id, args, ..) if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(*id) => {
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
        Value::TypeCon(id, args, ..) => {
            builtins.type_con(Known::PreludeNatural) == Some(id) && args.is_empty()
        }
        _ => false,
    })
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
        Value::TypeCon(id, args, ..) => {
            builtins.type_con(Known::PreludeInteger) == Some(id) && args.is_empty()
        }
        _ => false,
    })
}

/// True when this type is `Rational` of `rationals.lus`, the type whose
/// terms are read as rationals of either sign (`lang.md` 3.1).
///
/// # Cost
///
/// One [`force_at`] of the type.
///
/// # Called by
///
/// [`Translation::read_prop`], `lus_elab::holes::shape_of`.
pub fn is_rational<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    ty: &Value<'r>,
) -> Result<bool, CoreError> {
    Ok(match force_at(cx, *ty, 0)? {
        Value::TypeCon(id, args, ..) => {
            builtins.type_con(Known::RationalsRational) == Some(id) && args.is_empty()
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
        Value::TypeCon(id, args, ..) => {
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

/// Why a type is not of a goal form, in a sentence that needs no name.
fn why_not<'r>(cx: &mut Cx<'r>, builtins: &Builtins, ty: &Value<'r>) -> Result<String, CoreError> {
    let (negated, inner) = match goal_head(cx, ty)? {
        GoalHead::Not(only) => (true, only),
        _ => (false, *ty),
    };
    let forced = force_at(cx, inner, 0)?;
    let at_another_type = matches!(
        &forced,
        Value::TypeCon(id, args, ..) if builtins.type_con(Known::PreludeEqual) == Some(*id) && args.len() == 3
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
    let mut hasher = lus_term::ids::IdHasher::default();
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
    hasher: &mut lus_term::ids::IdHasher,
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
        Value::Ctor(id, args, ..) => {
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
        Value::TypeCon(id, args, ..) => {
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
                Value::Ctor(id, args, ..) if args.is_empty() => {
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
    use crate::region::Region;
    use lus_term::integer::IntegerType;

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
        let written = Value::own_ctor(prelude.succ, region.run(vec![zero]));
        let mut levels = LevelGraph::new();
        assert_eq!(
            converts_unsolved(&mut cx, &mut levels, Lvl(0), &one, &written),
            Ok(true)
        );
        let prints = (print_of(&cx, &one), print_of(&cx, &written));
        assert!(!prints_apart(&[prints.0, None], &[prints.1, None]));
    }
}
