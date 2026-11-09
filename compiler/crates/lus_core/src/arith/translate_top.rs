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
    Cx, Decisions, Env, Unfolding, apply_at, close_body, eval_at, force_at, force_at_with,
    open_telescope,
};
use crate::integer::{nat_at, sign_at, width_at};
use crate::level::LevelGraph;
use crate::nat::BigUint;
use crate::quote::{QuoteMode, quote};
use crate::strict::variables_named;
use crate::value::{Elim, Head, Identity, UnfoldHead, Value};
use lus_kernel::read_form::{Folded, Poly, Table, fold, made_sorts};
use lus_term::arith::certificate::{Certificate, EndAt, FactRef};
use lus_term::arith::linear::{BigInt, Linear, Unknown};
use lus_term::arith::problem::Problem;
use lus_term::arith::rational::Rational;
use lus_term::arith::read::{Atom, Made, Refutation, Sort, Source};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, IdMap, Ix, Lvl, Origin, TermId};
use lus_term::integer::{Sign, Width};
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
    reading: Reading,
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

    /// The certificate as a decided term holds it, cut to what `certificate`
    /// reads: its atoms, the sources it names and the steps, numbered again
    /// over those alone (`lang.md` 3.1, `compiler.md` 3.5). `held` is how many
    /// of the hypotheses the reading was given the decided term holds; the
    /// rest are the parameters of its goal, which it does not hold. Also
    /// gives the hypotheses the term holds, each by its number in the list
    /// the reading was given and then in `made`, in the order the term holds
    /// them: those given first.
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
        held: u32,
    ) -> Result<(Refutation, Vec<u32>), CoreError> {
        self.reading.cut(cx, certificate, held, &self.problem)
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
/// was solved since. A reading made at another depth is dropped, and so is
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
    Ok(Ok(run.finish(cx, hypotheses.len())?))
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
    run.finish(cx, hypotheses.len())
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
    atoms: Vec<Draft>,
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
    let translated = run.finish(cx, hypotheses.len())?;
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
enum Draft {
    /// A term under the binders of the hole.
    Term { term: TermId, sort: Sort },
    /// A rule over the readings of its arguments.
    Made {
        rule: Made,
        args: Vec<u32>,
        proof: Option<TermId>,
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
#[derive(Clone, Debug, Default)]
struct Reading {
    nodes: Vec<Node>,
    atoms: Vec<Draft>,
    sources: Vec<Read>,
    table: Table,
    folded: Folded,
    /// How many hypotheses the reading was given.
    given: u32,
}

/// The statements of a problem a certificate reads.
#[derive(Default)]
struct Named {
    facts: BTreeSet<u32>,
    differ: BTreeSet<u32>,
    guarded: BTreeSet<u32>,
    unknowns: BTreeSet<Unknown>,
}

/// What `certificate` reads of its problem: the facts, the differences and
/// the guarded facts it names, and the unknowns it names in a split or by
/// the `x >= 0` they carry.
fn named_statements(certificate: &Certificate) -> Named {
    let mut named = Named::default();
    let fact = |at: &FactRef, named: &mut Named| match at {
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
            Certificate::Use {
                guarded,
                guard,
                then,
            } => {
                named.guarded.insert(*guarded);
                fact(guard, &mut named);
                todo.push(then);
            }
            Certificate::Split {
                term, low, high, ..
            }
            | Certificate::SplitRational {
                term, low, high, ..
            } => {
                named.unknowns.extend(term.terms.iter().map(|(unknown, _)| *unknown));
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
            Node::Global(id, args) | Node::Ctor(_, args) if args.iter().any(|a| child(a).is_none()) => {
                let _ = id;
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

impl Reading {
    /// Each atom at its own number.
    fn renumbered_none(&self) -> Vec<Option<u32>> {
        (0..self.atoms.len()).map(|at| Some(count(at).unwrap_or(u32::MAX))).collect()
    }

    /// The atoms with their readings written, each over the atoms in
    /// `keep` before it and numbered by `place`, and the sources in `keep`
    /// with theirs, numbered by `hypothesis`.
    fn written(
        &self,
        cx: &mut Cx<'_>,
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
                Draft::Term { term, sort } => Atom::Term {
                    term: *term,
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
                    Atom::Made {
                        rule,
                        args: read,
                        proof: *proof,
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
        first.partition_point(|start| *start <= unknown.0).checked_sub(1)
    }

    /// The cut of [`Translated::refutation`].
    fn cut<'r>(
        &self,
        cx: &mut Cx<'r>,
        certificate: &Certificate,
        held: u32,
        problem: &Problem,
    ) -> Result<(Refutation, Vec<u32>), CoreError> {
        let named = named_statements(certificate);
        // The sources the certificate reads.
        let mut keep_sources = vec![false; self.sources.len()];
        let mut mark = |source: Option<&u32>| {
            if let Some(slot) = source.and_then(|at| keep_sources.get_mut(*at as usize)) {
                *slot = true;
            }
        };
        named.facts.iter().for_each(|at| mark(self.folded.facts.get(*at as usize)));
        named.differ.iter().for_each(|at| mark(self.folded.differ.get(*at as usize)));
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
                    if let Made::Remainder(of) | Made::Modulo(of) | Made::TowardsRemainder(of) = rule {
                        todo.push(*of as usize);
                    }
                }
                Some(Draft::Product(factors)) => {
                    todo.extend(factors.iter().filter_map(|factor| self.atom_of(*factor)));
                }
                _ => {}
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
        let held_given: Vec<u32> = named_hypotheses
            .iter()
            .copied()
            .filter(|at| *at < held)
            .collect();
        let made: Vec<u32> = named_hypotheses
            .iter()
            .copied()
            .filter(|at| *at >= self.given)
            .collect();
        let kept_count = count(held_given.len() + made.len())?;
        let hypothesis = |at: u32| -> Option<u32> {
            if at < held {
                held_given.iter().position(|kept| *kept == at).map(|p| p as u32)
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
        let refolded = fold(cx.store(), &builtins, &atoms, &sources).map_err(|_| CoreError::Malformed)?;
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
        let _ = problem;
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
                Some(Node::Global(_, args) | Node::Ctor(_, args)) => todo.extend(args.iter().copied()),
                Some(Node::Equal(_, a, b)) => todo.extend([*a, *b]),
                _ => {}
            }
        }
    }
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
        list.get(at as usize).copied().flatten().ok_or(CoreError::Malformed)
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
                    Certificate::Divide { fact: of, by, .. } => Certificate::Divide {
                        fact: fact(of)?,
                        by: by.clone(),
                        then: child()?,
                    },
                    Certificate::Use {
                        guarded: of, guard, ..
                    } => Certificate::Use {
                        guarded: at(guarded, *of)?,
                        guard: fact(guard)?,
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
    /// A product of unknowns.
    Product,
    /// The larger of two terms: how `natural_maximum(a, b)` is read.
    Max,
    /// The smaller of two terms: how `natural_minimum(a, b)` is read.
    Min,
}

impl Kind {
    /// True when an unknown of this kind is of the rational sort
    /// (`lang.md` 3.1).
    pub fn is_rational(self) -> bool {
        matches!(self, Kind::Part)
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
    atoms: Vec<Draft>,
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
