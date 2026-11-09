//! The Omega test over a problem of linear arithmetic (`lang.md` 3.1).
//!
//! A problem is refuted or solved, and there is no third answer: a certificate
//! that the trusted checker reads, or an assignment of numbers to the unknowns
//! that satisfies it. Nothing here is trusted. Every certificate goes through
//! `lus_kernel::certificate::check` before it leaves, and every
//! assignment through `Problem::holds`, so a defect of the search is a
//! `Decision::Fault` and never a wrong answer and never a crash.
//!
//! The shape of the search:
//!
//! - **Components.** Two unknowns belong together when one statement names
//!   both. A component with no solution refutes the whole problem, and the
//!   solutions of all the components together solve it, so each is searched
//!   alone. The component that holds the negated goal goes first and its
//!   answer stands; the others are only read for a contradiction among
//!   themselves. That is what `lang.md` 3.1 means by setting aside the
//!   hypotheses that share no atom with the goal.
//! - **Sorts.** No statement names unknowns of both sorts, so a component is
//!   over integers or over rationals, never both. One over rationals goes to
//!   `fourier`, where taking an unknown out is exact and nothing is rounded.
//!   Everything below is the search over integers.
//! - **Facts first.** Inside a component only the plain facts are searched.
//!   A guarded fact or a difference is read only when an assignment breaks it:
//!   a truncated `truncated_difference` is then a `Split` at its guard with a `Use` on each
//!   side, and a difference is a `Split` in three whose middle ends at
//!   `End::Differ`.
//! - **Facts carry their proof.** A fact in hand is its term together with the
//!   sum of already named facts, each times a natural number, that makes it.
//!   Adding facts therefore costs no step of the certificate until a step
//!   reads the sum, so only what a proof uses is written down.
//! - **Unknowns go one at a time.** An equality with a coefficient of one is
//!   substituted away. An equality with none goes by Pugh's `mod hat` step,
//!   which trades one of its unknowns for a new one; that new unknown is an
//!   integer combination of the problem's own unknowns, so a term the search
//!   holds is written back over them before any step names it, and the
//!   certificate never speaks of anything the problem does not have. Without
//!   this step nothing expresses the divisibility a pinned equality leaves
//!   over, and the search would have a third answer where `lang.md` 3.1
//!   promises two.
//! - **Then Fourier and Motzkin.** The unknown with the fewest pairs of
//!   bounds goes, exact eliminations first. When the elimination is not exact
//!   the dark shadow says whether a solution is left, the real shadow whether
//!   the problem is refuted, and the splinters are what lies between the two.

use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Deref;
use std::rc::Rc;

use lus_core::arith::int::Int;
use lus_core::nat::BigUint;
use lus_kernel::certificate::check;
use lus_term::arith::certificate::{Certificate, EndAt, FactRef};
use lus_term::arith::linear::{BigInt, Linear, Unknown};
use lus_term::arith::problem::{Problem, Sort};
use lus_term::arith::rational::Rational;
use lus_term::error::MAX_DEPTH;

use crate::fourier;
use crate::model::{Elimination, reconstruct};
use crate::row::Row;

/// How deep the certificate may grow. It is where the checker stops reading,
/// so a proof that leaves here is one the checker can still read.
///
/// A step of that depth costs the search a stack frame only where the step is
/// a `Split`: the run of `Sum` and `Divide` steps between two splits is a
/// list and not a recursion. So a branch is as deep in frames as it has
/// splits, and a chain of truncated `truncated_difference`s splits once for each `truncated_difference`. The
/// work below runs out long before that depth does: a chain of three hundred
/// odd is where it stops, which is a thousand frames or so.
const MAX_CERTIFICATE: u32 = MAX_DEPTH;

/// How much the search does before it gives up. It counts facts read, so a
/// problem that grows without end is a fault and not a hang.
///
/// A round of the elimination reads every fact in hand, and a branch starts
/// its rounds over, so a chain of `n` truncated `truncated_difference`s costs about `n` cubed.
/// This is what a chain of a few hundred spends.
pub const BUDGET: u64 = 100_000_000;

/// How many values one lower bound may pin its unknown to when the two
/// shadows disagree. Pugh's range belongs to one bound, so this counts each
/// bound on its own and not the whole cascade.
const MAX_SPLINTERS: usize = 512;

/// What the search found: a proof, a counterexample, or a defect of its own.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Decision {
    /// The problem has no solution, and here is the certificate. It has been
    /// through the checker already.
    Proved(Certificate),
    /// The problem has this solution, one number for each unknown: a natural
    /// number for one of the integer sort, a rational for one of the rational
    /// sort. It has been through `Problem::holds` already.
    Counterexample(Vec<Rational>),
    /// The problem has a solution of its linear facts and of the facts of
    /// products, but none in which every product of unknowns has the
    /// product of its factors: the facts of products do not decide it
    /// (`lang.md` 3.1, LUS3008). These are the numbers found.
    Undecided(Vec<Rational>),
    /// The search failed: a certificate the checker refused, an assignment
    /// that is no solution, or work past what it allows itself.
    Fault(String),
}

/// Decides a problem of linear arithmetic over natural numbers and over
/// rationals.
///
/// `goal` names the facts of `problem.facts` that the negated goal left; the
/// component that holds them is searched first and its answer stands. An
/// empty `goal` means the search has no hint and reads the largest component
/// as the goal's.
///
/// It answers `Proved` with a certificate the trusted checker has accepted, or
/// `Counterexample` with an assignment that satisfies the problem, or `Fault`
/// when the search itself went wrong.
///
/// A problem that `Problem::check` refuses is a mistake of what wrote it and
/// is a `Fault` too: a statement that names unknowns of both sorts is one.
pub fn decide(problem: &Problem, goal: &[u32]) -> Decision {
    decide_within(problem, goal, BUDGET)
}

/// [`decide`] with a budget of the caller's own for the search of each
/// component, where it is less than the one a search allows itself. The
/// budget is the compiler's and not the language's (`lang.md` 3.1): a search
/// that passes it is a `Fault`, and no answer about the problem.
pub fn decide_within(problem: &Problem, goal: &[u32], budget: u64) -> Decision {
    decide_remembering(problem, goal, budget, &mut Solved::default())
}

/// The components a search found to have a solution, by what they state,
/// with the solution it found.
///
/// A component is a problem of its own: whether it has a solution depends
/// on its statements alone, whatever stands beside it (`lang.md` 3.1). The
/// holes of a body stand under the same hypotheses and more after them, so
/// a component that shares no unknown with the goal of one hole is often
/// the same component in the next, and it is not searched again.
#[derive(Default)]
pub struct Solved {
    /// The numbers of a statement are the program's, so the table keeps the
    /// standard hasher.
    #[allow(clippy::disallowed_types)]
    found: std::collections::HashMap<Statements, Vec<(Unknown, Rational)>>,
}

impl Solved {
    /// Forgets every component.
    pub fn clear(&mut self) {
        self.found.clear();
    }

    /// How many components it holds.
    pub fn len(&self) -> usize {
        self.found.len()
    }

    /// Whether it holds no component.
    pub fn is_empty(&self) -> bool {
        self.found.is_empty()
    }
}

/// The decisions of whole problems, by what each states, the goal and the
/// budget it was decided within. A decision is a function of these alone,
/// so a problem asked again is answered as it was and not searched again.
#[derive(Default)]
pub struct Decided {
    /// The numbers of a problem are the program's, so the table keeps the
    /// standard hasher.
    #[allow(clippy::disallowed_types)]
    found: std::collections::HashMap<Asked, Decision>,
}

/// A problem with its goal and its budget, as the key of its decision.
#[derive(PartialEq, Eq, Hash)]
struct Asked {
    budget: u64,
    goal: Vec<u32>,
    unknowns: u32,
    rational: BTreeSet<Unknown>,
    facts: Vec<Linear>,
    strict: BTreeSet<u32>,
    differ: Vec<Linear>,
    guarded: Vec<(Vec<Linear>, Vec<Linear>)>,
    /// The products, which the facts of products read.
    products: Vec<(Unknown, Vec<Unknown>)>,
}

impl Asked {
    fn of(problem: &Problem, goal: &[u32], budget: u64) -> Asked {
        Asked {
            budget,
            goal: goal.to_vec(),
            unknowns: problem.unknowns,
            rational: problem.rational.clone(),
            facts: problem.facts.clone(),
            strict: problem.strict.clone(),
            differ: problem.differ.clone(),
            guarded: problem
                .guarded
                .iter()
                .map(|guarded| (guarded.guards.clone(), guarded.then.clone()))
                .collect(),
            products: problem
                .products
                .iter()
                .map(|product| (product.unknown, product.factors.clone()))
                .collect(),
        }
    }
}

impl Decided {
    /// Forgets every decision.
    pub fn clear(&mut self) {
        self.found.clear();
    }

    /// How many decisions it holds.
    pub fn len(&self) -> usize {
        self.found.len()
    }

    /// Whether it holds no decision.
    pub fn is_empty(&self) -> bool {
        self.found.is_empty()
    }

    /// The decision [`decide_remembering`] gives, taken from an earlier
    /// search of the same problem when there was one.
    pub fn decide(
        &mut self,
        problem: &Problem,
        goal: &[u32],
        budget: u64,
        solved: &mut Solved,
    ) -> Decision {
        self.decide_counted(problem, goal, budget, solved).0
    }

    /// [`Decided::decide`], and whether the problem was searched now: false
    /// where an earlier search of it answers.
    pub fn decide_counted(
        &mut self,
        problem: &Problem,
        goal: &[u32],
        budget: u64,
        solved: &mut Solved,
    ) -> (Decision, bool) {
        // The key is the whole problem, so it is hashed once: the entry is
        // where its decision is or goes.
        match self.found.entry(Asked::of(problem, goal, budget)) {
            Entry::Occupied(found) => (found.get().clone(), false),
            Entry::Vacant(place) => (
                place
                    .insert(decide_remembering(problem, goal, budget, solved))
                    .clone(),
                true,
            ),
        }
    }
}

/// What one component states, unknown by unknown and statement by
/// statement, and the budget it was searched within.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Statements {
    budget: u64,
    unknowns: Vec<(Unknown, Sort)>,
    facts: Vec<(Linear, bool)>,
    differ: Vec<Linear>,
    guarded: Vec<(Vec<Linear>, Vec<Linear>)>,
}

impl Statements {
    fn of(problem: &Problem, component: &Component, budget: u64) -> Statements {
        let pick = |list: &[Linear], at: &[u32]| -> Vec<Linear> {
            at.iter()
                .filter_map(|index| list.get(*index as usize).cloned())
                .collect()
        };
        Statements {
            budget,
            unknowns: component
                .unknowns
                .iter()
                .map(|unknown| (*unknown, problem.sort(*unknown)))
                .collect(),
            facts: component
                .facts
                .iter()
                .filter_map(|index| {
                    let fact = problem.facts.get(*index as usize)?;
                    Some((fact.clone(), problem.strict.contains(index)))
                })
                .collect(),
            differ: pick(&problem.differ, &component.differ),
            guarded: component
                .guarded
                .iter()
                .filter_map(|index| {
                    let guarded = problem.guarded.get(*index as usize)?;
                    Some((guarded.guards.clone(), guarded.then.clone()))
                })
                .collect(),
        }
    }
}

/// [`decide_within`], with the components found to have a solution by
/// earlier searches. A component that shares no unknown with the goal and
/// states what one of them stated takes the solution found then, and every
/// such component found now is added.
///
/// The answer is the one [`decide_within`] gives: the goal is proved when
/// some component has no solution, and a component that has one never
/// proves it.
pub fn decide_remembering(
    problem: &Problem,
    goal: &[u32],
    budget: u64,
    solved: &mut Solved,
) -> Decision {
    let first = decide_linear(problem, goal, budget, solved);
    let Decision::Counterexample(values) = &first else {
        return first;
    };
    // A model in which every product has the product of its factors is a
    // counterexample, as it is or once each product is set so.
    if crate::products::consistent(problem, values) {
        return first;
    }
    let fixed = crate::products::repaired(problem, values);
    if problem.holds(&fixed) {
        return Decision::Counterexample(fixed);
    }
    // The facts of products, once (`lang.md` 3.1).
    let (extended, made) = crate::products::with_products(problem, &facts_read(problem, goal));
    if made.is_empty() {
        return Decision::Undecided(values.clone());
    }
    // The real shadow first: the facts of products mostly refute a goal
    // over the rationals already, by one sum, where the integer search
    // would split on values of large coefficients one by one.
    let found = match real_shadow(&extended, goal, budget) {
        Some(certificate) => Decision::Proved(certificate),
        // The round is a search with no promise: where it fails, a
        // certificate deeper than one may be among them, the goal is not
        // decided.
        None => match decide_linear(&extended, goal, budget, solved) {
            Decision::Fault(_) => Decision::Undecided(values.clone()),
            other => other,
        },
    };
    match found {
        Decision::Proved(certificate) => {
            let own = u32::try_from(problem.facts.len()).unwrap_or(u32::MAX);
            let own_guarded = u32::try_from(problem.guarded.len()).unwrap_or(u32::MAX);
            let wrapped = crate::products::wrapped((own, own_guarded), &made, &certificate);
            match check(problem, &wrapped) {
                Ok(()) => Decision::Proved(wrapped),
                // A proof deeper than a certificate may be is no proof the
                // round found: the goal is not decided.
                Err(lus_kernel::certificate::CertificateError::TooDeep { .. }) => {
                    Decision::Undecided(values.clone())
                }
                Err(why) => Decision::Fault(format!("the certificate was refused: {why}")),
            }
        }
        Decision::Counterexample(values) => {
            let fixed = crate::products::repaired(problem, &values);
            if problem.holds(&fixed) {
                Decision::Counterexample(fixed)
            } else {
                Decision::Undecided(values)
            }
        }
        other => other,
    }
}

/// [`decide_remembering`] of the linear facts alone: what a product of
/// unknowns is a product of is not read.
/// A refutation of the facts of `problem` over the rationals, as a sum of
/// them with whole multipliers that is a negative constant, when the
/// elimination over the rationals finds one: a certificate over integers
/// of one `Add` and one end. `None` where the facts have a solution over the
/// rationals, or the elimination gives anything else.
fn real_shadow(problem: &Problem, goal: &[u32], budget: u64) -> Option<Certificate> {
    if problem.facts.is_empty() || !problem.strict.is_empty() || !problem.rational.is_empty() {
        return None;
    }
    // The facts of the goal's component, as the linear search reads them:
    // a component apart from the goal had a solution before the facts of
    // products, and the integer search reads it after them.
    let facts: Vec<u32> = components(problem, goal)
        .into_iter()
        .find(|component| component.goals)?
        .facts;
    let crate::fourier::Outcome::NoSolution(certificate) =
        crate::fourier::search(problem, &facts, &[], budget).ok()?
    else {
        return None;
    };
    let parts = match &certificate {
        Certificate::AddRational { parts, then }
            if matches!(
                **then,
                Certificate::End(EndAt::Negative(FactRef::Derived(0)))
            ) =>
        {
            parts.clone()
        }
        Certificate::End(EndAt::Negative(reference)) => {
            return Some(Certificate::End(EndAt::Negative(*reference)));
        }
        _ => return None,
    };
    // The multipliers over one denominator, which scales the negative
    // constant by a number above zero.
    let mut denominator = BigUint::from(1u8);
    for (_, by) in &parts {
        let common = lus_term::arith::linear::gcd(&denominator, by.denominator());
        denominator = (&denominator * by.denominator()) / common;
    }
    let mut whole = Vec::with_capacity(parts.len());
    for (reference, by) in parts {
        let scaled = by.times(&Rational::from(BigInt::from(denominator.clone())));
        if *scaled.denominator() != BigUint::from(1u8) || scaled.is_negative() {
            return None;
        }
        whole.push((reference, scaled.numerator().magnitude().clone()));
    }
    let made = Certificate::Add {
        parts: whole,
        then: Box::new(Certificate::End(EndAt::Negative(FactRef::Derived(0)))),
    };
    check(problem, &made).is_ok().then_some(made)
}

fn decide_linear(problem: &Problem, goal: &[u32], budget: u64, solved: &mut Solved) -> Decision {
    if let Err(place) = problem.check() {
        return Decision::Fault(if problem.mixed() == Some(place) {
            format!("the problem has a statement over unknowns of both sorts: {place:?}")
        } else {
            format!("the problem has a term that does not fit: {place:?}")
        });
    }
    let components = components(problem, goal);
    let mut values = vec![Rational::zero(); problem.unknowns as usize];
    // A component that shares no unknown with the goal cannot break it, so it
    // is read for a contradiction among its own facts and nothing else
    // (`lang.md` 3.1). Failing to read one therefore says nothing about the
    // goal, and is only reported when the goal itself was not refuted.
    let mut aside: Option<String> = None;
    for component in components {
        let goals = component.goals;
        // What the component states is hashed once: the entry is where the
        // solution found before is, or where the one found now goes.
        let place = match (!goals).then(|| {
            solved
                .found
                .entry(Statements::of(problem, &component, budget))
        }) {
            Some(Entry::Occupied(found)) => {
                for (unknown, value) in found.get() {
                    if let Some(slot) = values.get_mut(unknown.0 as usize) {
                        *slot = value.clone();
                    }
                }
                continue;
            }
            Some(Entry::Vacant(place)) => Some(place),
            None => None,
        };
        // The facts over the goal's own unknowns are tried alone first: a
        // goal next to many facts that reach it only through others is
        // refuted by its neighbours, and the whole component is searched
        // only where they do not refute it.
        if goals
            && let Some(near) = near_the_goal(problem, &component, goal)
            && let Ok(Answer::NoSolution(Some(certificate))) = search_one(problem, near, budget)
            && check(problem, &certificate).is_ok()
        {
            return Decision::Proved(certificate);
        }
        match search_one(problem, component, budget) {
            Err(why) => {
                if goals {
                    return Decision::Fault(why);
                }
                aside.get_or_insert(why);
            }
            Ok(Answer::NoSolution(Some(certificate))) => {
                return match check(problem, &certificate) {
                    Ok(()) => Decision::Proved(certificate),
                    Err(why) => Decision::Fault(format!("the certificate was refused: {why}")),
                };
            }
            Ok(Answer::NoSolution(None)) => {
                return Decision::Fault(
                    "the search refuted the problem without a proof".to_owned(),
                );
            }
            Ok(Answer::Model(found)) => {
                if let Some(place) = place {
                    place.insert(found.clone());
                }
                for (unknown, value) in found {
                    if let Some(slot) = values.get_mut(unknown.0 as usize) {
                        *slot = value;
                    }
                }
            }
        }
    }
    if let Some(why) = aside {
        return Decision::Fault(why);
    }
    if problem.holds(&values) {
        Decision::Counterexample(values)
    } else {
        Decision::Fault("the values the search found are no solution".to_owned())
    }
}

/// What the search over one component came to, in either sort.
enum Answer {
    NoSolution(Option<Certificate>),
    /// A value for each unknown of the component.
    Model(Vec<(Unknown, Rational)>),
}

/// Searches one component by the search of its sort.
fn search_one(problem: &Problem, component: Component, budget: u64) -> Result<Answer, String> {
    let unknowns = component.unknowns.clone();
    match component.sort {
        Sort::Integer => Ok(match search_integers(problem, component, budget)? {
            Outcome::NoSolution(certificate) => Answer::NoSolution(certificate),
            Outcome::Model(found) => Answer::Model(
                unknowns
                    .into_iter()
                    .filter_map(|unknown| {
                        let value = found.get(unknown.0 as usize)?;
                        Some((unknown, Rational::from(value.clone())))
                    })
                    .collect(),
            ),
        }),
        Sort::Rational => Ok(
            match fourier::search(problem, &component.facts, &component.differ, budget)? {
                fourier::Outcome::NoSolution(certificate) => Answer::NoSolution(Some(certificate)),
                fourier::Outcome::Model(found) => Answer::Model(
                    unknowns
                        .into_iter()
                        .filter_map(|unknown| {
                            let value = found.get(unknown.0 as usize)?;
                            Some((unknown, value.clone()))
                        })
                        .collect(),
                ),
            },
        ),
    }
}

/// Searches one component over integers from the facts it states and the
/// `x >= 0` of each of its unknowns.
fn search_integers(
    problem: &Problem,
    component: Component,
    budget: u64,
) -> Result<Outcome, String> {
    let mut search = Search {
        problem,
        guarded: component.guarded,
        differ: component.differ,
        budget: budget.min(BUDGET),
        defs: BTreeMap::new(),
        fresh: problem.unknowns,
    };
    let facts = search.start(&component.facts);
    search.branch(facts, true, 0, 0)
}

// ---- components ------------------------------------------------------------

/// The statements over one set of unknowns that no other statement reaches.
struct Component {
    /// The sort of every unknown it has.
    sort: Sort,
    unknowns: Vec<Unknown>,
    facts: Vec<u32>,
    differ: Vec<u32>,
    guarded: Vec<u32>,
    /// True for the one that holds the facts of the negated goal.
    goals: bool,
}

impl Component {
    /// A component with no unknown and no statement yet.
    fn new(sort: Sort) -> Component {
        Component {
            sort,
            unknowns: Vec::new(),
            facts: Vec::new(),
            differ: Vec::new(),
            guarded: Vec::new(),
            goals: false,
        }
    }
}

/// The part of the goal's component over the unknowns the facts of the
/// negated goal name: the statements that name no other unknown. `None`
/// where that is the whole component.
fn near_the_goal(problem: &Problem, component: &Component, goal: &[u32]) -> Option<Component> {
    let mut near: BTreeSet<Unknown> = BTreeSet::new();
    for at in goal {
        if let Some(fact) = problem.facts.get(*at as usize) {
            near.extend(fact.terms.iter().map(|(unknown, _)| *unknown));
        }
    }
    let within = |term: &Linear| term.terms.iter().all(|(unknown, _)| near.contains(unknown));
    let facts: Vec<u32> = component
        .facts
        .iter()
        .copied()
        .filter(|at| problem.facts.get(*at as usize).is_some_and(within))
        .collect();
    let differ: Vec<u32> = component
        .differ
        .iter()
        .copied()
        .filter(|at| problem.differ.get(*at as usize).is_some_and(within))
        .collect();
    let guarded: Vec<u32> = component
        .guarded
        .iter()
        .copied()
        .filter(|at| {
            problem.guarded.get(*at as usize).is_some_and(|guarded| {
                guarded.guards.iter().all(within) && guarded.then.iter().all(within)
            })
        })
        .collect();
    if facts.len() == component.facts.len()
        && differ.len() == component.differ.len()
        && guarded.len() == component.guarded.len()
    {
        return None;
    }
    Some(Component {
        sort: component.sort,
        unknowns: component
            .unknowns
            .iter()
            .copied()
            .filter(|unknown| near.contains(unknown))
            .collect(),
        facts,
        differ,
        guarded,
        goals: true,
    })
}

/// The problem cut into the parts that share no unknown, the one that holds
/// the goal first and the others by how many facts they have. A statement that
/// names no unknown goes into the first part that can read it.
/// Which facts of a problem a search reads: every one but those another
/// fact or the sort already states. A fact over unknowns of the integer
/// sort alone, each a natural number, whose constant and coefficients are
/// all at least zero holds of every assignment; and of facts with the same
/// unknowns and coefficients, the one with the least constant states all
/// the others do. Any model of the facts read is one of them all, and a
/// refutation of them is one of the problem. A fact of the goal is always
/// read, and so is a strict one, or one over a rational.
///
/// Lean's `omega` keeps the same: one lower and one upper bound for each
/// linear combination, the tightest it has met.
///
/// # Cost
///
/// One pass over the facts and one look-up in a map keyed by the terms of
/// each: linear in the size of the facts.
pub(crate) fn facts_read(problem: &Problem, goal: &[u32]) -> Vec<bool> {
    let mut read = vec![true; problem.facts.len()];
    let mut tightest: lus_term::ids::IdMap<&[(Unknown, BigInt)], usize> =
        lus_term::ids::IdMap::default();
    for (at, fact) in problem.facts.iter().enumerate() {
        let index = number(at);
        if goal.contains(&index)
            || problem.strict.contains(&index)
            || fact.terms.is_empty()
            || fact
                .terms
                .iter()
                .any(|(unknown, _)| problem.sort(*unknown) != Sort::Integer)
        {
            continue;
        }
        if fact.constant >= BigInt::ZERO && fact.terms.iter().all(|(_, by)| *by >= BigInt::ZERO) {
            if let Some(slot) = read.get_mut(at) {
                *slot = false;
            }
            continue;
        }
        match tightest.entry(fact.terms.as_slice()) {
            std::collections::hash_map::Entry::Vacant(place) => {
                place.insert(at);
            }
            std::collections::hash_map::Entry::Occupied(mut place) => {
                let kept = *place.get();
                let kept_constant = problem.facts.get(kept).map(|fact| &fact.constant);
                let (weaker, stronger) = match kept_constant {
                    Some(constant) if *constant <= fact.constant => (at, kept),
                    _ => (kept, at),
                };
                place.insert(stronger);
                if let Some(slot) = read.get_mut(weaker) {
                    *slot = false;
                }
            }
        }
    }
    read
}

fn components(problem: &Problem, goal: &[u32]) -> Vec<Component> {
    let mut parent: Vec<u32> = (0..problem.unknowns).collect();
    let join = |parent: &mut [u32], terms: &[&Linear]| {
        let mut first: Option<Unknown> = None;
        for term in terms {
            for (unknown, _) in &term.terms {
                match first {
                    None => first = Some(*unknown),
                    Some(other) => unite(parent, other, *unknown),
                }
            }
        }
    };
    let read = facts_read(problem, goal);
    for (fact, read) in problem.facts.iter().zip(&read) {
        if *read {
            join(&mut parent, &[fact]);
        }
    }
    for term in &problem.differ {
        join(&mut parent, &[term]);
    }
    for guarded in &problem.guarded {
        let mut terms: Vec<&Linear> = guarded.guards.iter().collect();
        terms.extend(guarded.then.iter());
        join(&mut parent, &terms);
    }

    let mut at: BTreeMap<u32, usize> = BTreeMap::new();
    let mut parts: Vec<Component> = Vec::new();
    for unknown in 0..problem.unknowns {
        let root = find(&parent, unknown);
        let index = *at.entry(root).or_insert_with(|| {
            // No statement names unknowns of both sorts, so the sort of one
            // unknown of a part is the sort of them all.
            parts.push(Component::new(problem.sort(Unknown(unknown))));
            parts.len() - 1
        });
        if let Some(part) = parts.get_mut(index) {
            part.unknowns.push(Unknown(unknown));
        }
    }
    let mut loose = Component::new(Sort::Integer);
    let place = |parts: &mut Vec<Component>,
                 loose: &mut Component,
                 terms: &[&Linear],
                 pick: &dyn Fn(&mut Component)| {
        let home = terms
            .iter()
            .find_map(|term| term.terms.first())
            .and_then(|(unknown, _)| at.get(&find(&parent, unknown.0)).copied())
            .and_then(|index| parts.get_mut(index));
        pick(home.unwrap_or(loose));
    };
    for (index, fact) in problem.facts.iter().enumerate() {
        if !read.get(index).copied().unwrap_or(true) {
            continue;
        }
        let index = number(index);
        place(&mut parts, &mut loose, &[fact], &|part| {
            part.facts.push(index)
        });
    }
    for (index, term) in problem.differ.iter().enumerate() {
        let index = number(index);
        place(&mut parts, &mut loose, &[term], &|part| {
            part.differ.push(index);
        });
    }
    for (index, guarded) in problem.guarded.iter().enumerate() {
        let index = number(index);
        let mut terms: Vec<&Linear> = guarded.guards.iter().collect();
        terms.extend(guarded.then.iter());
        place(&mut parts, &mut loose, &terms, &|part| {
            part.guarded.push(index);
        });
    }

    for part in &mut parts {
        part.goals = part.facts.iter().any(|index| goal.contains(index));
    }
    // The goal's part first, since its answer is the answer; then the largest,
    // which is where a contradiction is most likely to lie.
    parts.sort_by(|a, b| {
        b.goals
            .cmp(&a.goals)
            .then_with(|| b.facts.len().cmp(&a.facts.len()))
            .then_with(|| a.unknowns.first().cmp(&b.unknowns.first()))
    });
    // A statement that names no unknown has no sort. A strict one is read
    // over rationals only and a guarded one over integers only, so each goes
    // to the first part of that sort, or to a part of its own when there is
    // none; anything else goes with the first part, whatever its sort.
    let (strict, plain): (Vec<u32>, Vec<u32>) = loose
        .facts
        .iter()
        .partition(|index| problem.strict.contains(index));
    if parts.is_empty() {
        let mut alone = Component::new(Sort::Integer);
        alone.goals = true;
        parts.push(alone);
    }
    if let Some(first) = parts.first_mut() {
        first.facts.extend(plain);
        first.differ.extend(loose.differ);
        // With no word on where the goal is, the first part answers for it.
        first.goals |= goal.is_empty();
    }
    if !loose.guarded.is_empty()
        && let Some(part) = home(&mut parts, Sort::Integer)
    {
        part.guarded.extend(loose.guarded);
    }
    if !strict.is_empty()
        && let Some(part) = home(&mut parts, Sort::Rational)
    {
        part.facts.extend(strict);
    }
    parts
}

/// The first part of a sort, made when there is none.
fn home(parts: &mut Vec<Component>, sort: Sort) -> Option<&mut Component> {
    if !parts.iter().any(|part| part.sort == sort) {
        parts.push(Component::new(sort));
    }
    parts.iter_mut().find(|part| part.sort == sort)
}

/// The root of an unknown in the forest of components.
fn find(parent: &[u32], mut unknown: u32) -> u32 {
    for _ in 0..parent.len() {
        match parent.get(unknown as usize) {
            Some(up) if *up != unknown => unknown = *up,
            _ => break,
        }
    }
    unknown
}

/// Puts two unknowns in one component.
fn unite(parent: &mut [u32], a: Unknown, b: Unknown) {
    let (a, b) = (find(parent, a.0), find(parent, b.0));
    if a != b
        && let Some(slot) = parent.get_mut(a.max(b) as usize)
    {
        *slot = a.min(b);
    }
}

/// An index of a problem as a number. A problem never has `u32::MAX`
/// statements, so the saturation is not reachable; it keeps this total.
fn number(index: usize) -> u32 {
    u32::try_from(index).unwrap_or(u32::MAX)
}

// ---- facts and the steps that make them -------------------------------------

/// A fact in hand: its term, and the sum of named facts that makes it.
///
/// Both sit behind one shared pointer, because a branch starts from a copy of
/// every fact in hand and changes few of them: a fact is replaced and never
/// changed.
#[derive(Clone)]
struct Fact {
    made: Rc<Made>,
    /// True once the common factor of the coefficients has been taken out.
    /// A fact that has not changed since is not divided again: the greatest
    /// common divisor is the dearest thing in a round, and a long chain of
    /// truncated `truncated_difference`s brings the same facts round after round.
    whole: bool,
}

/// What a fact states and what proves it.
struct Made {
    term: Row,
    parts: Vec<(FactRef, Int)>,
}

impl Fact {
    fn new(term: Row, parts: Vec<(FactRef, Int)>, whole: bool) -> Fact {
        Fact {
            made: Rc::new(Made { term, parts }),
            whole,
        }
    }
}

impl Deref for Fact {
    type Target = Made;

    fn deref(&self) -> &Made {
        &self.made
    }
}

/// One step of the chain a branch writes before its last step. A `Use` is not
/// here: it reads a guard that a `Split` has just put in hand, so it is built
/// around that side of the split and not written into a chain.
enum Step {
    Add(Vec<(FactRef, BigUint)>),
    Divide(FactRef, BigUint),
}

/// A fact that is named already, and nothing else.
fn named(reference: FactRef) -> Vec<(FactRef, Int)> {
    vec![(reference, Int::ONE)]
}

/// The name of a fact in hand that is `guard` itself, term for term, and no
/// sum: what a `Use` may name as that guard.
fn in_hand(facts: &[Fact], guard: &Linear) -> Option<FactRef> {
    let row = Row::of(guard);
    facts
        .iter()
        .find_map(|fact| match fact.made.parts.as_slice() {
            [(reference, one)] if *one == Int::ONE && fact.made.term == row => Some(*reference),
            _ => None,
        })
}

/// The chain of steps, with `tail` as the last step of the branch.
fn close(steps: Vec<Step>, tail: Certificate) -> Certificate {
    let mut out = tail;
    for step in steps.into_iter().rev() {
        out = match step {
            Step::Add(parts) => Certificate::Add {
                parts,
                then: Box::new(out),
            },
            Step::Divide(fact, by) => Certificate::Divide {
                fact,
                by,
                then: Box::new(out),
            },
        };
    }
    out
}

/// The steps one branch has written, and how many facts it has named.
///
/// When `certify` is off the branch is searched for a solution only, so no
/// step is written and no fact is named: that is the run on the dark shadow,
/// whose facts are stronger than anything the problem proves.
struct Emitter {
    certify: bool,
    steps: Vec<Step>,
    next: u32,
}

impl Emitter {
    fn new(certify: bool, next: u32) -> Emitter {
        Emitter {
            certify,
            steps: Vec::new(),
            next,
        }
    }

    /// Names a fact, writing the sum that makes it when it is not one fact
    /// already. `None` when this branch writes no steps.
    fn emit(&mut self, fact: &Fact) -> Option<FactRef> {
        if !self.certify {
            return None;
        }
        if let [(reference, times)] = fact.parts.as_slice()
            && *times == Int::ONE
        {
            return Some(*reference);
        }
        self.steps.push(Step::Add(
            fact.parts
                .iter()
                .map(|(reference, times)| (*reference, times.to_magnitude()))
                .collect(),
        ));
        let made = FactRef::Derived(self.next);
        self.next = self.next.saturating_add(1);
        Some(made)
    }

    /// The fact with every coefficient and the constant divided by `by`, the
    /// constant rounded down.
    fn divide(&mut self, fact: &Fact, by: &Int) -> Option<Fact> {
        let term = fact.term.divide(by)?;
        // What is left has no common factor above one, so it is not divided
        // again.
        let Some(undivided) = self.emit(fact) else {
            return Some(Fact::new(term, Vec::new(), true));
        };
        self.steps.push(Step::Divide(undivided, by.to_magnitude()));
        let made = FactRef::Derived(self.next);
        self.next = self.next.saturating_add(1);
        Some(Fact::new(term, named(made), true))
    }

    /// `a * by_a + b * by_b`, which is a fact again because the multipliers
    /// are natural numbers.
    fn combine(&self, a: &Fact, by_a: &Int, b: &Fact, by_b: &Int) -> Fact {
        let term = a.term.combine(by_a, &b.term, by_b);
        if !self.certify {
            return Fact::new(term, Vec::new(), false);
        }
        // The parts of a fact are sorted by the fact they name, each named
        // once, so the two sums merge in one walk. The multipliers are
        // natural numbers, so a sum is zero only when both of its products
        // are.
        let mut parts: Vec<(FactRef, Int)> = Vec::with_capacity(a.parts.len() + b.parts.len());
        let mut left = a.parts.iter().peekable();
        let mut right = b.parts.iter().peekable();
        loop {
            let (reference, times) = match (left.peek(), right.peek()) {
                (Some((x, s)), Some((y, t))) if x == y => {
                    let sum = &(s * by_a) + &(t * by_b);
                    left.next();
                    right.next();
                    (*x, sum)
                }
                (Some((x, s)), Some((y, _))) if x < y => {
                    left.next();
                    (*x, s * by_a)
                }
                (Some(_), Some((y, t))) | (None, Some((y, t))) => {
                    right.next();
                    (*y, t * by_b)
                }
                (Some((x, s)), None) => {
                    left.next();
                    (*x, s * by_a)
                }
                (None, None) => break,
            };
            if !times.is_zero() {
                parts.push((reference, times));
            }
        }
        Fact::new(term, parts, false)
    }

    /// The branch ends at a fact with no unknown and a constant below zero.
    fn end(&mut self, fact: &Fact) -> Option<Certificate> {
        Some(Certificate::End(EndAt::Negative(self.emit(fact)?)))
    }
}

// ---- the search --------------------------------------------------------------

/// What one branch came to.
enum Outcome {
    NoSolution(Option<Certificate>),
    Model(Vec<BigUint>),
}

/// What the elimination of the unknowns came to.
enum Found {
    NoSolution(Option<Certificate>),
    Model {
        eliminations: Vec<Elimination>,
        steps: Vec<Step>,
        next: u32,
    },
}

/// The search over one component of one problem.
struct Search<'a> {
    problem: &'a Problem,
    guarded: Vec<u32>,
    differ: Vec<u32>,
    budget: u64,
    /// What each unknown the search made stands for, as a term over the
    /// problem's own unknowns. They are numbered from `problem.unknowns` up.
    defs: BTreeMap<Unknown, Linear>,
    /// The next number an unknown the search makes will have.
    fresh: u32,
}

impl Search<'_> {
    /// Counts work against the budget, so a problem that grows without end is
    /// a fault and not a hang.
    fn spend(&mut self, amount: u64) -> Result<(), String> {
        self.budget = self.budget.saturating_sub(amount);
        if self.budget == 0 {
            Err("the search did more work than it allows itself".to_owned())
        } else {
            Ok(())
        }
    }

    /// A term of the search written over the problem's own unknowns.
    ///
    /// Every unknown the search made stands for an integer combination of
    /// them, so this is what a step of the certificate names. `Sum` keeps its
    /// multipliers under it, a `Divide` by `g` stays one (each coefficient
    /// here is that coefficient times whole numbers, and the constant moves
    /// by a multiple of `g`), and a `Split` is emitted on the written-back
    /// term, which is what `check` reads against the problem.
    fn written(&self, term: &Row) -> Linear {
        if term
            .terms
            .iter()
            .all(|(unknown, _)| unknown.0 < self.problem.unknowns)
        {
            return term.linear();
        }
        let mut out = Linear::constant(term.constant.to_bigint());
        for (unknown, coefficient) in &term.terms {
            let stands_for = match self.defs.get(unknown) {
                Some(def) => def.clone(),
                None => Linear::unknown(*unknown),
            };
            out = out.add(&times(&stands_for, &coefficient.to_bigint()));
        }
        out
    }

    /// A new unknown of the search, with what it stands for over the
    /// problem's own unknowns.
    fn make(&mut self, stands_for: &Row) -> Unknown {
        let made = Unknown(self.fresh);
        self.fresh = self.fresh.saturating_add(1);
        let written = self.written(stands_for);
        self.defs.insert(made, written);
        made
    }

    /// The facts a component starts from: the ones it states.
    fn start(&self, facts: &[u32]) -> Vec<Fact> {
        let mut out: Vec<Fact> = Vec::with_capacity(facts.len());
        for index in facts {
            if let Some(term) = self.problem.facts.get(*index as usize) {
                out.push(Fact::new(
                    Row::of(term),
                    named(FactRef::Problem(*index)),
                    false,
                ));
            }
        }
        out
    }

    /// The facts with the `x >= 0` every unknown carries (`lang.md` 3.1) for
    /// each unknown some fact names and that has none yet.
    ///
    /// It is added here and not once at the start because a guarded fact
    /// brings its unknowns in only when it is read, and a search that carried
    /// the bound of every unknown of the problem from the first step would
    /// walk the whole problem at every branch.
    fn with_bounds(&self, mut facts: Vec<Fact>) -> Vec<Fact> {
        let mut named_already: BTreeSet<Unknown> = BTreeSet::new();
        let mut mentioned: BTreeSet<Unknown> = BTreeSet::new();
        for fact in &facts {
            if fact.term.constant.is_zero()
                && let [(unknown, coefficient)] = fact.term.terms.as_slice()
                && *coefficient == Int::ONE
            {
                named_already.insert(*unknown);
            }
            for (unknown, _) in &fact.term.terms {
                if self.natural(*unknown) {
                    mentioned.insert(*unknown);
                }
            }
        }
        for unknown in mentioned {
            if !named_already.contains(&unknown) {
                facts.push(Fact::new(
                    Row::of(&Linear::unknown(unknown)),
                    named(FactRef::NonNegative(unknown)),
                    false,
                ));
            }
        }
        facts
    }

    /// Searches the facts in hand, and reads a guarded fact or a difference
    /// only when what it found breaks one.
    fn branch(
        &mut self,
        facts: Vec<Fact>,
        certify: bool,
        next: u32,
        depth: u32,
    ) -> Result<Outcome, String> {
        if depth > MAX_CERTIFICATE {
            return Err("the proof the search was building grew too deep".to_owned());
        }
        let facts = self.with_bounds(facts);
        let (eliminations, steps, mark) = match self.solve(facts.clone(), certify, next, depth)? {
            Found::NoSolution(certificate) => return Ok(Outcome::NoSolution(certificate)),
            Found::Model {
                eliminations,
                steps,
                next,
            } => (eliminations, steps, next),
        };
        let values = self.values(&eliminations)?;
        for fact in &facts {
            if !fact.term.holds_at(&values) {
                return Err("the values the search found break a fact it started from".to_owned());
            }
        }
        let deeper = depth.saturating_add(number(steps.len()));
        if let Some(index) = self.broken_guard(&values) {
            return self.split_guard(facts, index, steps, mark, certify, deeper);
        }
        if let Some(index) = self.broken_differ(&values) {
            return self.split_differ(facts, index, steps, mark, certify, deeper);
        }
        Ok(Outcome::Model(values))
    }

    /// A value for each unknown of the problem, from the eliminations the
    /// search made. The unknowns the search made itself are dropped: only the
    /// problem's are a counterexample, and only they are natural numbers.
    fn values(&self, eliminations: &[Elimination]) -> Result<Vec<BigUint>, String> {
        let found = reconstruct(self.fresh, eliminations)
            .ok_or_else(|| "the walk back found no value for an unknown".to_owned())?;
        let mut values = Vec::with_capacity(self.problem.unknowns as usize);
        for unknown in 0..self.problem.unknowns {
            let value = found
                .get(unknown as usize)
                .cloned()
                .ok_or_else(|| "the walk back left an unknown out".to_owned())?;
            values.push(
                BigUint::try_from(value)
                    .map_err(|_| "the walk back gave an unknown a negative value".to_owned())?,
            );
        }
        Ok(values)
    }

    /// The first guarded fact of the component whose guard holds at `values`
    /// and one of whose facts does not.
    fn broken_guard(&self, values: &[BigUint]) -> Option<u32> {
        self.guarded.iter().copied().find(|index| {
            self.problem
                .guarded
                .get(*index as usize)
                .is_some_and(|guarded| {
                    guarded.guards.iter().all(|guard| holds_at(guard, values))
                        && !guarded.then.iter().all(|term| holds_at(term, values))
                })
        })
    }

    /// The first difference of the component that `values` makes zero.
    fn broken_differ(&self, values: &[BigUint]) -> Option<u32> {
        self.differ.iter().copied().find(|index| {
            self.problem
                .differ
                .get(*index as usize)
                .and_then(|term| term.evaluate(values))
                .is_some_and(|value| value == BigInt::ZERO)
        })
    }

    /// Splits at the first guard of one guarded fact that is not in hand: on
    /// the high side the guard itself is in hand, and once every guard is, the
    /// facts it carries are read there under a `Use` that names them; on the
    /// low side the mirror guard is what holds. A guarded fact of one guard
    /// whose mirror is the guard of another reads that one there: a truncated
    /// `truncated_difference` is two guarded facts that mirror each other
    /// (`lang.md` 3.1).
    fn split_guard(
        &mut self,
        facts: Vec<Fact>,
        index: u32,
        steps: Vec<Step>,
        mark: u32,
        certify: bool,
        depth: u32,
    ) -> Result<Outcome, String> {
        let guarded = self
            .problem
            .guarded
            .get(index as usize)
            .ok_or_else(|| "a guarded fact the problem does not have".to_owned())?;
        let guards = guarded.guards.clone();
        // One guard is split on as it comes: only a list of them asks which
        // are in hand already.
        let held: Vec<Option<FactRef>> = match guards.len() {
            1 => vec![None],
            _ => guards.iter().map(|guard| in_hand(&facts, guard)).collect(),
        };
        let Some(missing) = held.iter().position(Option::is_none) else {
            // Every guard is in hand: the facts it carries are read now.
            let held: Vec<FactRef> = held.into_iter().flatten().collect();
            let (out, next) = self.carried(facts, index, mark);
            let then = self.branch(out, certify, next, depth + 1)?;
            return Ok(match then {
                Outcome::Model(values) => Outcome::Model(values),
                Outcome::NoSolution(certificate) => Outcome::NoSolution(certificate.map(|then| {
                    close(
                        steps,
                        Certificate::Use {
                            guarded: index,
                            guards: held,
                            then: Box::new(then),
                        },
                    )
                })),
            });
        };
        let guard = guards.get(missing).cloned().unwrap_or_default();
        let mirror = Linear::constant(BigInt::from(-1)).add(&guard.negate());
        let last = held.iter().filter(|held| held.is_none()).count() == 1;

        // The high side: the guard in hand, and, when it was the last one
        // missing, the facts the guarded fact carries.
        let mut high_facts = facts.clone();
        high_facts.push(Fact::new(
            Row::of(&guard),
            named(FactRef::Derived(mark)),
            false,
        ));
        let mut high_next = mark.saturating_add(1);
        if last {
            let (out, next) = self.carried(std::mem::take(&mut high_facts), index, high_next);
            high_facts = out;
            high_next = next;
        }
        let high = self.branch(high_facts, certify, high_next, depth + 1)?;
        let high = match high {
            Outcome::Model(values) => return Ok(Outcome::Model(values)),
            Outcome::NoSolution(certificate) => match last {
                true => certificate.map(|then| {
                    let guards: Vec<FactRef> = held
                        .iter()
                        .map(|held| held.unwrap_or(FactRef::Derived(mark)))
                        .collect();
                    Certificate::Use {
                        guarded: index,
                        guards,
                        then: Box::new(then),
                    }
                }),
                false => certificate,
            },
        };

        let other = (guards.len() == 1)
            .then(|| {
                self.guarded.iter().copied().find(|other| {
                    self.problem
                        .guarded
                        .get(*other as usize)
                        .is_some_and(|guarded| guarded.guards == [mirror.clone()])
                })
            })
            .flatten();
        let mut low_facts = facts;
        low_facts.push(Fact::new(
            Row::of(&mirror),
            named(FactRef::Derived(mark)),
            false,
        ));
        let (low_facts, low_next) = match other {
            Some(other) => self.carried(low_facts, other, mark.saturating_add(1)),
            None => (low_facts, mark.saturating_add(1)),
        };
        let low = self.branch(low_facts, certify, low_next, depth + 1)?;
        let low = match low {
            Outcome::Model(values) => return Ok(Outcome::Model(values)),
            Outcome::NoSolution(certificate) => match (certificate, other) {
                (Some(then), Some(other)) => Some(Certificate::Use {
                    guarded: other,
                    guards: vec![FactRef::Derived(mark)],
                    then: Box::new(then),
                }),
                (certificate, _) => certificate,
            },
        };

        Ok(Outcome::NoSolution(both(
            steps,
            guard,
            BigInt::from(-1),
            low,
            high,
        )))
    }

    /// The facts in hand with every fact one guarded fact carries after
    /// them, numbered from `mark`, and the next number.
    fn carried(&self, facts: Vec<Fact>, index: u32, mark: u32) -> (Vec<Fact>, u32) {
        let mut out = facts;
        let mut next = mark;
        if let Some(guarded) = self.problem.guarded.get(index as usize) {
            for term in &guarded.then {
                out.push(Fact::new(
                    Row::of(term),
                    named(FactRef::Derived(next)),
                    false,
                ));
                next = next.saturating_add(1);
            }
        }
        (out, next)
    }

    /// Splits a difference in three: below, above, and the middle where the
    /// term is pinned to zero, which is where `End::Differ` closes the branch.
    fn split_differ(
        &mut self,
        facts: Vec<Fact>,
        index: u32,
        steps: Vec<Step>,
        mark: u32,
        certify: bool,
        depth: u32,
    ) -> Result<Outcome, String> {
        let term = self
            .problem
            .differ
            .get(index as usize)
            .ok_or_else(|| "a difference the problem does not have".to_owned())?
            .clone();
        let above = mark.saturating_add(1);

        let mut low_facts = facts.clone();
        low_facts.push(Fact::new(
            Row::of(&Linear::constant(BigInt::from(-1)).add(&term.negate())),
            named(FactRef::Derived(mark)),
            false,
        ));
        let low = match self.branch(low_facts, certify, above, depth + 1)? {
            Outcome::Model(values) => return Ok(Outcome::Model(values)),
            Outcome::NoSolution(certificate) => certificate,
        };

        let mut high_facts = facts;
        high_facts.push(Fact::new(
            Row::of(&term),
            named(FactRef::Derived(mark)),
            false,
        ));
        high_facts.push(Fact::new(
            Row::of(&term.add(&Linear::constant(BigInt::from(-1)))),
            named(FactRef::Derived(above)),
            false,
        ));
        let high = match self.branch(high_facts, certify, above.saturating_add(1), depth + 1)? {
            Outcome::Model(values) => return Ok(Outcome::Model(values)),
            Outcome::NoSolution(certificate) => certificate,
        };

        let middle = Certificate::End(EndAt::Differ {
            differ: index,
            up: FactRef::Derived(mark),
            down: FactRef::Derived(above),
        });
        let upper = both(Vec::new(), term.clone(), BigInt::ZERO, Some(middle), high);
        Ok(Outcome::NoSolution(both(
            steps,
            term,
            BigInt::from(-1),
            low,
            upper,
        )))
    }

    /// Takes the unknowns out one at a time until the facts are gone or one of
    /// them cannot hold.
    fn solve(
        &mut self,
        facts: Vec<Fact>,
        certify: bool,
        next: u32,
        depth: u32,
    ) -> Result<Found, String> {
        if depth > MAX_CERTIFICATE {
            return Err("the proof the search was building grew too deep".to_owned());
        }
        let mut emitter = Emitter::new(certify, next);
        // What is in hand stays sorted; what a round makes is merged into it.
        let mut coming = facts;
        let mut facts: Vec<Fact> = Vec::new();
        let mut eliminations: Vec<Elimination> = Vec::new();
        loop {
            self.spend(facts.len() as u64 + coming.len() as u64 + 1)?;
            if depth.saturating_add(number(emitter.steps.len())) > MAX_CERTIFICATE {
                return Err("the proof the search was building grew too deep".to_owned());
            }
            if let Some(bad) = absorb(&mut facts, &mut coming, &mut emitter) {
                let tail = emitter.end(&bad);
                return Ok(Found::NoSolution(
                    tail.map(|tail| close(emitter.steps, tail)),
                ));
            }
            if facts.is_empty() {
                return Ok(Found::Model {
                    eliminations,
                    steps: emitter.steps,
                    next: emitter.next,
                });
            }
            let equalities = equalities(&facts);
            if let Some((plus, minus, unknown)) = equalities.unit {
                let (Some(up), Some(down)) = (facts.get(plus), facts.get(minus)) else {
                    return Err("an equality the search does not have".to_owned());
                };
                eliminations.push(pinned(up, down, unknown, self.natural(unknown)));
                coming = substitute(&mut facts, plus, minus, unknown, &emitter);
                continue;
            }
            // An equality with no coefficient of one leaves a divisibility
            // that no inequality says, so it goes by Pugh's `mod hat` step.
            if let Some(pair) = equalities.first {
                self.spend(64)?;
                (facts, coming) = self.mod_hat(facts, pair, &mut eliminations, &emitter)?;
                continue;
            }
            let Some(chosen) = choose(&tally(&facts)) else {
                return Err("no unknown to take out of a problem that has facts".to_owned());
            };
            let natural = self.natural(chosen);
            let (lowers, uppers) = split_on(&mut facts, chosen);
            if lowers.is_empty() || uppers.is_empty() {
                // Nothing pairs up, so the facts on the one side are met by
                // taking the unknown far enough that way.
                eliminations.push(from(&lowers, &uppers, chosen, natural));
                continue;
            }
            let shadow = shadow(&lowers, &uppers, chosen, &emitter);
            if exact(&lowers, &uppers, chosen) {
                eliminations.push(from(&lowers, &uppers, chosen, natural));
                coming = shadow;
                continue;
            }
            return self.shadows(
                eliminations,
                emitter,
                lowers,
                uppers,
                facts,
                shadow,
                chosen,
                certify,
                depth,
            );
        }
    }

    /// The dark shadow, then the real shadow, then the splinters: the three
    /// answers an elimination that is not exact can have.
    #[allow(clippy::too_many_arguments)]
    fn shadows(
        &mut self,
        mut eliminations: Vec<Elimination>,
        mut emitter: Emitter,
        lowers: Vec<Fact>,
        uppers: Vec<Fact>,
        rest: Vec<Fact>,
        shadow: Vec<Fact>,
        chosen: Unknown,
        certify: bool,
        depth: u32,
    ) -> Result<Found, String> {
        // The dark shadow is stronger than anything the problem proves, so it
        // is searched for a solution only: when it has one, so has the problem.
        let mut dark = rest.clone();
        dark.extend(darken(&lowers, &uppers, &shadow, chosen));
        if let Found::Model {
            eliminations: below,
            ..
        } = self.solve(dark, false, emitter.next, depth + 1)?
        {
            eliminations.push(from(&lowers, &uppers, chosen, self.natural(chosen)));
            eliminations.extend(below);
            return Ok(Found::Model {
                eliminations,
                steps: emitter.steps,
                next: emitter.next,
            });
        }
        // The real shadow is what the problem proves, so a refutation of it
        // refutes the problem.
        let mut real = rest.clone();
        real.extend(shadow);
        if let Found::NoSolution(certificate) =
            self.solve(real, certify, emitter.next, depth + 1)?
        {
            return Ok(Found::NoSolution(
                certificate.map(|tail| close(emitter.steps, tail)),
            ));
        }
        // Between the two: the unknown is pinned to each value that the dark
        // shadow leaves out, and what is left over is exact.
        let plan = plan(&lowers, &uppers, chosen)?;
        let terms: Vec<Row> = lowers.iter().map(|fact| fact.term.clone()).collect();
        let found = self.splinter(
            &rest,
            lowers,
            &uppers,
            &terms,
            &plan,
            0,
            certify,
            emitter.next,
            depth + 1,
        )?;
        match found {
            Found::NoSolution(certificate) => Ok(Found::NoSolution(
                certificate.map(|tail| close(emitter.steps, tail)),
            )),
            Found::Model {
                eliminations: below,
                ..
            } => {
                eliminations.extend(below);
                let next = emitter.next;
                let steps = std::mem::take(&mut emitter.steps);
                Ok(Found::Model {
                    eliminations,
                    steps,
                    next,
                })
            }
        }
    }

    /// One splinter: the unknown is pinned to one value on the low side, and
    /// the lower bound it came from is tightened by one on the high side. Past
    /// the last splinter every lower bound is tightened, and there the dark
    /// shadow follows from the real one, so the elimination ends.
    #[allow(clippy::too_many_arguments)]
    fn splinter(
        &mut self,
        rest: &[Fact],
        lowers: Vec<Fact>,
        uppers: &[Fact],
        terms: &[Row],
        plan: &[(usize, Int)],
        pos: usize,
        certify: bool,
        next: u32,
        depth: u32,
    ) -> Result<Found, String> {
        self.spend(1)?;
        let Some((which, value)) = plan.get(pos) else {
            let mut facts = rest.to_vec();
            facts.extend(lowers);
            facts.extend_from_slice(uppers);
            return self.solve(facts, certify, next, depth);
        };
        let Some(term) = terms.get(*which) else {
            return Err("a splinter of a bound the search does not have".to_owned());
        };
        let above = next.saturating_add(1);

        let mut low_facts = rest.to_vec();
        low_facts.extend(lowers.iter().cloned());
        low_facts.extend_from_slice(uppers);
        low_facts.push(Fact::new(
            Row::constant(value.clone()).add(&term.negate()),
            named(FactRef::Derived(next)),
            false,
        ));
        let low = match self.solve(low_facts, certify, above, depth + 1)? {
            Found::Model {
                eliminations,
                steps,
                next,
            } => {
                return Ok(Found::Model {
                    eliminations,
                    steps,
                    next,
                });
            }
            Found::NoSolution(certificate) => certificate,
        };

        let mut high_lowers = lowers;
        let tight = Fact::new(
            term.add(&Row::constant(-&(value + &Int::ONE))),
            named(FactRef::Derived(next)),
            false,
        );
        match high_lowers.get_mut(*which) {
            Some(slot) => *slot = tight,
            None => return Err("a splinter of a bound the search does not have".to_owned()),
        }
        let high = match self.splinter(
            rest,
            high_lowers,
            uppers,
            terms,
            plan,
            pos + 1,
            certify,
            above,
            depth + 1,
        )? {
            Found::Model {
                eliminations,
                steps,
                next,
            } => {
                return Ok(Found::Model {
                    eliminations,
                    steps,
                    next,
                });
            }
            Found::NoSolution(certificate) => certificate,
        };

        // The split is read against the problem, so the term it cuts on is
        // the one written over the problem's own unknowns.
        Ok(Found::NoSolution(both(
            Vec::new(),
            self.written(term),
            value.to_bigint(),
            low,
            high,
        )))
    }

    /// True for an unknown of the problem, which is a natural number; false
    /// for one the search made, which has no sign.
    fn natural(&self, unknown: Unknown) -> bool {
        unknown.0 < self.problem.unknowns
    }

    /// Pugh's `mod hat` step on an equality with no coefficient of one.
    ///
    /// One unknown of the equality goes and a new one, `σ`, comes: with `m`
    /// one above the smallest coefficient and `b` the symmetric remainder by
    /// `m`, `m σ = Σ b_i x_i + b_c`, and `σ = -Σ floor_hat(a_i / m) x_i -
    /// floor_hat(c / m)` is what `σ` stands for over the unknowns it is made
    /// of. Putting the unknown's new form into a fact moves that fact by a
    /// multiple of the equality, so each fact keeps a proof: the multiple is
    /// added to the sum that makes it, with the half of the equality that has
    /// the right sign.
    fn mod_hat(
        &mut self,
        facts: Vec<Fact>,
        pair: (usize, usize),
        eliminations: &mut Vec<Elimination>,
        emitter: &Emitter,
    ) -> Result<(Vec<Fact>, Vec<Fact>), String> {
        let (plus, minus) = pair;
        let equality = facts
            .get(plus)
            .ok_or_else(|| "an equality the search does not have".to_owned())?
            .term
            .clone();
        let (chosen, smallest) = equality
            .terms
            .iter()
            .min_by_key(|(unknown, coefficient)| (coefficient.abs(), *unknown))
            .map(|(unknown, coefficient)| (*unknown, coefficient.clone()))
            .ok_or_else(|| "an equality with no unknown went to the mod hat step".to_owned())?;
        let sign = if smallest.is_positive() {
            Int::ONE
        } else {
            -Int::ONE
        };
        let modulus = &smallest.abs() + &Int::ONE;

        // What `σ` stands for, and the new form of the unknown that goes.
        let mut stands_for = Row::constant(-quotient(&equality.constant, &modulus));
        let mut rest: Vec<(Unknown, Int)> = Vec::new();
        for (unknown, coefficient) in &equality.terms {
            stands_for = stands_for.add(&Row::new(
                Int::ZERO,
                vec![(*unknown, -quotient(coefficient, &modulus))],
            ));
            if *unknown != chosen {
                rest.push((*unknown, &sign * &remainder(coefficient, &modulus)));
            }
        }
        let made = self.make(&stands_for);
        rest.push((made, -&(&sign * &modulus)));
        let becomes = Row::new(&sign * &remainder(&equality.constant, &modulus), rest);

        eliminations.push(Elimination {
            unknown: chosen,
            natural: self.natural(chosen),
            bounds: vec![
                (BigInt::from(1), becomes.negate().linear()),
                (BigInt::from(-1), becomes.linear()),
            ],
        });

        let (Some(up), Some(down)) = (facts.get(plus).cloned(), facts.get(minus).cloned()) else {
            return Err("an equality the search does not have".to_owned());
        };
        let mut kept: Vec<Fact> = Vec::with_capacity(facts.len());
        let mut changed: Vec<Fact> = Vec::new();
        for fact in facts {
            let coefficient = fact.term.coefficient(chosen).clone();
            if coefficient.is_zero() {
                kept.push(fact);
                continue;
            }
            let moved = &coefficient * &sign;
            let half = if moved.is_positive() { &up } else { &down };
            let carried = emitter.combine(&fact, &Int::ONE, half, &moved.abs());
            changed.push(Fact::new(
                fact.term.without(chosen).add(&becomes.times(&coefficient)),
                carried.parts.clone(),
                false,
            ));
        }
        Ok((kept, changed))
    }
}

/// A `Split` with both sides proved, or nothing when one of them is not.
fn both(
    steps: Vec<Step>,
    term: Linear,
    at: BigInt,
    low: Option<Certificate>,
    high: Option<Certificate>,
) -> Option<Certificate> {
    let (low, high) = (low?, high?);
    Some(close(
        steps,
        Certificate::Split {
            term,
            at,
            low: Box::new(low),
            high: Box::new(high),
        },
    ))
}

/// True when the term is at least zero under the assignment.
fn holds_at(term: &Linear, values: &[BigUint]) -> bool {
    term.evaluate(values)
        .is_some_and(|value| value >= BigInt::ZERO)
}

// ---- one round of the elimination -------------------------------------------

/// Divides each fact by the greatest common divisor of its coefficients,
/// drops the ones that always hold and the ones another fact is stronger
/// than, and gives back the first fact that cannot hold.
///
/// The division is where whole numbers come in: `2x = 2y + 1` is refuted only
/// because both halves round their constant down (`lang.md` 3.1).
fn absorb(facts: &mut Vec<Fact>, coming: &mut Vec<Fact>, emitter: &mut Emitter) -> Option<Fact> {
    if coming.is_empty() {
        return None;
    }
    let mut ready: Vec<Fact> = Vec::with_capacity(coming.len());
    for fact in std::mem::take(coming) {
        let mut fact = fact;
        if !fact.whole {
            let factor = fact.term.gcd();
            // Dividing by one writes a step and says nothing, so only a
            // factor that is really there is taken out.
            if factor > Int::ONE
                && let Some(smaller) = emitter.divide(&fact, &factor)
            {
                fact = smaller;
            }
            fact.whole = true;
        }
        if fact.term.is_constant() {
            if fact.term.constant.is_negative() {
                return Some(fact);
            }
            continue;
        }
        ready.push(fact);
    }
    ready.sort_by(order);
    // What was in hand was in order already, so only what came in is sorted.
    // A round that takes one unknown out of a long chain of truncated `truncated_difference`s
    // changes a handful of facts and leaves the others where they were, and
    // sorting them all again each round would be the square of the chain. A
    // few of them go straight to their place; many are merged.
    if ready.len().saturating_mul(8) < facts.len() {
        for fact in ready {
            match facts.binary_search_by(|had| order(had, &fact)) {
                Ok(_) => {}
                Err(at) => {
                    // The stronger of two facts over the same coefficients is
                    // the one with the smaller constant, and it sorts first.
                    let same = at
                        .checked_sub(1)
                        .and_then(|before| facts.get(before))
                        .is_some_and(|before| before.term.terms == fact.term.terms);
                    if same {
                        continue;
                    }
                    if facts
                        .get(at)
                        .is_some_and(|after| after.term.terms == fact.term.terms)
                    {
                        facts.remove(at);
                    }
                    facts.insert(at, fact);
                }
            }
        }
        return None;
    }
    let held = std::mem::take(facts);
    let mut out: Vec<Fact> = Vec::with_capacity(held.len() + ready.len());
    let mut held = held.into_iter().peekable();
    let mut ready = ready.into_iter().peekable();
    loop {
        let take_held = match (held.peek(), ready.peek()) {
            (Some(one), Some(other)) => order(one, other) != std::cmp::Ordering::Greater,
            (Some(_), None) => true,
            (None, Some(_)) => false,
            (None, None) => break,
        };
        let next = if take_held { held.next() } else { ready.next() };
        if let Some(next) = next {
            out.push(next);
        }
    }
    // Two facts over the same coefficients differ only in the constant, and
    // the smaller constant is the stronger fact.
    out.dedup_by(|a, b| a.term.terms == b.term.terms);
    *facts = out;
    None
}

/// Facts by their coefficients and then by their constant, which is the order
/// the search keeps them in.
fn order(a: &Fact, b: &Fact) -> std::cmp::Ordering {
    a.term
        .terms
        .cmp(&b.term.terms)
        .then_with(|| a.term.constant.cmp(&b.term.constant))
}

/// What the facts say is zero: a pair `t >= 0` and `-t >= 0`.
///
/// The first pair with a coefficient of one is what the search wants, so the
/// walk stops at one as soon as it finds it and gives the first pair it saw
/// otherwise. The facts are sorted, so the other half of a pair is a binary
/// search away.
struct Equalities {
    /// The half where the unknown is positive, the half where it is negative,
    /// and an unknown whose coefficient is one.
    unit: Option<(usize, usize, Unknown)>,
    /// The first pair, whatever its coefficients.
    first: Option<(usize, usize)>,
}

fn equalities(facts: &[Fact]) -> Equalities {
    let mut out = Equalities {
        unit: None,
        first: None,
    };
    for (index, fact) in facts.iter().enumerate() {
        let Some(other) = opposite(facts, &fact.term) else {
            continue;
        };
        if index >= other {
            continue;
        }
        if out.first.is_none() {
            out.first = Some((index, other));
        }
        for (unknown, coefficient) in &fact.term.terms {
            if coefficient.is_unit() {
                out.unit = Some(if coefficient.is_positive() {
                    (index, other, *unknown)
                } else {
                    (other, index, *unknown)
                });
                return out;
            }
        }
    }
    out
}

/// Where the negation of a term sits among the facts, which are sorted.
/// Every fact of every round is looked up, so the negation is compared and
/// never made.
fn opposite(facts: &[Fact], term: &Row) -> Option<usize> {
    facts
        .binary_search_by(|fact| fact.term.cmp_negated(term))
        .ok()
}

/// The two halves of an equality, which pin the unknown to one value.
///
/// Only they are written down. An equality with a coefficient of one gives
/// the unknown exactly, and the facts that named it were moved by the right
/// multiple of the equality, so they hold at that value by construction.
fn pinned(up: &Fact, down: &Fact, unknown: Unknown, natural: bool) -> Elimination {
    let mut bounds: Vec<(BigInt, Linear)> = Vec::with_capacity(2);
    for fact in [up, down] {
        let coefficient = fact.term.coefficient(unknown);
        if !coefficient.is_zero() {
            bounds.push((coefficient.to_bigint(), fact.term.without(unknown).linear()));
        }
    }
    Elimination {
        unknown,
        natural,
        bounds,
    }
}

/// The same, from facts already split into the two sides.
fn from(lowers: &[Fact], uppers: &[Fact], unknown: Unknown, natural: bool) -> Elimination {
    let mut bounds: Vec<(BigInt, Linear)> = Vec::with_capacity(lowers.len() + uppers.len());
    for fact in lowers.iter().chain(uppers.iter()) {
        let coefficient = fact.term.coefficient(unknown);
        if !coefficient.is_zero() {
            bounds.push((coefficient.to_bigint(), fact.term.without(unknown).linear()));
        }
    }
    Elimination {
        unknown,
        natural,
        bounds,
    }
}

/// `term * by`, where `by` may be negative.
fn times(term: &Linear, by: &BigInt) -> Linear {
    Linear::new(
        &term.constant * by,
        term.terms
            .iter()
            .map(|(unknown, coefficient)| (*unknown, coefficient * by))
            .collect(),
    )
}

/// `value` taken to the nearest side of zero by `modulus`: the remainder that
/// lies in `-modulus / 2` to `modulus / 2`. `modulus` is above zero.
fn remainder(value: &Int, modulus: &Int) -> Int {
    value - &(&quotient(value, modulus) * modulus)
}

/// `value / modulus` rounded to the nearest whole number, halves up. It is
/// the quotient that `remainder` leaves, so `value = quotient * modulus +
/// remainder`. A `modulus` of zero, which no caller passes, gives zero.
fn quotient(value: &Int, modulus: &Int) -> Int {
    let two = Int::from(2u32);
    (&(value * &two) + modulus)
        .div_floor(&(modulus * &two))
        .unwrap_or(Int::ZERO)
}

/// The facts with the unknown replaced by what the equality says it is. The
/// right multiple of the half that has the opposite sign cancels it, so every
/// multiplier is a natural number and each new fact is one `Sum`.
fn substitute(
    facts: &mut Vec<Fact>,
    plus: usize,
    minus: usize,
    unknown: Unknown,
    emitter: &Emitter,
) -> Vec<Fact> {
    let (Some(up), Some(down)) = (facts.get(plus).cloned(), facts.get(minus).cloned()) else {
        return Vec::new();
    };
    // A fact that does not name the unknown stays where it is, in order, and
    // is not copied: a chain of truncated `truncated_difference`s leaves most facts untouched
    // by each substitution.
    let touched: Vec<Fact> = facts
        .extract_if(.., |fact| !fact.term.coefficient(unknown).is_zero())
        .collect();
    let mut changed: Vec<Fact> = Vec::with_capacity(touched.len());
    for fact in touched {
        if fact.term == up.term || fact.term == down.term {
            continue;
        }
        let coefficient = fact.term.coefficient(unknown);
        let half = if coefficient.is_positive() {
            &down
        } else {
            &up
        };
        changed.push(emitter.combine(&fact, &Int::ONE, half, &coefficient.abs()));
    }
    changed
}

/// How many bounds of each side an unknown has, and whether all of those on a
/// side have a coefficient of one.
struct Sides {
    lowers: usize,
    uppers: usize,
    unit_low: bool,
    unit_up: bool,
    /// The largest coefficient the unknown has anywhere. Taking the smallest
    /// of those out first keeps the coefficients of what is left small, and
    /// small coefficients are few splinters.
    most: Int,
}

/// The bounds of every unknown the facts name, counted in one walk over them.
///
/// It is one walk and not one for each unknown: a problem that brings a long
/// chain of truncated `truncated_difference`s in has as many unknowns as facts, and counting
/// each unknown against every fact would be the square of that at every
/// branch.
fn tally(facts: &[Fact]) -> BTreeMap<Unknown, Sides> {
    let mut out: BTreeMap<Unknown, Sides> = BTreeMap::new();
    for fact in facts {
        for (unknown, coefficient) in &fact.term.terms {
            let sides = out.entry(*unknown).or_insert(Sides {
                lowers: 0,
                uppers: 0,
                unit_low: true,
                unit_up: true,
                most: Int::ZERO,
            });
            let unit = coefficient.is_unit();
            let size = coefficient.abs();
            if size > sides.most {
                sides.most = size;
            }
            if coefficient.is_positive() {
                sides.lowers = sides.lowers.saturating_add(1);
                sides.unit_low &= unit;
            } else {
                sides.uppers = sides.uppers.saturating_add(1);
                sides.unit_up &= unit;
            }
        }
    }
    out
}

/// The unknown to take out next: the ones nothing pairs up first, then the
/// exact eliminations, then the fewest pairs of bounds.
fn choose(tally: &BTreeMap<Unknown, Sides>) -> Option<Unknown> {
    let mut best: Option<(u8, usize, Int, Unknown)> = None;
    for (unknown, sides) in tally {
        let rank = if sides.lowers == 0 || sides.uppers == 0 {
            0
        } else if sides.unit_low || sides.unit_up {
            1
        } else {
            2
        };
        let key = (
            rank,
            sides.lowers.saturating_mul(sides.uppers),
            sides.most.clone(),
            *unknown,
        );
        if best.as_ref().is_none_or(|had| key < *had) {
            best = Some(key);
        }
    }
    best.map(|(_, _, _, unknown)| unknown)
}

/// The facts split into the lower bounds of the unknown, its upper bounds,
/// and the rest.
fn split_on(facts: &mut Vec<Fact>, unknown: Unknown) -> (Vec<Fact>, Vec<Fact>) {
    let touched: Vec<Fact> = facts
        .extract_if(.., |fact| !fact.term.coefficient(unknown).is_zero())
        .collect();
    let mut lowers = Vec::new();
    let mut uppers = Vec::new();
    for fact in touched {
        if fact.term.coefficient(unknown).is_positive() {
            lowers.push(fact);
        } else {
            uppers.push(fact);
        }
    }
    (lowers, uppers)
}

/// True when every pair of a lower and an upper bound has a coefficient of one
/// on one of its two sides. Then no solution of the shadow is lost.
fn exact(lowers: &[Fact], uppers: &[Fact], unknown: Unknown) -> bool {
    let unit = |fact: &Fact| fact.term.coefficient(unknown).is_unit();
    lowers.iter().all(unit) || uppers.iter().all(unit)
}

/// The real shadow: each lower bound with each upper bound, multiplied so that
/// the unknown cancels.
fn shadow(lowers: &[Fact], uppers: &[Fact], unknown: Unknown, emitter: &Emitter) -> Vec<Fact> {
    let mut out = Vec::with_capacity(lowers.len() * uppers.len());
    for low in lowers {
        let a = low.term.coefficient(unknown).abs();
        for up in uppers {
            let b = up.term.coefficient(unknown).abs();
            out.push(emitter.combine(up, &a, low, &b));
        }
    }
    out
}

/// The dark shadow: the real shadow with `(a - 1) (b - 1)` taken off each
/// term. Where it holds there is a whole number between the two bounds, so a
/// solution of it is a solution of the problem.
fn darken(lowers: &[Fact], uppers: &[Fact], shadow: &[Fact], unknown: Unknown) -> Vec<Fact> {
    let mut out = Vec::with_capacity(shadow.len());
    let mut at = 0;
    for low in lowers {
        let a = low.term.coefficient(unknown);
        for up in uppers {
            let b = -up.term.coefficient(unknown);
            if let Some(fact) = shadow.get(at) {
                let away = &(a - &Int::ONE) * &(&b - &Int::ONE);
                out.push(Fact::new(
                    Row {
                        constant: &fact.term.constant - &away,
                        terms: fact.term.terms.clone(),
                    },
                    Vec::new(),
                    false,
                ));
            }
            at += 1;
        }
    }
    out
}

/// The splinters: for each lower bound `a x + r >= 0` and the largest upper
/// coefficient `b`, the values `a x + r = v` for `v` from zero to
/// `(a b - a - b) / b`. Past them the dark shadow follows from the real one.
fn plan(lowers: &[Fact], uppers: &[Fact], unknown: Unknown) -> Result<Vec<(usize, Int)>, String> {
    let mut largest = Int::ZERO;
    for up in uppers {
        let b = -up.term.coefficient(unknown);
        if b > largest {
            largest = b;
        }
    }
    if !largest.is_positive() {
        return Err("an elimination with no upper bound went to the splinters".to_owned());
    }
    let mut out: Vec<(usize, Int)> = Vec::new();
    for (which, low) in lowers.iter().enumerate() {
        let a = low.term.coefficient(unknown);
        let top = (&(&(a * &largest) - a) - &largest).div_floor(&largest);
        let Some(Ok(top)) = top.map(|top| i64::try_from(&top.to_bigint())) else {
            return Err("a bound pinned its unknown to too many values".to_owned());
        };
        // The range belongs to this bound alone, so it is counted alone: two
        // bounds that each pin a few dozen values are still a search.
        if usize::try_from(top).is_ok_and(|top| top >= MAX_SPLINTERS) {
            return Err("a bound pinned its unknown to too many values".to_owned());
        }
        for value in 0..=top {
            out.push((which, Int::from(value)));
        }
    }
    if out.is_empty() {
        return Err("an elimination that is not exact left no splinter".to_owned());
    }
    Ok(out)
}
