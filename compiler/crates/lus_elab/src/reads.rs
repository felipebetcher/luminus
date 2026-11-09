//! What the decision of a hole keeps of its scope from one hole to the next
//! (`lang.md` 3.1).
//!
//! The holes of a definition are decided one after the other, each under the
//! binders and the hypotheses that stood where it was written. Two holes of
//! one block share most of them, so what the decision reads of a binder or
//! of a hypothesis is kept here and read once.
//!
//! What is kept here is what a decision makes of a hypothesis: the text of
//! its type, whether that holds a read of a content, and its proof written
//! with every solution, by the local the hypothesis is. Then the reading of
//! the first hypotheses of the last scope as a problem of 3.1: the holes of
//! a body stand under the same first hypotheses and more after them, so the
//! next hole reads only what is new. And the components of those problems
//! that a search found to have a solution, which the next hole does not
//! search again, and the decision of each whole problem, which a problem
//! asked again takes. Only what holds no unknown is kept. It
//! is right while the solutions it was read under stand, so it is dropped
//! whole when a solution is taken back and when the context goes back to a
//! checkpoint. What is read while a `match` branch defines a variable is
//! read under that definition, and is not kept. The value of a hypothesis
//! under the binders of a hole is kept with its local
//! ([`crate::tokens::FactKept<'r>`]).
//!
//! The value of the type of each binder a hole stands under is kept too,
//! by the term the type is written as and the place of the binder: the
//! holes of a body stand under the same binders, and a type with no unknown
//! is the same value under each. One whose reading looked at the
//! definitions of the branches is not kept. A value reads only nodes the
//! store held when it was read, so it is kept while the store stands as
//! it was then: no rewind cut back below it and no node it held was
//! written over. A rewind to a mark taken after it leaves it standing. Past a
//! checkpoint the context goes back to, a value is kept when it was read
//! before the checkpoint: the solutions and the globals it was read from
//! are there again as they were.
//!
//! Last, the scope of the last goal as the decision prepared it: its facts,
//! the steps taken on them, and what the decision read of them. It is known
//! by the read of its site, which holds the definitions of the branches
//! there, and by the solutions, and is kept while the store stands as it
//! was when it was read, so it serves the next goal asked in the same
//! scope and no other.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use lus_core::arith::translate::Kept;
use lus_core::eval::Cx;
use lus_core::value::Value;
use lus_decide::omega::{Decided, Decision, Solved, decide_within};
use lus_term::arith::problem::Problem;
use lus_term::ids::{Lvl, TermId};
use lus_term::store::StoreStamp;

use crate::holes::{Prepared, ScopeKey};
use crate::tokens::FactKept;

/// What was read of the scope of the holes decided so far.
#[derive(Default)]
pub struct Reads<'r> {
    /// How many solutions had been taken back when the first of it was
    /// read.
    taken_back: Cell<u64>,
    /// What was read of a hypothesis, by the local it is.
    facts: RefCell<BTreeMap<u64, FactRead<'r>>>,
    /// The reading of the first hypotheses of the last hole.
    reading: RefCell<Option<Reading<'r>>>,
    /// When each hypothesis of the reading a hole goes on from was read,
    /// between [`Reads::reading`] and [`Reads::keep_reading`].
    going_on: RefCell<Vec<When>>,
    /// The components of the problems of 3.1 that a search found to have a
    /// solution, by what they state.
    solved: RefCell<Solved>,
    /// The decisions of the problems of 3.1 searched so far.
    decided: RefCell<Decided>,
    /// What was prepared of the last scope a goal was decided in, for the
    /// next goal asked there.
    prepared: RefCell<Option<Rc<Prepared<'r>>>>,
    /// The value of the type of a binder of a hole.
    binder_types: RefCell<BinderTypes<'r>>,
}

/// The value of the type of each binder read, by the term of the type and
/// the place of the binder. Each value comes with the count of values kept
/// before it, which tells it from a checkpoint, and with the stamp of the
/// store when it was read.
#[derive(Default)]
struct BinderTypes<'r> {
    values: BTreeMap<(TermId, u32), (Value<'r>, u64, StoreStamp)>,
    kept: u64,
}

/// The reading of the first hypotheses of a hole as a problem of 3.1.
struct Reading<'r> {
    /// The depth it was read at.
    depth: Lvl,
    /// Each hypothesis it read, by its local and the term of its proof.
    first: Vec<(u64, TermId)>,
    /// For each of them, when it was read: how many terms the store held,
    /// and the innermost local definition in force.
    when: Vec<When>,
    kept: Kept<'r>,
}

/// When a hypothesis of a reading was read.
#[derive(Clone, Copy)]
struct When {
    terms: u32,
    defs: Option<lus_core::eval::DefStamp>,
}

/// What the decision read of one hypothesis.
#[derive(Clone, Default)]
pub(crate) struct FactRead<'r> {
    /// Its type as a report writes it, with the names in scope it was
    /// written under: a binder of the type that one of them names is
    /// written apart from it, as `at'1`.
    pub shown: Option<(u64, String)>,
    /// Whether its type holds no read of a content, when that was asked.
    pub no_read: Option<bool>,
    /// Its proof written with every solution, once that and its type hold
    /// no unknown: what it was written from and under how many binders.
    proof: Option<(Rc<FactKept<'r>>, Lvl, TermId)>,
}

impl<'r> Reads<'r> {
    /// Forgets everything.
    pub fn clear(&self) {
        self.clear_but_binder_types();
        self.clear_decisions();
        self.binder_types.borrow_mut().values.clear();
    }

    /// Forgets everything but the values of the types of binders.
    fn clear_but_binder_types(&self) {
        self.facts.borrow_mut().clear();
        self.reading.replace(None);
        self.going_on.borrow_mut().clear();
        self.prepared.replace(None);
    }

    /// Forgets the decisions of problems too. A decision is a function of
    /// the problem alone, numbers and nothing of the program, so a rewind
    /// keeps them: an attempt that goes back and reads the same scope again
    /// asks the same problems, and they are not searched again. A new
    /// definition starts with none.
    fn clear_decisions(&self) {
        self.solved.borrow_mut().clear();
        self.decided.borrow_mut().clear();
    }

    /// How many values of types of binders were kept so far: a checkpoint
    /// notes it, and going back to it keeps those.
    pub fn binder_types_kept(&self) -> u64 {
        self.binder_types.borrow().kept
    }

    /// Forgets what the context going back to a checkpoint takes back.
    /// `kept` is the count of values of types of binders when the
    /// checkpoint was taken. A value kept before the checkpoint was read
    /// from solutions and globals that were there at the checkpoint and are
    /// there again as they were; its stamp says whether the nodes are.
    ///
    /// The reading kept is kept too when it was kept before the checkpoint:
    /// when the store held fewer terms than `terms`, the count the store is
    /// taken back to. What it names was made before the checkpoint, and is
    /// not handed out again.
    pub fn go_back(&self, kept: u64, terms: u32) {
        // A reading goes on from the one before it, so what was read before
        // the checkpoint is a first part of it, cut back to.
        let reading = self.reading.take().and_then(|mut reading| {
            let before = reading
                .when
                .iter()
                .take_while(|when| when.terms < terms)
                .count();
            (before > 0).then(|| {
                reading.kept.truncate(before);
                reading.first.truncate(before);
                reading.when.truncate(before);
                reading
            })
        });
        self.clear_but_binder_types();
        self.reading.replace(reading);
        self.binder_types
            .borrow_mut()
            .values
            .retain(|_, (_, number, _)| *number < kept);
    }

    /// Decides a problem of 3.1 as [`decide_within`] does. A problem
    /// decided before is not searched again, and no component that an
    /// earlier search found to have a solution is (`lang.md` 3.1: each
    /// component is decided alone).
    pub(crate) fn decide(
        &self,
        cx: &Cx<'r>,
        problem: &Problem,
        goal: &[u32],
        budget: u64,
    ) -> Decision {
        let counts = cx.decisions();
        let (decision, searched) =
            match (self.decided.try_borrow_mut(), self.solved.try_borrow_mut()) {
                (Ok(mut decided), Ok(mut solved)) => {
                    decided.decide_counted(problem, goal, budget, &mut solved)
                }
                _ => (decide_within(problem, goal, budget), true),
            };
        let count = match searched {
            true => &counts.problems_searched,
            false => &counts.problems_remembered,
        };
        count.set(count.get().saturating_add(1));
        decision
    }

    /// Whether what is kept may be read and added to where the decision
    /// stands: no local definition is in force. What was read before a
    /// solution was taken back is dropped here.
    pub(crate) fn stands(&self, cx: &Cx<'r>) -> bool {
        self.forget_taken_back(cx);
        cx.def_count() == 0
    }

    /// Drops what was read before a solution was taken back.
    fn forget_taken_back(&self, cx: &Cx<'r>) {
        let taken_back = cx.metas().taken_back();
        if self.taken_back.get() != taken_back {
            // The decisions of problems stand: they read nothing a solution
            // gave.
            self.clear_but_binder_types();
            self.binder_types.borrow_mut().values.clear();
            self.taken_back.set(taken_back);
        }
    }

    /// What was prepared of a scope, when it is the last one a goal was
    /// decided in and the store stands as it was when it was last kept. It
    /// is read under the definitions of the branches of its site, which its
    /// key says.
    pub(crate) fn prepared(&self, cx: &Cx<'r>, key: &ScopeKey) -> Option<Rc<Prepared<'r>>> {
        self.forget_taken_back(cx);
        self.prepared
            .borrow()
            .as_ref()
            .filter(|prepared| prepared.key() == key && cx.store().stands(prepared.store()))
            .cloned()
    }

    /// Keeps what was prepared of a scope for the next goal.
    pub(crate) fn keep_prepared(&self, prepared: Rc<Prepared<'r>>) {
        self.prepared.replace(Some(prepared));
    }

    /// The value of the type of the binder at place `at` of a hole, which
    /// the term `ty` writes under the binders before it, when it was kept.
    pub(crate) fn binder_type(&self, cx: &Cx<'r>, ty: TermId, at: u32) -> Option<Value<'r>> {
        self.forget_taken_back(cx);
        let kept = self.binder_types.borrow();
        kept.values
            .get(&(ty, at))
            .filter(|(_, _, store)| cx.store().stands(*store))
            .map(|(value, ..)| *value)
    }

    /// Keeps the value of the type of a binder, whose term holds no
    /// unknown and whose reading looked at no definition of a branch.
    pub(crate) fn keep_binder_type(&self, cx: &Cx<'r>, ty: TermId, at: u32, value: Value<'r>) {
        let mut kept = self.binder_types.borrow_mut();
        let number = kept.kept;
        kept.kept = number.saturating_add(1);
        kept.values
            .insert((ty, at), (value, number, cx.store().stamp()));
    }

    /// What was read of the hypothesis a local is.
    pub(crate) fn fact(&self, local: u64) -> FactRead<'r> {
        self.facts.borrow().get(&local).cloned().unwrap_or_default()
    }

    /// Keeps what was read of the hypothesis a local is.
    pub(crate) fn keep_fact(&self, local: u64, keep: impl FnOnce(&mut FactRead<'r>)) {
        keep(self.facts.borrow_mut().entry(local).or_default());
    }

    /// The proof of a hypothesis written with every solution under `arity`
    /// binders, when it was kept from these values.
    pub(crate) fn proof(&self, fact: &Rc<FactKept<'r>>, arity: Lvl) -> Option<TermId> {
        let facts = self.facts.borrow();
        let (from, under, term) = facts.get(&fact.local)?.proof.as_ref()?;
        (Rc::ptr_eq(from, fact) && *under == arity).then_some(*term)
    }

    /// Keeps the proof of a hypothesis written with every solution under
    /// `arity` binders. It holds no unknown, so no later solution changes
    /// it.
    pub(crate) fn keep_proof(&self, fact: &Rc<FactKept<'r>>, arity: Lvl, term: TermId) {
        self.keep_fact(fact.local, |read| {
            read.proof = Some((Rc::clone(fact), arity, term));
        });
    }

    /// The kept reading of the hypotheses that `first` begins with, read at
    /// `depth`: the reading of the last hole, cut back to the hypotheses the
    /// two share at their start. A hypothesis is the same one when its
    /// local and the term of its proof are: that term is written once for
    /// the values kept with the local.
    ///
    /// Unlike the other things kept, it is taken under local definitions:
    /// a value names its variables by level, so a reading made under fewer
    /// binders holds under more, and under the same definitions with only
    /// definitions of later locals added.
    pub(crate) fn reading(&self, cx: &Cx<'r>, depth: Lvl, first: &[(u64, TermId)]) -> Kept<'r> {
        self.forget_taken_back(cx);
        self.going_on.borrow_mut().clear();
        let Some(Reading {
            depth: at,
            first: read,
            mut when,
            mut kept,
        }) = self.reading.take()
        else {
            return Kept::default();
        };
        // The definitions in force when the first of it was read are in
        // force still, with only later locals defined since.
        let defs = when.first().and_then(|first| first.defs);
        if !cx.defs_since_are_at_or_above(defs, at) {
            return Kept::default();
        }
        // A reading holds under more binders than it was made under
        // (`lus_core::arith::translate::Kept`).
        if at.0 > depth.0 {
            return Kept::default();
        }
        let shared = read
            .iter()
            .zip(first)
            .take_while(|(one, other)| one == other)
            .count();
        kept.truncate(shared);
        when.truncate(shared);
        self.going_on.replace(when);
        kept
    }

    /// Keeps the reading of the first hypotheses of a hole for the next.
    pub(crate) fn keep_reading(
        &self,
        cx: &Cx<'r>,
        depth: Lvl,
        mut first: Vec<(u64, TermId)>,
        kept: Kept<'r>,
    ) {
        first.truncate(kept.read());
        let mut when = std::mem::take(&mut *self.going_on.borrow_mut());
        when.truncate(first.len());
        let now = When {
            terms: cx.store().term_count(),
            defs: cx.innermost_def(),
        };
        when.resize(first.len(), now);
        self.reading.replace(Some(Reading {
            depth,
            first,
            when,
            kept,
        }));
    }
}
