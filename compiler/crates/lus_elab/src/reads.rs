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
//! ([`crate::tokens::FactKept`]).
//!
//! The value of the type of each binder a hole stands under is kept too,
//! by the term the type is written as and the place of the binder: the
//! holes of a body stand under the same binders, and a type with no unknown
//! is the same value under each. One whose reading looked at the
//! definitions of the branches is not kept. A value reads only nodes the
//! store held when it was read, so it is kept while none of those is
//! written over, and past a checkpoint the context goes back to when it
//! was read before the checkpoint: the nodes, the solutions and the
//! globals it was read from are there again as they were. Any other change
//! to the store drops them all.
//!
//! Last, the scope of the last goal as the decision prepared it: its facts,
//! the steps taken on them, and what the decision read of them. It is known
//! by the read of its site, which holds the definitions of the branches
//! there, and by the solutions and the store, so it serves the next goal
//! asked in the same scope and no other.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use lus_core::arith::problem::Problem;
use lus_core::arith::translate::Kept;
use lus_core::eval::Cx;
use lus_core::ids::{Lvl, TermId};
use lus_core::value::Value;
use lus_decide::omega::{Decided, Decision, Solved, decide_within};

use crate::holes::{Prepared, ScopeKey};
use crate::tokens::FactKept;

/// What was read of the scope of the holes decided so far.
#[derive(Default)]
pub struct Reads {
    /// How many solutions had been taken back when the first of it was
    /// read.
    taken_back: Cell<u64>,
    /// What was read of a hypothesis, by the local it is.
    facts: RefCell<BTreeMap<u64, FactRead>>,
    /// The reading of the first hypotheses of the last hole.
    reading: RefCell<Option<Reading>>,
    /// The components of the problems of 3.1 that a search found to have a
    /// solution, by what they state.
    solved: RefCell<Solved>,
    /// The decisions of the problems of 3.1 searched so far.
    decided: RefCell<Decided>,
    /// What was prepared of the last scope a goal was decided in, for the
    /// next goal asked there.
    prepared: RefCell<Option<Rc<Prepared>>>,
    /// The value of the type of a binder of a hole.
    binder_types: RefCell<BinderTypes>,
    /// The table of the equations of the scopes read so far, for each
    /// binders the atoms of a goal of 3.1 are read under.
    equations: RefCell<Vec<crate::holes::Equations>>,
}

/// The value of the type of each binder read, by the term of the type and
/// the place of the binder, with the count of rewrites of the store they
/// stand under. Each value comes with the count of values kept before it,
/// which tells it from a checkpoint, and with how many nodes the store held
/// when it was read.
#[derive(Default)]
struct BinderTypes {
    rewrites: u64,
    values: BTreeMap<(TermId, u32), (Value, u64, u32)>,
    kept: u64,
}

/// The reading of the first hypotheses of a hole as a problem of 3.1.
struct Reading {
    /// The depth it was read at.
    depth: Lvl,
    /// Each hypothesis it read, by its local and the term of its proof.
    first: Vec<(u64, TermId)>,
    kept: Kept,
}

/// What the decision read of one hypothesis.
#[derive(Clone, Default)]
pub(crate) struct FactRead {
    /// Its type as a report writes it, with the names in scope it was
    /// written under: a binder of the type that one of them names is
    /// written apart from it, as `at'1`.
    pub shown: Option<(u64, String)>,
    /// Whether its type holds no read of a content, when that was asked.
    pub no_read: Option<bool>,
    /// Its proof written with every solution, once that and its type hold
    /// no unknown: what it was written from and under how many binders.
    proof: Option<(Rc<FactKept>, Lvl, TermId)>,
}

impl Reads {
    /// Forgets everything.
    pub fn clear(&self) {
        self.clear_but_binder_types();
        self.binder_types.borrow_mut().values.clear();
    }

    /// Forgets everything but the values of the types of binders.
    fn clear_but_binder_types(&self) {
        self.facts.borrow_mut().clear();
        self.reading.replace(None);
        self.solved.borrow_mut().clear();
        self.decided.borrow_mut().clear();
        self.prepared.replace(None);
        self.equations.borrow_mut().clear();
    }

    /// How many values of types of binders were kept so far: a checkpoint
    /// notes it, and going back to it keeps those.
    pub fn binder_types_kept(&self) -> u64 {
        self.binder_types.borrow().kept
    }

    /// Forgets what the context going back to a checkpoint takes back.
    /// `rewrites` is the count of rewrites of the store before it went
    /// back, and `kept` the count of values of types of binders when the
    /// checkpoint was taken. A value that still stood and was kept before
    /// the checkpoint was read from nodes, solutions and globals that were
    /// there at the checkpoint and are there again as they were.
    pub fn go_back(&self, cx: &Cx, rewrites: u64, kept: u64) {
        crate::prof::count("reads.clear.go_back", 1);
        if !self.equations.borrow().is_empty() {
            crate::prof::count("reads.clear.go_back.with_tables", 1);
        }
        self.clear_but_binder_types();
        let mut types = self.binder_types.borrow_mut();
        if types.rewrites == rewrites {
            types.values.retain(|_, (_, number, _)| *number < kept);
            types.rewrites = cx.store().rewrites();
        } else {
            types.values.clear();
        }
    }

    /// Forgets the values of types of binders that the node `node`, just
    /// written over, may stand in: those read when the store held it.
    /// `rewrites` is the count of rewrites of the store before the write.
    pub fn written_over(&self, cx: &Cx, node: TermId, rewrites: u64) {
        let mut types = self.binder_types.borrow_mut();
        if types.rewrites == rewrites {
            types
                .values
                .retain(|_, (_, _, terms)| *terms <= node.index());
            types.rewrites = cx.store().rewrites();
        } else {
            types.values.clear();
        }
    }

    /// Decides a problem of 3.1 as [`decide_within`] does. A problem
    /// decided before is not searched again, and no component that an
    /// earlier search found to have a solution is (`lang.md` 3.1: each
    /// component is decided alone).
    pub(crate) fn decide(&self, problem: &Problem, goal: &[u32], budget: u64) -> Decision {
        match (self.decided.try_borrow_mut(), self.solved.try_borrow_mut()) {
            (Ok(mut decided), Ok(mut solved)) => decided.decide(problem, goal, budget, &mut solved),
            _ => decide_within(problem, goal, budget),
        }
    }

    /// Whether what is kept may be read and added to where the decision
    /// stands: no local definition is in force. What was read before a
    /// solution was taken back is dropped here.
    pub(crate) fn stands(&self, cx: &Cx) -> bool {
        self.forget_taken_back(cx);
        cx.def_count() == 0
    }

    /// Drops what was read before a solution was taken back.
    pub(crate) fn forget_taken_back(&self, cx: &Cx) {
        let taken_back = cx.metas().taken_back();
        if self.taken_back.get() != taken_back {
            crate::prof::count("reads.clear.taken_back", 1);
            self.clear();
            self.taken_back.set(taken_back);
        }
    }

    /// What was prepared of a scope, when it is the last one a goal was
    /// decided in. It is read under the definitions of the branches of
    /// its site, which its key says.
    pub(crate) fn prepared(&self, cx: &Cx, key: &ScopeKey) -> Option<Rc<Prepared>> {
        self.forget_taken_back(cx);
        self.prepared
            .borrow()
            .as_ref()
            .filter(|prepared| prepared.key() == key)
            .cloned()
    }

    /// Keeps what was prepared of a scope for the next goal.
    pub(crate) fn keep_prepared(&self, prepared: Rc<Prepared>) {
        self.prepared.replace(Some(prepared));
    }

    /// The value of the type of the binder at place `at` of a hole, which
    /// the term `ty` writes under the binders before it, when it was kept.
    pub(crate) fn binder_type(&self, cx: &Cx, ty: TermId, at: u32) -> Option<Value> {
        self.forget_taken_back(cx);
        let kept = self.binder_types.borrow();
        if kept.rewrites != cx.store().rewrites() {
            return None;
        }
        kept.values.get(&(ty, at)).map(|(value, ..)| value.clone())
    }

    /// Keeps the value of the type of a binder, whose term holds no
    /// unknown and whose reading looked at no definition of a branch.
    pub(crate) fn keep_binder_type(&self, cx: &Cx, ty: TermId, at: u32, value: Value) {
        let mut kept = self.binder_types.borrow_mut();
        let now = cx.store().rewrites();
        if kept.rewrites != now {
            kept.values.clear();
            kept.rewrites = now;
        }
        let number = kept.kept;
        kept.kept = number.saturating_add(1);
        let terms = cx.store().term_count();
        kept.values.insert((ty, at), (value, number, terms));
    }

    /// The table of the equations read under these binders, taken out to
    /// be added to, or an empty one.
    pub(crate) fn take_equations(
        &self,
        key: &crate::holes::EquationsKey,
    ) -> Option<crate::holes::Equations> {
        let mut kept = self.equations.borrow_mut();
        crate::prof::count("tables.kept_at_take", kept.len() as u64);
        if kept
            .iter()
            .any(|table| table.key().depth_types() == key.depth_types())
        {
            crate::prof::count("tables.same_binders", 1);
        }
        let at = kept.iter().position(|table| table.key() == key)?;
        Some(kept.swap_remove(at))
    }

    /// Keeps the table of the equations read under its binders.
    pub(crate) fn keep_equations(&self, table: crate::holes::Equations) {
        self.equations.borrow_mut().push(table);
    }

    /// What was read of the hypothesis a local is.
    pub(crate) fn fact(&self, local: u64) -> FactRead {
        self.facts.borrow().get(&local).cloned().unwrap_or_default()
    }

    /// Keeps what was read of the hypothesis a local is.
    pub(crate) fn keep_fact(&self, local: u64, keep: impl FnOnce(&mut FactRead)) {
        keep(self.facts.borrow_mut().entry(local).or_default());
    }

    /// The proof of a hypothesis written with every solution under `arity`
    /// binders, when it was kept from these values.
    pub(crate) fn proof(&self, fact: &Rc<FactKept>, arity: Lvl) -> Option<TermId> {
        let facts = self.facts.borrow();
        let (from, under, term) = facts.get(&fact.local)?.proof.as_ref()?;
        (Rc::ptr_eq(from, fact) && *under == arity).then_some(*term)
    }

    /// Keeps the proof of a hypothesis written with every solution under
    /// `arity` binders. It holds no unknown, so no later solution changes
    /// it.
    pub(crate) fn keep_proof(&self, fact: &Rc<FactKept>, arity: Lvl, term: TermId) {
        self.keep_fact(fact.local, |read| {
            read.proof = Some((Rc::clone(fact), arity, term));
        });
    }

    /// The kept reading of the hypotheses that `first` begins with, read at
    /// `depth`: the reading of the last hole, cut back to the hypotheses the
    /// two share at their start. A hypothesis is the same one when its
    /// local and the term of its proof are: that term is written once for
    /// the values kept with the local.
    pub(crate) fn reading(&self, depth: Lvl, first: &[(u64, TermId)]) -> Kept {
        let Some(Reading {
            depth: at,
            first: read,
            mut kept,
        }) = self.reading.take()
        else {
            return Kept::default();
        };
        if at != depth {
            return Kept::default();
        }
        let shared = read
            .iter()
            .zip(first)
            .take_while(|(one, other)| one == other)
            .count();
        kept.truncate(shared);
        kept
    }

    /// Keeps the reading of the first hypotheses of a hole for the next.
    pub(crate) fn keep_reading(&self, depth: Lvl, mut first: Vec<(u64, TermId)>, kept: Kept) {
        first.truncate(kept.read());
        self.reading.replace(Some(Reading { depth, first, kept }));
    }
}
