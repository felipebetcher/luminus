//! What the decision of a hole keeps of its scope from one hole to the next
//! (`lang.md` 3.1).
//!
//! The holes of a definition are decided one after the other, each under the
//! binders and the hypotheses that stood where it was written. Two holes of
//! one block share most of them, so what the decision reads of a binder or
//! of a hypothesis is kept here and read once.
//!
//! What is kept here is what a decision makes of the type of a hypothesis:
//! its text, and whether it holds a read of a content. It is kept by the
//! local the hypothesis is, and only for a type that holds no unknown. It
//! is right while the solutions it was read under stand, so it is dropped
//! whole when a solution is taken back and when the context goes back to a
//! checkpoint. What is read while a `match` branch defines a variable is
//! read under that definition, and is not kept. The value of a hypothesis
//! under the binders of a hole is kept with its local
//! ([`crate::tokens::FactKept`]).

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

use lus_core::eval::Cx;

/// What was read of the scope of the holes decided so far.
#[derive(Default)]
pub struct Reads {
    /// How many solutions had been taken back when the first of it was
    /// read.
    taken_back: Cell<u64>,
    /// What was read of a hypothesis, by the local it is.
    facts: RefCell<BTreeMap<u64, FactRead>>,
}

/// What the decision read of one hypothesis.
#[derive(Clone, Default)]
pub(crate) struct FactRead {
    /// Its type as a report writes it.
    pub shown: Option<String>,
    /// Whether its type holds no read of a content, when that was asked.
    pub no_read: Option<bool>,
}

impl Reads {
    /// Forgets everything.
    pub fn clear(&self) {
        self.facts.borrow_mut().clear();
    }

    /// Whether what is kept may be read and added to where the decision
    /// stands: no local definition is in force. What was read before a
    /// solution was taken back is dropped here.
    pub(crate) fn stands(&self, cx: &Cx) -> bool {
        let taken_back = cx.metas().taken_back();
        if self.taken_back.get() != taken_back {
            self.clear();
            self.taken_back.set(taken_back);
        }
        cx.def_count() == 0
    }

    /// What was read of the hypothesis a local is.
    pub(crate) fn fact(&self, local: u64) -> FactRead {
        self.facts.borrow().get(&local).cloned().unwrap_or_default()
    }

    /// Keeps what was read of the hypothesis a local is.
    pub(crate) fn keep_fact(&self, local: u64, keep: impl FnOnce(&mut FactRead)) {
        keep(self.facts.borrow_mut().entry(local).or_default());
    }
}
