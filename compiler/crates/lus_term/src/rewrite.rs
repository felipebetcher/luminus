//! The rules of computation a signature states (`lang.md` 1.5): a lemma
//! whose result is `Computes(lhs, rhs)` of the prelude makes conversion read
//! a value that matches `lhs` as the `rhs` at the values the match binds.
//! Here they are read off the globals; what the checker asks of a rule is
//! `lus_core::rewrite`.

use std::sync::Mutex;

use crate::ids::{GlobalId, IdMap, TermId};
use crate::library::Known;
use crate::signature::{GlobalKind, Signature};
use crate::store::TermStore;
use crate::term::Term;

/// A rule: the lemma, the head of its left side, how many parameters the
/// lemma has, and its two sides, terms under those parameters.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rule {
    /// The lemma that proves it.
    pub lemma: GlobalId,
    /// The definition its left side calls.
    pub head: GlobalId,
    /// The parameters of the lemma: the variables of the rule.
    pub binders: u32,
    /// The left side, a pattern.
    pub lhs: TermId,
    /// The right side.
    pub rhs: TermId,
}

/// The rule a global states, where its type is a function to `Computes`
/// whose left side is a call of a definition with a body. Only a definition
/// with a body states a rule: an `external` or an `axiom` proves nothing.
///
/// # Cost
///
/// A few reads of the store: the type's telescope and its result.
pub fn rule_of(signature: &Signature, store: &TermStore, id: GlobalId) -> Option<Rule> {
    signature.global(id)?.body()?;
    stated(signature, store, id)
}

/// The rule a definition states by its type, whether or not it has its body
/// yet: what the checker checks before the rule holds.
///
/// # Cost
///
/// As [`rule_of`].
pub fn stated(signature: &Signature, store: &TermStore, id: GlobalId) -> Option<Rule> {
    let computes = signature.builtins().global(Known::PreludeComputes)?;
    let decl = signature.global(id)?;
    if decl.kind != GlobalKind::Def || id == computes {
        return None;
    }
    let (binders, result) = match store.term(decl.ty)? {
        Term::Pi(telescope, result, _) => (store.telescope_len(telescope), result),
        _ => (0, decl.ty),
    };
    let Term::App(callee, args) = store.term(result)? else {
        return None;
    };
    if !matches!(store.term(callee)?, Term::Global(id, _) if id == computes) {
        return None;
    }
    let [_, lhs, rhs] = store.terms(args) else {
        return None;
    };
    let head = head_of(store, *lhs)?;
    Some(Rule {
        lemma: id,
        head,
        binders,
        lhs: *lhs,
        rhs: *rhs,
    })
}

/// The global a term calls, where it is a call of one.
fn head_of(store: &TermStore, term: TermId) -> Option<GlobalId> {
    match store.term(term)? {
        Term::App(callee, _) => match store.term(callee)? {
            Term::Global(id, ..) => Some(id),
            _ => None,
        },
        _ => None,
    }
}

/// The rules of a signature by the head of their left side, read off its
/// globals as the checker asks: a cache the signature holds, emptied where a
/// type or a body changes, so it never outlives what it read.
#[derive(Default)]
pub struct Index(Mutex<Table>);

impl Clone for Index {
    fn clone(&self) -> Self {
        Index(Mutex::new(self.table().clone()))
    }
}

/// The globals below `scanned` were read, and those of `waiting` state a
/// rule and had no body yet when they were.
#[derive(Clone, Default)]
struct Table {
    scanned: u32,
    rules: IdMap<GlobalId, Vec<Rule>>,
    waiting: Vec<GlobalId>,
}

impl Index {
    fn table(&self) -> std::sync::MutexGuard<'_, Table> {
        self.0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// Empties the cache: the next question reads every global again.
    ///
    /// # Cost
    ///
    /// The drop of the table.
    pub(crate) fn forget(&mut self) {
        *self
            .0
            .get_mut()
            .unwrap_or_else(std::sync::PoisonError::into_inner) = Table::default();
    }

    /// The rules whose left side calls `head`.
    ///
    /// # Cost
    ///
    /// A read of each global added since the last question, and of each that
    /// stated a rule and waited for its body; then one look in the table.
    pub(crate) fn at(&self, signature: &Signature, store: &TermStore, head: GlobalId) -> Vec<Rule> {
        let mut table = self.table();
        let count = signature.global_count();
        for index in table.scanned..count {
            let id = GlobalId::new(index);
            if stated(signature, store, id).is_some() {
                table.waiting.push(id);
            }
        }
        table.scanned = count;
        let Table { rules, waiting, .. } = &mut *table;
        waiting.retain(|id| match rule_of(signature, store, *id) {
            Some(rule) => {
                rules.entry(rule.head).or_default().push(rule);
                false
            }
            None => true,
        });
        rules.get(&head).cloned().unwrap_or_default()
    }
}
