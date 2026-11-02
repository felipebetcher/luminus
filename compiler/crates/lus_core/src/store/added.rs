//! A whole copy of a store that adds terms of its own: everything the
//! store added since a mark, origins and all, under the ids of the store,
//! for a copy that a checker runs on as on the store itself.

use num_bigint::BigUint;

use super::summary::Summary;
use super::{Evidence, StoreMark, TermStore, tail};
use crate::count;
use crate::ids::{Origin, StrId, TermId};
use crate::term::{
    Binder, BranchData, DecidedData, FixData, Form, LetData, MatchData, Range, Term,
};

/// What a store added since a mark, every list whole from the mark on.
///
/// # Invariants
///
/// It applies to a store that stands at `from`, as the store it was taken
/// from stood there, and brings it where that store stood when it was
/// taken.
///
/// # Called by
///
/// [`TermStore::added_since`], [`TermStore::catch_up`].
#[derive(Default)]
pub struct StoreAdded {
    from: StoreMark,
    terms: Vec<Term>,
    origins: Vec<Origin>,
    hashes: Vec<u64>,
    summaries: Vec<Summary>,
    binders: Vec<Binder>,
    telescopes: Vec<Range<Binder>>,
    term_lists: Vec<TermId>,
    branch_lists: Vec<BranchData>,
    name_lists: Vec<crate::ids::Name>,
    lets: Vec<LetData>,
    matches: Vec<MatchData>,
    fixes: Vec<FixData>,
    decided: Vec<DecidedData>,
    evidence: Vec<Evidence>,
    forms: Vec<Form>,
    nats: Vec<BigUint>,
    strings: Vec<Box<[u8]>>,
}

impl StoreAdded {
    /// How many nodes it adds.
    pub fn nodes(&self) -> usize {
        self.terms.len()
    }
}

impl TermStore {
    /// Everything added since `mark`, for a whole copy that stands at
    /// `mark` to catch up with [`TermStore::catch_up`]. `None` when it could
    /// not: since the last such call or [`TermStore::delta_since`], a list
    /// was cut back below `mark` or a node older than it was overwritten or
    /// put back.
    ///
    /// # Cost
    ///
    /// Clones each list from `mark` on: linear in what was added, and it
    /// walks nothing.
    ///
    /// # Called by
    ///
    /// `lus_cli::pipeline::Pipeline::left`, `lus_cli::pipeline::Pipeline::end`.
    pub fn added_since(&mut self, mark: StoreMark) -> Option<StoreAdded> {
        let now = self.mark();
        let kept = self.kept.take().unwrap_or(now);
        if !mark.within(kept) || !mark.within(now) {
            return None;
        }
        Some(StoreAdded {
            from: mark,
            terms: tail(&self.terms, mark.terms),
            origins: tail(&self.origins, mark.terms),
            hashes: tail(&self.hashes, mark.terms),
            summaries: tail(&self.summaries, mark.terms),
            binders: tail(&self.binders, mark.binders),
            telescopes: tail(&self.telescopes, mark.telescopes),
            term_lists: tail(&self.term_lists, mark.term_lists),
            branch_lists: tail(&self.branch_lists, mark.branch_lists),
            name_lists: tail(&self.name_lists, mark.name_lists),
            lets: tail(&self.lets, mark.lets),
            matches: tail(&self.matches, mark.matches),
            fixes: tail(&self.fixes, mark.fixes),
            decided: tail(&self.decided, mark.decided),
            evidence: tail(&self.evidence, mark.evidence),
            forms: tail(&self.forms, mark.forms),
            nats: tail(&self.nats, mark.nats),
            strings: tail(&self.strings, mark.strings),
        })
    }

    /// Adds what `added` holds, under the ids of the store it was taken
    /// from. False, with nothing changed, when this store does not stand
    /// where `added` starts.
    ///
    /// No node added this way is given back by a later add: an equal node
    /// is made anew, which reads the same. A string is, so that two equal
    /// literals keep one id.
    ///
    /// # Cost
    ///
    /// Moves each list in: linear in what was added. Each string is hashed
    /// once.
    ///
    /// # Called by
    ///
    /// `lus_elab::passes::Beside::piece`.
    pub fn catch_up(&mut self, added: StoreAdded) -> bool {
        let here = StoreMark {
            overwritten: added.from.overwritten,
            ..self.mark()
        };
        if here != added.from {
            return false;
        }
        self.terms.extend(added.terms);
        self.origins.extend(added.origins);
        self.hashes.extend(added.hashes);
        self.summaries.extend(added.summaries);
        self.binders.extend(added.binders);
        self.telescopes.extend(added.telescopes);
        self.term_lists.extend(added.term_lists);
        self.branch_lists.extend(added.branch_lists);
        self.name_lists.extend(added.name_lists);
        self.lets.extend(added.lets);
        self.matches.extend(added.matches);
        self.fixes.extend(added.fixes);
        self.decided.extend(added.decided);
        self.evidence.extend(added.evidence);
        self.forms.extend(added.forms);
        self.nats.extend(added.nats);
        for bytes in added.strings {
            let id = StrId::new(count(self.strings.len()));
            self.string_ids.insert(bytes.clone(), id);
            self.strings.push(bytes);
        }
        true
    }
}

impl TermStore {
    /// How many `Let`s and how many local recursive functions the store
    /// holds: what a table keyed by their ids may name.
    pub fn let_and_fix_counts(&self) -> (usize, usize) {
        (self.lets.len(), self.fixes.len())
    }
}
