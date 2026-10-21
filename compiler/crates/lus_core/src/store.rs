//! The store of terms: one vector for each kind of node and one for
//! each side list, as in the surface syntax tree. Terms are not hash-consed.
//!
//! Every reader is total. An id the store does not hold gives `None`, and a
//! range that does not fit gives an empty slice, so no malformed id can make
//! the compiler panic.

use std::collections::{BTreeSet, HashMap};
use std::sync::{Arc, Mutex, PoisonError};

use num_bigint::BigUint;

use crate::arith::certificate::Certificate;
use crate::arith::problem::Problem;
use crate::ids::{CertificateId, DecidedId, FixId, FormId, LetId, MatchId, Name, NatId, Origin};
use crate::ids::{StrId, TelescopeId, TermId};
use crate::term::{
    Binder, BranchData, DecidedData, FixData, Form, LetData, MatchData, Range, Term,
};

/// What stands behind a decided hole (`lang.md` section 3).
///
/// A goal of linear arithmetic leaves a certificate, which the checker of
/// `arith::certificate` reads again (3.1). A `Lex` goal is one of its two
/// cases and leaves the certificate of each goal that case owes (2.8). A
/// `Splits` goal leaves nothing: the judgment of 3.7 is a walk over the type
/// and writes down no proof, so the type itself is the evidence.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Evidence {
    /// A goal of linear arithmetic, refuted with a certificate, with the
    /// problem the certificate was found for (`lang.md` 3.1, "The reading
    /// is compared"). The checker writes this one.
    Refuted(Box<Refutation>),
    /// A `Splits` goal, decided by reading the type (`lang.md` 3.7). It
    /// leaves nothing.
    Splits,
    /// An `Objective` goal, decided by reading the type (`lang.md` 3.8).
    /// The hypotheses of the decision are the facts `Objective` in scope,
    /// which answer for the parts the rules do not decide. It is checked
    /// again by running the judgment under those facts.
    Objective,
    /// A `NoMask` goal, decided by reading the type with the walk of what a
    /// type mentions (`lang.md` 4.8). The hypotheses of the decision are the
    /// facts `NoMask` in scope, which answer for the parts the rules do not
    /// decide. It is checked again by running the judgment under those facts.
    NoMask,
    /// A goal `Lt(depth(P), level)`, decided by reading `P` (`lang.md`
    /// 3.6): the evidence of `Lt(bound, level)` for each bound that `P`
    /// reaches, in the order the judgment gives them, and of `Lt(0, level)`
    /// alone when it reaches none. A part of `P` that nothing computes
    /// reaches `depth` of itself, an atom of 3.1.
    Depth(Vec<Evidence>),
    /// A term that proves the goal, under the binders of the goal: a chain
    /// of lemmas over the goal's own terms, and computation where the data
    /// is closed (`lang.md` section 3). Whoever checks it types the term
    /// against the goal.
    Term(TermId),
}

/// A certificate with the problem it refutes, as the one who found it read
/// that problem from the goal and the hypotheses (`lang.md` 3.1).
///
/// The problem proves nothing. Whoever checks the certificate reads the
/// problem again from the goal and the hypotheses, runs the certificate on
/// its own reading, and compares that reading with this one: two readers
/// that number the unknowns apart are told so at the first statement that
/// differs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Refutation {
    /// The problem as it was read where the certificate was found.
    pub problem: Problem,
    /// The steps that refute it.
    pub certificate: Certificate,
}

/// A point in the history of a [`TermStore`], which the store can be taken
/// back to: how long each of its lists was.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StoreMark {
    terms: usize,
    binders: usize,
    telescopes: usize,
    term_lists: usize,
    branch_lists: usize,
    name_lists: usize,
    lets: usize,
    matches: usize,
    fixes: usize,
    decided: usize,
    evidence: usize,
    forms: usize,
    nats: usize,
    strings: usize,
}

/// Holds every term of a run and the side lists they point into.
#[derive(Clone, Default)]
pub struct TermStore {
    /// The nodes. `TermId` indexes this.
    terms: Vec<Term>,
    /// Where each node came from, one for each node.
    origins: Vec<Origin>,
    /// The binders of every telescope, as neighbours.
    binders: Vec<Binder>,
    /// The run of binders of each telescope. `TelescopeId` indexes this.
    telescopes: Vec<Range<Binder>>,
    /// The arguments of calls and the fields of tuples, as neighbours.
    term_lists: Vec<TermId>,
    /// The branches of every `match`, as neighbours.
    branch_lists: Vec<BranchData>,
    /// The names a branch gives the fields it binds, as neighbours.
    name_lists: Vec<Name>,
    /// The parts of every `Let`. `LetId` indexes this.
    lets: Vec<LetData>,
    /// Every `match`. `MatchId` indexes this.
    matches: Vec<MatchData>,
    /// Every local recursive function. `FixId` indexes this.
    fixes: Vec<FixData>,
    /// Every decided hole. `DecidedId` indexes this.
    decided: Vec<DecidedData>,
    /// The evidence every decided hole holds. `CertificateId` indexes this.
    evidence: Vec<Evidence>,
    /// Every built-in form of memory. `FormId` indexes this.
    forms: Vec<Form>,
    /// Every closed natural number. `NatId` indexes this.
    nats: Vec<BigUint>,
    /// The bytes of every string literal. `StrId` indexes this.
    strings: Vec<Box<[u8]>>,
    /// From the bytes of a string to its id, so that equal literals share one
    /// id and conversion can compare strings by id. It is never iterated, so
    /// no output of the compiler depends on the order of a hash map.
    string_ids: HashMap<Box<[u8]>, StrId>,
    /// What each decided hole was zonked to, with the count of changes of
    /// the solutions it was zonked under. A hole is closed, so it zonks to
    /// the same hole wherever it stands, and a hole held in the hypotheses
    /// of many others is zonked once.
    zonked: HashMap<DecidedId, (u64, DecidedId)>,
    /// The variables each `match` names in the environment it waits with,
    /// as [`crate::strict::match_names`] reads them off its terms. Those
    /// terms stay as they are until a node is overwritten or the store goes
    /// back, which empties this, so a `match` that conversion meets many
    /// times is read once.
    named: Named,
    /// How many times a node already handed out was overwritten or the store
    /// went back. It only goes up, so a value computed from the terms stays
    /// their value while it stays the same.
    rewrites: u64,
}

/// The table of what each `match` names. It is read through a shared
/// store, so it sits behind a lock, and a store shared among threads still
/// clones and reads as one.
#[derive(Default)]
struct Named(Mutex<HashMap<MatchId, Arc<BTreeSet<u32>>>>);

impl Named {
    fn table(&self) -> std::sync::MutexGuard<'_, HashMap<MatchId, Arc<BTreeSet<u32>>>> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn clear(&mut self) {
        self.0
            .get_mut()
            .unwrap_or_else(PoisonError::into_inner)
            .clear();
    }
}

impl Clone for Named {
    fn clone(&self) -> Self {
        Named(Mutex::new(self.table().clone()))
    }
}

impl TermStore {
    /// A store that holds nothing.
    pub fn new() -> Self {
        TermStore::default()
    }

    // ---- terms -------------------------------------------------------------

    /// Adds a node and says where it came from.
    pub fn add(&mut self, term: Term, origin: Origin) -> TermId {
        let id = TermId::new(count(self.terms.len()));
        self.terms.push(term);
        self.origins.push(origin);
        id
    }

    /// Puts a new node and a new origin under an id that is already handed
    /// out, so that every term that holds the id reads the new one. False,
    /// with nothing changed, when the store does not hold the id.
    pub fn overwrite(&mut self, id: TermId, term: Term, origin: Origin) -> bool {
        let at = id.index() as usize;
        match (self.terms.get_mut(at), self.origins.get_mut(at)) {
            (Some(node), Some(from)) => {
                *node = term;
                *from = origin;
                self.named.clear();
                self.rewrites = self.rewrites.saturating_add(1);
                true
            }
            _ => false,
        }
    }

    /// The node under `id`, or `None` when the store does not hold it.
    pub fn term(&self, id: TermId) -> Option<Term> {
        self.terms.get(id.index() as usize).copied()
    }

    /// Where the node under `id` came from.
    pub fn origin(&self, id: TermId) -> Option<Origin> {
        self.origins.get(id.index() as usize).copied()
    }

    /// How many times a node handed out changed: it was overwritten, or the
    /// store went back and may hand its id out again.
    pub fn rewrites(&self) -> u64 {
        self.rewrites
    }

    /// How many nodes the store holds.
    pub fn term_count(&self) -> u32 {
        count(self.terms.len())
    }

    // ---- telescopes --------------------------------------------------------

    /// Adds a list of binders as neighbours and gives the id of the telescope.
    pub fn add_telescope(&mut self, binders: &[Binder]) -> TelescopeId {
        let range = append(&mut self.binders, binders);
        let id = TelescopeId::new(count(self.telescopes.len()));
        self.telescopes.push(range);
        id
    }

    /// The binders of a telescope, or `None` when the store has no such
    /// telescope.
    pub fn telescope(&self, id: TelescopeId) -> Option<&[Binder]> {
        let range = self.telescopes.get(id.index() as usize)?;
        Some(slice(&self.binders, *range))
    }

    /// How many binders a telescope has. An unknown telescope has none.
    pub fn telescope_len(&self, id: TelescopeId) -> u32 {
        self.telescope(id).map_or(0, |binders| count(binders.len()))
    }

    // ---- side lists --------------------------------------------------------

    /// Adds the arguments of a call or the fields of a tuple as neighbours.
    pub fn add_terms(&mut self, terms: &[TermId]) -> Range<TermId> {
        append(&mut self.term_lists, terms)
    }

    /// The terms a range points at. A range that does not fit gives nothing.
    pub fn terms(&self, range: Range<TermId>) -> &[TermId] {
        slice(&self.term_lists, range)
    }

    /// Adds the branches of a `match` as neighbours.
    pub fn add_branches(&mut self, branches: &[BranchData]) -> Range<BranchData> {
        append(&mut self.branch_lists, branches)
    }

    /// The branches a range points at. A range that does not fit gives
    /// nothing.
    pub fn branches(&self, range: Range<BranchData>) -> &[BranchData] {
        slice(&self.branch_lists, range)
    }

    /// Adds the names a branch gives the fields it binds, as neighbours.
    pub fn add_names(&mut self, names: &[Name]) -> Range<Name> {
        append(&mut self.name_lists, names)
    }

    /// The names a range points at. A range that does not fit gives nothing.
    pub fn names(&self, range: Range<Name>) -> &[Name] {
        slice(&self.name_lists, range)
    }

    // ---- nodes with their own vector ---------------------------------------

    /// Adds the parts of a `Let`.
    pub fn add_let(&mut self, data: LetData) -> LetId {
        let id = LetId::new(count(self.lets.len()));
        self.lets.push(data);
        id
    }

    /// The parts of a `Let`.
    pub fn let_data(&self, id: LetId) -> Option<LetData> {
        self.lets.get(id.index() as usize).copied()
    }

    /// Adds a `match`.
    pub fn add_match(&mut self, data: MatchData) -> MatchId {
        let id = MatchId::new(count(self.matches.len()));
        self.matches.push(data);
        id
    }

    /// The parts of a `match`.
    pub fn match_data(&self, id: MatchId) -> Option<MatchData> {
        self.matches.get(id.index() as usize).copied()
    }

    /// Adds a local recursive function.
    pub fn add_fix(&mut self, data: FixData) -> FixId {
        let id = FixId::new(count(self.fixes.len()));
        self.fixes.push(data);
        id
    }

    /// The parts of a local recursive function.
    pub fn fix_data(&self, id: FixId) -> Option<FixData> {
        self.fixes.get(id.index() as usize).copied()
    }

    /// Adds a decided hole. Two holes of one goal are two ids: conversion
    /// makes them equal and never compares their ids (`lang.md` 3.1).
    pub fn add_decided(&mut self, data: DecidedData) -> DecidedId {
        let id = DecidedId::new(count(self.decided.len()));
        self.decided.push(data);
        id
    }

    /// The parts of a decided hole.
    pub fn decided(&self, id: DecidedId) -> Option<DecidedData> {
        self.decided.get(id.index() as usize).copied()
    }

    /// Adds the evidence of a decided hole (`lang.md` section 3).
    pub fn add_evidence(&mut self, evidence: Evidence) -> CertificateId {
        let id = CertificateId::new(count(self.evidence.len()));
        self.evidence.push(evidence);
        id
    }

    /// The evidence behind a decided hole.
    pub fn evidence(&self, id: CertificateId) -> Option<&Evidence> {
        self.evidence.get(id.index() as usize)
    }

    /// Adds a built-in form of memory.
    pub fn add_form(&mut self, form: Form) -> FormId {
        let id = FormId::new(count(self.forms.len()));
        self.forms.push(form);
        id
    }

    /// The form under `id`.
    pub fn form(&self, id: FormId) -> Option<Form> {
        self.forms.get(id.index() as usize).copied()
    }

    /// The terms a built-in form of memory holds, in the order they are
    /// written. None of them stands under a binder of the form.
    pub fn form_parts(&self, form: Form) -> Vec<TermId> {
        match form {
            Form::Bytes(_) | Form::Frozen(_) | Form::ConstantRef(_) | Form::ConstantFrozen(_) => {
                Vec::new()
            }
            Form::Cell(part) | Form::Frame(part) | Form::Field(part, ..) | Form::Cut(part) => {
                vec![part]
            }
            Form::End(frame, access)
            | Form::Sized(frame, access)
            | Form::ValueRef(frame, access)
            | Form::ValueFrozen(frame, access) => vec![frame, access],
            Form::Mend(content, parts) => {
                let mut found = vec![content];
                found.extend_from_slice(self.terms(parts));
                found
            }
        }
    }

    /// The same form over other parts, given in the order [`form_parts`]
    /// lists them: what a walk that writes each part again makes. `None`
    /// when the parts are not as many as the form holds.
    ///
    /// [`form_parts`]: TermStore::form_parts
    pub fn form_with_parts(&mut self, form: Form, parts: &[TermId]) -> Option<Form> {
        Some(match (form, parts) {
            (
                Form::Bytes(_) | Form::Frozen(_) | Form::ConstantRef(_) | Form::ConstantFrozen(_),
                [],
            ) => form,
            (Form::Cell(_), [part]) => Form::Cell(*part),
            (Form::Frame(_), [part]) => Form::Frame(*part),
            (Form::Field(_, field, name), [part]) => Form::Field(*part, field, name),
            (Form::Cut(_), [part]) => Form::Cut(*part),
            (Form::ValueRef(..), [ty, value]) => Form::ValueRef(*ty, *value),
            (Form::ValueFrozen(..), [ty, value]) => Form::ValueFrozen(*ty, *value),
            (Form::End(..), [frame, access]) => Form::End(*frame, *access),
            (Form::Sized(..), [list, proof]) => Form::Sized(*list, *proof),
            (Form::Mend(_, before), [content, rest @ ..])
                if rest.len() == before.len() as usize =>
            {
                Form::Mend(*content, self.add_terms(rest))
            }
            _ => return None,
        })
    }

    /// The terms of a built-in form of memory that stand where the form
    /// does, in code: every part but a type and the content a mend names,
    /// which are erased.
    pub fn form_code_parts(&self, form: Form) -> Vec<TermId> {
        match form {
            Form::Bytes(_)
            | Form::Frozen(_)
            | Form::ConstantRef(_)
            | Form::ConstantFrozen(_)
            // The value is chosen in each copy, and is no code there.
            | Form::ValueRef(..)
            | Form::ValueFrozen(..)
            | Form::Cell(_)
            | Form::Frame(_)
            | Form::Sized(..) => Vec::new(),
            Form::Field(part, ..) | Form::Cut(part) => vec![part],
            Form::End(frame, access) => vec![frame, access],
            Form::Mend(_, parts) => self.terms(parts).to_vec(),
        }
    }

    /// The terms an array type, a list, a built-in form or a `Const` holds,
    /// in the order they are written; `None` for any other term. None of
    /// these binds a variable, so a walk over terms reads their parts here
    /// with nothing to shift.
    pub fn flat_parts(&self, term: Term) -> Option<Vec<TermId>> {
        Some(match term {
            Term::Const(written, value) => vec![written, value],
            Term::Array(elem, len) => vec![elem, len],
            Term::List(elem, items) => {
                let mut found = vec![elem];
                found.extend_from_slice(self.terms(items));
                found
            }
            Term::Repeat(elem, item, count) => vec![elem, item, count],
            Term::Form(id) => self.form_parts(self.form(id)?),
            _ => return None,
        })
    }

    // ---- literals ----------------------------------------------------------

    /// Adds a closed natural number. Equal numbers are not shared: closed
    /// `Nat` values are compared as numbers and never as ids.
    pub fn add_nat(&mut self, value: BigUint) -> NatId {
        let id = NatId::new(count(self.nats.len()));
        self.nats.push(value);
        id
    }

    /// The number under `id`.
    pub fn nat(&self, id: NatId) -> Option<&BigUint> {
        self.nats.get(id.index() as usize)
    }

    /// Adds the bytes of a string literal. Equal literals share one id, so
    /// conversion may compare two strings by their ids.
    pub fn add_str(&mut self, bytes: &[u8]) -> StrId {
        if let Some(&id) = self.string_ids.get(bytes) {
            return id;
        }
        let stored: Box<[u8]> = Box::from(bytes);
        let id = StrId::new(count(self.strings.len()));
        self.strings.push(stored.clone());
        self.string_ids.insert(stored, id);
        id
    }

    /// The bytes of the string under `id`.
    pub fn str_bytes(&self, id: StrId) -> Option<&[u8]> {
        self.strings.get(id.index() as usize).map(|bytes| &**bytes)
    }

    /// What a decided hole was zonked to under the solutions as they stand
    /// at `changes` (see [`crate::meta::MetaStore::changes`]).
    pub fn zonked(&self, id: DecidedId, changes: u64) -> Option<DecidedId> {
        match self.zonked.get(&id) {
            Some(&(at, made)) if at == changes => Some(made),
            _ => None,
        }
    }

    /// Keeps what a decided hole was zonked to under the solutions as they
    /// stand at `changes`.
    pub fn note_zonked(&mut self, id: DecidedId, changes: u64, made: DecidedId) {
        self.zonked.insert(id, (changes, made));
    }

    /// What a `match` names, when it was read since its terms last changed.
    pub(crate) fn match_names(&self, id: MatchId) -> Option<Arc<BTreeSet<u32>>> {
        self.named.table().get(&id).cloned()
    }

    /// Keeps what a `match` names, read off its terms as they stand.
    pub(crate) fn keep_match_names(&self, id: MatchId, named: Arc<BTreeSet<u32>>) {
        self.named.table().insert(id, named);
    }

    // ---- going back --------------------------------------------------------

    /// The point the store stands at now, for [`TermStore::rewind`].
    pub fn mark(&self) -> StoreMark {
        StoreMark {
            terms: self.terms.len(),
            binders: self.binders.len(),
            telescopes: self.telescopes.len(),
            term_lists: self.term_lists.len(),
            branch_lists: self.branch_lists.len(),
            name_lists: self.name_lists.len(),
            lets: self.lets.len(),
            matches: self.matches.len(),
            fixes: self.fixes.len(),
            decided: self.decided.len(),
            evidence: self.evidence.len(),
            forms: self.forms.len(),
            nats: self.nats.len(),
            strings: self.strings.len(),
        }
    }

    /// Takes back everything added since `mark`. Every list only grows, so
    /// cutting each one back to its length at the mark is the store as it was
    /// there, and the ids handed out since are handed out again.
    pub fn rewind(&mut self, mark: StoreMark) {
        self.zonked.clear();
        self.named.clear();
        self.rewrites = self.rewrites.saturating_add(1);
        self.terms.truncate(mark.terms);
        self.origins.truncate(mark.terms);
        self.binders.truncate(mark.binders);
        self.telescopes.truncate(mark.telescopes);
        self.term_lists.truncate(mark.term_lists);
        self.branch_lists.truncate(mark.branch_lists);
        self.name_lists.truncate(mark.name_lists);
        self.lets.truncate(mark.lets);
        self.matches.truncate(mark.matches);
        self.fixes.truncate(mark.fixes);
        self.decided.truncate(mark.decided);
        self.evidence.truncate(mark.evidence);
        self.forms.truncate(mark.forms);
        self.nats.truncate(mark.nats);
        if self.strings.len() > mark.strings {
            self.strings.truncate(mark.strings);
            let kept = count(mark.strings);
            self.string_ids.retain(|_, id| id.index() < kept);
        }
    }
}

/// A length as a `u32`. A run never makes more nodes than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

/// Puts `items` at the end of `side` as neighbours and gives the run they now
/// occupy.
fn append<T: Copy>(side: &mut Vec<T>, items: &[T]) -> Range<T> {
    let start = count(side.len());
    side.extend_from_slice(items);
    Range::new(start, count(items.len()))
}

/// The slice a range points at, or nothing when it does not fit.
fn slice<T>(side: &[T], range: Range<T>) -> &[T] {
    let start = range.start as usize;
    let end = start.saturating_add(range.len as usize);
    side.get(start..end).unwrap_or(&[])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::{CtorId, Ix, Name, TypeConId};
    use crate::integer::IntegerType;
    use crate::term::{FixKind, SortClass, Unfold, Written};

    fn binder(name: u32, ty: TermId) -> Binder {
        Binder::new(Name(name), ty, Written::None, false)
    }

    #[test]
    fn a_term_comes_back_with_its_origin() {
        let mut store = TermStore::new();
        let first = store.add(Term::Var(Ix(0)), Origin(7));
        let second = store.add(Term::Integer(IntegerType::U64, 9), Origin::CHECKER);
        assert_eq!(store.term(first), Some(Term::Var(Ix(0))));
        assert_eq!(store.origin(first), Some(Origin(7)));
        assert_eq!(store.term(second), Some(Term::Integer(IntegerType::U64, 9)));
        assert_eq!(store.origin(second), Some(Origin::CHECKER));
        assert_eq!(store.term_count(), 2);
    }

    #[test]
    fn an_id_the_store_does_not_hold_gives_nothing() {
        let store = TermStore::new();
        assert_eq!(store.term(TermId::new(0)), None);
        assert_eq!(store.origin(TermId::new(3)), None);
        assert_eq!(store.telescope(TelescopeId::new(0)), None);
        assert_eq!(store.let_data(LetId::new(0)), None);
        assert_eq!(store.match_data(MatchId::new(0)), None);
        assert_eq!(store.fix_data(FixId::new(0)), None);
        assert_eq!(store.nat(NatId::new(0)), None);
        assert_eq!(store.str_bytes(StrId::new(0)), None);
        assert_eq!(store.decided(DecidedId::new(0)), None);
    }

    #[test]
    fn a_decided_hole_keeps_its_goal_and_its_certificate() {
        let mut store = TermStore::new();
        let goal = store.add(Term::Integer(IntegerType::U64, 1), Origin::CHECKER);
        let data = DecidedData {
            goal,
            hypotheses: Range::empty(),
            certificate: None,
        };
        let id = store.add_decided(data);
        assert_eq!(store.decided(id), Some(data));
        // Two holes of one goal are two ids; nothing compares them.
        assert_ne!(store.add_decided(data), id);
    }

    #[test]
    fn a_range_that_does_not_fit_gives_nothing() {
        let store = TermStore::new();
        assert!(store.terms(Range::new(4, 2)).is_empty());
        assert!(store.branches(Range::new(0, 1)).is_empty());
        // A range whose count would run past the end gives nothing either.
        let mut store = TermStore::new();
        let one = store.add(Term::Integer(IntegerType::U64, 1), Origin::CHECKER);
        let _ = store.add_terms(&[one]);
        assert!(store.terms(Range::new(0, 5)).is_empty());
    }

    #[test]
    fn two_lists_are_two_runs_of_neighbours() {
        let mut store = TermStore::new();
        let a = store.add(Term::Integer(IntegerType::U64, 1), Origin::CHECKER);
        let b = store.add(Term::Integer(IntegerType::U64, 2), Origin::CHECKER);
        let c = store.add(Term::Integer(IntegerType::U64, 3), Origin::CHECKER);
        let first = store.add_terms(&[a, b]);
        let second = store.add_terms(&[c]);
        assert_eq!(store.terms(first), &[a, b]);
        assert_eq!(store.terms(second), &[c]);
        assert_eq!(first.start, 0);
        assert_eq!(second.start, 2);
    }

    #[test]
    fn a_rewind_takes_back_what_was_added_since_the_mark() {
        let mut store = TermStore::new();
        let kept = store.add(Term::Integer(IntegerType::U64, 1), Origin(1));
        let old_string = store.add_str(b"old");
        let mark = store.mark();
        let dropped = store.add(Term::Integer(IntegerType::U64, 2), Origin(2));
        let _ = store.add_terms(&[kept, dropped]);
        let _ = store.add_telescope(&[binder(0, kept)]);
        let data = DecidedData {
            goal: dropped,
            hypotheses: Range::empty(),
            certificate: None,
        };
        let decided = store.add_decided(data);
        let new_string = store.add_str(b"new");
        store.rewind(mark);
        assert_eq!(store.mark(), mark);
        assert_eq!(store.term(dropped), None);
        assert_eq!(store.decided(decided), None);
        assert_eq!(store.str_bytes(new_string), None);
        assert_eq!(store.term(kept), Some(Term::Integer(IntegerType::U64, 1)));
        // What was there before the mark is shared as it was, and what was
        // added after it is made again under the same id.
        assert_eq!(store.add_str(b"old"), old_string);
        assert_eq!(store.add_str(b"new"), new_string);
        assert_eq!(
            store.add(Term::Integer(IntegerType::U64, 3), Origin(3)),
            dropped
        );
    }

    #[test]
    fn an_empty_list_takes_no_room() {
        let mut store = TermStore::new();
        let range = store.add_terms(&[]);
        assert!(range.is_empty());
        assert!(store.terms(range).is_empty());
    }

    #[test]
    fn a_telescope_keeps_its_binders_in_order() {
        let mut store = TermStore::new();
        let ty = store.add(Term::Var(Ix(0)), Origin::CHECKER);
        let first = store.add_telescope(&[binder(1, ty), binder(2, ty)]);
        let second = store.add_telescope(&[binder(3, ty)]);
        let names: Vec<u32> = store
            .telescope(first)
            .unwrap_or(&[])
            .iter()
            .map(|b| b.name.0)
            .collect();
        assert_eq!(names, vec![1, 2]);
        assert_eq!(store.telescope_len(first), 2);
        assert_eq!(store.telescope_len(second), 1);
        assert_eq!(store.telescope_len(TelescopeId::new(9)), 0);
    }

    #[test]
    fn the_parts_of_a_let_come_back() {
        let mut store = TermStore::new();
        let ty = store.add(
            Term::Sort(crate::ids::LevelId::new(0), SortClass::Any),
            Origin::CHECKER,
        );
        let value = store.add(Term::Integer(IntegerType::U64, 4), Origin::CHECKER);
        let body = store.add(Term::Var(Ix(0)), Origin::CHECKER);
        let data = LetData {
            name: Name(5),
            ty,
            written: Written::Ghost,
            value,
            body,
        };
        let id = store.add_let(data);
        assert_eq!(store.let_data(id), Some(data));
        let term = store.add(Term::Let(id), Origin::CHECKER);
        assert_eq!(store.term(term), Some(Term::Let(id)));
    }

    #[test]
    fn a_match_keeps_its_branches_in_order() {
        let mut store = TermStore::new();
        let scrutinee = store.add(Term::Var(Ix(0)), Origin::CHECKER);
        let motive = store.add(
            Term::Sort(crate::ids::LevelId::new(0), SortClass::Any),
            Origin::CHECKER,
        );
        let names = store.add_names(&[Name(7), Name(8)]);
        let hypotheses = store.add_telescope(&[]);
        let branches = store.add_branches(&[
            BranchData {
                ctor: Some(CtorId::new(0)),
                names: Range::empty(),
                hypotheses,
                body: scrutinee,
            },
            BranchData {
                ctor: Some(CtorId::new(1)),
                names,
                hypotheses,
                body: motive,
            },
        ]);
        let id = store.add_match(MatchData {
            scrutinee,
            type_con: Some(TypeConId::new(0)),
            motive_name: Name(1),
            motive,
            branches,
            default: Some(scrutinee),
        });
        let data = store.match_data(id).unwrap_or(MatchData {
            scrutinee,
            type_con: None,
            motive_name: Name(0),
            motive,
            branches: Range::empty(),
            default: None,
        });
        let taken: Vec<Option<CtorId>> = store
            .branches(data.branches)
            .iter()
            .map(|b| b.ctor)
            .collect();
        assert_eq!(taken, vec![Some(CtorId::new(0)), Some(CtorId::new(1))]);
        assert_eq!(data.motive_name, Name(1));
        assert_eq!(data.default, Some(scrutinee));
        // The second branch names the fields its pattern wrote.
        let second = store.branches(data.branches).get(1).map(|b| b.names);
        assert_eq!(
            second.map(|range| store.names(range).to_vec()),
            Some(vec![Name(7), Name(8)])
        );
    }

    #[test]
    fn a_match_on_a_tuple_has_no_type_former_and_one_branch() {
        let mut store = TermStore::new();
        let scrutinee = store.add(Term::Var(Ix(0)), Origin::CHECKER);
        let names = store.add_names(&[Name(2), Name(3)]);
        let hypotheses = store.add_telescope(&[]);
        let branches = store.add_branches(&[BranchData {
            ctor: None,
            names,
            hypotheses,
            body: scrutinee,
        }]);
        let id = store.add_match(MatchData {
            scrutinee,
            type_con: None,
            motive_name: Name(1),
            motive: scrutinee,
            branches,
            default: None,
        });
        let data = store.match_data(id);
        assert_eq!(data.map(|d| d.type_con), Some(None));
        assert_eq!(data.map(|d| store.branches(d.branches).len()), Some(1));
        assert_eq!(
            data.map(|d| store.branches(d.branches).first().map(|b| b.ctor)),
            Some(Some(None))
        );
    }

    #[test]
    fn two_name_lists_are_two_runs_of_neighbours() {
        let mut store = TermStore::new();
        let first = store.add_names(&[Name(1), Name(2)]);
        let second = store.add_names(&[Name(3)]);
        assert_eq!(store.names(first), &[Name(1), Name(2)]);
        assert_eq!(store.names(second), &[Name(3)]);
        assert!(store.names(Range::new(9, 2)).is_empty());
    }

    #[test]
    fn a_fix_keeps_what_it_was_given() {
        let mut store = TermStore::new();
        let body = store.add(Term::Var(Ix(0)), Origin::CHECKER);
        let telescope = store.add_telescope(&[binder(1, body)]);
        let id = store.add_fix(FixData {
            name: Name(2),
            kind: FixKind::Loop,
            telescope,
            result: body,
            body,
            unfold: Unfold::Opaque,
        });
        assert_eq!(store.fix_data(id).map(|f| f.unfold), Some(Unfold::Opaque));
        assert_eq!(store.fix_data(id).map(|f| f.name), Some(Name(2)));
        assert_eq!(store.fix_data(id).map(|f| f.kind), Some(FixKind::Loop));
    }

    #[test]
    fn a_number_is_kept_as_it_was_given() {
        let mut store = TermStore::new();
        let small = store.add_nat(BigUint::from(3u32));
        // Past `2^64`, which is why the store keeps a big integer.
        let big = store.add_nat(BigUint::from(1u32) << 64);
        assert_eq!(store.nat(small), Some(&BigUint::from(3u32)));
        assert_eq!(
            store.nat(big).map(|n| n.to_string()).as_deref(),
            Some("18446744073709551616")
        );
    }

    #[test]
    fn two_numbers_of_the_same_value_are_two_ids() {
        // Closed `Nat` values are compared as numbers, so sharing them buys
        // nothing and hashing a big integer at every literal would cost.
        let mut store = TermStore::new();
        let first = store.add_nat(BigUint::from(3u32));
        let second = store.add_nat(BigUint::from(3u32));
        assert_ne!(first, second);
        assert_eq!(store.nat(first), store.nat(second));
    }

    #[test]
    fn two_equal_strings_share_one_id() {
        let mut store = TermStore::new();
        let first = store.add_str(b"hello");
        let second = store.add_str(b"hello");
        let other = store.add_str(b"bye");
        assert_eq!(first, second);
        assert_ne!(first, other);
        assert_eq!(store.str_bytes(first), Some(&b"hello"[..]));
        assert_eq!(store.str_bytes(other), Some(&b"bye"[..]));
    }

    #[test]
    fn a_string_may_hold_any_byte() {
        let mut store = TermStore::new();
        let id = store.add_str(&[0, 0xff, b'a']);
        assert_eq!(store.str_bytes(id), Some(&[0u8, 0xff, b'a'][..]));
    }

    #[test]
    fn the_empty_string_is_a_string_like_any_other() {
        let mut store = TermStore::new();
        let id = store.add_str(b"");
        assert_eq!(store.str_bytes(id), Some(&[][..]));
        assert_eq!(store.add_str(b""), id);
    }
}
