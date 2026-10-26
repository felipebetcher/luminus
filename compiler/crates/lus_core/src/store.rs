//! The store of terms: one vector for each kind of node and one for
//! each side list, as in the surface syntax tree. A node is hash-consed:
//! adding one equal to a live node, origin included, gives the live one's id.
//! Children are added before their parents, so two equal terms are one id.
//! The side lists and the vectors of their own are not shared, so a node
//! that holds one of them is new at each add and is not looked up.
//!
//! Every reader is total. An id the store does not hold gives `None`, and a
//! range that does not fit gives an empty slice, so no malformed id can make
//! the compiler panic.

use std::collections::{BTreeSet, HashMap};
use std::sync::{Arc, Mutex, PoisonError};

use hashbrown::HashTable;
use num_bigint::BigUint;

use crate::arith::certificate::Certificate;
use crate::arith::problem::Problem;
use crate::count;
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
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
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
    overwritten: usize,
}

impl StoreMark {
    /// How many nodes the store held.
    pub fn terms(self) -> usize {
        self.terms
    }
}

/// Holds every term of a run and the side lists they point into.
#[derive(Clone, Default)]
pub struct TermStore {
    /// The nodes. `TermId` indexes this.
    terms: Vec<Term>,
    /// Where each node came from, one for each node.
    origins: Vec<Origin>,
    /// Every live node an add may give back, found by its node and its
    /// origin. Only ids are kept: the key is read from `terms` and
    /// `origins`.
    shared: HashTable<TermId>,
    /// The hash of each node, one for each node, so that the table grows
    /// and the store goes back without hashing a node again.
    hashes: Vec<u64>,
    /// The live leaves the checker made, by their kind and their number:
    /// most adds are one of them, and a slot read here is a small array
    /// that stays in the cache where the table is not. They are not in
    /// `shared`.
    leaves: [Vec<Option<TermId>>; LEAF_KINDS],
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
    /// Each node as it was before it was overwritten, oldest first, so that
    /// going back puts the nodes made before the mark as they were there.
    overwritten: Vec<(TermId, Term, Origin)>,
    /// How far back each list was cut, and the oldest node overwritten or
    /// put back, since the last [`TermStore::delta_since`]; `None` when
    /// nothing was. A copy that stopped at a mark is still a prefix of this
    /// store while the mark lies within it.
    kept: Option<StoreMark>,
    /// True of a copy made of deltas, which carry no origins: it reads
    /// every node it holds as one the checker made.
    placeless: bool,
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

    /// Adds a node and says where it came from. A live node equal to it,
    /// with the same origin, is given back in its place.
    pub fn add(&mut self, term: Term, origin: Origin) -> TermId {
        if let Some((kind, at)) = leaf_slot(term, origin) {
            if let Some(&Some(id)) = self.leaves[kind].get(at) {
                return id;
            }
            let id = self.add_apart(term, origin);
            let slots = &mut self.leaves[kind];
            if slots.len() <= at {
                slots.resize(at + 1, None);
            }
            slots[at] = Some(id);
            return id;
        }
        if holds_a_new_part(term) {
            return self.add_apart(term, origin);
        }
        let hash = node_hash(term, origin);
        let TermStore {
            terms,
            origins,
            shared,
            hashes,
            ..
        } = self;
        let equal = |id: &TermId| {
            let at = id.index() as usize;
            terms.get(at) == Some(&term) && origins.get(at) == Some(&origin)
        };
        if let Some(&id) = shared.find(hash, equal) {
            return id;
        }
        let id = TermId::new(count(terms.len()));
        terms.push(term);
        origins.push(origin);
        hashes.push(hash);
        shared.insert_unique(hash, id, |id| stored_hash(hashes, *id));
        id
    }

    /// Adds a node that no other add gives back, for a node that
    /// [`TermStore::overwrite`] writes later: what is written there is meant
    /// for this one place.
    pub fn add_apart(&mut self, term: Term, origin: Origin) -> TermId {
        let id = TermId::new(count(self.terms.len()));
        self.terms.push(term);
        self.origins.push(origin);
        // The table never holds this node, so its hash is never read.
        self.hashes.push(0);
        id
    }

    /// Puts a new node and a new origin under an id that is already handed
    /// out, so that every term that holds the id reads the new one. False,
    /// with nothing changed, when the store does not hold the id or an add
    /// may have given it out twice: only a node made by
    /// [`TermStore::add_apart`] is written.
    pub fn overwrite(&mut self, id: TermId, term: Term, origin: Origin) -> bool {
        if self.is_shared(id) {
            return false;
        }
        let at = id.index() as usize;
        match (self.terms.get_mut(at), self.origins.get_mut(at)) {
            (Some(node), Some(from)) => {
                self.overwritten.push((id, *node, *from));
                *node = term;
                *from = origin;
                self.named.clear();
                self.rewrites = self.rewrites.saturating_add(1);
                self.cut_to_node(at);
                true
            }
            _ => false,
        }
    }

    /// Writes a node already handed out whether or not it may be shared, for
    /// a test that alters a checked program: every term that holds the id
    /// reads the new node.
    #[cfg(any(test, feature = "testing"))]
    pub fn overwrite_shared(&mut self, id: TermId, term: Term, origin: Origin) -> bool {
        if let Some(slot) = self.leaf_of(id) {
            *slot = None;
        }
        let hash = stored_hash(&self.hashes, id);
        if let Ok(entry) = self.shared.find_entry(hash, |found| *found == id) {
            entry.remove();
        }
        self.overwrite(id, term, origin)
    }

    /// The slot of the leaves that gives out the node under `id`, if one
    /// does.
    fn leaf_of(&mut self, id: TermId) -> Option<&mut Option<TermId>> {
        let at = id.index() as usize;
        let (kind, number) = leaf_slot(*self.terms.get(at)?, *self.origins.get(at)?)?;
        self.leaves[kind]
            .get_mut(number)
            .filter(|slot| **slot == Some(id))
    }

    /// Whether an add may give out the node under `id`.
    fn is_shared(&mut self, id: TermId) -> bool {
        if self.leaf_of(id).is_some() {
            return true;
        }
        let hash = stored_hash(&self.hashes, id);
        self.shared.find(hash, |found| *found == id).is_some()
    }

    /// The node under `id`, or `None` when the store does not hold it.
    pub fn term(&self, id: TermId) -> Option<Term> {
        self.terms.get(id.index() as usize).copied()
    }

    /// Where the node under `id` came from.
    pub fn origin(&self, id: TermId) -> Option<Origin> {
        let at = id.index() as usize;
        if self.placeless {
            return self.terms.get(at).map(|_| Origin::CHECKER);
        }
        self.origins.get(at).copied()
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
            overwritten: self.overwritten.len(),
        }
    }

    /// Takes back everything added or overwritten since `mark`. Every list
    /// only grows, so cutting each one back to its length at the mark is the
    /// store as it was there, and the ids handed out since are handed out
    /// again. A node from before the mark that was overwritten since is as it
    /// was there.
    pub fn rewind(&mut self, mark: StoreMark) {
        self.cut_to(mark);
        self.rewind_overwrites(mark);
        for at in mark.terms..self.terms.len() {
            let id = TermId::new(count(at));
            if let Some(slot) = self.leaf_of(id) {
                *slot = None;
                continue;
            }
            let hash = stored_hash(&self.hashes, id);
            if let Ok(entry) = self.shared.find_entry(hash, |found| *found == id) {
                entry.remove();
            }
        }
        self.terms.truncate(mark.terms);
        self.origins.truncate(mark.terms);
        self.hashes.truncate(mark.terms);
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

    /// Puts each node from before `mark` that was overwritten since as it was
    /// there, and keeps everything added since: a value kept past a rewind
    /// stands on the nodes added, as they stand.
    pub fn rewind_overwrites(&mut self, mark: StoreMark) {
        self.zonked.clear();
        self.named.clear();
        self.rewrites = self.rewrites.saturating_add(1);
        let before = count(mark.terms);
        let mut oldest = None;
        while self.overwritten.len() > mark.overwritten {
            let Some((id, term, origin)) = self.overwritten.pop() else {
                break;
            };
            let at = id.index() as usize;
            if id.index() < before
                && let (Some(node), Some(from)) = (self.terms.get_mut(at), self.origins.get_mut(at))
            {
                *node = term;
                *from = origin;
                oldest = Some(oldest.unwrap_or(at).min(at));
            }
        }
        if let Some(at) = oldest {
            self.cut_to_node(at);
        }
    }

    // ---- copies --------------------------------------------------------------

    /// What the store added since `mark`, for a copy that stands at `mark`
    /// to catch up with [`TermStore::apply`], but where each node came
    /// from and the table that shares equal nodes: a copy that only reads
    /// the terms, as the kernel does, needs a place only to report a refusal
    /// and adds nothing. `None` when the copy could not
    /// catch up by adding: since the last delta, a list was cut back below
    /// `mark` or a node older than it was overwritten or put back. Either
    /// way, from here a delta is taken from the store as it stands.
    pub fn delta_since(&mut self, mark: StoreMark) -> Option<StoreDelta> {
        let now = self.mark();
        let kept = self.kept.take().unwrap_or(now);
        if !mark.within(kept) || !mark.within(now) {
            return None;
        }
        Some(StoreDelta {
            from: mark,
            terms: tail(&self.terms, mark.terms),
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

    /// Notes that the lists were cut back to `mark`.
    fn cut_to(&mut self, mark: StoreMark) {
        let now = self.mark();
        self.kept = Some(self.kept.unwrap_or(now).lowest(mark));
    }

    /// Notes that the node at `at` changed: a copy holds no node from it on
    /// as it now stands.
    fn cut_to_node(&mut self, at: usize) {
        let mut mark = self.mark();
        mark.terms = at;
        self.cut_to(mark);
    }

    /// Adds what `delta` holds at the end of each list. False, with nothing
    /// changed, when the store does not stand where the delta starts. A
    /// delta carries no origins, so from here the store reads every node as
    /// one the checker made. It carries no table of shared nodes either:
    /// the store is a copy to read, and an add there would share nothing.
    pub fn apply(&mut self, delta: StoreDelta) -> bool {
        let here = self.mark();
        let from = StoreMark {
            overwritten: here.overwritten,
            ..delta.from
        };
        if here != from {
            return false;
        }
        for (at, bytes) in delta.strings.iter().enumerate() {
            let id = StrId::new(count(self.strings.len().saturating_add(at)));
            self.string_ids.insert(bytes.clone(), id);
        }
        self.placeless = true;
        self.terms.extend(delta.terms);
        self.binders.extend(delta.binders);
        self.telescopes.extend(delta.telescopes);
        self.term_lists.extend(delta.term_lists);
        self.branch_lists.extend(delta.branch_lists);
        self.name_lists.extend(delta.name_lists);
        self.lets.extend(delta.lets);
        self.matches.extend(delta.matches);
        self.fixes.extend(delta.fixes);
        self.decided.extend(delta.decided);
        self.evidence.extend(delta.evidence);
        self.forms.extend(delta.forms);
        self.nats.extend(delta.nats);
        self.strings.extend(delta.strings);
        true
    }
}

/// What one store added after a mark: the end of each of its lists but
/// the origins.
#[derive(Clone, Default)]
pub struct StoreDelta {
    /// The mark the delta starts at.
    from: StoreMark,
    terms: Vec<Term>,
    binders: Vec<Binder>,
    telescopes: Vec<Range<Binder>>,
    term_lists: Vec<TermId>,
    branch_lists: Vec<BranchData>,
    name_lists: Vec<Name>,
    lets: Vec<LetData>,
    matches: Vec<MatchData>,
    fixes: Vec<FixData>,
    decided: Vec<DecidedData>,
    evidence: Vec<Evidence>,
    forms: Vec<Form>,
    nats: Vec<BigUint>,
    strings: Vec<Box<[u8]>>,
}

impl StoreMark {
    /// The shorter of the two lengths of each list.
    fn lowest(self, other: StoreMark) -> StoreMark {
        StoreMark {
            terms: self.terms.min(other.terms),
            binders: self.binders.min(other.binders),
            telescopes: self.telescopes.min(other.telescopes),
            term_lists: self.term_lists.min(other.term_lists),
            branch_lists: self.branch_lists.min(other.branch_lists),
            name_lists: self.name_lists.min(other.name_lists),
            lets: self.lets.min(other.lets),
            matches: self.matches.min(other.matches),
            fixes: self.fixes.min(other.fixes),
            decided: self.decided.min(other.decided),
            evidence: self.evidence.min(other.evidence),
            forms: self.forms.min(other.forms),
            nats: self.nats.min(other.nats),
            strings: self.strings.min(other.strings),
            overwritten: self.overwritten.min(other.overwritten),
        }
    }

    /// True when no list is longer here than at `other`. The log of
    /// overwritten nodes is not compared: a copy holds the nodes as they
    /// stand, not their history.
    fn within(self, other: StoreMark) -> bool {
        self.lowest(other)
            == StoreMark {
                overwritten: self.overwritten.min(other.overwritten),
                ..self
            }
    }
}

/// The items of `list` from `from` on, cloned.
fn tail<T: Clone>(list: &[T], from: usize) -> Vec<T> {
    list.get(from..).unwrap_or_default().to_vec()
}

/// Whether a node holds a side list or an entry of a vector of its own,
/// which each add makes anew: an equal node is then never live, and looking
/// for one only spends a probe of the table and grows it.
fn holds_a_new_part(term: Term) -> bool {
    matches!(
        term,
        Term::Pi(..)
            | Term::Lam(..)
            | Term::App(..)
            | Term::Let(_)
            | Term::TupleTy(..)
            | Term::Tuple(..)
            | Term::Match(_)
            | Term::Fix(_)
            | Term::Nat(_)
            | Term::List(..)
            | Term::Form(_)
    )
}

/// How many kinds of leaves have slots of their own.
const LEAF_KINDS: usize = 4;

/// A leaf numbers past this are found in the table: a slot for each
/// number up to it is memory no run spends.
const LEAF_NUMBERS: usize = 1 << 20;

/// The kind of leaf and the number of its slot, for a leaf the checker made.
fn leaf_slot(term: Term, origin: Origin) -> Option<(usize, usize)> {
    if !origin.is_checker() {
        return None;
    }
    let (kind, number) = match term {
        Term::Var(ix) => (0, ix.0),
        Term::Global(id) => (1, id.index()),
        Term::Ctor(id) => (2, id.index()),
        Term::TypeCon(id) => (3, id.index()),
        _ => return None,
    };
    Some((kind, number as usize)).filter(|(_, number)| *number < LEAF_NUMBERS)
}

/// The hash a node is found by in the table of shared nodes. Every node
/// fits in two words besides its variant, which two folded multiplies mix:
/// the derived `Hash` costs a call into the hasher for each field, on the
/// most frequent operation of the store.
fn node_hash(term: Term, origin: Origin) -> u64 {
    let pair = |low: u32, high: u32| u64::from(low) | u64::from(high) << 32;
    let range = |range: Range<TermId>| pair(range.start, range.len);
    let (variant, first, second): (u64, u64, u64) = match term {
        Term::Var(ix) => (0, ix.0.into(), 0),
        Term::Global(id) => (1, id.index().into(), 0),
        Term::TypeCon(id) => (2, id.index().into(), 0),
        Term::Ctor(id) => (3, id.index().into(), 0),
        Term::Meta(id) => (4, id.index().into(), 0),
        Term::Sort(level, class) => (5, level.index().into(), class as u64),
        Term::Pi(binders, body, class) => (6, pair(binders.index(), body.index()), class as u64),
        Term::Lam(binders, body) => (7, pair(binders.index(), body.index()), 0),
        Term::App(head, args) => (8, head.index().into(), range(args)),
        Term::Let(id) => (9, id.index().into(), 0),
        Term::TupleTy(binders, class) => {
            let class = class.map_or(0, |class| class as u64 + 1);
            (10, binders.index().into(), class)
        }
        Term::Tuple(ty, fields) => (11, ty.index().into(), range(fields)),
        Term::Proj(tuple, number, name) => (12, pair(tuple.index(), number), name.0.into()),
        Term::Match(id) => (13, id.index().into(), 0),
        Term::Fix(id) => (14, id.index().into(), 0),
        Term::Nat(id) => (15, id.index().into(), 0),
        Term::Integer(ty, bits) => (16, bits, (ty.sign as u64) << 8 | ty.width as u64),
        Term::Str(id) => (17, id.index().into(), 0),
        Term::Decided(id) => (18, id.index().into(), 0),
        Term::Array(elem, len) => (19, pair(elem.index(), len.index()), 0),
        Term::List(elem, items) => (20, elem.index().into(), range(items)),
        Term::Repeat(elem, item, count) => {
            (21, pair(elem.index(), item.index()), count.index().into())
        }
        Term::Const(written, value) => (22, pair(written.index(), value.index()), 0),
        Term::Form(id) => (23, id.index().into(), 0),
    };
    let mixed = fold(
        first ^ 0x243f_6a88_85a3_08d3,
        second ^ 0x1319_8a2e_0370_7344,
    );
    fold(
        mixed ^ variant ^ u64::from(origin.0) << 8,
        0xa409_3822_299f_31d0,
    )
}

/// The two halves of the full product of two words, folded into one: every
/// bit of the result depends on every bit of both.
fn fold(left: u64, right: u64) -> u64 {
    let full = u128::from(left) * u128::from(right);
    (full as u64) ^ (full >> 64) as u64
}

/// The hash kept for the node under `id`.
fn stored_hash(hashes: &[u64], id: TermId) -> u64 {
    hashes.get(id.index() as usize).copied().unwrap_or(0)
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
    use crate::ids::{Ix, Name};
    use crate::integer::IntegerType;
    use crate::term::Written;

    fn binder(name: u32, ty: TermId) -> Binder {
        Binder::new(Name(name), ty, Written::None, false)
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
    fn an_equal_node_with_the_same_origin_is_the_same_id() {
        let mut store = TermStore::new();
        let one = store.add(Term::Integer(IntegerType::U64, 1), Origin(1));
        let parent = store.add(Term::Array(one, one), Origin(1));
        let again = store.add(Term::Integer(IntegerType::U64, 1), Origin(1));
        assert_eq!(again, one);
        assert_eq!(store.add(Term::Array(again, again), Origin(1)), parent);
        // The origin is part of what is compared, so where a node came from
        // stays one answer.
        let elsewhere = store.add(Term::Integer(IntegerType::U64, 1), Origin(2));
        assert_ne!(elsewhere, one);
        assert_eq!(store.origin(elsewhere), Some(Origin(2)));
        assert_eq!(store.term_count(), 3);
    }

    #[test]
    fn only_a_node_made_apart_is_written_over() {
        let mut store = TermStore::new();
        let node = Term::Integer(IntegerType::U64, 1);
        let shared = store.add(node, Origin(1));
        let apart = store.add_apart(node, Origin(1));
        assert_ne!(apart, shared);
        assert_eq!(store.add(node, Origin(1)), shared);
        let other = Term::Integer(IntegerType::U64, 2);
        assert!(!store.overwrite(shared, other, Origin(1)));
        assert_eq!(store.term(shared), Some(node));
        assert!(store.overwrite(apart, other, Origin(1)));
        assert_eq!(store.term(apart), Some(other));
        // A node written over is not given out for its new content.
        assert_ne!(store.add(other, Origin(1)), apart);
    }

    #[test]
    fn a_leaf_the_checker_made_is_shared_and_taken_back() {
        let mut store = TermStore::new();
        let var = store.add(Term::Var(Ix(2)), Origin::CHECKER);
        assert_eq!(store.add(Term::Var(Ix(2)), Origin::CHECKER), var);
        assert_ne!(store.add(Term::Var(Ix(2)), Origin(1)), var);
        assert!(!store.overwrite(var, Term::Var(Ix(3)), Origin::CHECKER));
        let mark = store.mark();
        let dropped = store.add(Term::Var(Ix(5)), Origin::CHECKER);
        store.rewind(mark);
        let other = store.add(Term::Var(Ix(6)), Origin::CHECKER);
        assert_eq!(other, dropped);
        let made = store.add(Term::Var(Ix(5)), Origin::CHECKER);
        assert_ne!(made, other);
        assert_eq!(store.term(made), Some(Term::Var(Ix(5))));
    }

    #[test]
    fn a_node_that_holds_a_side_list_is_new_at_each_add() {
        let mut store = TermStore::new();
        let head = store.add(Term::Var(Ix(0)), Origin(1));
        let args = store.add_terms(&[head]);
        let call = store.add(Term::App(head, args), Origin(1));
        assert_ne!(store.add(Term::App(head, args), Origin(1)), call);
    }

    #[test]
    fn a_node_taken_back_is_not_given_out_again() {
        let mut store = TermStore::new();
        let mark = store.mark();
        let first = Term::Integer(IntegerType::U64, 1);
        let dropped = store.add(first, Origin(1));
        store.rewind(mark);
        let second = Term::Integer(IntegerType::U64, 2);
        let reused = store.add(second, Origin(1));
        assert_eq!(reused, dropped);
        let made = store.add(first, Origin(1));
        assert_ne!(made, reused);
        assert_eq!(store.term(made), Some(first));
        assert_eq!(store.term(reused), Some(second));
    }

    #[test]
    fn a_copy_that_takes_each_delta_reads_as_the_store() {
        let mut store = TermStore::new();
        let mut copy = TermStore::new();
        let one = store.add(Term::Integer(IntegerType::U64, 1), Origin(1));
        let _ = store.add_terms(&[one]);
        let named = store.add_str(b"one");
        let Some(delta) = store.delta_since(StoreMark::default()) else {
            panic!("an empty copy is a prefix of any store");
        };
        assert!(copy.apply(delta.clone()));
        // A delta applies where it starts and nowhere else.
        assert!(!copy.apply(delta));
        let mark = store.mark();
        // What a statement takes back of its own leaves the copy a prefix.
        let inner = store.mark();
        let _ = store.add(Term::Integer(IntegerType::U64, 9), Origin(9));
        store.rewind(inner);
        let two = store.add(Term::Integer(IntegerType::U64, 2), Origin(2));
        let Some(delta) = store.delta_since(mark) else {
            panic!("nothing before the mark changed");
        };
        assert!(copy.apply(delta));
        assert_eq!(copy.term(one), store.term(one));
        assert_eq!(copy.term(two), store.term(two));
        // The copy knows no place: every node it holds is the checker's.
        assert_eq!(copy.origin(two), Some(Origin::CHECKER));
        assert_eq!(copy.origin(TermId::new(99)), None);
        assert_eq!(copy.str_bytes(named), Some(&b"one"[..]));
        assert_eq!(copy.add_str(b"one"), named);
    }

    #[test]
    fn a_rewind_or_an_overwrite_below_the_mark_gives_no_delta() {
        let mut store = TermStore::new();
        let start = store.mark();
        let one = store.add(Term::Integer(IntegerType::U64, 1), Origin(1));
        let mark = store.mark();
        assert!(store.delta_since(start).is_some());
        // The store goes back past the mark and grows again to it.
        store.rewind(start);
        // Made apart, so that it may be written over below.
        let again = store.add_apart(Term::Integer(IntegerType::U64, 3), Origin(3));
        assert_eq!(again, one);
        assert_eq!(store.mark(), mark);
        assert!(store.delta_since(mark).is_none());
        // From there a delta is taken from the store as it stands.
        assert!(store.delta_since(mark).is_some());
        assert!(store.overwrite(one, Term::Integer(IntegerType::U64, 4), Origin(4)));
        assert!(store.delta_since(mark).is_none());
        // A node put back as it was is a change too.
        let mark = store.mark();
        let before = store.mark();
        assert!(store.overwrite(one, Term::Integer(IntegerType::U64, 5), Origin(5)));
        assert!(store.delta_since(mark).is_none());
        store.rewind_overwrites(before);
        assert!(store.delta_since(mark).is_none());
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
}
