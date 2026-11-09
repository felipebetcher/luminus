//! The store of terms: one vector for each kind of node and one for
//! each side list, as in the surface syntax tree. A node is hash-consed:
//! adding one equal to a live node, origin included, gives the live one's id.
//! Children are added before their parents, so two equal terms are one id.
//! The side lists and the vectors of their own are not shared, so a node
//! that holds one of them is new at each add and is not looked up, but for
//! a call or a list the checker made: it is found by its head and the terms
//! of its list, so a type the checker writes again is one node.
//!
//! Every reader is total. An id the store does not hold gives `None`, and a
//! range that does not fit gives an empty slice, so no malformed id can make
//! the compiler panic.

mod compact;
pub mod portable;
mod summary;

pub use compact::Tail;
use summary::Summary;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use hashbrown::HashTable;
use num_bigint::BigUint;

use crate::count;
use crate::ids::{CertificateId, DecidedId, FixId, FormId, LetId, MatchId, Name, NatId, Origin};
use crate::ids::{IdMap, IdSet, StrId, TelescopeId, TermId};

use crate::term::{
    Binder, BranchData, DecidedData, FixData, Form, LetData, MatchData, Range, Step, Term,
};

/// What stands behind a decided hole (`lang.md` section 3).
///
/// A goal of linear arithmetic leaves a certificate with its atoms and the
/// sources of its facts, which the kernel reads again (3.1). A `Lexicographic` goal is one of its two
/// cases and leaves the certificate of each goal that case owes (2.8). A
/// `Splits` goal leaves nothing: the judgment of 3.7 is a walk over the type
/// and writes down no proof, so the type itself is the evidence.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Evidence {
    /// A goal of linear arithmetic, refuted with a certificate, with the
    /// atoms and the sources of the facts it reads (`lang.md` 3.1). The
    /// checker writes this one.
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
    /// A goal `NaturalLess(depth(P), level)`, decided by reading `P` (`lang.md`
    /// 3.6): the evidence of `NaturalLess(bound, level)` for each bound that `P`
    /// reaches, in the order the judgment gives them, and of `NaturalLess(0, level)`
    /// alone when it reaches none. A part of `P` that nothing computes
    /// reaches `depth` of itself, an atom of 3.1.
    Depth(Vec<Evidence>),
    /// A term that proves the goal, under the binders of the goal: a chain
    /// of lemmas over the goal's own terms, and computation where the data
    /// is closed (`lang.md` section 3). Whoever checks it types the term
    /// against the goal.
    Term(TermId),
}

pub use crate::arith::read::Refutation;

impl Evidence {
    /// Puts each term the evidence holds through `map`, in place: the proof
    /// of a term, and every term a certificate holds, the readings over its
    /// atoms included, at any depth.
    ///
    /// # Cost
    ///
    /// One call of `map` for each term held, in the order the evidence
    /// holds them, and a walk of the nested cases on a stack of its own.
    pub fn map_terms<E>(
        &mut self,
        map: &mut impl FnMut(TermId) -> Result<TermId, E>,
    ) -> Result<(), E> {
        let mut todo: Vec<&mut Evidence> = vec![self];
        while let Some(evidence) = todo.pop() {
            match evidence {
                Evidence::Term(proof) => *proof = map(*proof)?,
                Evidence::Depth(parts) => todo.extend(parts.iter_mut()),
                Evidence::Refuted(found) => {
                    found.map_terms(map)?;
                    found.map_readings(map)?;
                }
                Evidence::Splits | Evidence::Objective | Evidence::NoMask => {}
            }
        }
        Ok(())
    }

    /// Puts each term the evidence holds under the binders of its decided
    /// term through `map`, in place: the atoms of each certificate and the
    /// proofs its made atoms take, at any depth. A reading stands over the
    /// atoms and is left as it is, and so is the proof of a term, which its
    /// writer moves itself.
    ///
    /// # Cost
    ///
    /// One call of `map` for each term the certificates hold, with a stack
    /// linear in the depth of the evidence.
    pub fn map_bound_terms<E>(
        &mut self,
        map: &mut impl FnMut(TermId) -> Result<TermId, E>,
    ) -> Result<(), E> {
        let mut todo: Vec<&mut Evidence> = vec![self];
        while let Some(evidence) = todo.pop() {
            match evidence {
                Evidence::Depth(parts) => todo.extend(parts.iter_mut().rev()),
                Evidence::Refuted(found) => found.map_terms(map)?,
                Evidence::Term(_) | Evidence::Splits | Evidence::Objective | Evidence::NoMask => {}
            }
        }
        Ok(())
    }

    /// Each term the evidence holds, in the order [`Evidence::map_terms`]
    /// meets them.
    ///
    /// # Cost
    ///
    /// One copy of the evidence, then one [`Evidence::map_terms`] over the
    /// copy: linear in the size of the evidence.
    pub fn terms(&self) -> Vec<TermId> {
        let mut found = Vec::new();
        let mut copy = self.clone();
        let _ = copy.map_terms(&mut |term| {
            found.push(term);
            Ok::<TermId, ()>(term)
        });
        found
    }
}

/// A point in the history of a [`TermStore`], which the store can be taken
/// back to: how long each of its lists was.
///
/// # Invariants
///
/// Each field is the length one list of the store had at the mark. It is valid
/// for the store it was taken from, and for that store only while no rewind has
/// gone below it.
///
/// # Called by
///
/// [`TermStore::mark`], [`TermStore::rewind`], [`TermStore::delta_since`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct StoreMark {
    terms: usize,
    binders: usize,
    telescopes: usize,
    term_lists: usize,
    branch_lists: usize,
    name_lists: usize,
    step_lists: usize,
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

/// How many of the last rewrites [`TermStore::stands`] looks back over. A
/// read older than that is read again, whatever the rewrites cut.
const CUTS_KEPT: usize = 256;

/// What a read of the store stands on: how many rewrites there had been
/// when it was made, and how long each list was then.
///
/// # Invariants
///
/// It was taken from one store with [`TermStore::stamp`], and says something
/// of that store only.
///
/// # Called by
///
/// [`TermStore::stamp`], [`TermStore::stands`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct StoreStamp {
    rewrites: u64,
    held: StoreMark,
}

/// Holds every term of a run and the side lists they point into.
///
/// # Invariants
///
/// `terms`, `origins`, `hashes` and `summaries` have one entry for each node
/// and `TermId` indexes them. A summary is never more precise than what an
/// overwrite may make of the node and the nodes below it. `shared` and
/// `leaves` hold the ids of the live nodes an [`TermStore::add`] may give
/// back, each in one place only. A node made by [`TermStore::add_apart`], or
/// one that holds a side list or a vector of its own, is in neither, but for
/// a call or a list the checker made, which `shared` finds by the terms it
/// holds; only a node in neither may be overwritten. The side lists only
/// grow between marks, and runs are valid until a rewind goes below them.
///
/// `rewrites` only goes up. `zonked` and `named` are valid while it stays the
/// same: an overwrite and a rewind empty them. `overwritten` is the log a rewind
/// reads, oldest first.
///
/// # Called by
///
/// `lus_core::eval::Cx`, `lus_elab::ctx::Ctx`.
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
    /// What each node and everything below it holds, one for each node,
    /// made when the node is added from its children's. A node made apart
    /// may be overwritten, so its summary, and that of every node above it,
    /// says nothing.
    summaries: Vec<Summary>,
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
    step_lists: Vec<Step>,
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
    /// no output of the compiler depends on the order of a hash map. The
    /// bytes are the source's, so the table keeps the standard hasher.
    #[allow(clippy::disallowed_types)]
    string_ids: std::collections::HashMap<Box<[u8]>, StrId>,
    /// What each decided hole was zonked to, with the count of changes of
    /// the solutions it was zonked under. A hole is closed, so it zonks to
    /// the same hole wherever it stands, and a hole held in the hypotheses
    /// of many others is zonked once.
    zonked: IdMap<DecidedId, (u64, DecidedId)>,
    /// What each `match` reads of the environment it waits with, as
    /// `lus_core::strict::match_reads` finds it in its terms. Those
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
    /// For each of the last [`CUTS_KEPT`] rewrites, oldest first, the count
    /// it brought `rewrites` to, and how far back each list was cut, and
    /// the oldest node overwritten or put back, by it and by every rewrite
    /// after it.
    cuts: VecDeque<(u64, StoreMark)>,
}

/// How a stuck `match` reads one entry of the environment it waits with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Read {
    /// Somewhere as a whole value.
    Whole,
    /// Only through fields: each path is the fields taken from the entry
    /// outward, as `state.book` takes `book` of `state`.
    Fields(BTreeSet<Vec<(u32, Name)>>),
}

/// What a stuck `match` reads of the environment it waits with, by the
/// index of each entry there.
pub type Reads = BTreeMap<u32, Read>;

/// The table of what each `match` reads. It is read through a shared
/// store, so it sits behind a lock, and a store shared among threads still
/// clones and reads as one.
#[derive(Default)]
struct Named(Mutex<IdMap<MatchId, Arc<Reads>>>);

impl Named {
    fn table(&self) -> std::sync::MutexGuard<'_, IdMap<MatchId, Arc<Reads>>> {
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
    /// with the same origin, is given back in its place. A call, a list or a
    /// mention at an instance the checker made is equal to one with the
    /// same head and the same terms, wherever its list of terms is kept.
    ///
    /// # Cost
    ///
    /// One hash of the node, two multiplies, and one probe of the table of shared
    /// nodes: constant time, expected. A leaf the checker made goes by its slot and
    /// no hash. A call or a list the checker made hashes and compares its terms
    /// too, so it is linear in their number. Any other node that holds a side
    /// list or a vector of its own is pushed with no probe and is never shared.
    /// It does not walk the children: they were added first. A node pushed
    /// also gets its summary, one read of each child's.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::add`.
    pub fn add(&mut self, term: Term, origin: Origin) -> TermId {
        if let Some((kind, at)) = leaf_slot(term, origin) {
            if let Some(&Some(id)) = self.leaves[kind].get(at) {
                return id;
            }
            let id = self.push(term, origin, 0);
            let slots = &mut self.leaves[kind];
            if slots.len() <= at {
                slots.resize(at + 1, None);
            }
            slots[at] = Some(id);
            return id;
        }
        if let Some(hash) = self.listed_hash(term, origin) {
            return self.add_listed(term, origin, hash);
        }
        if holds_a_new_part(term) {
            return self.push(term, origin, 0);
        }
        let hash = node_hash(term, origin);
        let equal = |id: &TermId| {
            let at = id.index() as usize;
            self.terms.get(at) == Some(&term) && self.origins.get(at) == Some(&origin)
        };
        if let Some(&id) = self.shared.find(hash, equal) {
            return id;
        }
        let id = self.push(term, origin, hash);
        let hashes = &self.hashes;
        self.shared
            .insert_unique(hash, id, |id| stored_hash(hashes, *id));
        id
    }

    /// Pushes a node no add has given out yet, with its hash and what it
    /// holds.
    fn push(&mut self, term: Term, origin: Origin, hash: u64) -> TermId {
        let summary = self.summarize(term);
        let id = TermId::new(count(self.terms.len()));
        self.terms.push(term);
        self.origins.push(origin);
        self.hashes.push(hash);
        self.summaries.push(summary);
        id
    }

    /// The hash of a call or a list the checker made, read from its head
    /// and the terms it holds, not from where they are kept; `None` for any
    /// other node. Only a node with no place in the source is shared so:
    /// an error stands at the place of the node it reports, and two calls
    /// written apart are reported apart.
    ///
    /// # Cost
    ///
    /// Two multiplies for the head and one for each term of the list.
    fn listed_hash(&self, term: Term, origin: Origin) -> Option<u64> {
        if !origin.is_checker() {
            return None;
        }
        // A mention at an instance is one with the same head and the same
        // sorts, as a call is.
        let (variant, head, items) = match term {
            Term::App(head, args) => (8, head.index(), args),
            Term::List(elem, items) => (20, elem.index(), items),
            Term::Global(id, levels) if !levels.is_empty() => (1, id.index(), levels),
            Term::TypeCon(id, levels) if !levels.is_empty() => (2, id.index(), levels),
            Term::Ctor(id, levels) if !levels.is_empty() => (3, id.index(), levels),
            _ => return None,
        };
        let mut hash = fold(
            u64::from(head) ^ 0x243f_6a88_85a3_08d3,
            variant ^ 0x1319_8a2e_0370_7344,
        );
        for item in slice(&self.term_lists, items) {
            hash = fold(hash ^ u64::from(item.index()), 0xa409_3822_299f_31d0);
        }
        Some(hash)
    }

    /// Adds a call, a list or a mention at an instance the checker made, or
    /// gives back the live one with the same head and the same terms. The list of terms the caller
    /// added stays where it is, held by no node, until the store goes back
    /// below it.
    ///
    /// # Cost
    ///
    /// One probe of the table, which compares the list of each call or list
    /// it meets under the hash with this one: linear in the terms of the
    /// list, expected.
    fn add_listed(&mut self, term: Term, origin: Origin, hash: u64) -> TermId {
        let found = {
            let TermStore {
                terms,
                origins,
                shared,
                term_lists,
                ..
            } = &*self;
            let equal = |id: &TermId| {
                let at = id.index() as usize;
                let same = match (terms.get(at), term) {
                    (Some(Term::App(head, args)), Term::App(other, others))
                    | (Some(Term::List(head, args)), Term::List(other, others)) => {
                        *head == other && slice(term_lists, *args) == slice(term_lists, others)
                    }
                    (Some(Term::Global(head, args)), Term::Global(other, others)) => {
                        *head == other && slice(term_lists, *args) == slice(term_lists, others)
                    }
                    (Some(Term::TypeCon(head, args)), Term::TypeCon(other, others)) => {
                        *head == other && slice(term_lists, *args) == slice(term_lists, others)
                    }
                    (Some(Term::Ctor(head, args)), Term::Ctor(other, others)) => {
                        *head == other && slice(term_lists, *args) == slice(term_lists, others)
                    }
                    _ => false,
                };
                same && origins.get(at) == Some(&origin)
            };
            shared.find(hash, equal).copied()
        };
        if let Some(id) = found {
            return id;
        }
        let id = self.push(term, origin, hash);
        let hashes = &self.hashes;
        self.shared
            .insert_unique(hash, id, |id| stored_hash(hashes, *id));
        id
    }

    /// Adds a node that no other add gives back, for a node that
    /// [`TermStore::overwrite`] writes later: what is written there is meant
    /// for this one place.
    ///
    /// # Cost
    ///
    /// Constant time: four pushes. Nothing is hashed and the table is not touched.
    /// Its summary says nothing, and so does the summary of every node added
    /// above it.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::meta_in_scope`.
    pub fn add_apart(&mut self, term: Term, origin: Origin) -> TermId {
        let id = TermId::new(count(self.terms.len()));
        self.terms.push(term);
        self.origins.push(origin);
        // The table never holds this node, so its hash is never read.
        self.hashes.push(0);
        // What is written over it later is not known here.
        self.summaries.push(Summary::TOP);
        id
    }

    /// Puts a new node and a new origin under an id that is already handed
    /// out, so that every term that holds the id reads the new one. False,
    /// with nothing changed, when the store does not hold the id or an add
    /// may have given it out twice: only a node made by
    /// [`TermStore::add_apart`], or one that holds a side list or a vector of
    /// its own, is written.
    ///
    /// # Cost
    ///
    /// One probe of the table to tell whether the node is shared, then a push on the
    /// log of overwrites. It also empties the table of what each `match` names, so
    /// it costs the number of entries that table holds, and every `match` read
    /// before is read again. Each call bumps `rewrites`, so every value computed from
    /// the terms is dropped. A node not made apart has its summary, and that of
    /// every node added after it, made unknown: linear in those nodes.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::overwrite`.
    pub fn overwrite(&mut self, id: TermId, term: Term, origin: Origin) -> bool {
        if self.is_shared(id) {
            return false;
        }
        let at = id.index() as usize;
        match (self.terms.get_mut(at), self.origins.get_mut(at)) {
            (Some(node), Some(from)) => {
                // A node above this one was added after it and read what it
                // held; a node made apart says nothing already.
                if let Some(above) = self.summaries.get_mut(at..)
                    && above.first() != Some(&Summary::TOP)
                {
                    above.fill(Summary::TOP);
                }
                self.overwritten.push((id, *node, *from));
                *node = term;
                *from = origin;
                self.named.clear();
                let mut cut = self.mark();
                cut.terms = at;
                self.rewritten(Some(cut));
                true
            }
            _ => false,
        }
    }

    /// Writes a node already handed out whether or not it may be shared, for
    /// a test that alters a checked program: every term that holds the id
    /// reads the new node.
    ///
    /// # Cost
    ///
    /// One probe to take the node out of the table, then [`TermStore::overwrite`].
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

    /// How many binders the telescopes of the store hold, all together.
    pub fn binder_count(&self) -> u32 {
        count(self.binders.len())
    }

    /// How many entries the lists of arguments and of fields hold, all
    /// together.
    pub fn term_list_count(&self) -> u32 {
        count(self.term_lists.len())
    }

    // ---- telescopes --------------------------------------------------------

    /// Adds a list of binders as neighbours and gives the id of the telescope.
    ///
    /// # Cost
    ///
    /// Copies the binders into the side list: linear in their number.
    ///
    /// # Called by
    ///
    /// `lus_core::zonk::zonk_telescope_at`, `lus_core::quote::Write::telescope`,
    /// `lus_core::rebuild::telescope_with`.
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
    ///
    /// # Cost
    ///
    /// Copies the terms: linear in their number.
    pub fn add_terms(&mut self, terms: &[TermId]) -> Range<TermId> {
        append(&mut self.term_lists, terms)
    }

    /// The terms a range points at. A range that does not fit gives nothing.
    pub fn terms(&self, range: Range<TermId>) -> &[TermId] {
        slice(&self.term_lists, range)
    }

    /// The parts of a [`Term::Cast`] by its run, or `None` where the run
    /// does not hold four terms.
    ///
    /// # Cost
    ///
    /// Constant: one slice of the term lists.
    pub fn cast(&self, range: Range<TermId>) -> Option<crate::term::CastData> {
        match *self.terms(range) {
            [from, to, eq, value] => Some(crate::term::CastData {
                from,
                to,
                eq,
                value,
            }),
            _ => None,
        }
    }

    /// The parts of a [`Term::Ap`] by its run, or `None` where the run does
    /// not hold four terms.
    ///
    /// # Cost
    ///
    /// Constant: one slice of the term lists.
    pub fn ap(&self, range: Range<TermId>) -> Option<crate::term::ApData> {
        match *self.terms(range) {
            [family, left, right, eq] => Some(crate::term::ApData {
                family,
                left,
                right,
                eq,
            }),
            _ => None,
        }
    }

    /// Adds `ap(family, left, right, equal)` (`lang.md` 1.5).
    ///
    /// # Cost
    ///
    /// Two pushes: the run of the four parts and the node.
    pub fn add_ap(&mut self, data: crate::term::ApData, origin: Origin) -> TermId {
        let parts = self.add_terms(&[data.family, data.left, data.right, data.eq]);
        self.add(Term::Ap(parts), origin)
    }

    /// Adds `cast(from, to, equal, value)` (`lang.md` 1.5).
    ///
    /// # Cost
    ///
    /// Two pushes: the run of the four parts and the node.
    pub fn add_cast(&mut self, data: crate::term::CastData, origin: Origin) -> TermId {
        let parts = self.add_terms(&[data.from, data.to, data.eq, data.value]);
        self.add(Term::Cast(parts), origin)
    }

    /// Adds the branches of a `match` as neighbours.
    ///
    /// # Cost
    ///
    /// Copies the branches: linear in their number.
    pub fn add_branches(&mut self, branches: &[BranchData]) -> Range<BranchData> {
        append(&mut self.branch_lists, branches)
    }

    /// The branches a range points at. A range that does not fit gives
    /// nothing.
    pub fn branches(&self, range: Range<BranchData>) -> &[BranchData] {
        slice(&self.branch_lists, range)
    }

    /// Adds the names a branch gives the fields it binds, as neighbours.
    ///
    /// # Cost
    ///
    /// Copies the names: linear in their number.
    pub fn add_names(&mut self, names: &[Name]) -> Range<Name> {
        append(&mut self.name_lists, names)
    }

    /// The names a range points at. A range that does not fit gives nothing.
    pub fn names(&self, range: Range<Name>) -> &[Name] {
        slice(&self.name_lists, range)
    }

    /// Adds a run of steps of index unification, as neighbours.
    ///
    /// # Cost
    ///
    /// Copies the steps: linear in their number.
    pub fn add_steps(&mut self, steps: &[Step]) -> Range<Step> {
        append(&mut self.step_lists, steps)
    }

    /// The steps a range points at. A range that does not fit gives nothing.
    pub fn steps(&self, range: Range<Step>) -> &[Step] {
        slice(&self.step_lists, range)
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
    ///
    /// # Cost
    ///
    /// Allocates a vector of the parts: linear in their number.
    pub fn form_parts(&self, form: Form) -> Vec<TermId> {
        Terms::form_parts(self, form)
    }

    /// The same form over other parts, given in the order [`form_parts`]
    /// lists them: what a walk that writes each part again makes. `None`
    /// when the parts are not as many as the form holds.
    ///
    /// [`form_parts`]: TermStore::form_parts
    ///
    /// # Cost
    ///
    /// Constant time, except for a `Mend`, which copies its parts into a new list:
    /// linear in their number.
    pub fn form_with_parts(&mut self, form: Form, parts: &[TermId]) -> Option<Form> {
        Some(match (form, parts) {
            (
                Form::Bytes(_) | Form::Frozen(_) | Form::ConstantRef(_) | Form::ConstantFrozen(_),
                [],
            ) => form,
            (Form::Cell(_), [part]) => Form::Cell(*part),
            (Form::Frame(_), [part]) => Form::Frame(*part),
            (Form::Field(_, field, name), [part]) => Form::Field(*part, field, name),
            (Form::Arm(_, ctor, field), [part]) => Form::Arm(*part, ctor, field),
            (Form::View(..), [at, access]) => Form::View(*at, *access),
            (Form::Cut(_), [part]) => Form::Cut(*part),
            (Form::Begin(.., ctor), [at, access]) => Form::Begin(*at, *access, ctor),
            (Form::Outer(..), [at, field, proof]) => Form::Outer(*at, *field, *proof),
            (Form::ValueRef(..), [ty, value]) => Form::ValueRef(*ty, *value),
            (Form::ValueFrozen(..), [ty, value]) => Form::ValueFrozen(*ty, *value),
            (Form::End(..), [frame, access]) => Form::End(*frame, *access),
            (Form::Sized(..), [list, proof]) => Form::Sized(*list, *proof),
            (Form::Mend(_, before), [content, rest @ ..])
                if rest.len() == before.len() as usize =>
            {
                Form::Mend(*content, self.add_terms(rest))
            }
            (Form::Empty(_, before), [access, rest @ ..])
                if rest.len() == before.len() as usize =>
            {
                Form::Empty(*access, self.add_terms(rest))
            }
            (Form::At(_, before), [at, rest @ ..]) if rest.len() == before.len() as usize => {
                Form::At(*at, self.add_terms(rest))
            }
            _ => return None,
        })
    }

    /// The terms of a built-in form of memory that stand where the form
    /// does, in code: every part but a type and the content a mend names,
    /// which are erased.
    ///
    /// # Cost
    ///
    /// Allocates a vector of the parts: linear in their number.
    pub fn form_code_parts(&self, form: Form) -> Vec<TermId> {
        Terms::form_code_parts(self, form)
    }

    /// The terms an array type, a list, a built-in form or a `Const` holds,
    /// in the order they are written; `None` for any other term. None of
    /// these binds a variable, so a walk over terms reads their parts here
    /// with nothing to shift.
    ///
    /// # Cost
    ///
    /// Allocates a vector of the parts: linear in their number. It reads no child.
    pub fn flat_parts(&self, term: Term) -> Option<Vec<TermId>> {
        Terms::flat_parts(self, term)
    }

    // ---- literals ----------------------------------------------------------

    /// Adds a closed natural number. Equal numbers are not shared: closed
    /// `Natural` values are compared as numbers and never as ids.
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
    ///
    /// # Cost
    ///
    /// Hashes the bytes and compares them with those it finds: linear in their
    /// length. A string it holds already costs that and nothing more. A new string
    /// is copied twice, into the list and into the table.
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
    /// at `changes` (see `lus_core::meta::MetaStore::changes`).
    ///
    /// # Cost
    ///
    /// One lookup: constant time, expected.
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

    /// What a `match` reads, when it was found since its terms last changed.
    ///
    /// # Cost
    ///
    /// Takes the lock of the table and clones one `Arc`: constant time, and it
    /// copies none of the names.
    pub fn match_reads(&self, id: MatchId) -> Option<Arc<Reads>> {
        self.named.table().get(&id).cloned()
    }

    /// Keeps what a `match` reads, found in its terms as they stand.
    ///
    /// # Cost
    ///
    /// Takes the lock of the table and inserts one entry: constant time, expected.
    pub fn keep_match_reads(&self, id: MatchId, reads: Arc<Reads>) {
        self.named.table().insert(id, reads);
    }

    // ---- going back --------------------------------------------------------

    /// The point the store stands at now, for [`TermStore::rewind`].
    ///
    /// # Cost
    ///
    /// Reads the length of each list: constant time, and it copies nothing.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::checkpoint`, `lus_elab::holes::same_value`,
    /// `lus_elab::holes::same_zonk`.
    pub fn mark(&self) -> StoreMark {
        StoreMark {
            terms: self.terms.len(),
            binders: self.binders.len(),
            telescopes: self.telescopes.len(),
            term_lists: self.term_lists.len(),
            branch_lists: self.branch_lists.len(),
            name_lists: self.name_lists.len(),
            step_lists: self.step_lists.len(),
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
    ///
    /// # Cost
    ///
    /// Linear in what was added since `mark`: it takes each dropped node out of the
    /// table of shared nodes or the slots of the leaves, then truncates every list.
    /// Like [`TermStore::rewind_overwrites`] it puts back the nodes overwritten
    /// since and empties the cache of decided holes and the table of what each
    /// `match` names, so every entry of both is read again after a rewind,
    /// whatever the mark. A rewind taken to ask and be thrown away therefore costs
    /// the whole cache, not only what it added. Noting the cut for
    /// [`TermStore::stands`] lowers the cuts of the rewrites before it that it
    /// cuts below, newest first.
    ///
    /// # Invariants
    ///
    /// After it `mark` gives `mark` again, and the ids handed out since are handed
    /// out again. A `StoreMark` taken after `mark` is invalid.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::go_back`, `lus_elab::holes::same_value`,
    /// `lus_elab::holes::same_zonk`.
    pub fn rewind(&mut self, mark: StoreMark) {
        let oldest = self.put_back(mark);
        let mut cut = mark;
        if let Some(at) = oldest {
            cut.terms = cut.terms.min(at);
        }
        self.rewritten(Some(cut));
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
        self.summaries.truncate(mark.terms);
        self.binders.truncate(mark.binders);
        self.telescopes.truncate(mark.telescopes);
        self.term_lists.truncate(mark.term_lists);
        self.branch_lists.truncate(mark.branch_lists);
        self.name_lists.truncate(mark.name_lists);
        self.step_lists.truncate(mark.step_lists);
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
    ///
    /// # Cost
    ///
    /// Pops one entry of the log for each overwrite since `mark`, and empties the
    /// cache of decided holes and the table of what each `match` names: linear in
    /// those two plus the overwrites undone.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::go_back`.
    pub fn rewind_overwrites(&mut self, mark: StoreMark) {
        let cut = self.put_back(mark).map(|at| {
            let mut cut = self.mark();
            cut.terms = at;
            cut
        });
        self.rewritten(cut);
    }

    /// Puts each node from before `mark` that was overwritten since as it
    /// was there, empties the cache of decided holes and the table of what
    /// each `match` names, and gives the oldest node it put back.
    fn put_back(&mut self, mark: StoreMark) -> Option<usize> {
        self.zonked.clear();
        self.named.clear();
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
        oldest
    }

    /// Counts one rewrite, which cut each list back to `cut` and changed no
    /// node below its `terms`, or changed nothing the store held when
    /// `cut` is `None`. It notes the cut for a copy and for
    /// [`TermStore::stands`].
    fn rewritten(&mut self, cut: Option<StoreMark>) {
        self.rewrites = self.rewrites.saturating_add(1);
        if let Some(cut) = cut {
            self.cut_to(cut);
        }
        let mut lowest = cut.unwrap_or(StoreMark::NOTHING);
        lowest.overwritten = usize::MAX;
        // Each entry holds the lowest cut of its rewrite and every later
        // one, so an entry this cut does not lower has every older entry
        // at or below it too.
        for (_, held) in self.cuts.iter_mut().rev() {
            let both = held.lowest(lowest);
            if both == *held {
                break;
            }
            *held = both;
        }
        if self.cuts.len() >= CUTS_KEPT {
            self.cuts.pop_front();
        }
        self.cuts.push_back((self.rewrites, lowest));
    }

    /// Where the store stands now, for a read made from it: a later
    /// [`TermStore::stands`] says whether it still reads the same.
    ///
    /// # Cost
    ///
    /// Constant: the count of rewrites and the length of each list.
    pub fn stamp(&self) -> StoreStamp {
        StoreStamp {
            rewrites: self.rewrites,
            held: self.mark(),
        }
    }

    /// Whether everything the store held at `stamp` is as it was there: no
    /// rewrite since cut a list below its length then, or changed a node
    /// it held. A value read from the store before `stamp` was taken still
    /// reads the same nodes, so going back to a checkpoint taken after it
    /// leaves it standing.
    ///
    /// # Cost
    ///
    /// Constant: one look at the cut of the first rewrite after `stamp`. A
    /// stamp older than the last [`CUTS_KEPT`] rewrites does not stand.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::read_scope`, `lus_elab::reads::Reads::prepared`,
    /// `lus_elab::reads::Reads::binder_type`, `lus_elab::holes::Decide::run`.
    pub fn stands(&self, stamp: StoreStamp) -> bool {
        if stamp.rewrites == self.rewrites {
            return true;
        }
        let Some((first, _)) = self.cuts.front() else {
            return false;
        };
        let after = stamp
            .rewrites
            .checked_add(1)
            .and_then(|next| next.checked_sub(*first))
            .and_then(|at| usize::try_from(at).ok());
        after
            .and_then(|at| self.cuts.get(at))
            .is_some_and(|(_, lowest)| stamp.held.within(*lowest))
    }

    // ---- copies --------------------------------------------------------------

    /// What the store added since `mark`, for a copy that stands at `mark`
    /// to catch up with [`StoreCopy::apply`], but where each node came
    /// from and the table that shares equal nodes: a copy that only reads
    /// the terms, as the kernel does, needs a place only to report a refusal
    /// and adds nothing. `None` when the copy could not
    /// catch up by adding: since the last delta, a list was cut back below
    /// `mark` or a node older than it was overwritten or put back. Either
    /// way, from here a delta is taken from the store as it stands.
    ///
    /// # Cost
    ///
    /// Clones each list since `mark`, so linear in what was added. Then it reaches
    /// from `roots`: each node, term list and run of binders that `reached` does not
    /// hold yet is walked once and copied, so over a run the walk is linear in the
    /// store that the roots reach. Each call also visits every root, so it costs at
    /// least the size of `roots`, even when nothing was added. The command line
    /// calls it once for each piece it hands to the kernel.
    ///
    /// # Invariants
    ///
    /// `reached` is the same one for every delta of one copy: it keeps what the copy
    /// holds, so a fresh one gives a delta that repeats what the copy has. A `None`
    /// means that the copy cannot catch up, and the next delta starts from the store
    /// as it stands.
    ///
    /// # Called by
    ///
    /// `lus_cli::pipeline::Pipeline::left`, `lus_cli::pipeline::Pipeline::end`: once for
    /// each piece.
    pub fn delta_since(
        &mut self,
        mark: StoreMark,
        roots: &Roots,
        reached: &mut Reached,
    ) -> Option<StoreDelta> {
        let now = self.mark();
        let kept = self.kept.take().unwrap_or(now);
        if !mark.within(kept) || !mark.within(now) {
            return None;
        }
        let mut delta = StoreDelta {
            from: mark,
            to: now,
            telescopes: tail(&self.telescopes, mark.telescopes),
            branch_lists: tail(&self.branch_lists, mark.branch_lists),
            name_lists: tail(&self.name_lists, mark.name_lists),
            step_lists: tail(&self.step_lists, mark.step_lists),
            lets: tail(&self.lets, mark.lets),
            matches: tail(&self.matches, mark.matches),
            fixes: tail(&self.fixes, mark.fixes),
            decided: tail(&self.decided, mark.decided),
            evidence: tail(&self.evidence, mark.evidence),
            forms: tail(&self.forms, mark.forms),
            ..StoreDelta::default()
        };
        self.reach(roots, reached, &mut delta);
        Some(delta)
    }

    /// How many nodes, entries of term lists and binders `roots` reach: what
    /// of the store a later reader can still read.
    ///
    /// # Cost
    ///
    /// One walk of what the roots reach, each part once, into a scratch
    /// delta that is dropped.
    pub fn reached_counts(&self, roots: &Roots) -> (u32, u32, u32) {
        let mut delta = StoreDelta::default();
        self.reach(roots, &mut Reached::default(), &mut delta);
        let entries: usize = delta.lists.iter().map(Vec::len).sum();
        let binders: usize = delta.binders.iter().map(Vec::len).sum();
        (count(delta.nodes.len()), count(entries), count(binders))
    }

    /// Puts in `delta` every node, term list and run of binders that
    /// `roots` reach and `reached` does not hold yet, and notes them there.
    fn reach(&self, roots: &Roots, reached: &mut Reached, delta: &mut StoreDelta) {
        let mut todo: Vec<TermId> = roots.terms.clone();
        for &telescope in &roots.telescopes {
            self.reach_telescope(telescope, reached, delta, &mut todo);
        }
        for &list in &roots.lists {
            let _ = self.reach_list(list, true, reached, delta, &mut todo);
        }
        for &decided in &roots.decided {
            self.reach_decided(decided, reached, delta, &mut todo);
        }
        while let Some(id) = todo.pop() {
            if !reached.first_node(id) {
                continue;
            }
            let Some(term) = self.term(id) else {
                continue;
            };
            let mut copied = term;
            match term {
                Term::Var(_)
                | Term::Meta(_)
                | Term::Sort(..)
                | Term::Integer(..)
                | Term::Str(_) => {}
                Term::Global(id, list) => {
                    let held = self.reach_list(list, false, reached, delta, &mut todo);
                    copied = Term::Global(id, held.unwrap_or(list));
                }
                Term::TypeCon(id, list) => {
                    let held = self.reach_list(list, false, reached, delta, &mut todo);
                    copied = Term::TypeCon(id, held.unwrap_or(list));
                }
                Term::Ctor(id, list) => {
                    let held = self.reach_list(list, false, reached, delta, &mut todo);
                    copied = Term::Ctor(id, held.unwrap_or(list));
                }
                Term::Nat(at) => {
                    if let Some(value) = self.nat(at) {
                        delta.nats.push((at, value.clone()));
                    }
                }
                Term::Pi(telescope, body, _) | Term::Lam(telescope, body) => {
                    self.reach_telescope(telescope, reached, delta, &mut todo);
                    todo.push(body);
                }
                Term::TupleTy(telescope, _) => {
                    self.reach_telescope(telescope, reached, delta, &mut todo);
                }
                Term::MetaIn(meta, list) => {
                    let held = self.reach_list(list, false, reached, delta, &mut todo);
                    copied = Term::MetaIn(meta, held.unwrap_or(list));
                }
                Term::Cast(list) => {
                    let held = self.reach_list(list, false, reached, delta, &mut todo);
                    copied = Term::Cast(held.unwrap_or(list));
                }
                Term::Ap(list) => {
                    let held = self.reach_list(list, false, reached, delta, &mut todo);
                    copied = Term::Ap(held.unwrap_or(list));
                }
                Term::App(head, list) | Term::Tuple(head, list) | Term::List(head, list) => {
                    todo.push(head);
                    // The copy reads the list where it holds it, with no
                    // table between.
                    let held = self.reach_list(list, false, reached, delta, &mut todo);
                    let list = held.unwrap_or(list);
                    copied = match term {
                        Term::App(..) => Term::App(head, list),
                        Term::Tuple(..) => Term::Tuple(head, list),
                        _ => Term::List(head, list),
                    };
                }
                Term::Proj(of, ..) => todo.push(of),
                Term::Let(at) => {
                    if let Some(data) = self.let_data(at) {
                        todo.extend([data.ty, data.value, data.body]);
                    }
                }
                Term::Match(at) => {
                    if let Some(data) = self.match_data(at) {
                        todo.extend([data.scrutinee, data.motive]);
                        todo.extend(data.default);
                        if let Some(place) = data.place {
                            todo.extend([place.at, place.access]);
                        }
                        todo.extend(data.of);
                        todo.extend(data.respects);
                        for branch in self.branches(data.branches) {
                            self.reach_telescope(branch.hypotheses, reached, delta, &mut todo);
                            todo.push(branch.body);
                        }
                    }
                }
                Term::Fix(at) => {
                    if let Some(data) = self.fix_data(at) {
                        self.reach_telescope(data.telescope, reached, delta, &mut todo);
                        todo.extend([data.result, data.body]);
                    }
                }
                Term::Decided(at) => self.reach_decided(at, reached, delta, &mut todo),
                Term::Array(first, second) | Term::Const(first, second) => {
                    todo.extend([first, second]);
                }
                Term::Repeat(elem, item, times) => todo.extend([elem, item, times]),
                Term::Form(at) => {
                    if let Some(form) = self.form(at) {
                        if let Form::Mend(_, parts) | Form::Empty(_, parts) | Form::At(_, parts) =
                            form
                        {
                            let _ = self.reach_list(parts, true, reached, delta, &mut todo);
                        }
                        todo.extend(self.form_parts(form));
                    }
                }
            }
            delta.nodes.push((id, copied));
        }
    }

    /// The binders of a telescope, for [`TermStore::reach`].
    fn reach_telescope(
        &self,
        telescope: TelescopeId,
        reached: &mut Reached,
        delta: &mut StoreDelta,
        todo: &mut Vec<TermId>,
    ) {
        let Some(&range) = self.telescopes.get(telescope.index() as usize) else {
            return;
        };
        let binders = slice(&self.binders, range);
        let held = match reached.held_run(range.start, range.len) {
            Some(held) => held,
            None => {
                for binder in binders {
                    todo.push(binder.ty);
                    todo.extend(binder.default.given());
                }
                delta.binders.push(binders.to_vec());
                reached.hold_run(range.start, range.len)
            }
        };
        if reached.telescopes.insert(telescope.index())
            && let Some(held) = held
        {
            delta.telescopes_held.push((telescope, held));
        }
    }

    /// The terms of a list, for [`TermStore::reach`]. It gives the run
    /// where the copy holds the list, marked, for a node to point at; a list
    /// that no node of the copy points at, but a decided hole, a form or the
    /// signature, is read `by_place`, through the copy's table.
    fn reach_list(
        &self,
        list: Range<TermId>,
        by_place: bool,
        reached: &mut Reached,
        delta: &mut StoreDelta,
        todo: &mut Vec<TermId>,
    ) -> Option<Range<TermId>> {
        let held = match reached.held_list(list.start, list.len) {
            Some(held) => held,
            None => {
                let items = slice(&self.term_lists, list);
                todo.extend_from_slice(items);
                delta.lists.push(items.to_vec());
                reached.hold_list(list.start, list.len)
            }
        };
        if by_place
            && let Some(held) = held
            && reached.by_place.insert(list.start)
        {
            delta.lists_by_place.push((list.start, held));
        }
        held
    }

    /// The goal, the hypotheses and the evidence of a decided hole, for
    /// [`TermStore::reach`].
    fn reach_decided(
        &self,
        decided: DecidedId,
        reached: &mut Reached,
        delta: &mut StoreDelta,
        todo: &mut Vec<TermId>,
    ) {
        let Some(data) = self.decided(decided) else {
            return;
        };
        todo.push(data.goal);
        let _ = self.reach_list(data.hypotheses, true, reached, delta, todo);
        let mut evidence: Vec<&Evidence> = data
            .certificate
            .and_then(|at| self.evidence(at))
            .into_iter()
            .collect();
        while let Some(found) = evidence.pop() {
            todo.extend(found.terms());
        }
    }

    /// Notes that the lists were cut back to `mark`.
    fn cut_to(&mut self, mark: StoreMark) {
        let now = self.mark();
        self.kept = Some(self.kept.unwrap_or(now).lowest(mark));
    }
}

/// What one store added after a mark, for a copy that reads only what its
/// reader reaches: the end of each list of its own, and the nodes, the term
/// lists and the runs of binders the roots reach that the copy does not
/// hold yet, without their origins.
///
/// # Invariants
///
/// It applies to a copy that stands at `from` and brings it to `to`. The lists
/// in it are those of the store from the mark on, and the nodes, term lists and
/// runs of binders are those the roots reach that the copy did not hold.
///
/// # Called by
///
/// [`TermStore::delta_since`], [`StoreCopy::apply`].
#[derive(Clone, Default)]
pub struct StoreDelta {
    /// The mark the delta starts at.
    from: StoreMark,
    /// The mark it brings the copy to.
    to: StoreMark,
    nodes: Vec<(TermId, Term)>,
    /// The term lists and the runs of binders, each put after those the
    /// copy holds.
    lists: Vec<Vec<TermId>>,
    binders: Vec<Vec<Binder>>,
    /// The lists read by their place in the store, with where the copy
    /// holds them.
    lists_by_place: Vec<(u32, Range<TermId>)>,
    /// The telescopes whose binders the copy now holds, each with where.
    telescopes_held: Vec<(TelescopeId, Range<Binder>)>,
    telescopes: Vec<Range<Binder>>,
    branch_lists: Vec<BranchData>,
    name_lists: Vec<Name>,
    step_lists: Vec<Step>,
    lets: Vec<LetData>,
    matches: Vec<MatchData>,
    fixes: Vec<FixData>,
    decided: Vec<DecidedData>,
    evidence: Vec<Evidence>,
    forms: Vec<Form>,
    nats: Vec<(NatId, BigUint)>,
}

/// Where a copy starts reading: the terms, telescopes, term lists and
/// decided holes that the signature names for what it is to check.
#[derive(Clone, Default, Debug)]
pub struct Roots {
    pub terms: Vec<TermId>,
    pub telescopes: Vec<TelescopeId>,
    pub lists: Vec<Range<TermId>>,
    pub decided: Vec<DecidedId>,
}

/// What a store handed to its copy so far, so that each node, term list
/// and run of binders goes once.
///
/// # Invariants
///
/// `nodes` has a bit for each node handed to the copy, and `lists` and `runs`
/// say where the copy holds each list and run, so that the places a delta names
/// agree with the lists of the copy. It must be used with one copy only, in the
/// order the deltas were made.
#[derive(Default)]
pub struct Reached {
    /// One bit for each node.
    nodes: Vec<u64>,
    /// The term lists and the runs of binders the copy holds, by their
    /// first place in the store: how many items, and where the copy holds
    /// them.
    lists: IdMap<u32, (u32, u32)>,
    runs: IdMap<u32, (u32, u32)>,
    /// How many terms and binders the copy holds in its own lists, so that
    /// where it puts the next one is known here.
    list_items: u32,
    run_items: u32,
    /// The telescopes the copy reads its binders of where it holds them.
    telescopes: IdSet<u32>,
    /// The lists the copy reads by their place in the store.
    by_place: IdSet<u32>,
}

impl Reached {
    /// True the first time the node is met.
    fn first_node(&mut self, id: TermId) -> bool {
        let at = id.index() as usize;
        let (word, bit) = (at / 64, 1u64 << (at % 64));
        if self.nodes.len() <= word {
            self.nodes.resize(word.saturating_add(1), 0);
        }
        match self.nodes.get_mut(word) {
            Some(bits) if *bits & bit == 0 => {
                *bits |= bit;
                true
            }
            _ => false,
        }
    }

    /// Where the copy holds the list from `start` with `count` terms, when it
    /// holds it with as many at least; the inner `None` when it holds it
    /// but cannot say where.
    fn held_list(&self, start: u32, len: u32) -> Option<Option<Range<TermId>>> {
        held(&self.lists, start, len)
    }

    /// Notes that the copy holds the list from `start` with `count` terms, put
    /// after those it held, and gives where.
    fn hold_list(&mut self, start: u32, len: u32) -> Option<Range<TermId>> {
        hold(&mut self.lists, &mut self.list_items, start, len)
    }

    /// The same for a run of binders.
    fn held_run(&self, start: u32, len: u32) -> Option<Option<Range<Binder>>> {
        held(&self.runs, start, len)
    }

    /// The same for a run of binders.
    fn hold_run(&mut self, start: u32, len: u32) -> Option<Range<Binder>> {
        hold(&mut self.runs, &mut self.run_items, start, len)
    }
}

/// The high bit of the first place of a run that a copy holds in its own
/// lists: a store holds fewer than 2^31 items in a list, so no run of the
/// store it copies has it.
const HELD: u32 = 1 << 31;

/// See [`Reached::held_list`]. An empty run is held anywhere.
fn held<T>(seen: &IdMap<u32, (u32, u32)>, start: u32, len: u32) -> Option<Option<Range<T>>> {
    if len == 0 {
        return Some(None);
    }
    let &(held, at) = seen.get(&start)?;
    (held >= len).then(|| at_held(at, len))
}

/// See [`Reached::hold_list`].
fn hold<T>(
    seen: &mut IdMap<u32, (u32, u32)>,
    items: &mut u32,
    start: u32,
    len: u32,
) -> Option<Range<T>> {
    let at = *items;
    *items = items.saturating_add(len);
    seen.insert(start, (len, at));
    at_held(at, len)
}

/// The run of `count` items from `at` in a copy's own list, marked as held
/// there, or `None` when it reaches as far as the mark.
fn at_held<T>(at: u32, len: u32) -> Option<Range<T>> {
    at.checked_add(len)
        .is_some_and(|end| end < HELD)
        .then(|| Range::new(at | HELD, len))
}

/// How many nodes a page of a copy's table of nodes spans, as a power of
/// two.
const PAGE_BITS: u32 = 6;

/// One page of a copy's table of nodes: for each node, one more than its
/// place among the nodes held, or zero when it is not held.
type Page = Box<[u32; 1 << PAGE_BITS]>;

/// A copy of a store made of deltas ([`TermStore::delta_since`]) that holds
/// only what its reader reaches, under the ids of the store it copies: the
/// nodes, the term lists, the binders and the numbers met from the roots,
/// and the small lists whole. It holds no origins: every node it holds
/// reads as one the checker made. What it is asked for and does not hold
/// it answers as missing, and notes ([`StoreCopy::missed`]).
///
/// # Invariants
///
/// `at` is the mark of the last delta applied. A node, list, telescope or
/// number it is asked for and does not hold is answered as missing and sets
/// `missed`. It holds no origin: every node it holds reads as one the checker
/// made.
#[derive(Default)]
pub struct StoreCopy {
    /// Where the store it copies stood at the last delta.
    at: StoreMark,
    /// The pages of the table of nodes, by the ids they span: most are
    /// absent.
    pages: Vec<Option<Page>>,
    /// The nodes held.
    items: Vec<Term>,
    /// The terms of the lists held, one after the other. A node points at
    /// its list there, by a run marked [`HELD`].
    list_items: Vec<TermId>,
    /// The lists read by their place in the store, each with where it is
    /// held.
    lists: IdMap<u32, Range<TermId>>,
    /// The binders of the telescopes held, one after the other. A telescope
    /// points at its run there, marked [`HELD`].
    run_items: Vec<Binder>,
    /// The closed natural numbers the nodes held name.
    nats: IdMap<NatId, BigUint>,
    telescopes: Vec<Range<Binder>>,
    branch_lists: Vec<BranchData>,
    name_lists: Vec<Name>,
    step_lists: Vec<Step>,
    lets: Vec<LetData>,
    matches: Vec<MatchData>,
    fixes: Vec<FixData>,
    decided: Vec<DecidedData>,
    evidence: Vec<Evidence>,
    forms: Vec<Form>,
    /// Set when the copy was asked for what it does not hold.
    missed: AtomicBool,
}

impl StoreCopy {
    /// A copy that holds nothing, for the store as it stands before
    /// anything is added.
    pub fn new() -> Self {
        StoreCopy::default()
    }

    /// Where the store it copies stood at the last delta.
    pub fn mark(&self) -> StoreMark {
        self.at
    }

    /// True when the copy was asked for a node, a list, a telescope or a
    /// number it does not hold: what read it may have read wrong.
    pub fn missed(&self) -> bool {
        self.missed.load(Ordering::Relaxed)
    }

    /// Adds what `delta` holds. False, with nothing changed, when the copy
    /// does not stand where the delta starts.
    ///
    /// # Cost
    ///
    /// Moves each part of the delta into the lists of the copy: linear in the size
    /// of the delta. Nothing is walked twice.
    ///
    /// # Called by
    ///
    /// `lus_cli::pipeline::Copy::module`, once for each delta.
    pub fn apply(&mut self, delta: StoreDelta) -> bool {
        let from = StoreMark {
            overwritten: self.at.overwritten,
            ..delta.from
        };
        if self.at != from {
            return false;
        }
        for (id, term) in delta.nodes {
            self.put_node(id, term);
        }
        for items in delta.lists {
            self.list_items.extend(items);
        }
        for binders in delta.binders {
            self.run_items.extend(binders);
        }
        for (start, held) in delta.lists_by_place {
            self.lists.insert(start, held);
        }
        self.nats.extend(delta.nats);
        self.telescopes.extend(delta.telescopes);
        for (telescope, held) in delta.telescopes_held {
            if let Some(range) = self.telescopes.get_mut(telescope.index() as usize) {
                *range = held;
            }
        }
        self.branch_lists.extend(delta.branch_lists);
        self.name_lists.extend(delta.name_lists);
        self.step_lists.extend(delta.step_lists);
        self.lets.extend(delta.lets);
        self.matches.extend(delta.matches);
        self.fixes.extend(delta.fixes);
        self.decided.extend(delta.decided);
        self.evidence.extend(delta.evidence);
        self.forms.extend(delta.forms);
        self.at = StoreMark {
            overwritten: self.at.overwritten,
            ..delta.to
        };
        true
    }

    fn node(&self, id: TermId) -> Option<Term> {
        let at = id.index() as usize;
        let place = self
            .pages
            .get(at >> PAGE_BITS)
            .and_then(Option::as_ref)
            .map_or(0, |page| page[at & ((1 << PAGE_BITS) - 1)]);
        let found = place
            .checked_sub(1)
            .and_then(|place| self.items.get(place as usize))
            .copied();
        if found.is_none() {
            self.miss();
        }
        found
    }

    fn put_node(&mut self, id: TermId, term: Term) {
        let at = id.index() as usize;
        let page = at >> PAGE_BITS;
        if self.pages.len() <= page {
            self.pages.resize_with(page.saturating_add(1), || None);
        }
        let place = count(self.items.len()).saturating_add(1);
        self.items.push(term);
        if let Some(slot) = self.pages.get_mut(page) {
            let page = slot.get_or_insert_with(|| Box::new([0; 1 << PAGE_BITS]));
            page[at & ((1 << PAGE_BITS) - 1)] = place;
        }
    }

    fn list(&self, range: Range<TermId>) -> &[TermId] {
        let range = if range.start & HELD == 0 && range.len > 0 {
            match self.lists.get(&range.start) {
                Some(held) if held.len >= range.len => Range::new(held.start, range.len),
                _ => {
                    self.miss();
                    return &[];
                }
            }
        } else {
            range
        };
        self.held(&self.list_items, range.start, range.len)
    }

    /// The `count` items held from the marked place `start`. A place not
    /// marked is no run the copy holds.
    fn held<'a, T>(&self, items: &'a [T], start: u32, len: u32) -> &'a [T] {
        if len == 0 {
            return &[];
        }
        let at = (start & !HELD) as usize;
        match items.get(at..at.saturating_add(len as usize)) {
            Some(found) if start & HELD != 0 => found,
            _ => {
                self.miss();
                &[]
            }
        }
    }

    fn miss(&self) {
        self.missed.store(true, Ordering::Relaxed);
    }
}

/// What a reader of the core reads of a store: the store a run built, or a
/// copy that holds only what its reader reaches ([`StoreCopy`]). The kernel
/// reads through it, so that each is read by its own code and the store a
/// run builds pays nothing for the copy.
pub trait Terms {
    /// The node under `id`, or `None` when the store does not hold it.
    fn term(&self, id: TermId) -> Option<Term>;

    /// Where the node under `id` came from.
    fn origin(&self, id: TermId) -> Option<Origin>;

    /// The binders of a telescope, or `None` when there is no such
    /// telescope.
    fn telescope(&self, id: TelescopeId) -> Option<&[Binder]>;

    /// How many binders a telescope has. An unknown telescope has none.
    fn telescope_len(&self, id: TelescopeId) -> u32 {
        self.telescope(id).map_or(0, |binders| count(binders.len()))
    }

    /// The terms a range points at. A range that does not fit gives nothing.
    fn terms(&self, range: Range<TermId>) -> &[TermId];

    /// The branches a range points at.
    fn branches(&self, range: Range<BranchData>) -> &[BranchData];

    /// The names a range points at.
    fn names(&self, range: Range<Name>) -> &[Name];

    /// The steps of index unification a range points at.
    fn steps(&self, range: Range<Step>) -> &[Step];

    /// The parts of a `Let`.
    fn let_data(&self, id: LetId) -> Option<LetData>;

    /// The parts of a `match`.
    fn match_data(&self, id: MatchId) -> Option<MatchData>;

    /// The parts of a local recursive function.
    fn fix_data(&self, id: FixId) -> Option<FixData>;

    /// The parts of a decided hole.
    fn decided(&self, id: DecidedId) -> Option<DecidedData>;

    /// The evidence of a decided hole.
    fn evidence(&self, id: CertificateId) -> Option<&Evidence>;

    /// The form under `id`.
    fn form(&self, id: FormId) -> Option<Form>;

    /// A closed natural number.
    fn nat(&self, id: NatId) -> Option<&BigUint>;

    /// The terms a built-in form of memory holds, in the order they are
    /// written. None of them stands under a binder of the form.
    fn form_parts(&self, form: Form) -> Vec<TermId> {
        match form {
            Form::Bytes(_) | Form::Frozen(_) | Form::ConstantRef(_) | Form::ConstantFrozen(_) => {
                Vec::new()
            }
            Form::Cell(part)
            | Form::Frame(part)
            | Form::Field(part, ..)
            | Form::Arm(part, ..)
            | Form::Cut(part) => vec![part],
            Form::End(frame, access)
            | Form::View(frame, access)
            | Form::Begin(frame, access, _)
            | Form::Sized(frame, access)
            | Form::ValueRef(frame, access)
            | Form::ValueFrozen(frame, access) => vec![frame, access],
            Form::Outer(at, field, proof) => vec![at, field, proof],
            Form::Mend(content, parts) | Form::Empty(content, parts) | Form::At(content, parts) => {
                let mut found = vec![content];
                found.extend_from_slice(self.terms(parts));
                found
            }
        }
    }

    /// The terms of a built-in form of memory that stand where the form
    /// does, in code: every part but a type and the content a mend names,
    /// which are erased.
    fn form_code_parts(&self, form: Form) -> Vec<TermId> {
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
                Form::Field(part, ..)
                | Form::Arm(part, ..)
                | Form::Cut(part)
                | Form::View(part, _)
                | Form::Outer(part, ..)
                | Form::Empty(part, _)
                | Form::At(part, _) => vec![part],
                Form::End(frame, access) | Form::Begin(frame, access, _) => vec![frame, access],
                Form::Mend(_, parts) => self.terms(parts).to_vec(),
            }
    }

    /// The terms an array type, a list, a built-in form or a `Const` holds,
    /// in the order they are written; `None` for any other term. None of
    /// these binds a variable, so a walk over terms reads their parts here
    /// with nothing to shift.
    fn flat_parts(&self, term: Term) -> Option<Vec<TermId>> {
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
            Term::Cast(parts) | Term::Ap(parts) => self.terms(parts).to_vec(),
            _ => return None,
        })
    }
}

impl Terms for TermStore {
    fn term(&self, id: TermId) -> Option<Term> {
        TermStore::term(self, id)
    }

    fn origin(&self, id: TermId) -> Option<Origin> {
        TermStore::origin(self, id)
    }

    fn telescope(&self, id: TelescopeId) -> Option<&[Binder]> {
        TermStore::telescope(self, id)
    }

    fn terms(&self, range: Range<TermId>) -> &[TermId] {
        TermStore::terms(self, range)
    }

    fn branches(&self, range: Range<BranchData>) -> &[BranchData] {
        TermStore::branches(self, range)
    }

    fn names(&self, range: Range<Name>) -> &[Name] {
        TermStore::names(self, range)
    }

    fn steps(&self, range: Range<Step>) -> &[Step] {
        TermStore::steps(self, range)
    }

    fn let_data(&self, id: LetId) -> Option<LetData> {
        TermStore::let_data(self, id)
    }

    fn match_data(&self, id: MatchId) -> Option<MatchData> {
        TermStore::match_data(self, id)
    }

    fn fix_data(&self, id: FixId) -> Option<FixData> {
        TermStore::fix_data(self, id)
    }

    fn decided(&self, id: DecidedId) -> Option<DecidedData> {
        TermStore::decided(self, id)
    }

    fn evidence(&self, id: CertificateId) -> Option<&Evidence> {
        TermStore::evidence(self, id)
    }

    fn form(&self, id: FormId) -> Option<Form> {
        TermStore::form(self, id)
    }

    fn nat(&self, id: NatId) -> Option<&BigUint> {
        TermStore::nat(self, id)
    }
}

impl Terms for StoreCopy {
    fn term(&self, id: TermId) -> Option<Term> {
        self.node(id)
    }

    fn origin(&self, id: TermId) -> Option<Origin> {
        self.node(id).map(|_| Origin::CHECKER)
    }

    fn telescope(&self, id: TelescopeId) -> Option<&[Binder]> {
        let range = *self.telescopes.get(id.index() as usize)?;
        Some(self.held(&self.run_items, range.start, range.len))
    }

    fn terms(&self, range: Range<TermId>) -> &[TermId] {
        self.list(range)
    }

    fn branches(&self, range: Range<BranchData>) -> &[BranchData] {
        slice(&self.branch_lists, range)
    }

    fn names(&self, range: Range<Name>) -> &[Name] {
        slice(&self.name_lists, range)
    }

    fn steps(&self, range: Range<Step>) -> &[Step] {
        slice(&self.step_lists, range)
    }

    fn let_data(&self, id: LetId) -> Option<LetData> {
        self.lets.get(id.index() as usize).copied()
    }

    fn match_data(&self, id: MatchId) -> Option<MatchData> {
        self.matches.get(id.index() as usize).copied()
    }

    fn fix_data(&self, id: FixId) -> Option<FixData> {
        self.fixes.get(id.index() as usize).copied()
    }

    fn decided(&self, id: DecidedId) -> Option<DecidedData> {
        self.decided.get(id.index() as usize).copied()
    }

    fn evidence(&self, id: CertificateId) -> Option<&Evidence> {
        self.evidence.get(id.index() as usize)
    }

    fn form(&self, id: FormId) -> Option<Form> {
        self.forms.get(id.index() as usize).copied()
    }

    fn nat(&self, id: NatId) -> Option<&BigUint> {
        let found = self.nats.get(&id);
        if found.is_none() {
            self.miss();
        }
        found
    }
}

impl StoreMark {
    /// A cut that cuts no list.
    const NOTHING: StoreMark = StoreMark {
        terms: usize::MAX,
        binders: usize::MAX,
        telescopes: usize::MAX,
        term_lists: usize::MAX,
        branch_lists: usize::MAX,
        name_lists: usize::MAX,
        step_lists: usize::MAX,
        lets: usize::MAX,
        matches: usize::MAX,
        fixes: usize::MAX,
        decided: usize::MAX,
        evidence: usize::MAX,
        forms: usize::MAX,
        nats: usize::MAX,
        strings: usize::MAX,
        overwritten: usize::MAX,
    };

    /// The shorter of the two lengths of each list.
    fn lowest(self, other: StoreMark) -> StoreMark {
        StoreMark {
            terms: self.terms.min(other.terms),
            binders: self.binders.min(other.binders),
            telescopes: self.telescopes.min(other.telescopes),
            term_lists: self.term_lists.min(other.term_lists),
            branch_lists: self.branch_lists.min(other.branch_lists),
            name_lists: self.name_lists.min(other.name_lists),
            step_lists: self.step_lists.min(other.step_lists),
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
        // A mention at an instance is no leaf: it holds its sorts.
        Term::Global(id, levels) if levels.is_empty() => (1, id.index()),
        Term::Ctor(id, levels) if levels.is_empty() => (2, id.index()),
        Term::TypeCon(id, levels) if levels.is_empty() => (3, id.index()),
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
        Term::Global(id, levels) => (1, id.index().into(), range(levels)),
        Term::TypeCon(id, levels) => (2, id.index().into(), range(levels)),
        Term::Ctor(id, levels) => (3, id.index().into(), range(levels)),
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
        Term::MetaIn(id, args) => (24, id.index().into(), range(args)),
        Term::Cast(parts) => (25, 0, range(parts)),
        Term::Ap(parts) => (26, 0, range(parts)),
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
///
/// An empty run is [`Range::empty`] wherever the side list stands: two
/// nodes that hold no items are then equal as values, as they are as terms,
/// whatever the run made before them.
fn append<T: Copy>(side: &mut Vec<T>, items: &[T]) -> Range<T> {
    if items.is_empty() {
        return Range::empty();
    }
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

lus_image::image_enum!(Evidence { 0 = Refuted(a0), 1 = Splits, 2 = Objective, 3 = NoMask, 4 = Depth(a0), 5 = Term(a0) });

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::{GlobalId, Ix, Name};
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
    fn an_empty_list_made_before_the_mark_stays_where_it_was() {
        let mut store = TermStore::new();
        let empty = store.add_terms(&[]);
        let mark = store.mark();
        let one = store.add(Term::Integer(IntegerType::U64, 1), Origin(1));
        let past = store.add_terms(&[one]);
        let mut tail = store.cut_back(mark);
        // The list past the mark is written again first, as a definition
        // that is kept is; the empty one, which a declaration made before
        // the mark holds, is the same range after it.
        assert_eq!(tail.list(&mut store, past, 0).map(|list| list.len), Ok(1));
        assert_eq!(tail.list(&mut store, empty, 0), Ok(empty));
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
    fn a_call_or_a_list_the_checker_made_is_shared_by_its_terms() {
        let mut store = TermStore::new();
        let head = store.add(Term::own_global(GlobalId::new(0)), Origin::CHECKER);
        let arg = store.add(Term::Var(Ix(0)), Origin::CHECKER);
        let first = store.add_terms(&[arg]);
        let call = store.add(Term::App(head, first), Origin::CHECKER);
        // Another list of the same terms gives the same call.
        let again = store.add_terms(&[arg]);
        assert_eq!(store.add(Term::App(head, again), Origin::CHECKER), call);
        // Other terms, another head or a place in the source give another
        // node.
        let other = store.add(Term::Var(Ix(1)), Origin::CHECKER);
        let others = store.add_terms(&[other]);
        assert_ne!(store.add(Term::App(head, others), Origin::CHECKER), call);
        assert_ne!(store.add(Term::App(arg, again), Origin::CHECKER), call);
        assert_ne!(store.add(Term::App(head, again), Origin(1)), call);
        let list = store.add(Term::List(head, again), Origin::CHECKER);
        assert_ne!(list, call);
        assert_eq!(store.add(Term::List(head, first), Origin::CHECKER), list);
        // A node an add may give out is never overwritten.
        assert!(!store.overwrite(call, Term::Var(Ix(2)), Origin::CHECKER));
    }

    #[test]
    fn a_call_taken_back_or_cut_is_not_given_out_again() {
        let mut store = TermStore::new();
        let head = store.add(Term::own_global(GlobalId::new(0)), Origin::CHECKER);
        let arg = store.add(Term::Var(Ix(0)), Origin::CHECKER);
        let mark = store.mark();
        let args = store.add_terms(&[arg]);
        let dropped = store.add(Term::App(head, args), Origin::CHECKER);
        store.rewind(mark);
        let other = store.add(Term::Integer(IntegerType::U64, 1), Origin(1));
        assert_eq!(other, dropped);
        // Made again, the call is a node of its own over the list it holds.
        let args = store.add_terms(&[arg]);
        let made = store.add(Term::App(head, args), Origin::CHECKER);
        assert_ne!(made, other);
        assert_eq!(store.term(made), Some(Term::App(head, args)));
        let mark = store.mark();
        let args = store.add_terms(&[arg, arg]);
        let cut = store.add(Term::App(head, args), Origin::CHECKER);
        let _tail = store.cut_back(mark);
        let args = store.add_terms(&[arg, arg]);
        let again = store.add(Term::App(head, args), Origin::CHECKER);
        assert_eq!(again, cut);
        assert_eq!(store.term(again), Some(Term::App(head, args)));
        assert_eq!(store.terms(args), &[arg, arg]);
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
    fn a_copy_holds_what_its_roots_reach_and_says_when_it_lacks_one() {
        let mut store = TermStore::new();
        let mut copy = StoreCopy::new();
        let mut reached = Reached::default();
        let one = store.add(Term::Integer(IntegerType::U64, 1), Origin(1));
        let args = store.add_terms(&[one, one]);
        let head = store.add(Term::Integer(IntegerType::U64, 7), Origin(7));
        let call = store.add(Term::App(head, args), Origin(2));
        let unreached = store.add(Term::Integer(IntegerType::U64, 8), Origin(8));
        let roots = Roots {
            terms: vec![call],
            ..Roots::default()
        };
        let Some(delta) = store.delta_since(StoreMark::default(), &roots, &mut reached) else {
            panic!("an empty copy is a prefix of any store");
        };
        assert!(copy.apply(delta.clone()));
        // A delta applies where it starts and nowhere else.
        assert!(!copy.apply(delta));
        // The copy reads the list of a node it holds where it holds it.
        let Some(Term::App(copied, list)) = copy.term(call) else {
            panic!("the copy lacks the call");
        };
        assert_eq!(copied, head);
        assert_eq!(copy.terms(list), &[one, one]);
        assert_eq!(copy.term(one), store.term(one));
        assert_eq!(copy.mark(), store.mark());
        // The copy knows no place: every node it holds is the checker's.
        assert_eq!(copy.origin(call), Some(Origin::CHECKER));
        assert!(!copy.missed());
        // What a statement takes back of its own leaves the copy a prefix,
        // and a later root reaches what the copy holds already and more.
        let mark = store.mark();
        let inner = store.mark();
        let _ = store.add(Term::Integer(IntegerType::U64, 9), Origin(9));
        store.rewind(inner);
        let pair = store.add(Term::Array(call, unreached), Origin(3));
        let roots = Roots {
            terms: vec![pair],
            ..Roots::default()
        };
        let Some(delta) = store.delta_since(mark, &roots, &mut reached) else {
            panic!("nothing before the mark changed");
        };
        assert!(copy.apply(delta));
        assert_eq!(copy.term(unreached), store.term(unreached));
        assert!(!copy.missed());
        // A node no root reaches is not held, and asking for it is noted.
        let alone = store.add(Term::Integer(IntegerType::U64, 10), Origin(10));
        let Some(delta) = store.delta_since(store.mark(), &Roots::default(), &mut reached) else {
            panic!("nothing changed");
        };
        let _ = delta;
        assert_eq!(copy.term(alone), None);
        assert!(copy.missed());
        // So is a list a node points at, asked by its place in the store.
        let mut other = StoreCopy::new();
        let mut reached = Reached::default();
        let roots = Roots {
            terms: vec![call],
            ..Roots::default()
        };
        let Some(delta) = store.delta_since(StoreMark::default(), &roots, &mut reached) else {
            panic!("an empty copy is a prefix of any store");
        };
        assert!(other.apply(delta));
        assert_eq!(other.terms(args), &[] as &[TermId]);
        assert!(other.missed());
    }

    #[test]
    fn a_rewind_or_an_overwrite_below_the_mark_gives_no_delta() {
        let mut store = TermStore::new();
        let start = store.mark();
        let one = store.add(Term::Integer(IntegerType::U64, 1), Origin(1));
        let mark = store.mark();
        let mut reached = Reached::default();
        let roots = Roots::default();
        assert!(store.delta_since(start, &roots, &mut reached).is_some());
        // The store goes back past the mark and grows again to it.
        store.rewind(start);
        // Made apart, so that it may be written over below.
        let again = store.add_apart(Term::Integer(IntegerType::U64, 3), Origin(3));
        assert_eq!(again, one);
        assert_eq!(store.mark(), mark);
        assert!(store.delta_since(mark, &roots, &mut reached).is_none());
        // From there a delta is taken from the store as it stands.
        assert!(store.delta_since(mark, &roots, &mut reached).is_some());
        assert!(store.overwrite(one, Term::Integer(IntegerType::U64, 4), Origin(4)));
        assert!(store.delta_since(mark, &roots, &mut reached).is_none());
        // A node put back as it was is a change too.
        let mark = store.mark();
        let before = store.mark();
        assert!(store.overwrite(one, Term::Integer(IntegerType::U64, 5), Origin(5)));
        assert!(store.delta_since(mark, &roots, &mut reached).is_none());
        store.rewind_overwrites(before);
        assert!(store.delta_since(mark, &roots, &mut reached).is_none());
    }

    #[test]
    fn a_read_stands_past_a_rewind_to_a_mark_taken_after_it() {
        let mut store = TermStore::new();
        let one = store.add_apart(Term::Integer(IntegerType::U64, 1), Origin(1));
        let read = store.stamp();
        // Terms written and taken back, as for the text of a goal.
        let mark = store.mark();
        let _ = store.add(Term::Integer(IntegerType::U64, 2), Origin(2));
        let inside = store.stamp();
        store.rewind(mark);
        assert!(store.stands(read));
        // A read of what was taken back stands no more.
        assert!(!store.stands(inside));
        // A rewind below the read cuts what it read, even once the store
        // grows back to where it was.
        let mark = store.mark();
        let _ = store.add(Term::Integer(IntegerType::U64, 3), Origin(3));
        let later = store.stamp();
        store.rewind(mark);
        let start = TermStore::new().mark();
        store.rewind(start);
        let again = store.add_apart(Term::Integer(IntegerType::U64, 4), Origin(4));
        assert_eq!(again, one);
        assert!(!store.stands(read));
        assert!(!store.stands(later));
    }

    #[test]
    fn a_read_stands_past_an_overwrite_of_a_node_made_after_it() {
        let mut store = TermStore::new();
        let one = store.add_apart(Term::Integer(IntegerType::U64, 1), Origin(1));
        let read = store.stamp();
        let two = store.add_apart(Term::Integer(IntegerType::U64, 2), Origin(2));
        let mark = store.mark();
        assert!(store.overwrite(two, Term::Integer(IntegerType::U64, 3), Origin(3)));
        assert!(store.stands(read));
        // Putting back a node made after the read changes nothing it read.
        store.rewind_overwrites(mark);
        assert!(store.stands(read));
        // A node the read held is written over, or put back.
        let both = store.stamp();
        assert!(store.overwrite(one, Term::Integer(IntegerType::U64, 4), Origin(4)));
        assert!(!store.stands(read));
        assert!(!store.stands(both));
        let after = store.stamp();
        store.rewind_overwrites(mark);
        assert!(!store.stands(after));
    }

    #[test]
    fn a_read_older_than_the_cuts_kept_does_not_stand() {
        let mut store = TermStore::new();
        let _ = store.add(Term::Integer(IntegerType::U64, 1), Origin(1));
        let read = store.stamp();
        let taken_back = |store: &mut TermStore| {
            let mark = store.mark();
            let _ = store.add(Term::Integer(IntegerType::U64, 2), Origin(2));
            store.rewind(mark);
        };
        for _ in 0..CUTS_KEPT {
            taken_back(&mut store);
            assert!(store.stands(read));
        }
        taken_back(&mut store);
        assert!(!store.stands(read));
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
