//! Compaction of the store after a definition: what a finished definition
//! made and nothing reads is dropped, and what its roots reach is written
//! again from the mark the definition began at.

use num_bigint::BigUint;

use super::{Evidence, StoreMark, TermStore};
use crate::count;
use crate::error::{CoreError, MAX_DEPTH};
use crate::ids::{CertificateId, DecidedId, FixId, FormId, LetId, MatchId, NatId, Origin};
use crate::ids::{TelescopeId, TermId};
use crate::term::{
    Binder, BranchData, DecidedData, FixData, Form, InPlace, LetData, MatchData, Range, Step, Term,
};

/// What the store held from a mark on, read off before the store goes back
/// to the mark, and the ids each part was written again at.
///
/// # Invariants
///
/// Each list holds the entries of the store from `mark` on, in order, so
/// the entry of an id at or past the mark is at `id - mark` in its list.
/// The tables of what moved hold only ids at or past the mark.
pub struct Tail {
    mark: StoreMark,
    terms: Vec<Term>,
    origins: Vec<Origin>,
    binders: Vec<Binder>,
    telescopes: Vec<Range<Binder>>,
    term_lists: Vec<TermId>,
    branch_lists: Vec<BranchData>,
    name_lists: Vec<crate::ids::Name>,
    step_lists: Vec<Step>,
    lets: Vec<LetData>,
    matches: Vec<MatchData>,
    fixes: Vec<FixData>,
    decided: Vec<DecidedData>,
    evidence: Vec<Evidence>,
    forms: Vec<Form>,
    nats: Vec<BigUint>,
    moved_terms: Moved<TermId>,
    moved_telescopes: Moved<TelescopeId>,
    moved_decided: Moved<DecidedId>,
}

/// The id each entry past the mark was written again at, by its place past
/// the mark. The ids past a mark are dense, so this is a list and a lookup
/// is one index.
struct Moved<T> {
    from: usize,
    at: Vec<Option<T>>,
}

impl<T: Copy> Moved<T> {
    /// A table for the `len` entries from `from` on, none moved yet.
    fn new(from: usize, len: usize) -> Moved<T> {
        Moved {
            from,
            at: vec![None; len],
        }
    }

    fn get(&self, index: u32) -> Option<T> {
        *self.at.get((index as usize).checked_sub(self.from)?)?
    }

    fn insert(&mut self, index: u32, moved: T) {
        let slot = (index as usize)
            .checked_sub(self.from)
            .and_then(|at| self.at.get_mut(at));
        if let Some(slot) = slot {
            *slot = Some(moved);
        }
    }
}

/// The entry of `list` for the id `at`, read past `from`.
fn past<T: Clone>(list: &[T], from: usize, at: u32) -> Result<T, CoreError> {
    (at as usize)
        .checked_sub(from)
        .and_then(|at| list.get(at))
        .cloned()
        .ok_or(CoreError::BadId)
}

impl TermStore {
    /// Takes the store back to `mark`, keeping what was added since in a
    /// [`Tail`] to write again what the roots of the definition reach
    /// ([`Tail::term`] and its neighbours). Nothing before the mark moves,
    /// and a node from before it that was overwritten since stays as it is
    /// now.
    ///
    /// # Cost
    ///
    /// Moves each list's entries since the mark into the tail, and takes
    /// each node since the mark out of the table of shared nodes: linear in
    /// what was added since the mark.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::item_statement`.
    pub fn cut_back(&mut self, mark: StoreMark) -> Tail {
        self.zonked.clear();
        self.named.clear();
        // A copy that read past the mark is a prefix no more, and neither
        // does a read past it stand.
        self.rewritten(Some(mark));
        for at in mark.terms..self.terms.len() {
            let id = TermId::new(count(at));
            if let Some(slot) = self.leaf_of(id) {
                *slot = None;
                continue;
            }
            let hash = super::stored_hash(&self.hashes, id);
            if let Ok(entry) = self.shared.find_entry(hash, |found| *found == id) {
                entry.remove();
            }
        }
        // No checkpoint lives past the definition, so the log of what was
        // overwritten since the mark is read no more.
        self.overwritten.truncate(mark.overwritten);
        let terms = self.terms.split_off(mark.terms);
        let telescopes = self.telescopes.split_off(mark.telescopes);
        let decided = self.decided.split_off(mark.decided);
        let tail = Tail {
            mark,
            moved_terms: Moved::new(mark.terms, terms.len()),
            moved_telescopes: Moved::new(mark.telescopes, telescopes.len()),
            moved_decided: Moved::new(mark.decided, decided.len()),
            terms,
            origins: self.origins.split_off(mark.terms),
            binders: self.binders.split_off(mark.binders),
            telescopes,
            term_lists: self.term_lists.split_off(mark.term_lists),
            branch_lists: self.branch_lists.split_off(mark.branch_lists),
            name_lists: self.name_lists.split_off(mark.name_lists),
            step_lists: self.step_lists.split_off(mark.step_lists),
            lets: self.lets.split_off(mark.lets),
            matches: self.matches.split_off(mark.matches),
            fixes: self.fixes.split_off(mark.fixes),
            decided,
            evidence: self.evidence.split_off(mark.evidence),
            forms: self.forms.split_off(mark.forms),
            nats: self.nats.split_off(mark.nats),
        };
        self.hashes.truncate(mark.terms);
        self.summaries.truncate(mark.terms);
        tail
    }
}

impl Tail {
    /// The id `term` has in `store` once what it reaches is written again:
    /// itself before the mark, and a copy made once past it.
    ///
    /// # Cost
    ///
    /// Each node past the mark that the term reaches is written once, with
    /// its side lists; a node met again is one index into the table of what moved.
    pub fn term(&mut self, store: &mut TermStore, term: TermId) -> Result<TermId, CoreError> {
        self.term_at(store, term, 0)
    }

    fn term_at(
        &mut self,
        store: &mut TermStore,
        term: TermId,
        rec: u32,
    ) -> Result<TermId, CoreError> {
        if (term.index() as usize) < self.mark.terms {
            return Ok(term);
        }
        if let Some(moved) = self.moved_terms.get(term.index()) {
            return Ok(moved);
        }
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let from = self.mark.terms;
        let node = past(&self.terms, from, term.index())?;
        let origin = past(&self.origins, from, term.index())?;
        let made = match node {
            Term::Global(id, levels) => Term::Global(id, self.list(store, levels, next)?),
            Term::TypeCon(id, levels) => Term::TypeCon(id, self.list(store, levels, next)?),
            Term::Ctor(id, levels) => Term::Ctor(id, self.list(store, levels, next)?),
            Term::Var(_) | Term::Meta(_) | Term::Sort(..) | Term::Integer(..) | Term::Str(_) => {
                node
            }
            Term::MetaIn(meta, args) => Term::MetaIn(meta, self.list(store, args, next)?),
            Term::Pi(telescope, body, class) => Term::Pi(
                self.telescope_at(store, telescope, next)?,
                self.term_at(store, body, next)?,
                class,
            ),
            Term::Lam(telescope, body) => Term::Lam(
                self.telescope_at(store, telescope, next)?,
                self.term_at(store, body, next)?,
            ),
            Term::App(head, args) => Term::App(
                self.term_at(store, head, next)?,
                self.list(store, args, next)?,
            ),
            Term::Let(id) => Term::Let(self.binding(store, id, next)?),
            Term::TupleTy(telescope, class) => {
                Term::TupleTy(self.telescope_at(store, telescope, next)?, class)
            }
            Term::Tuple(ty, fields) => Term::Tuple(
                self.term_at(store, ty, next)?,
                self.list(store, fields, next)?,
            ),
            Term::Proj(base, field, name) => {
                Term::Proj(self.term_at(store, base, next)?, field, name)
            }
            Term::Match(id) => Term::Match(self.matching(store, id, next)?),
            Term::Fix(id) => Term::Fix(self.fix(store, id, next)?),
            Term::Nat(id) => Term::Nat(self.nat(store, id)?),
            Term::Decided(id) => Term::Decided(self.decided_at(store, id, next)?),
            Term::Array(elem, len) => Term::Array(
                self.term_at(store, elem, next)?,
                self.term_at(store, len, next)?,
            ),
            Term::List(elem, items) => Term::List(
                self.term_at(store, elem, next)?,
                self.list(store, items, next)?,
            ),
            Term::Repeat(elem, item, len) => Term::Repeat(
                self.term_at(store, elem, next)?,
                self.term_at(store, item, next)?,
                self.term_at(store, len, next)?,
            ),
            Term::Const(written, value) => Term::Const(
                self.term_at(store, written, next)?,
                self.term_at(store, value, next)?,
            ),
            Term::Form(id) => Term::Form(self.form(store, id, next)?),
            Term::Cast(parts) => Term::Cast(self.list(store, parts, next)?),
            Term::Ap(parts) => Term::Ap(self.list(store, parts, next)?),
        };
        let moved = store.add(made, origin);
        self.moved_terms.insert(term.index(), moved);
        Ok(moved)
    }

    /// The same for a list of terms.
    ///
    /// # Cost
    ///
    /// One [`Tail::term`] for each term of a list past the mark, and one new
    /// list; a list before the mark, or an empty one, is given back as it
    /// is.
    pub fn list(
        &mut self,
        store: &mut TermStore,
        list: Range<TermId>,
        rec: u32,
    ) -> Result<Range<TermId>, CoreError> {
        // An empty list made before the mark may start at the mark itself:
        // written again, it would start elsewhere, and a declaration that
        // holds it would no longer be the one a copy of the signature holds.
        if list.len == 0 || (list.start as usize) < self.mark.term_lists {
            return Ok(list);
        }
        let from = self.mark.term_lists;
        let mut terms = Vec::with_capacity(list.len as usize);
        for at in list.start..list.start.saturating_add(list.len) {
            let old = past(&self.term_lists, from, at)?;
            terms.push(self.term_at(store, old, rec)?);
        }
        Ok(store.add_terms(&terms))
    }

    /// The same for a telescope.
    pub fn telescope(
        &mut self,
        store: &mut TermStore,
        telescope: TelescopeId,
    ) -> Result<TelescopeId, CoreError> {
        self.telescope_at(store, telescope, 0)
    }

    fn telescope_at(
        &mut self,
        store: &mut TermStore,
        telescope: TelescopeId,
        rec: u32,
    ) -> Result<TelescopeId, CoreError> {
        if (telescope.index() as usize) < self.mark.telescopes {
            return Ok(telescope);
        }
        if let Some(moved) = self.moved_telescopes.get(telescope.index()) {
            return Ok(moved);
        }
        let run = past(&self.telescopes, self.mark.telescopes, telescope.index())?;
        let mut binders = Vec::with_capacity(run.len as usize);
        for at in run.start..run.start.saturating_add(run.len) {
            let binder = if (at as usize) < self.mark.binders {
                *store.binders.get(at as usize).ok_or(CoreError::BadId)?
            } else {
                past(&self.binders, self.mark.binders, at)?
            };
            let ty = self.term_at(store, binder.ty, rec)?;
            let default = match binder.default {
                Some(default) => Some(self.term_at(store, default, rec)?),
                None => None,
            };
            binders.push(Binder {
                ty,
                default,
                ..binder
            });
        }
        let moved = store.add_telescope(&binders);
        self.moved_telescopes.insert(telescope.index(), moved);
        Ok(moved)
    }

    fn binding(&mut self, store: &mut TermStore, id: LetId, rec: u32) -> Result<LetId, CoreError> {
        if (id.index() as usize) < self.mark.lets {
            return Ok(id);
        }
        let data = past(&self.lets, self.mark.lets, id.index())?;
        let made = LetData {
            ty: self.term_at(store, data.ty, rec)?,
            value: self.term_at(store, data.value, rec)?,
            body: self.term_at(store, data.body, rec)?,
            ..data
        };
        Ok(store.add_let(made))
    }

    /// A run of steps, copied into the store when it lies past the mark.
    /// A step names no node of the store, so it is copied as it is.
    fn steps_at(
        &self,
        store: &mut TermStore,
        range: Range<Step>,
    ) -> Result<Range<Step>, CoreError> {
        if (range.start as usize) < self.mark.step_lists {
            return Ok(range);
        }
        let mut steps = Vec::with_capacity(range.len as usize);
        for at in range.start..range.start.saturating_add(range.len) {
            steps.push(past(&self.step_lists, self.mark.step_lists, at)?);
        }
        Ok(store.add_steps(&steps))
    }

    fn matching(
        &mut self,
        store: &mut TermStore,
        id: MatchId,
        rec: u32,
    ) -> Result<MatchId, CoreError> {
        if (id.index() as usize) < self.mark.matches {
            return Ok(id);
        }
        let data = past(&self.matches, self.mark.matches, id.index())?;
        let mut branches = Vec::with_capacity(data.branches.len as usize);
        for at in data.branches.start..data.branches.start.saturating_add(data.branches.len) {
            let branch = if (at as usize) < self.mark.branch_lists {
                *store
                    .branch_lists
                    .get(at as usize)
                    .ok_or(CoreError::BadId)?
            } else {
                past(&self.branch_lists, self.mark.branch_lists, at)?
            };
            let names = if (branch.names.start as usize) < self.mark.name_lists {
                branch.names
            } else {
                let from = self.mark.name_lists;
                let mut names = Vec::with_capacity(branch.names.len as usize);
                for at in branch.names.start..branch.names.start.saturating_add(branch.names.len) {
                    names.push(past(&self.name_lists, from, at)?);
                }
                store.add_names(&names)
            };
            branches.push(BranchData {
                names,
                trace: self.steps_at(store, branch.trace)?,
                hypotheses: self.telescope_at(store, branch.hypotheses, rec)?,
                body: self.term_at(store, branch.body, rec)?,
                ..branch
            });
        }
        let default = match data.default {
            Some(default) => Some(self.term_at(store, default, rec)?),
            None => None,
        };
        let place = match data.place {
            Some(place) => Some(InPlace {
                at: self.term_at(store, place.at, rec)?,
                access: self.term_at(store, place.access, rec)?,
            }),
            None => None,
        };
        let of = match data.of {
            Some(of) => Some(self.term_at(store, of, rec)?),
            None => None,
        };
        let respects = match data.respects {
            Some(proof) => Some(self.term_at(store, proof, rec)?),
            None => None,
        };
        let invert = match data.invert {
            Some(invert) => Some(self.list(store, invert, rec)?),
            None => None,
        };
        let made = MatchData {
            omitted: self.steps_at(store, data.omitted)?,
            scrutinee: self.term_at(store, data.scrutinee, rec)?,
            motive: self.term_at(store, data.motive, rec)?,
            branches: store.add_branches(&branches),
            default,
            place,
            of,
            respects,
            invert,
            ..data
        };
        Ok(store.add_match(made))
    }

    fn fix(&mut self, store: &mut TermStore, id: FixId, rec: u32) -> Result<FixId, CoreError> {
        if (id.index() as usize) < self.mark.fixes {
            return Ok(id);
        }
        let data = past(&self.fixes, self.mark.fixes, id.index())?;
        let made = FixData {
            telescope: self.telescope_at(store, data.telescope, rec)?,
            result: self.term_at(store, data.result, rec)?,
            body: self.term_at(store, data.body, rec)?,
            ..data
        };
        Ok(store.add_fix(made))
    }

    fn nat(&mut self, store: &mut TermStore, id: NatId) -> Result<NatId, CoreError> {
        if (id.index() as usize) < self.mark.nats {
            return Ok(id);
        }
        let value = past(&self.nats, self.mark.nats, id.index())?;
        Ok(store.add_nat(value))
    }

    /// The same for a decided hole.
    pub fn decided(
        &mut self,
        store: &mut TermStore,
        id: DecidedId,
    ) -> Result<DecidedId, CoreError> {
        self.decided_at(store, id, 0)
    }

    fn decided_at(
        &mut self,
        store: &mut TermStore,
        id: DecidedId,
        rec: u32,
    ) -> Result<DecidedId, CoreError> {
        if (id.index() as usize) < self.mark.decided {
            return Ok(id);
        }
        if let Some(moved) = self.moved_decided.get(id.index()) {
            return Ok(moved);
        }
        let data = past(&self.decided, self.mark.decided, id.index())?;
        let certificate = match data.certificate {
            Some(at) => Some(self.certificate(store, at, rec)?),
            None => None,
        };
        let made = DecidedData {
            goal: self.term_at(store, data.goal, rec)?,
            hypotheses: self.list(store, data.hypotheses, rec)?,
            certificate,
        };
        let moved = store.add_decided(made);
        self.moved_decided.insert(id.index(), moved);
        Ok(moved)
    }

    fn certificate(
        &mut self,
        store: &mut TermStore,
        id: CertificateId,
        rec: u32,
    ) -> Result<CertificateId, CoreError> {
        if (id.index() as usize) < self.mark.evidence {
            return Ok(id);
        }
        let evidence = past(&self.evidence, self.mark.evidence, id.index())?;
        let made = self.evidence_at(store, evidence, rec)?;
        Ok(store.add_evidence(made))
    }

    fn evidence_at(
        &mut self,
        store: &mut TermStore,
        evidence: Evidence,
        rec: u32,
    ) -> Result<Evidence, CoreError> {
        Ok(match evidence {
            Evidence::Term(proof) => Evidence::Term(self.term_at(store, proof, rec)?),
            Evidence::Depth(parts) => {
                let mut made = Vec::with_capacity(parts.len());
                for part in parts {
                    made.push(self.evidence_at(store, part, rec)?);
                }
                Evidence::Depth(made)
            }
            other => other,
        })
    }

    fn form(&mut self, store: &mut TermStore, id: FormId, rec: u32) -> Result<FormId, CoreError> {
        if (id.index() as usize) < self.mark.forms {
            return Ok(id);
        }
        let form = past(&self.forms, self.mark.forms, id.index())?;
        // The parts of a mend or of an empty cell past the mark are a list of
        // the tail; the others are terms.
        let parts: Vec<TermId> = match form {
            Form::Mend(content, rest) | Form::Empty(content, rest)
                if (rest.start as usize) >= self.mark.term_lists =>
            {
                let mut parts = vec![content];
                for at in rest.start..rest.start.saturating_add(rest.len) {
                    parts.push(past(&self.term_lists, self.mark.term_lists, at)?);
                }
                parts
            }
            form => store.form_parts(form),
        };
        let mut moved = Vec::with_capacity(parts.len());
        for part in parts {
            moved.push(self.term_at(store, part, rec)?);
        }
        let made = store
            .form_with_parts(form, &moved)
            .ok_or(CoreError::Malformed)?;
        Ok(store.add_form(made))
    }
}
