//! Compaction of the store after a definition: what a finished definition
//! made and nothing reads is dropped, and what its roots reach is written
//! again from the mark the definition began at.

use num_bigint::BigUint;

use super::{Evidence, StoreMark, TermStore};
use crate::count;
use crate::error::{CoreError, MAX_DEPTH};
use crate::ids::{CertificateId, DecidedId, FixId, FormId, LetId, MatchId, NatId, Origin};
use crate::ids::{IdMap, TelescopeId, TermId};
use crate::term::{
    Binder, BranchData, DecidedData, FixData, Form, InPlace, LetData, MatchData, Range, Term,
};

/// What the store held from a mark on, read off before the store goes back
/// to the mark, and the ids each part was written again at.
///
/// # Invariants
///
/// Each list holds the entries of the store from `mark` on, in order, so
/// the entry of an id at or past the mark is at `id - mark` in its list.
/// The maps hold only ids at or past the mark.
#[derive(Clone)]
pub struct Tail {
    mark: StoreMark,
    terms: Vec<Term>,
    origins: Vec<Origin>,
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
    moved_terms: IdMap<u32, TermId>,
    moved_telescopes: IdMap<u32, TelescopeId>,
    moved_decided: IdMap<u32, DecidedId>,
}

/// What the ids a tail holds stand for where it is written again: in the
/// store it was cut from, each id is itself; in another store whose lists
/// agree below the mark, the globals, type formers, constructors, levels,
/// names, strings and origins past what both share are read again.
pub trait Remap {
    /// A leaf that names something of the signature or of the levels.
    fn leaf(&mut self, term: Term) -> Result<Term, CoreError>;
    /// A name.
    fn name(&mut self, name: crate::ids::Name) -> Result<crate::ids::Name, CoreError>;
    /// A constructor.
    fn ctor(&mut self, ctor: crate::ids::CtorId) -> Result<crate::ids::CtorId, CoreError>;
    /// A type former.
    fn type_con(
        &mut self,
        type_con: crate::ids::TypeConId,
    ) -> Result<crate::ids::TypeConId, CoreError>;
    /// An origin.
    fn origin(&mut self, origin: Origin) -> Result<Origin, CoreError>;
    /// What a form of memory holds besides its terms: a name, a
    /// constructor, a string or a global.
    fn form(&mut self, form: Form) -> Result<Form, CoreError>;
}

/// Each id is itself: a tail written again in the store it was cut from.
pub struct Same;

impl Remap for Same {
    #[inline]
    fn leaf(&mut self, term: Term) -> Result<Term, CoreError> {
        Ok(term)
    }
    #[inline]
    fn name(&mut self, name: crate::ids::Name) -> Result<crate::ids::Name, CoreError> {
        Ok(name)
    }
    #[inline]
    fn ctor(&mut self, ctor: crate::ids::CtorId) -> Result<crate::ids::CtorId, CoreError> {
        Ok(ctor)
    }
    #[inline]
    fn type_con(
        &mut self,
        type_con: crate::ids::TypeConId,
    ) -> Result<crate::ids::TypeConId, CoreError> {
        Ok(type_con)
    }
    #[inline]
    fn origin(&mut self, origin: Origin) -> Result<Origin, CoreError> {
        Ok(origin)
    }
    #[inline]
    fn form(&mut self, form: Form) -> Result<Form, CoreError> {
        Ok(form)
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
        let tail = Tail {
            mark,
            terms: self.terms.split_off(mark.terms),
            origins: self.origins.split_off(mark.terms),
            binders: self.binders.split_off(mark.binders),
            telescopes: self.telescopes.split_off(mark.telescopes),
            term_lists: self.term_lists.split_off(mark.term_lists),
            branch_lists: self.branch_lists.split_off(mark.branch_lists),
            name_lists: self.name_lists.split_off(mark.name_lists),
            lets: self.lets.split_off(mark.lets),
            matches: self.matches.split_off(mark.matches),
            fixes: self.fixes.split_off(mark.fixes),
            decided: self.decided.split_off(mark.decided),
            evidence: self.evidence.split_off(mark.evidence),
            forms: self.forms.split_off(mark.forms),
            nats: self.nats.split_off(mark.nats),
            moved_terms: IdMap::default(),
            moved_telescopes: IdMap::default(),
            moved_decided: IdMap::default(),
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
    /// its side lists; a node met again is one look in a map.
    pub fn term(&mut self, store: &mut TermStore, term: TermId) -> Result<TermId, CoreError> {
        self.term_at(store, &mut Same, term, 0)
    }

    /// The same, written into another store whose lists agree with the one
    /// the tail was cut from below its mark, each id past what the two
    /// share read again by `remap`.
    pub fn term_into<R: Remap>(
        &mut self,
        store: &mut TermStore,
        remap: &mut R,
        term: TermId,
    ) -> Result<TermId, CoreError> {
        self.term_at(store, remap, term, 0)
    }

    fn term_at<R: Remap>(
        &mut self,
        store: &mut TermStore,
        remap: &mut R,
        term: TermId,
        rec: u32,
    ) -> Result<TermId, CoreError> {
        if (term.index() as usize) < self.mark.terms {
            return Ok(term);
        }
        if let Some(&moved) = self.moved_terms.get(&term.index()) {
            return Ok(moved);
        }
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let from = self.mark.terms;
        let node = past(&self.terms, from, term.index())?;
        let origin = past(&self.origins, from, term.index())?;
        let origin = remap.origin(origin)?;
        let made = match node {
            Term::Var(_) | Term::Integer(..) => node,
            Term::Global(_)
            | Term::TypeCon(_)
            | Term::Ctor(_)
            | Term::Meta(_)
            | Term::Sort(..)
            | Term::Str(_) => remap.leaf(node)?,
            Term::MetaIn(meta, args) => {
                let Term::MetaIn(meta, _) = remap.leaf(Term::MetaIn(meta, args))? else {
                    return Err(CoreError::Malformed);
                };
                Term::MetaIn(meta, self.list_at(store, remap, args, next)?)
            }
            Term::Pi(telescope, body, class) => Term::Pi(
                self.telescope_at(store, remap, telescope, next)?,
                self.term_at(store, remap, body, next)?,
                class,
            ),
            Term::Lam(telescope, body) => Term::Lam(
                self.telescope_at(store, remap, telescope, next)?,
                self.term_at(store, remap, body, next)?,
            ),
            Term::App(head, args) => Term::App(
                self.term_at(store, remap, head, next)?,
                self.list_at(store, remap, args, next)?,
            ),
            Term::Let(id) => Term::Let(self.binding(store, remap, id, next)?),
            Term::TupleTy(telescope, class) => {
                Term::TupleTy(self.telescope_at(store, remap, telescope, next)?, class)
            }
            Term::Tuple(ty, fields) => Term::Tuple(
                self.term_at(store, remap, ty, next)?,
                self.list_at(store, remap, fields, next)?,
            ),
            Term::Proj(base, field, name) => Term::Proj(
                self.term_at(store, remap, base, next)?,
                field,
                remap.name(name)?,
            ),
            Term::Match(id) => Term::Match(self.matching(store, remap, id, next)?),
            Term::Fix(id) => Term::Fix(self.fix(store, remap, id, next)?),
            Term::Nat(id) => Term::Nat(self.nat(store, id)?),
            Term::Decided(id) => Term::Decided(self.decided_at(store, remap, id, next)?),
            Term::Array(elem, len) => Term::Array(
                self.term_at(store, remap, elem, next)?,
                self.term_at(store, remap, len, next)?,
            ),
            Term::List(elem, items) => Term::List(
                self.term_at(store, remap, elem, next)?,
                self.list_at(store, remap, items, next)?,
            ),
            Term::Repeat(elem, item, len) => Term::Repeat(
                self.term_at(store, remap, elem, next)?,
                self.term_at(store, remap, item, next)?,
                self.term_at(store, remap, len, next)?,
            ),
            Term::Const(written, value) => Term::Const(
                self.term_at(store, remap, written, next)?,
                self.term_at(store, remap, value, next)?,
            ),
            Term::Form(id) => Term::Form(self.form(store, remap, id, next)?),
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
        self.list_at(store, &mut Same, list, rec)
    }

    fn list_at<R: Remap>(
        &mut self,
        store: &mut TermStore,
        remap: &mut R,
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
            terms.push(self.term_at(store, remap, old, rec)?);
        }
        Ok(store.add_terms(&terms))
    }

    /// The same for a telescope.
    pub fn telescope(
        &mut self,
        store: &mut TermStore,
        telescope: TelescopeId,
    ) -> Result<TelescopeId, CoreError> {
        self.telescope_at(store, &mut Same, telescope, 0)
    }

    fn telescope_at<R: Remap>(
        &mut self,
        store: &mut TermStore,
        remap: &mut R,
        telescope: TelescopeId,
        rec: u32,
    ) -> Result<TelescopeId, CoreError> {
        if (telescope.index() as usize) < self.mark.telescopes {
            return Ok(telescope);
        }
        if let Some(&moved) = self.moved_telescopes.get(&telescope.index()) {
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
            let ty = self.term_at(store, remap, binder.ty, rec)?;
            let default = match binder.default {
                Some(default) => Some(self.term_at(store, remap, default, rec)?),
                None => None,
            };
            let name = match (at as usize) < self.mark.binders {
                true => binder.name,
                false => remap.name(binder.name)?,
            };
            binders.push(Binder {
                name,
                ty,
                default,
                ..binder
            });
        }
        let moved = store.add_telescope(&binders);
        self.moved_telescopes.insert(telescope.index(), moved);
        Ok(moved)
    }

    fn binding<R: Remap>(
        &mut self,
        store: &mut TermStore,
        remap: &mut R,
        id: LetId,
        rec: u32,
    ) -> Result<LetId, CoreError> {
        if (id.index() as usize) < self.mark.lets {
            return Ok(id);
        }
        let data = past(&self.lets, self.mark.lets, id.index())?;
        let made = LetData {
            name: remap.name(data.name)?,
            ty: self.term_at(store, remap, data.ty, rec)?,
            value: self.term_at(store, remap, data.value, rec)?,
            body: self.term_at(store, remap, data.body, rec)?,
            ..data
        };
        Ok(store.add_let(made))
    }

    fn matching<R: Remap>(
        &mut self,
        store: &mut TermStore,
        remap: &mut R,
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
                    names.push(remap.name(past(&self.name_lists, from, at)?)?);
                }
                store.add_names(&names)
            };
            let ctor = match branch.ctor {
                Some(ctor) => Some(remap.ctor(ctor)?),
                None => None,
            };
            branches.push(BranchData {
                names,
                ctor,
                hypotheses: self.telescope_at(store, remap, branch.hypotheses, rec)?,
                body: self.term_at(store, remap, branch.body, rec)?,
            });
        }
        let default = match data.default {
            Some(default) => Some(self.term_at(store, remap, default, rec)?),
            None => None,
        };
        let place = match data.place {
            Some(place) => Some(InPlace {
                at: self.term_at(store, remap, place.at, rec)?,
                access: self.term_at(store, remap, place.access, rec)?,
            }),
            None => None,
        };
        let type_con = match data.type_con {
            Some(type_con) => Some(remap.type_con(type_con)?),
            None => None,
        };
        let made = MatchData {
            type_con,
            motive_name: remap.name(data.motive_name)?,
            scrutinee: self.term_at(store, remap, data.scrutinee, rec)?,
            motive: self.term_at(store, remap, data.motive, rec)?,
            branches: store.add_branches(&branches),
            default,
            place,
        };
        Ok(store.add_match(made))
    }

    fn fix<R: Remap>(
        &mut self,
        store: &mut TermStore,
        remap: &mut R,
        id: FixId,
        rec: u32,
    ) -> Result<FixId, CoreError> {
        if (id.index() as usize) < self.mark.fixes {
            return Ok(id);
        }
        let data = past(&self.fixes, self.mark.fixes, id.index())?;
        let made = FixData {
            name: remap.name(data.name)?,
            telescope: self.telescope_at(store, remap, data.telescope, rec)?,
            result: self.term_at(store, remap, data.result, rec)?,
            body: self.term_at(store, remap, data.body, rec)?,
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
        self.decided_at(store, &mut Same, id, 0)
    }

    fn decided_at<R: Remap>(
        &mut self,
        store: &mut TermStore,
        remap: &mut R,
        id: DecidedId,
        rec: u32,
    ) -> Result<DecidedId, CoreError> {
        if (id.index() as usize) < self.mark.decided {
            return Ok(id);
        }
        if let Some(&moved) = self.moved_decided.get(&id.index()) {
            return Ok(moved);
        }
        let data = past(&self.decided, self.mark.decided, id.index())?;
        let certificate = match data.certificate {
            Some(at) => Some(self.certificate(store, remap, at, rec)?),
            None => None,
        };
        let made = DecidedData {
            goal: self.term_at(store, remap, data.goal, rec)?,
            hypotheses: self.list_at(store, remap, data.hypotheses, rec)?,
            certificate,
        };
        let moved = store.add_decided(made);
        self.moved_decided.insert(id.index(), moved);
        Ok(moved)
    }

    fn certificate<R: Remap>(
        &mut self,
        store: &mut TermStore,
        remap: &mut R,
        id: CertificateId,
        rec: u32,
    ) -> Result<CertificateId, CoreError> {
        if (id.index() as usize) < self.mark.evidence {
            return Ok(id);
        }
        let evidence = past(&self.evidence, self.mark.evidence, id.index())?;
        let made = self.evidence_at(store, remap, evidence, rec)?;
        Ok(store.add_evidence(made))
    }

    fn evidence_at<R: Remap>(
        &mut self,
        store: &mut TermStore,
        remap: &mut R,
        evidence: Evidence,
        rec: u32,
    ) -> Result<Evidence, CoreError> {
        Ok(match evidence {
            Evidence::Term(proof) => Evidence::Term(self.term_at(store, remap, proof, rec)?),
            Evidence::Depth(parts) => {
                let mut made = Vec::with_capacity(parts.len());
                for part in parts {
                    made.push(self.evidence_at(store, remap, part, rec)?);
                }
                Evidence::Depth(made)
            }
            other => other,
        })
    }

    fn form<R: Remap>(
        &mut self,
        store: &mut TermStore,
        remap: &mut R,
        id: FormId,
        rec: u32,
    ) -> Result<FormId, CoreError> {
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
            moved.push(self.term_at(store, remap, part, rec)?);
        }
        let form = remap.form(form)?;
        let made = store
            .form_with_parts(form, &moved)
            .ok_or(CoreError::Malformed)?;
        Ok(store.add_form(made))
    }
}
