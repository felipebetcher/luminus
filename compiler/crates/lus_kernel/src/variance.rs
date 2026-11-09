//! The variance of the levels of a block (`lang.md` 1.4): how each level is
//! compared where two mentions of one of its globals or formers meet. The
//! checker calls [`of_global`] and [`of_former`] to infer it; the kernel
//! calls them again and checks that the variance the context declares is at
//! least what they find (`docs/compiler.md` 3.5). The walk is one: inference
//! and check read the same occurrences.
//!
//! **Where a level stands.** Each occurrence of a level gets a variance by
//! the place it stands at:
//!
//! - the body of a definition and the type of a field of a constructor are
//!   covariant places: a sort there is `Covariant`;
//! - the result of a function type at a covariant place is one too; its
//!   binder types are not, since fit does not enter them (`lang.md` 1.4), so
//!   contravariance counts as invariance;
//! - the types of the leading binders of the function a definition's body
//!   is are `Binder`: a call that gives every one of them reads none of
//!   them;
//! - a level in an instance of a mention stands where the callee's variance
//!   of that level puts it: nowhere for `Irrelevant`, at the mention's own
//!   place for `Covariant`, at an invariant place for `Invariant`, and for
//!   `Binder` nowhere in a call that gives every argument and at an
//!   invariant place otherwise;
//! - every other place is invariant: an argument, a binder of a lambda, a
//!   field of a tuple type, the result indices of a constructor.
//!
//! What is read nowhere: a proof (a decided hole, an `ap`, the proof a cast
//! is along), the sort, parameters and indices of a former, and a mention of
//! a member of the block itself, which counts for nothing, as Rocq's
//! `InferCumulativity` reads the inductive being defined as a `Rel`
//! (Timany and Sozeau, FSCD 2018). A level read nowhere is `Irrelevant`.

use std::collections::{BTreeMap, BTreeSet};

use lus_term::children::each_child;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{GlobalId, LevelId, TermId, TypeConId};
use lus_term::level::{LevelContext, Variance};
use lus_term::signature::Signature;
use lus_term::store::Terms;
use lus_term::term::Term;

/// A global or a former a block made, whose mentions inside the block count
/// for nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Member {
    /// A definition, an `external` or an `axiom`.
    Global(GlobalId),
    /// A type former, and so each of its constructors.
    Former(TypeConId),
}

/// The variance found of each level, by level. A level absent is read
/// nowhere, `Irrelevant`.
pub type Found = BTreeMap<LevelId, Variance>;

/// The variances the body of the global `id` gives the levels it names:
/// its body at a covariant place, the types of the leading binders of the
/// function it is at `Binder`. `None` for a global with no body, an
/// `external` or an `axiom`. The global of a `type` statement, `of_former`,
/// is its former applied to its parameters: the types of its leading
/// binders are the parameters of the former, read nowhere (`lang.md` 1.4).
///
/// # Cost
///
/// One walk of the body, each node once for each place it stands at, with a
/// lookup of the context of each mention.
///
/// # Called by
///
/// `lus_elab::generalize::read_block`, [`crate::level::check_global`].
pub fn of_global<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    id: GlobalId,
    of_former: bool,
    member: &dyn Fn(Member) -> bool,
) -> Result<Option<Found>, CoreError> {
    let decl = signature.global(id).ok_or(CoreError::BadId)?;
    let Some(body) = decl.body() else {
        return Ok(None);
    };
    let mut walk = Walk::new(store, signature, member);
    match store.term(body).ok_or(CoreError::BadId)? {
        Term::Lam(_, inner) if of_former => walk.term(inner, At::Covariant, 0)?,
        Term::Lam(telescope, inner) => {
            let binders = store.telescope(telescope).ok_or(CoreError::BadId)?;
            for binder in binders {
                walk.term(binder.ty, At::Binder, 0)?;
                if let Some(default) = binder.default.given() {
                    walk.term(default, At::Binder, 0)?;
                }
            }
            walk.term(inner, At::Covariant, 0)?;
        }
        _ => walk.term(body, At::Covariant, 0)?,
    }
    Ok(Some(walk.found))
}

/// The variances the constructors of the former `id` give the levels they
/// name: the type of each field at a covariant place, each result index at
/// an invariant one. The sort, the parameters and the indices of the former
/// are read nowhere.
///
/// # Cost
///
/// One walk of the fields and result indices of each constructor.
///
/// # Called by
///
/// `lus_elab::generalize::read_block`, [`crate::level::check_global`].
pub fn of_former<S: Terms + ?Sized>(
    store: &S,
    signature: &Signature,
    id: TypeConId,
    member: &dyn Fn(Member) -> bool,
) -> Result<Found, CoreError> {
    let decl = signature.type_con(id).ok_or(CoreError::BadId)?;
    let mut walk = Walk::new(store, signature, member);
    for &ctor in &decl.ctors {
        let data = signature.ctor(ctor).ok_or(CoreError::BadId)?;
        let fields = store.telescope(data.own_fields).ok_or(CoreError::BadId)?;
        for field in fields {
            walk.term(field.ty, At::Covariant, 0)?;
            if let Some(default) = field.default.given() {
                walk.term(default, At::Invariant, 0)?;
            }
        }
        for &index in store.terms(data.own_result_indices) {
            walk.term(index, At::Invariant, 0)?;
        }
    }
    Ok(walk.found)
}

/// The variance a context declares of each of its levels, inferred: the
/// join of what each part found, `Invariant` for each level of a global with
/// no body, and `Irrelevant` for the mark, which marks a mention and is
/// compared as a mark (`lang.md` 1.4).
///
/// # Cost
///
/// Linear in the levels of the context and in the entries found.
pub fn declared(context: &LevelContext, parts: &[Option<Found>]) -> Vec<Variance> {
    context
        .levels
        .iter()
        .map(|level| {
            if Some(*level) == context.mark {
                return Variance::Irrelevant;
            }
            parts
                .iter()
                .fold(Variance::Irrelevant, |was, part| match part {
                    None => Variance::Invariant,
                    Some(found) => was.join(found.get(level).copied().unwrap_or_default()),
                })
        })
        .collect()
}

/// The first level of `context` whose declared variance is below what a
/// part found, with what it found: a variance the kernel refuses
/// (`docs/compiler.md` 3.5). The mark is not asked.
///
/// # Cost
///
/// Linear in the levels of the context, with a lookup in each part.
pub fn first_below(context: &LevelContext, part: Option<&Found>) -> Option<(LevelId, Variance)> {
    context
        .levels
        .iter()
        .zip(&context.variance)
        .filter(|(level, _)| Some(**level) != context.mark)
        .find_map(|(level, declared)| {
            let found = match part {
                None => Variance::Invariant,
                Some(found) => found.get(level).copied().unwrap_or_default(),
            };
            (!found.within(*declared)).then_some((*level, found))
        })
}

/// Where a term stands, for the levels it names.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum At {
    Covariant,
    Invariant,
    Binder,
}

impl At {
    /// The variance a sort standing here gives its level.
    fn variance(self) -> Variance {
        match self {
            At::Covariant => Variance::Covariant,
            At::Invariant => Variance::Invariant,
            At::Binder => Variance::Binder,
        }
    }

    /// The place an invariant part of a term standing here stands at: a
    /// binder type stays a binder type.
    fn inside(self) -> At {
        match self {
            At::Binder => At::Binder,
            _ => At::Invariant,
        }
    }
}

struct Walk<'a, S: Terms + ?Sized> {
    store: &'a S,
    signature: &'a Signature,
    member: &'a dyn Fn(Member) -> bool,
    found: Found,
    seen: BTreeSet<(TermId, At)>,
}

impl<'a, S: Terms + ?Sized> Walk<'a, S> {
    fn new(store: &'a S, signature: &'a Signature, member: &'a dyn Fn(Member) -> bool) -> Self {
        Walk {
            store,
            signature,
            member,
            found: Found::new(),
            seen: BTreeSet::new(),
        }
    }

    fn note(&mut self, level: LevelId, variance: Variance) {
        let was = self.found.entry(level).or_default();
        *was = was.join(variance);
    }

    fn term(&mut self, id: TermId, at: At, rec: u32) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if !self.seen.insert((id, at)) {
            return Ok(());
        }
        let next = rec.saturating_add(1);
        let node = self.store.term(id).ok_or(CoreError::BadId)?;
        match node {
            Term::Sort(level, _) => self.note(level, at.variance()),
            // A proof is read by no rule (`lang.md` 1.5).
            Term::Decided(_) | Term::Ap(_) => {}
            // From, to, the proof, the value: the proof is read nowhere, and
            // the value stands where the cast does.
            Term::Cast(range) => {
                let parts = self.store.terms(range).to_vec();
                for (place, part) in parts.into_iter().enumerate() {
                    match place {
                        2 => {}
                        3 => self.term(part, at, next)?,
                        _ => self.term(part, at.inside(), next)?,
                    }
                }
            }
            Term::Pi(telescope, result, _) => {
                let binders = self
                    .store
                    .telescope(telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                for binder in binders {
                    self.term(binder.ty, at.inside(), next)?;
                    if let Some(default) = binder.default.given() {
                        self.term(default, at.inside(), next)?;
                    }
                }
                self.term(result, at, next)?;
            }
            Term::App(head, args) => {
                let args = self.store.terms(args).to_vec();
                match self.store.term(head).ok_or(CoreError::BadId)? {
                    Term::Global(global, levels) => self.global(global, levels, true, at, next)?,
                    Term::TypeCon(..) | Term::Ctor(..) => self.term(head, at, next)?,
                    _ => self.term(head, at.inside(), next)?,
                }
                for arg in args {
                    self.term(arg, at.inside(), next)?;
                }
            }
            Term::Global(global, levels) => self.global(global, levels, false, at, next)?,
            Term::TypeCon(former, levels) => self.former(former, levels, at, next)?,
            Term::Ctor(ctor, levels) => {
                let former = self.signature.ctor(ctor).ok_or(CoreError::BadId)?.type_con;
                self.former(former, levels, at, next)?;
            }
            _ => {
                let mut children = Vec::new();
                each_child(self.store, self.signature, node, &mut |child| {
                    children.push(child.term);
                })?;
                for child in children {
                    self.term(child, at.inside(), next)?;
                }
            }
        }
        Ok(())
    }

    /// The instance of a mention of the global `id`, read by its variances;
    /// `full` for the head of a call, which gives every argument.
    fn global(
        &mut self,
        id: GlobalId,
        levels: lus_term::term::Range<TermId>,
        full: bool,
        at: At,
        rec: u32,
    ) -> Result<(), CoreError> {
        if (self.member)(Member::Global(id)) {
            return Ok(());
        }
        let context = self.signature.level_context(id).cloned();
        self.instance(context.as_ref(), levels, full, at, rec)
    }

    /// The same for a mention of the former `id` or of one of its
    /// constructors.
    fn former(
        &mut self,
        id: TypeConId,
        levels: lus_term::term::Range<TermId>,
        at: At,
        rec: u32,
    ) -> Result<(), CoreError> {
        if (self.member)(Member::Former(id)) {
            return Ok(());
        }
        let context = self.signature.former_context(id).cloned();
        self.instance(context.as_ref(), levels, false, at, rec)
    }

    fn instance(
        &mut self,
        context: Option<&LevelContext>,
        levels: lus_term::term::Range<TermId>,
        full: bool,
        at: At,
        rec: u32,
    ) -> Result<(), CoreError> {
        let given = self.store.terms(levels).to_vec();
        for (place, level) in given.into_iter().enumerate() {
            let variance = context
                .and_then(|context| context.variance.get(place).copied())
                .unwrap_or(Variance::Invariant);
            let here = match variance {
                Variance::Irrelevant => continue,
                Variance::Binder if full => continue,
                Variance::Covariant => at,
                Variance::Binder | Variance::Invariant => at.inside(),
            };
            self.term(level, here, rec)?;
        }
        Ok(())
    }
}
