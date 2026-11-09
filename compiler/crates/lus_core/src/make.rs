//! The mentions the checker writes (`lang.md` 1.4).
//!
//! Every mention of a global, a former or a constructor that has a scheme
//! writes an instance when it is made: one new level for each own level of
//! the scheme. A mention inside its own statement, before the scheme exists,
//! writes none, which reads as the identity.
//!
//! The levels are named in [`Cx`], so a mention is made where no level graph
//! is at hand, as in a rule of evaluation. The level graph gives the levels
//! of an instance their levels of the graph, with the constraints of the
//! scheme and the mark noted, the first time it reads one of them
//! ([`crate::level::LevelGraph::resolve`]). Before that no constraint names
//! them, so the graph holds what it would have held had they been made at
//! once. A graph taken back past that read forgets those levels and gives
//! them again at the next, so a mention made in a step that was taken back,
//! and kept in a term, stays good. At the end of its statement each level a
//! term of the statement names is read, so the terms the run keeps name
//! levels of the graph only.

use crate::eval::Cx;
use crate::value::{Args, Levels, Value};
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Origin, TermId, TypeConId};
use lus_term::level::LevelContext;
use lus_term::signature::Signature;
use lus_term::term::{Range, SortClass, Term};

/// What a mention stands under the scheme of: a global, or a former, whose
/// constructors share its scheme.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Owner {
    /// A global.
    Global(GlobalId),
    /// A former, or one of its constructors.
    Former(TypeConId),
}

/// The scheme a mention of `owner` stands under, with the global a mark of
/// it marks a mention of, where it has a scheme with own levels.
///
/// # Cost
///
/// One read of the signature: logarithmic in the globals or the formers.
pub fn scheme_of(signature: &Signature, owner: Owner) -> Option<(&LevelContext, Option<GlobalId>)> {
    let (scheme, global) = match owner {
        Owner::Global(id) => (signature.level_context(id)?, Some(id)),
        Owner::Former(id) => (signature.former_context(id)?, signature.former_global(id)),
    };
    (!scheme.levels.is_empty()).then_some((scheme, global))
}

/// The owner of the scheme a constructor stands under: its former.
fn of_ctor(signature: &Signature, id: CtorId) -> Result<Owner, CoreError> {
    Ok(Owner::Former(
        signature.ctor(id).ok_or(CoreError::BadId)?.type_con,
    ))
}

/// The levels of a new mention of `owner`: a new level for each own level
/// of its scheme, in the order of the scheme, and none where it has no
/// scheme (`lang.md` 1.4).
///
/// # Cost
///
/// A lookup of the scheme, and one push and a run of the levels in the
/// region where it has one.
pub fn levels<'r>(cx: &Cx<'r>, owner: Owner) -> Levels<'r> {
    let Some((scheme, _)) = scheme_of(cx.signature(), owner) else {
        return Levels::empty();
    };
    let count = crate::count(scheme.levels.len());
    let named = cx.name_instance(owner, count);
    cx.region().run_of(&named)
}

/// The instance of a new mention of `owner`: one sort for each level of
/// [`levels`], the run of none where it has no scheme.
///
/// # Cost
///
/// As [`levels`], and one node for each level.
pub fn instance(cx: &mut Cx<'_>, owner: Owner) -> Range<TermId> {
    let levels = levels(cx, owner);
    if levels.is_empty() {
        return Range::empty();
    }
    let sorts: Vec<TermId> = levels
        .as_slice()
        .iter()
        .map(|&level| {
            cx.store_mut()
                .add(Term::Sort(level, SortClass::Any), Origin::CHECKER)
        })
        .collect();
    cx.store_mut().add_terms(&sorts)
}

/// The instance of a mention at `levels`, which a value of the mention
/// stands at: one sort for each.
///
/// # Cost
///
/// One node for each level.
pub fn instance_at<'r>(cx: &mut Cx<'r>, levels: Levels<'r>) -> Range<TermId> {
    if levels.is_empty() {
        return Range::empty();
    }
    let sorts: Vec<TermId> = levels
        .as_slice()
        .iter()
        .map(|&level| {
            cx.store_mut()
                .add(Term::Sort(level, SortClass::Any), Origin::CHECKER)
        })
        .collect();
    cx.store_mut().add_terms(&sorts)
}

/// A new mention of the global `id`, at an instance of its own.
///
/// # Cost
///
/// As [`instance`].
pub fn global(cx: &mut Cx<'_>, id: GlobalId) -> Term {
    Term::Global(id, instance(cx, Owner::Global(id)))
}

/// A new mention of the former `id`, at an instance of its own.
///
/// # Cost
///
/// As [`instance`].
pub fn type_con(cx: &mut Cx<'_>, id: TypeConId) -> Term {
    Term::TypeCon(id, instance(cx, Owner::Former(id)))
}

/// A new mention of the constructor `id`, at an instance of its own.
///
/// # Cost
///
/// As [`instance`].
pub fn ctor(cx: &mut Cx<'_>, id: CtorId) -> Term {
    // A constructor the signature does not hold has no scheme; the term is
    // refused where it is read.
    match of_ctor(cx.signature(), id) {
        Ok(owner) => Term::Ctor(id, instance(cx, owner)),
        Err(_) => Term::Ctor(id, Range::empty()),
    }
}

/// The value of a new mention of the global `id`.
///
/// # Cost
///
/// As [`levels`] and [`crate::eval::global_value`].
pub fn global_value<'r>(cx: &Cx<'r>, id: GlobalId) -> Result<Value<'r>, CoreError> {
    let levels = levels(cx, Owner::Global(id));
    crate::eval::global_value(cx, id, levels)
}

/// The value of a new mention of the former `id` applied to `args`.
///
/// # Cost
///
/// As [`levels`].
pub fn type_con_value<'r>(cx: &Cx<'r>, id: TypeConId, args: Args<'r>) -> Value<'r> {
    Value::TypeCon(id, args, levels(cx, Owner::Former(id)))
}

/// The levels of a new mention of the constructor `id`: those of its former
/// ([`levels`]).
///
/// # Cost
///
/// As [`levels`].
pub fn ctor_levels<'r>(cx: &Cx<'r>, id: CtorId) -> Levels<'r> {
    match of_ctor(cx.signature(), id) {
        Ok(owner) => levels(cx, owner),
        Err(_) => Levels::empty(),
    }
}

/// The value of a new mention of the constructor `id` applied to `args`.
///
/// # Cost
///
/// As [`levels`].
pub fn ctor_value<'r>(cx: &Cx<'r>, id: CtorId, args: Args<'r>) -> Value<'r> {
    Value::Ctor(id, args, ctor_levels(cx, id))
}

/// [`global`], added to the store at `origin`.
///
/// # Cost
///
/// As [`instance`], and one node.
pub fn add_global(cx: &mut Cx<'_>, id: GlobalId, origin: Origin) -> TermId {
    let term = global(cx, id);
    cx.store_mut().add(term, origin)
}

/// [`type_con`], added to the store at `origin`.
///
/// # Cost
///
/// As [`instance`], and one node.
pub fn add_type_con(cx: &mut Cx<'_>, id: TypeConId, origin: Origin) -> TermId {
    let term = type_con(cx, id);
    cx.store_mut().add(term, origin)
}

/// [`ctor`], added to the store at `origin`.
///
/// # Cost
///
/// As [`instance`], and one node.
pub fn add_ctor(cx: &mut Cx<'_>, id: CtorId, origin: Origin) -> TermId {
    let term = ctor(cx, id);
    cx.store_mut().add(term, origin)
}

/// A new mention of `head`, a global, a former or a constructor, at an
/// instance of its own ([`instance`]), added to the store at `origin`.
///
/// # Cost
///
/// As [`instance`], and one node.
pub fn add(cx: &mut Cx<'_>, head: Head, origin: Origin) -> TermId {
    let term = match head {
        Head::Global(id) => global(cx, id),
        Head::Former(id) => type_con(cx, id),
        Head::Ctor(id) => ctor(cx, id),
    };
    cx.store_mut().add(term, origin)
}

/// What a mention names: a global, a former or a constructor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Head {
    /// A global.
    Global(GlobalId),
    /// A former.
    Former(TypeConId),
    /// A constructor.
    Ctor(CtorId),
}
