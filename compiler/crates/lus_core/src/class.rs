//! The class of a type: `*`, `1`, `tracked` or `0` (`lang.md` 1.1). A class
//! is two answers, whether a value of the type is in the program and whether
//! it is used once. A variable has the class of its type, so every pass that
//! counts asks here, on the type as it stands at the use.
//!
//! The rules, on a type in weak head normal form (rule 2 of `lang.md` 1.3):
//!
//! - A sort is `0`: a type never exists at runtime.
//! - A function type is `0` when it is written `0 function` or `tracked
//!   function`, and otherwise `0` when its result is of class `0` or a sort and no binder is declared used once,
//!   and `*` when it is not: a function value that runs is a code address
//!   (`lang.md` 1.2).
//! - A tuple type is the class written in front of it, or the class its
//!   fields give: used once when a field is, in the program when a field is.
//!   A field written `tracked` whose type is of class `0` where the type
//!   stands holds a fact, and adds nothing (`lang.md` 1.2).
//! - A type former applied to its arguments is its declared class, or the
//!   structural fixed point over its constructors with the parameters
//!   replaced by the arguments. One that is used once and has more than one
//!   constructor whose result types unify needs a tag, and is in the program
//!   for it (`lang.md` 2.4).
//! - A variable, or a declared former, applied or not, is the class of the
//!   sort that ends its type: unknown for bare `Type`.
//! - `Str` is `*`.
//! - A call of a definition that does not reduce is the class of the sort
//!   its definition declares, and that comes before the `match` it unfolds
//!   to.
//! - A `match` that does not reduce is the class its branches share, and
//!   not known where they differ.
//! - Any other projection that does not reduce is `1`: what is not known is
//!   treated as owned.
//!
//! A whole has both answers of its parts, so `1` is above every class and
//! `0` below every class, and `*` with `tracked` gives `1`. An unknown class
//! counts as `1` wherever a count is made.
//!
//! Whether a function runs is asked of what is known (`lang.md` 1.2): a
//! binder is declared used once when its mark says so, or when its type is
//! of class `1` or `tracked` with no variable deciding it. [`known_class_of`]
//! is the class read that way: a variable, and anything else whose class is
//! only taken to be `1`, adds nothing there.
//!
//! A value held `tracked` reads a `0 type` among its fields as what the
//! fields of that type give: the mark before `type` only states the class of
//! a binder with nothing written (`lang.md` 2.4). [`class_held_tracked`] is
//! the class read that way.
//!
//! The structural class of a type former is computed once, with the
//! parameters as unknowns, and kept in the signature as a [`ClassFormula`]:
//! a small expression over the classes of the arguments. The computation is
//! a fixed point: every former being computed starts at `0` and is raised
//! by its fields until nothing moves, so a recursive occurrence adds nothing
//! a field does not add, and mutually recursive formers are computed
//! together. A formula that read something that may still change without
//! the signature knowing, an unknown of the elaborator, a global waiting
//! for its body or a name the checker knows that is not set yet, is not
//! kept.
//!
//! A field whose type is a parameter applied, projected or taken apart, as
//! `D.Running(at)` is, waits on the parameter itself and not on its class:
//! it is a type only once the parameter is given. The class of an applied
//! type is computed after substitution (rule 2 of `lang.md` 1.3), so such a
//! field is kept in the formula as [`ClassFormula::Field`] and read at each
//! instance, with the arguments in place of the parameters.
//!
//! A function or tuple type as written is summarized the same way: its
//! class is computed once with a parameter for each variable of its
//! environment it names, and kept in the context by the written term. Each
//! later question reads the summary and the classes of the values the
//! environment holds for those variables, and does not walk the type again.
//! A type whose class reads such a variable as a value, as the length of an
//! array, a `match` on it or a call that waits on it, may have another class
//! at each value: its summary says so, and it is walked each time. A summary
//! stands while the nodes of the written term stand and the signature
//! changes nothing declared before it was made.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::check::typing::field_type_at;
use crate::count;
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, Unfolding, close_body, eval_at, force_at, force_at_with};
use crate::ids::{
    Class, CtorId, GlobalId, IdMap, Ix, Lvl, MatchId, Name, TelescopeId, TermId, TypeConId,
};
use crate::library::Known;
use crate::nat::BigUint;
use crate::signature::GlobalKind;
use crate::store::StoreStamp;
use crate::term::{Binder, BranchData, PiClass, SortClass, Written};
use crate::value::{Closure, Elim, Env, FormValue, Head, Spine, UnfoldHead, Value};

/// The class of a type, or `Unknown` when nothing says it: a variable whose
/// type ends in bare `Type`, or a type that is still an unknown of the
/// elaborator.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Class4 {
    /// `0`.
    Zero,
    /// `1`.
    One,
    /// `*`.
    Many,
    /// `tracked`.
    Tracked,
    /// Not known here. It counts as `1`.
    Unknown,
}

impl Class4 {
    /// The class a count is made at: an unknown class counts as `1`, since
    /// what is not known is treated as owned.
    ///
    /// # Cost
    ///
    /// Constant: one match.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::class::Class4::counted` checks this again: the class a use
    /// is counted at when the class is not known (`lang.md` 1.3).
    pub fn counts_as(self) -> Class {
        match self {
            Class4::Zero => Class::Zero,
            Class4::Many => Class::Many,
            Class4::Tracked => Class::Tracked,
            Class4::One | Class4::Unknown => Class::One,
        }
    }

    /// The class of a whole that holds both, answer by answer. `1` is above
    /// every class. A token beside bytes, or beside a part of unknown class,
    /// which counts as `1`, is `1`. An unknown class, which may be `1`, is
    /// above `*`, and `0` adds nothing.
    ///
    /// # Cost
    ///
    /// Constant: one match on the two classes.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::class::Class4::join` checks this again: the class of a
    /// whole made of two parts (`lang.md` 2.4).
    pub fn join(self, other: Class4) -> Class4 {
        match (self, other) {
            (Class4::One, _) | (_, Class4::One) => Class4::One,
            (Class4::Tracked, Class4::Many | Class4::Unknown)
            | (Class4::Many | Class4::Unknown, Class4::Tracked) => Class4::One,
            (Class4::Unknown, _) | (_, Class4::Unknown) => Class4::Unknown,
            (Class4::Many, _) | (_, Class4::Many) => Class4::Many,
            (Class4::Tracked, _) | (_, Class4::Tracked) => Class4::Tracked,
            (Class4::Zero, Class4::Zero) => Class4::Zero,
        }
    }
}

impl From<Class> for Class4 {
    fn from(class: Class) -> Class4 {
        match class {
            Class::Zero => Class4::Zero,
            Class::One => Class4::One,
            Class::Many => Class4::Many,
            Class::Tracked => Class4::Tracked,
        }
    }
}

/// The class of a type former as a function of its arguments.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ClassFormula {
    /// The same class at every instance.
    Constant(Class),
    /// The class of the argument at this parameter. `Option(T)` is `Param(0)`.
    Param(u32),
    /// The class of a whole that holds a part of each formula: used once
    /// when one is, in the program when one is.
    Max(Vec<ClassFormula>),
    /// `1` when the inner formula is `tracked`, and its class otherwise: what
    /// a part that needs a tag adds to the type that holds it (`lang.md`
    /// 2.4).
    Tag(Box<ClassFormula>),
    /// `*` when the inner formula is a class that makes a function run, and
    /// `0` otherwise: the class of a function type with a fact for a result
    /// and a binder of that class (`lang.md` 1.2).
    Takes(Box<ClassFormula>),
    /// `0` when the inner formula is `0` and `*` otherwise: the class of a
    /// function type whose result waits on a parameter.
    Runs(Box<ClassFormula>),
    /// `*` when the argument at this parameter, a length, is the closed number
    /// `0`, and the class of the inner formula otherwise: the class of `[T; n]`
    /// (`lang.md` 2.10), which holds nothing when `n` is `0`.
    NonEmpty(u32, Box<ClassFormula>),
    /// The class of the field at `place`, from zero, of the constructor
    /// `ctor`, read at the arguments: its type waits on a parameter itself,
    /// as `D.Running(at)` does, and is a type only once the parameter is
    /// given (rule 2 of `lang.md` 1.3).
    Field {
        /// The constructor.
        ctor: CtorId,
        /// The place of the field among its fields.
        place: u32,
    },
}

/// Whether a type of class `class` is a member of a sort of class `sort`
/// (rule 2 of `lang.md` 1.3). `Type` holds every type, `0 Type` the types of
/// class `0`, `1 Type` those of class `1` or `*`, the types in the program,
/// `tracked Type` those of class `tracked` or `0`, the types that are not,
/// and `* Type` those of class `*`. An unknown class is taken as `1`: it is
/// what a type variable of bare `Type` is.
///
/// # Cost
///
/// Constant: one match.
///
/// # Mirrors
///
/// `lus_kernel::class::fits` checks this again: a type belongs to a sort of a
/// given class (`lang.md` 1.3).
pub fn fits(class: Class4, sort: SortClass) -> bool {
    match sort {
        SortClass::Any => true,
        SortClass::Zero => class == Class4::Zero,
        SortClass::One => matches!(class, Class4::One | Class4::Many | Class4::Unknown),
        SortClass::Many => class == Class4::Many,
        SortClass::Tracked => matches!(class, Class4::Tracked | Class4::Zero),
    }
}

/// The types of the variables a type stands under.
#[derive(Clone, Copy)]
pub enum Locals<'a, 'r> {
    /// The type of each variable by its level, the outermost first.
    Types(&'a [Value<'r>]),
    /// How many variables there are, and the type of one by its level.
    Lookup(Lvl, &'a dyn Fn(Lvl) -> Option<Value<'r>>),
}

impl<'r> Locals<'_, 'r> {
    /// No variable: the type is closed, and its binders are opened from the
    /// first level. It is for a reader that runs with no definition of a
    /// branch in force; any other takes [`Locals::closed_in`].
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn closed() -> Locals<'r, 'r> {
        Locals::Types(&[])
    }

    /// The locals of a closed type: none has a type, and the binders of
    /// the type are opened past every local a branch defined. A closed type
    /// is read inside a branch too, and a binder opened at the level of a
    /// local the branch defined would be read as that local (`lang.md` 2.6).
    ///
    /// # Cost
    ///
    /// Constant: reads the depth the checker is past the local definitions of a
    /// branch.
    pub fn closed_in(cx: &Cx<'r>) -> Locals<'r, 'r> {
        Locals::Lookup(cx.past_defs(), &no_local)
    }

    /// How many variables there are.
    ///
    /// # Cost
    ///
    /// Constant.
    pub(crate) fn depth(&self) -> u32 {
        match self {
            Locals::Types(types) => count(types.len()),
            Locals::Lookup(depth, _) => depth.0,
        }
    }

    /// The type of the variable at this level.
    ///
    /// # Cost
    ///
    /// Constant for [`Locals::Types`]: one clone of the type, which shares it. For
    /// [`Locals::Lookup`] it is one call of the caller's lookup.
    pub(crate) fn type_of(&self, level: Lvl) -> Option<Value<'r>> {
        match self {
            Locals::Types(types) => types.get(level.0 as usize).cloned(),
            Locals::Lookup(_, lookup) => lookup(level),
        }
    }
}

/// The type of no local: a closed type stands under none.
fn no_local<'r>(_: Lvl) -> Option<Value<'r>> {
    None
}

/// The class of a type that stands under `locals`. The type is forced
/// first, so a definition that returns a type has the class of what it
/// returns.
///
/// # Cost
///
/// One [`Walk::class`] of the type, which forces it and reads its head. A
/// function or tuple type is read off its summary, kept in the context: one
/// hash lookup and one class of each value its variables stand for. The
/// first time it is met, and where its class reads a variable as a value,
/// a function type opens its binders and reads the result once, and each
/// binder's type once when the result does not settle the class, and a tuple
/// type reads each field once. A type former reads its [`ClassFormula`], kept in
/// the signature, and applies it to the arguments it names, one class per
/// argument used, and one [`Walk::field_at`] per field whose type waits on a
/// parameter itself, which evaluates the types of the fields before it
/// again. When the former is not yet in the signature its formula is
/// computed once with [`structural`] and kept, which can be a fixed point over
/// every former it reaches. A former of more than one constructor that is not
/// in the program yet is also asked [`needs_tag`], which unifies the result
/// indices of every pair of its constructors. A stuck `match` reads the class
/// of each branch body, with [`branch_bodies`] evaluating each one. A variable
/// or a declared global evaluates the type it stands at and walks the `Pi`s
/// of its spine. The type is cloned once. Asked of every binder by each count,
/// so a function of `n` binders costs `n` of these walks.
///
/// # Mirrors
///
/// `lus_kernel::class::class_of` checks this again: the class of a type
/// (`lang.md` 1.3).
///
/// # Called by
///
/// `crate::valid::Walk::class`, `crate::layout::Walk::class`,
/// `crate::filled::Types::class`, `crate::walk::Walk::class`,
/// [`known_class_of`].
pub fn class_of<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
) -> Result<Class4, CoreError> {
    let mut walk = Walk::new(cx, locals, None);
    let found = walk.class(*ty, 0)?;
    // No parameter is an unknown here, so the formula holds none.
    Ok(found.base)
}

/// Whether the former `id` at the arguments `args`, under `locals`, needs a
/// tag (`lang.md` 3.3): it has more than one constructor whose result types
/// may unify.
///
/// # Cost
///
/// One [`Walk::needs_tag`]: for each constructor it evaluates the result indices
/// under the arguments, then unifies them with those of each constructor before
/// it, so a former of `c` constructors costs `c * (c - 1) / 2` unifications of
/// the index lists, each stopping at the first equation that no rule fits.
/// Nothing is kept: [`class_of`] asks it once for each application of such a
/// former that is not already in the program.
///
/// # Mirrors
///
/// `lus_kernel::size::untagged` checks this again: a type of several
/// constructors needs a tag when two result types may unify (`lang.md` 3.3).
///
/// # Called by
///
/// `crate::layout::Walk::former`, `crate::check::usage::Walk::no_tag`.
pub fn needs_tag<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    id: TypeConId,
    args: &[Value<'r>],
) -> Result<bool, CoreError> {
    Walk::new(cx, locals, None).needs_tag(id, args, 0)
}

/// What the unification of the result indices of two constructors comes
/// to, with the fields of both as the only unknowns (`lang.md` 2.10).
#[derive(Clone, Debug)]
pub(crate) enum Unified<'r> {
    /// Two different constructors or numbers meet, or a field is set against
    /// a term that holds it under a constructor: the two never unify.
    Clash,
    /// Every equation was solved or dropped, with none left open.
    Done,
    /// The first equation no rule decides, its two sides, and the fields
    /// solved before it, each by its level.
    Stopped(Value<'r>, Value<'r>, BTreeMap<Lvl, Value<'r>>),
}

/// The unification of two lists of result indices by the rules of `lang.md`
/// 2.6, left to right, where only a variable at `fields` or above is solved:
/// those are the fields of the two constructors. A variable below `fields`
/// is one the parameters name, and stands as it is (`lang.md` 2.10). The
/// unification stops at the first equation no rule decides, as
/// `Walk::may_unify` does.
///
/// # Cost
///
/// One pass over the equations, each split at a constructor into one
/// equation per field. Each step puts the definitions made so far into both
/// sides, and an occurs check reads the side a field is set against once.
/// The steps are bounded by `MAX_DEPTH`.
///
/// # Invariants
///
/// Every level in the map of [`Unified::Stopped`] is at `fields` or above,
/// and no definition in it names its own level.
///
/// # Called by
///
/// [`crate::layout::decided`], whose mirror in the kernel checks this
/// again.
pub(crate) fn unify_fields<'r>(
    cx: &Cx<'r>,
    left: &[Value<'r>],
    right: &[Value<'r>],
    fields: Lvl,
    depth: Lvl,
) -> Result<Unified<'r>, CoreError> {
    let walk = Walk::new(cx, Locals::closed(), None);
    let mut made: BTreeMap<Lvl, Value> = BTreeMap::new();
    let mut queue: std::collections::VecDeque<(Value, Value)> =
        left.iter().cloned().zip(right.iter().cloned()).collect();
    let solvable = |value: &Value<'r>| variable(value).filter(|level| level.0 >= fields.0);
    let mut steps = 0u32;
    while let Some((one, other)) = queue.pop_front() {
        if steps >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        steps = steps.saturating_add(1);
        let one = walk.put_in(&one, &made, steps)?;
        let other = walk.put_in(&other, &made, steps)?;
        if walk.equal(&one, &other, steps)? {
            continue;
        }
        let (level, against) = match (solvable(&one), solvable(&other)) {
            // Two fields: the one bound later takes the definition.
            (Some(level), Some(theirs)) => {
                match level.0 >= theirs.0 {
                    true => made.insert(level, other),
                    false => made.insert(theirs, one),
                };
                continue;
            }
            (Some(level), None) => (level, other),
            (None, Some(level)) => (level, one),
            (None, None) => {
                // A variable of the parameters against anything but itself
                // is decided by no rule.
                if variable(&one).is_some() || variable(&other).is_some() {
                    return Ok(Unified::Stopped(one, other, made));
                }
                if let (Value::Nat(_), Value::Nat(_)) = (&one, &other) {
                    return Ok(Unified::Clash);
                }
                let (Some(first), Some(second)) = (
                    crate::index_unify::as_constructor(cx, &one),
                    crate::index_unify::as_constructor(cx, &other),
                ) else {
                    return Ok(Unified::Stopped(one, other, made));
                };
                if first.ctor != second.ctor {
                    return Ok(Unified::Clash);
                }
                if first.fields.len() != second.fields.len() {
                    return Ok(Unified::Stopped(one, other, made));
                }
                for pair in first.fields.into_iter().zip(second.fields).rev() {
                    queue.push_front(pair);
                }
                continue;
            }
        };
        match crate::index_unify::occurs(cx, level, depth, &against, true, steps)? {
            crate::index_unify::Occurs::Absent => {
                made.insert(level, against);
            }
            crate::index_unify::Occurs::UnderCtor => return Ok(Unified::Clash),
            crate::index_unify::Occurs::Elsewhere => {
                return Ok(Unified::Stopped(Value::var(level), against, made));
            }
        }
    }
    Ok(Unified::Done)
}

/// A type that a sort does not hold, where a type of that sort is expected.
#[derive(Clone, Debug)]
pub struct Misfit<'r> {
    /// The type: the one that was asked about, or a branch of it when it is
    /// a `match` that does not reduce.
    pub ty: Value<'r>,
    /// Its class.
    pub class: Class4,
    /// The names of the variables the branch stands under, past the ones
    /// the type that was asked about stands under, the outermost first.
    pub under: Vec<Name>,
    /// The body of the branch, when it is one.
    pub term: Option<TermId>,
}

/// The first type the sort `sort` does not hold in a type that stands under
/// `locals`, or `None` when the type is a member of the sort (rule 2 of
/// `lang.md` 1.3). Membership is decided by the class of the type, and a
/// `match` that does not reduce belongs to the sort when each of its
/// branches does (`lang.md` 1.4): it is checked branch by branch, and the
/// branch the sort does not hold is what is given.
///
/// # Cost
///
/// One [`Walk::misfit`] of the type: one [`class_of`] of it, and for a `match`
/// that does not reduce one [`class_of`] of each branch body, with
/// [`branch_bodies`] evaluating each. The type is cloned once.
///
/// # Called by
///
/// `lus_elab::top::check_classes`.
pub fn misfit<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
    sort: SortClass,
) -> Result<Option<Misfit<'r>>, CoreError> {
    let mut walk = Walk::new(cx, locals, None);
    walk.misfit(*ty, sort, &[], None, 0)
}

/// The class of a type as far as it is known: what rule 2 of `lang.md` 1.3
/// gives with no variable deciding it. A type variable, whatever its sort, a
/// call that does not reduce and a type that is not found yet add nothing,
/// so `Thread(R)`, `Heap` and a `type` with such a field are known to be
/// used once, and a bare `T` is not. It is what "declared of class `1` or
/// `tracked`" reads (`lang.md` 1.2).
///
/// # Cost
///
/// The same walk as [`class_of`], with the flag that skips what is not known:
/// a variable or a call that does not reduce is not looked up, so it is cheaper
/// than [`class_of`] on a type that holds one.
///
/// # Mirrors
///
/// `lus_kernel::class::Class4::known_once` checks this again: a type is known
/// to be used once whatever its type variables stand for (`lang.md` 1.2).
///
/// # Called by
///
/// `crate::check::erased::used_once_under`, `lus_elab::roles::known_once`.
pub fn known_class_of<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
) -> Result<Class, CoreError> {
    let mut walk = Walk::new(cx, locals, None);
    walk.known = true;
    let found = walk.class(*ty, 0)?;
    Ok(found.base.counts_as())
}

/// The class of a type as a value held `tracked` reads it among its fields
/// (`lang.md` 2.4). A `0 type` states the class of a binder with nothing
/// written; a field is no such binder there, so the type has the class its
/// own fields give, at every depth: the tail of a `List(Entry)` held
/// `tracked` holds its tokens as the head does.
///
/// # Cost
///
/// The same walk as [`class_of`], reading each `0 type` by its fields: the
/// structural formula of a former is kept in a table of its own, so a former
/// is read once and its formula applied to the arguments afterwards.
///
/// # Mirrors
///
/// `lus_kernel::class::class_held` checks this again: the class of a type as a
/// value held tracked reads it (`lang.md` 2.4).
///
/// # Called by
///
/// [`crate::check::typing::class_above`], [`crate::check::typing::held_at`].
pub fn class_held_tracked<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
) -> Result<Class4, CoreError> {
    let mut walk = Walk::new(cx, locals, None);
    walk.held = true;
    let found = walk.class(*ty, 0)?;
    Ok(found.base)
}

/// Whether a value of the type may hold a code address: the type is a
/// function type that runs, or a tuple type, a `type` or an array with a
/// field in the program that may hold one (`lang.md` 2.5). A type variable
/// and a declared type hold none that is known. It is what rule 6 of
/// `lang.md` 1.3 reads to know which arguments of a call have to be closed.
///
/// # Cost
///
/// One [`Walk::holds_code`] of the type: forces it and, for a tuple type, a
/// `type` or an array, reads each field once. A type seen again on the walk
/// is read once, by the list of formers the walk stands inside. Each field is
/// evaluated and classified with [`class_of`] where it is not written `0`.
///
/// # Mirrors
///
/// `lus_kernel::class::holds_code` checks this again: a value of a type may
/// hold a code address (`lang.md` 2.5).
///
/// # Called by
///
/// `crate::eval::code_binders`.
pub fn holds_code_address<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
) -> Result<bool, CoreError> {
    let mut walk = Walk::new(cx, locals, None);
    let mut seen = Vec::new();
    walk.holds_code(*ty, &mut seen, 0)
}

/// The class of the field at `place` of the constructor `ctor`, with the
/// parameters of its former given by `args`, which stand under `locals`:
/// what a [`ClassFormula::Field`] gives at those arguments (rule 2 of
/// `lang.md` 1.3).
///
/// # Cost
///
/// One evaluation of the type of each field up to `place`, and one
/// [`class_of`] walk of the last.
///
/// # Called by
///
/// `lus_elab::roles::structural_class`.
pub fn field_class<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    ctor: CtorId,
    place: u32,
    args: &[Value<'r>],
) -> Result<Class4, CoreError> {
    let mut walk = Walk::new(cx, locals, None);
    Ok(walk.field_at(ctor, place, args, 0)?.base)
}

/// The class formula of a type former: its declared class, or the
/// structural one. It is computed once and kept in the signature until a
/// former changes.
///
/// # Cost
///
/// A lookup when the former declares a class or its formula is kept in the
/// signature. Otherwise one [`structural`], which is a fixed point over the
/// former and every former its fields reach, and is kept afterwards unless it
/// read something that may still change.
pub fn formula<'r>(cx: &Cx<'r>, id: TypeConId) -> Result<ClassFormula, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    if let Some(class) = decl.class {
        return Ok(ClassFormula::Constant(class));
    }
    if let Some(kept) = cx.signature().class_formula(id) {
        debug_assert!(
            kept_formula_holds(cx, id, (false, false), kept),
            "a kept class formula is not what computing it again gives"
        );
        return Ok(kept.clone());
    }
    structural(cx, id)
}

/// Whether the formula kept for `id`, read as `(held, known)` says, is what
/// computing it again gives, where it outlived a change of the signature and
/// was not computed again since. A computation that fails or reads something
/// that may still change says nothing.
///
/// # Cost
///
/// One [`fixed_point`] when the formula outlived a change, and a lookup
/// otherwise.
///
/// # Called by
///
/// [`formula`], [`Walk::type_con`], in a build with debug assertions.
fn kept_formula_holds(
    cx: &Cx,
    id: TypeConId,
    (held, known): (bool, bool),
    kept: &ClassFormula,
) -> bool {
    if !cx.signature().formula_to_check(id, held, known) {
        return true;
    }
    match fixed_point(cx, id, held, known) {
        Ok(fixpoint) if !fixpoint.tainted => {
            let again = fixpoint
                .guesses
                .get(&id)
                .map_or(ClassFormula::Constant(Class::Zero), Sym::formula);
            again == *kept
        }
        _ => true,
    }
}

/// The structural class of a type former, whatever class it declares: what
/// the fields of its constructors give (`lang.md` 2.4). It is used once when
/// a field is and in the program when a field is, so it is `0` when no
/// constructor has a field of class `1`, `tracked` or `*`. A field written
/// `0` adds nothing, one written `1` adds `1` and one written `tracked` adds
/// `tracked`. The tag is no part of it: [`class_of`] adds it where the
/// former is applied, since whether two constructors unify is read at the
/// arguments. It is the fixed point over every former whose class is not
/// known yet, and each of those is kept in the signature.
///
/// # Cost
///
/// A fixed point: rounds until no guess rises, at most `MAX_DEPTH` of them, each
/// reading every field of every constructor of every former in the guess,
/// with one `Walk` per former. A former that mentions itself or another is
/// added to the guesses once. Each round evaluates the type of each field again.
/// The formulas it computed are kept in the signature unless one read an
/// unknown of the elaborator, a global with no body yet or a name not set.
///
/// # Called by
///
/// [`formula`], `lus_elab::roles::structural_class`.
pub fn structural<'r>(cx: &Cx<'r>, id: TypeConId) -> Result<ClassFormula, CoreError> {
    structural_as(cx, id, false, false)
}

/// [`structural`], read as a value in the program reads the fields, or as
/// one held `tracked` does, and with every class counted or only what is
/// known.
fn structural_as<'r>(
    cx: &Cx<'r>,
    id: TypeConId,
    held: bool,
    known: bool,
) -> Result<ClassFormula, CoreError> {
    let fixpoint = fixed_point(cx, id, held, known)?;
    // A formula that read an unknown of the elaborator, a global with no
    // body yet or an unset name may change with no change to the signature's
    // formers, so it is given but not kept.
    if !fixpoint.tainted {
        for (former, guess) in &fixpoint.guesses {
            let declared = cx.signature().type_con(*former).and_then(|decl| decl.class);
            match (held, known, declared) {
                (false, false, None) => cx.signature().keep_class_formula(*former, guess.formula()),
                (false, true, None) => cx.signature().keep_known_formula(*former, guess.formula()),
                (true, false, None | Some(Class::Zero)) => {
                    cx.signature().keep_held_formula(*former, guess.formula());
                }
                _ => {}
            }
        }
    }
    Ok(fixpoint
        .guesses
        .get(&id)
        .map_or(ClassFormula::Constant(Class::Zero), Sym::formula))
}

/// The fixed point of [`structural_as`]: every former it reached, with its
/// class, and whether it read something that may still change.
fn fixed_point(cx: &Cx, id: TypeConId, held: bool, known: bool) -> Result<Fixpoint, CoreError> {
    let mut fixpoint = Fixpoint {
        held,
        known,
        ..Fixpoint::default()
    };
    fixpoint.guesses.insert(id, Sym::zero());
    let mut rounds: u32 = 0;
    loop {
        rounds = rounds.saturating_add(1);
        if rounds >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        fixpoint.changed = false;
        let formers: Vec<TypeConId> = fixpoint.guesses.keys().copied().collect();
        for former in formers {
            let body = fields_class(cx, former, &mut fixpoint)?;
            let guess = fixpoint
                .guesses
                .get(&former)
                .cloned()
                .unwrap_or_else(Sym::zero);
            let raised = guess.clone().join(body);
            if raised != guess {
                fixpoint.changed = true;
                fixpoint.guesses.insert(former, raised);
            }
        }
        if !fixpoint.changed {
            break;
        }
    }
    Ok(fixpoint)
}

/// The formers of one structural computation and their classes so far.
#[derive(Default)]
struct Fixpoint {
    guesses: BTreeMap<TypeConId, Sym>,
    /// True when a pass over the formers raised a guess or met a former it had not seen.
    changed: bool,
    /// True when a field read something that may still change without the
    /// signature knowing: then no formula of this computation is kept.
    tainted: bool,
    /// Whether the fields are read as a value held `tracked` reads them.
    held: bool,
    /// Whether only what is known is counted.
    known: bool,
}

/// The class of the fields of every constructor of a former, over fresh
/// variables for its parameters, which stand for themselves. A field whose
/// class waits on a parameter itself is the part that reads it at the
/// instance (rule 2 of `lang.md` 1.3).
fn fields_class<'r>(cx: &Cx<'r>, id: TypeConId, fixpoint: &mut Fixpoint) -> Result<Sym, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let params = cx
        .store()
        .telescope(decl.params)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let ctors = decl.ctors.clone();
    let (held, known) = (fixpoint.held, fixpoint.known);
    let mut walk = Walk::new(cx, Locals::closed_in(cx), Some(fixpoint));
    walk.held = held;
    walk.known = known;
    walk.own = Some(id);
    walk.params = count(params.len());
    let mut env = Env::empty();
    for binder in &params {
        let ty = eval_at(cx, &env, binder.ty, 0)?;
        env = env.push(cx.region(), Value::var(walk.level()));
        walk.inner.push(Some(ty));
    }
    let mut found = Sym::zero();
    for ctor in ctors {
        let fields = cx
            .signature()
            .ctor(ctor)
            .and_then(|decl| cx.store().telescope(decl.fields))
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut pushed = 0;
        let class = walk.ctor_fields(ctor, &fields, env, &mut pushed);
        walk.close(pushed);
        found = found.join(class?);
    }
    Ok(found)
}

/// A class that may still wait on the arguments of the former being
/// computed: the join of `base`, of the classes of the arguments at
/// `params`, of `Tag` of those at `tagged`, of `Runs` of those at `runs`, of
/// `Takes` of those at `takes`, of `NonEmpty` of the class in `arrays` at
/// each length, and of the fields at `fields` read at the instance. It is
/// kept in a normal
/// form, so that two equal classes compare equal and the fixed point sees
/// when nothing moves.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Sym {
    base: Class4,
    params: BTreeSet<u32>,
    tagged: BTreeSet<u32>,
    runs: BTreeSet<u32>,
    takes: BTreeSet<u32>,
    /// The class of the elements of an array whose length is the parameter at
    /// the key: `*` when that length is `0`, this class otherwise.
    arrays: BTreeMap<u32, Sym>,
    /// The fields, by constructor and place, whose class is read at the
    /// instance ([`ClassFormula::Field`]).
    fields: BTreeSet<(CtorId, u32)>,
    /// Whether the class waits on a parameter itself, and not only on its
    /// class: what is read is a parameter applied, projected or taken apart.
    /// The rest of the class is then what it counts as with the parameter
    /// not given, and the field that holds it is read at the instance.
    open: bool,
}

impl Sym {
    fn zero() -> Sym {
        Sym::constant(Class4::Zero)
    }

    fn constant(base: Class4) -> Sym {
        Sym {
            base,
            params: BTreeSet::new(),
            tagged: BTreeSet::new(),
            runs: BTreeSet::new(),
            takes: BTreeSet::new(),
            arrays: BTreeMap::new(),
            fields: BTreeSet::new(),
            open: false,
        }
    }

    /// The class of `[T; n]` where `n` is the parameter at `length` and `elem`
    /// is the class of `T`.
    fn array(length: u32, elem: Sym) -> Sym {
        let mut sym = Sym::zero();
        sym.open = elem.open;
        sym.arrays.insert(length, elem);
        sym
    }

    /// Whether the class waits on no parameter: it is its base alone.
    fn is_constant(&self) -> bool {
        self.params.is_empty()
            && self.tagged.is_empty()
            && self.runs.is_empty()
            && self.takes.is_empty()
            && self.arrays.is_empty()
            && self.fields.is_empty()
            && !self.open
    }

    fn param(index: u32) -> Sym {
        let mut sym = Sym::zero();
        sym.params.insert(index);
        sym
    }

    /// The field at `place` of `ctor`, read at the instance.
    fn field(ctor: CtorId, place: u32) -> Sym {
        let mut sym = Sym::zero();
        sym.fields.insert((ctor, place));
        sym
    }

    /// This class, marked as waiting on a parameter itself when `open` is.
    fn opened(mut self, open: bool) -> Sym {
        self.open |= open;
        self
    }

    fn join(mut self, other: Sym) -> Sym {
        self.base = self.base.join(other.base);
        self.params.extend(other.params);
        self.tagged.extend(other.tagged);
        self.runs.extend(other.runs);
        self.takes.extend(other.takes);
        self.fields.extend(other.fields);
        self.open |= other.open;
        // Two arrays of one length are `*` at zero and the join of their
        // classes elsewhere.
        for (length, elem) in other.arrays {
            let joined = match self.arrays.remove(&length) {
                Some(mine) => mine.join(elem),
                None => elem,
            };
            self.arrays.insert(length, joined);
        }
        self.normal()
    }

    /// The class of a function type whose result has this class: `0` when
    /// the result is `0`, else `*`. What waits on a parameter waits on it
    /// through `Runs`, which is `0` or `*` and so is below `*`. A `Tag` is
    /// `0` only when what it holds is, and a `Takes` is `0` or `*` already.
    fn runs(self) -> Sym {
        if self == Sym::zero() {
            return self;
        }
        let open = self.open;
        if self.base != Class4::Zero || !self.arrays.is_empty() {
            // An array is `*` at length `0`.
            return Sym::constant(Class4::Many).opened(open);
        }
        let mut runs = self.runs;
        runs.extend(self.params);
        runs.extend(self.tagged);
        Sym {
            runs,
            takes: self.takes,
            open,
            ..Sym::zero()
        }
    }

    /// What a part of this class adds to a type that tells its constructors
    /// apart by a tag: `1` where the class is `tracked`, since the tag is in
    /// the program, and the class itself elsewhere (`lang.md` 2.4). `Runs`
    /// and `Takes` are never `tracked`, and an array is tagged as
    /// its elements are.
    fn tag(mut self) -> Sym {
        if self.base == Class4::Tracked {
            return Sym::constant(Class4::One).opened(self.open);
        }
        let params = std::mem::take(&mut self.params);
        self.tagged.extend(params);
        self.arrays = self
            .arrays
            .into_iter()
            .map(|(length, elem)| (length, elem.tag()))
            .collect();
        self.normal()
    }

    /// The class of a function type with a fact for a result and a binder
    /// of this class: `*` when the binder is declared used once, which makes
    /// the function run, and `0` when it is not (`lang.md` 1.2). A binder
    /// declared `1` or `tracked` is. A class that is not known is not
    /// declared, and does not.
    fn takes(self) -> Sym {
        let once = match self.base {
            Class4::Tracked | Class4::One => true,
            Class4::Zero | Class4::Many | Class4::Unknown => false,
        };
        if once {
            return Sym::constant(Class4::Many).opened(self.open);
        }
        let mut found = Sym::zero().opened(self.open);
        found.takes = self.params;
        found.takes.extend(self.tagged);
        // An array of no element is `*`, which takes nothing; at any other
        // length it is its elements. Reading it as its elements at every
        // length can only say that a function runs where it does not.
        for elem in self.arrays.into_values() {
            found = found.join(elem.takes());
        }
        found
    }

    /// Drops what cannot raise the class: everything under `1`, which is
    /// above every class; a `Runs` or a `Takes` under `*` or under an unknown
    /// class, both at least `*`; the tag of a parameter there too, since
    /// what is in the program needs none; the own class of a parameter whose
    /// tag is there; and a `Runs` of such a parameter, which is `*` only
    /// where the tag is in the program. A class that waits on a parameter
    /// itself stays marked so under `1`: the `1` may be what that part only
    /// counts as.
    fn normal(mut self) -> Sym {
        if self.base == Class4::One {
            return Sym::constant(Class4::One).opened(self.open);
        }
        if matches!(self.base, Class4::Many | Class4::Unknown) {
            self.runs.clear();
            self.takes.clear();
            let tagged = std::mem::take(&mut self.tagged);
            self.params.extend(tagged);
        }
        let tagged = &self.tagged;
        self.params.retain(|index| !tagged.contains(index));
        self.runs.retain(|index| !tagged.contains(index));
        self
    }

    /// The formula this stands for. A field of unknown class counts as `1`.
    fn formula(&self) -> ClassFormula {
        let base = self.base.counts_as();
        if base == Class::One {
            return ClassFormula::Constant(Class::One);
        }
        let mut parts = Vec::new();
        if base != Class::Zero {
            parts.push(ClassFormula::Constant(base));
        }
        let param = |index: &u32| Box::new(ClassFormula::Param(*index));
        parts.extend(self.params.iter().map(|&index| ClassFormula::Param(index)));
        parts.extend(
            self.tagged
                .iter()
                .map(|index| ClassFormula::Tag(param(index))),
        );
        parts.extend(
            self.runs
                .iter()
                .map(|&index| ClassFormula::Runs(Box::new(ClassFormula::Param(index)))),
        );
        parts.extend(
            self.takes
                .iter()
                .map(|index| ClassFormula::Takes(param(index))),
        );
        parts.extend(
            self.arrays
                .iter()
                .map(|(&length, elem)| ClassFormula::NonEmpty(length, Box::new(elem.formula()))),
        );
        parts.extend(
            self.fields
                .iter()
                .map(|&(ctor, place)| ClassFormula::Field { ctor, place }),
        );
        if parts.len() > 1 {
            return ClassFormula::Max(parts);
        }
        parts.pop().unwrap_or(ClassFormula::Constant(Class::Zero))
    }
}

/// A written function or tuple type, which a [`Summary`] is of.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    /// A function type with no written kind.
    Function,
    /// A tuple type.
    Tuple,
}

/// What a [`Summary`] is kept by: the written type, and whether the walk
/// reads it as a value held `tracked` does and counts only what is known.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct SummaryKey {
    telescope: TelescopeId,
    body: TermId,
    function: bool,
    held: bool,
    known: bool,
}

/// The class of a written function or tuple type as a function of the
/// classes of the variables of its environment it names, as a
/// [`ClassFormula`] is the class of a former as a function of the classes
/// of its arguments (rule 2 of `lang.md` 1.3). The class of a type is
/// computed after substitution, and the class of a value put in for a
/// variable that is read only by its class is what the class of the whole
/// reads of it: so the class at any environment is `class` with the class
/// of each value put in for its parameter.
struct Summary {
    /// The class, over a parameter for each variable named.
    class: Sym,
    /// The index in the environment of the variable of each parameter.
    names: Vec<Ix>,
    /// The parameter the result of a function type is, when it is one: a
    /// function whose result is a sort is `0` whatever its binders are, so
    /// where the value put in is a sort the class is `0`.
    result: Option<u32>,
    /// How deep the walk that made it started. A type read deeper may pass
    /// the limit where this walk did not, so it is summarized again there.
    depth: u32,
}

/// One summary kept, or `None` where the written type is read whole each
/// time: it holds an unknown, names a variable the store cannot list, or
/// reads a variable as a value.
struct Kept {
    summary: Option<Rc<Summary>>,
    /// The nodes the written type is made of.
    stamp: StoreStamp,
    /// What the signature stood at when it was made: the count of its
    /// changes, and how many globals and type formers it declared.
    epoch: u64,
    globals: u32,
    type_cons: u32,
}

/// How many summaries are kept at most. A summary of a type that is gone is
/// never asked again, so the table is emptied when it holds this many.
const SUMMARIES_KEPT: usize = 1 << 16;

/// The summaries of the written function and tuple types met so far.
///
/// # Invariants
///
/// An entry stands while the nodes its stamp holds stand and every change of
/// the signature since it was made touched only globals and formers declared
/// after it ([`Signature::class_stands`]). A summary that read an unknown of
/// the elaborator or a global with no body is not kept, so a solution or a
/// body given later changes none.
///
/// [`Signature::class_stands`]: crate::signature::Signature::class_stands
#[derive(Default)]
pub(crate) struct Summaries {
    kept: IdMap<SummaryKey, Kept>,
}

impl Summaries {
    /// The summary kept for `key`, when one stands: `Some(None)` says to
    /// walk the written type.
    ///
    /// # Cost
    ///
    /// One hash lookup, one look at the cuts of the store and one at the
    /// changes of the signature.
    fn get(&mut self, cx: &Cx<'_>, key: SummaryKey) -> Option<Option<Rc<Summary>>> {
        let kept = self.kept.get_mut(&key)?;
        let signature = cx.signature();
        let stands = signature.class_stands(kept.epoch, kept.globals, kept.type_cons);
        match cx.store().renew(kept.stamp).filter(|_| stands) {
            Some(stamp) => {
                kept.stamp = stamp;
                kept.epoch = signature.class_epoch();
                Some(kept.summary.clone())
            }
            None => {
                self.kept.remove(&key);
                None
            }
        }
    }

    /// Keeps a summary for `key`, standing on the nodes `stamp` holds and on
    /// the signature as it is now.
    ///
    /// # Cost
    ///
    /// One hash insert, and emptying the table when it is full.
    fn keep(
        &mut self,
        cx: &Cx<'_>,
        key: SummaryKey,
        summary: Option<Rc<Summary>>,
        stamp: StoreStamp,
    ) {
        if self.kept.len() >= SUMMARIES_KEPT {
            self.kept.clear();
        }
        let signature = cx.signature();
        self.kept.insert(
            key,
            Kept {
                summary,
                stamp,
                epoch: signature.class_epoch(),
                globals: signature.global_count(),
                type_cons: signature.type_con_count(),
            },
        );
    }
}

/// The summary of a written function or tuple type: its class read with a
/// fresh variable for each variable of the environment it names, which the
/// walk takes as a parameter. `None` for the summary when the type holds an
/// unknown, names a variable the store does not list exactly, or reads such
/// a variable as a value (`Walk::observed`): there the class is walked each
/// time. `None` for the stamp when nothing is to be kept: the walk failed,
/// or read an unknown of the elaborator or a global with no body. The walk
/// starts at `depth`, where the walk that asks stands, so that it meets the
/// limit of depth where that one would.
///
/// # Cost
///
/// One look at the summary of each node of the written type, then one walk
/// of its class, as [`Walk::function`] or [`Walk::tuple`] does it, and a
/// look through the values a stuck part of it holds.
///
/// # Called by
///
/// [`Walk::summarized`].
fn summarize<'r>(
    cx: &Cx<'r>,
    closure: &Closure<'r>,
    shape: Shape,
    (held, known): (bool, bool),
    depth: u32,
) -> (Option<Rc<Summary>>, Option<StoreStamp>) {
    let store = cx.store();
    let Some(binders) = store.telescope(closure.telescope) else {
        return (None, None);
    };
    // The indices the type names past its own binders, and the newest
    // node it is made of.
    let mut named: u32 = 0;
    let mut exact = true;
    let mut newest = closure.body;
    let mut note = |term: TermId, under: usize| {
        newest = newest.max(term);
        match store.exact_variables(term) {
            Some(bits) if store.holds_no_meta(term) => {
                named |= bits.checked_shr(count(under)).unwrap_or(0);
            }
            _ => exact = false,
        }
    };
    match shape {
        Shape::Function => {
            for (at, binder) in binders.iter().enumerate() {
                note(binder.ty, at);
            }
            note(closure.body, binders.len());
        }
        // The node of a tuple type holds its binders.
        Shape::Tuple => note(closure.body, 0),
    }
    let stamp = store.stamp_of(newest, closure.telescope);
    if !exact {
        return (None, Some(stamp));
    }
    let names: Vec<Ix> = (0..32u32)
        .filter(|at| named & (1 << at) != 0)
        .map(Ix)
        .collect();
    let mut walk = Walk::new(cx, Locals::closed_in(cx), None);
    walk.summary = true;
    walk.held = held;
    walk.known = known;
    walk.params = count(names.len());
    let first = walk.level().0;
    // The environment the type is read in: the variable of its parameter
    // for each index it names, and a number for each one it does not, which
    // nothing reads. The oldest value comes first.
    let span = names.last().map_or(0, |ix| ix.0.saturating_add(1));
    let mut values = Vec::with_capacity(span as usize);
    for ix in (0..span).rev() {
        values.push(match names.iter().position(|name| name.0 == ix) {
            Some(at) => Value::var(Lvl(first.saturating_add(count(at)))),
            None => Value::Nat(cx.region().nat(BigUint::from(0u32))),
        });
    }
    walk.inner.extend(names.iter().map(|_| None));
    let written = Closure {
        env: Env::empty().extend(cx.region(), values),
        telescope: closure.telescope,
        body: closure.body,
    };
    let misses = cx.metas().misses();
    walk.top = shape == Shape::Function;
    let found = walk.written(&written, shape, depth);
    let keep = (!walk.tainted && cx.metas().misses() == misses).then_some(stamp);
    match found {
        Ok(class)
            if !walk.observed
                && class.arrays.is_empty()
                && class.fields.is_empty()
                && !class.open =>
        {
            let result = walk.result;
            let summary = Summary {
                class,
                names,
                result,
                depth,
            };
            (Some(Rc::new(summary)), keep)
        }
        Ok(_) => (None, keep),
        Err(_) => (None, None),
    }
}

/// One walk over a type. The variables below `outer.depth()` are the
/// caller's; the ones above are what the walk opened, and `inner` holds
/// their types. During a structural computation the first `params` of them
/// are the parameters of the former, which stand for themselves.
struct Walk<'a, 'f, 'r> {
    cx: &'a Cx<'r>,
    outer: Locals<'a, 'r>,
    /// `None` for a variable whose type the walk does not have: a field or
    /// a hypothesis a branch of a `match` binds.
    inner: Vec<Option<Value<'r>>>,
    params: u32,
    fixpoint: Option<&'f mut Fixpoint>,
    /// Whether the type is read as a value held `tracked` reads its fields:
    /// a `0 type` is then the class its fields give (`lang.md` 2.4).
    held: bool,
    /// The former whose fields the walk reads, during a structural
    /// computation.
    own: Option<TypeConId>,
    /// Whether only what is known counts: a class that is taken and not
    /// known adds nothing ([`known_class_of`]).
    known: bool,
    /// The `match`es whose branches the walk is reading, the outermost
    /// first: a branch that is one of them again adds nothing to what the
    /// other branches share.
    matches: Vec<MatchId>,
    /// The fields the walk is reading at an instance, by constructor and
    /// place, the outermost first: a field met again inside its own type
    /// adds nothing to it, as a former met again inside its own fixed point
    /// starts at `0`.
    reading: Vec<(CtorId, u32)>,
    /// Whether the walk makes a [`Summary`]: the first `params` variables it
    /// opened stand for the variables the written type names, as the
    /// parameters of a former do in a structural computation.
    summary: bool,
    /// Whether the walk read something that may change while the signature
    /// and the store stand: an unknown of the elaborator, or a global with
    /// no body yet.
    tainted: bool,
    /// Whether the class read, while a [`Summary`] is made, a variable it
    /// stands for as a value and not only by its class: where it is put
    /// back the class may be another, so the summary says to walk.
    observed: bool,
    /// Whether the next function type the walk reads is the one a summary
    /// is made of.
    top: bool,
    /// The parameter the result of the function type a summary is made of
    /// is, when it is one.
    result: Option<u32>,
    /// Whether the walk is checking that a summary gives what walking the
    /// type gives, in a build with debug assertions.
    checking: bool,
}

impl<'a, 'f, 'r> Walk<'a, 'f, 'r> {
    fn new(cx: &'a Cx<'r>, outer: Locals<'a, 'r>, fixpoint: Option<&'f mut Fixpoint>) -> Self {
        Walk {
            cx,
            outer,
            inner: Vec::new(),
            params: 0,
            fixpoint,
            held: false,
            own: None,
            known: false,
            matches: Vec::new(),
            reading: Vec::new(),
            summary: false,
            tainted: false,
            observed: false,
            top: false,
            result: None,
            checking: false,
        }
    }

    /// A class that is taken where nothing says it: `1` for what does not
    /// reduce, unknown for a variable of bare `Type`. It adds nothing where
    /// only what is known counts.
    fn taken(&self, class: Class4) -> Sym {
        match self.known {
            true => Sym::zero(),
            false => Sym::constant(class),
        }
    }

    /// The class of a type with only what is known counted, whatever the
    /// walk counts around it.
    fn known_class(&mut self, ty: Value<'r>, rec: u32) -> Result<Sym, CoreError> {
        let around = std::mem::replace(&mut self.known, true);
        let found = self.class(ty, rec);
        self.known = around;
        found
    }

    /// The level the next variable the walk opens takes.
    fn level(&self) -> Lvl {
        Lvl(self.outer.depth().saturating_add(count(self.inner.len())))
    }

    fn type_of(&self, level: Lvl) -> Option<Value<'r>> {
        let depth = self.outer.depth();
        if level.0 >= depth {
            return self
                .inner
                .get((level.0 - depth) as usize)
                .cloned()
                .flatten();
        }
        self.outer.type_of(level)
    }

    /// Marks the structural computation, when there is one, as having read
    /// something that may change without the signature knowing.
    fn taint(&mut self) {
        self.tainted = true;
        if let Some(fixpoint) = self.fixpoint.as_deref_mut() {
            fixpoint.tainted = true;
        }
    }

    /// The parameter a variable stands for, when the walk computes the
    /// structural class of a former and the variable is one of its
    /// parameters, or makes a summary and the variable is one the written
    /// type names.
    fn param_of(&self, level: Lvl) -> Option<u32> {
        let index = level.0.checked_sub(self.outer.depth())?;
        ((self.fixpoint.is_some() || self.summary) && index < self.params).then_some(index)
    }

    /// Notes, while a summary is made, that the class read the variables it
    /// stands for as values where `read` mentions one of them.
    fn observe(&mut self, read: &Value<'r>) {
        if self.summary && !self.observed && self.mentions_param(read, 0) {
            self.observed = true;
        }
    }

    /// [`Walk::observe`], for a type read for the sort that ends it: one
    /// that is no sort may be one once a variable is put back.
    fn observe_unsorted(&mut self, ended: &Value<'r>) {
        if !matches!(ended, Value::Sort(..)) {
            self.observe(ended);
        }
    }

    /// Whether a value mentions a variable a summary stands for. A part
    /// that is not read through, an environment of a closure or a form of
    /// memory, is taken to mention one when it may.
    fn mentions_param(&self, value: &Value<'r>, rec: u32) -> bool {
        if rec >= MAX_DEPTH {
            return true;
        }
        let next = rec.saturating_add(1);
        match value {
            Value::Rigid(head, spine) => {
                let head = match head {
                    Head::Var(level) => self.param_of(*level).is_some(),
                    Head::Global(_) | Head::Decided(_) => false,
                    Head::Fix(_, env) | Head::Bound(_, env) => self.env_mentions(env, next),
                    Head::Form(_) => true,
                };
                head || self.spine_mentions(spine, next)
            }
            Value::Flex(..) => true,
            Value::Unfold(head, spine, _) => {
                !matches!(head, UnfoldHead::Global(_)) || self.spine_mentions(spine, next)
            }
            Value::Pi(closure, _) | Value::Lam(closure) | Value::TupleTy(closure, _) => {
                self.env_mentions(&closure.env, next)
            }
            Value::Tuple(_, fields) => fields.iter().any(|field| self.mentions_param(field, next)),
            Value::TypeCon(_, args) | Value::Ctor(_, args) => {
                args.iter().any(|arg| self.mentions_param(arg, next))
            }
            Value::Array(parts) => {
                self.mentions_param(&parts.0, next) || self.mentions_param(&parts.1, next)
            }
            Value::Sort(..) | Value::Nat(_) | Value::Integer(..) | Value::Str(_) => false,
        }
    }

    /// Whether an elimination of a spine mentions a variable a summary
    /// stands for.
    fn spine_mentions(&self, spine: &Spine<'r>, rec: u32) -> bool {
        spine.iter().any(|elim| match elim {
            Elim::App(args) | Elim::Scope(args) => {
                args.iter().any(|arg| self.mentions_param(arg, rec))
            }
            Elim::Proj(..) => false,
            Elim::Match(_, env) => self.env_mentions(env, rec),
        })
    }

    /// Whether a value of an environment mentions a variable a summary
    /// stands for.
    fn env_mentions(&self, env: &Env<'r>, rec: u32) -> bool {
        (0..env.len()).any(|ix| {
            env.lookup(Ix(ix))
                .is_none_or(|value| self.mentions_param(value, rec))
        })
    }

    fn class(&mut self, ty: Value<'r>, rec: u32) -> Result<Sym, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let glued = force_at_with(self.cx, ty, rec, Unfolding::No)?;
        let call = a_call(&glued);
        let forced = force_at(self.cx, glued, rec)?;
        // A call of a definition that does not reduce has the class of the
        // sort its definition declares, and that comes before the class of
        // the `match` it unfolds to. What it waits on may reduce once a
        // variable a summary stands for is put back.
        if let Some((id, spine)) = call
            && does_not_reduce(&forced)
        {
            self.observe(&forced);
            if let Some(found) = self.declared(id, &spine, next)? {
                return Ok(found);
            }
        }
        match forced {
            Value::Sort(..) => Ok(Sym::zero()),
            // A tracked or erased function type is `0` whatever it reads.
            Value::Pi(_, PiClass::Zero | PiClass::Tracked) => Ok(Sym::zero()),
            Value::Pi(closure, PiClass::Computed) => {
                self.summarized(&closure, Shape::Function, next)
            }
            // A tuple type written `0` is read as a `0 type` is.
            Value::TupleTy(closure, Some(Class::Zero)) if self.held => {
                self.summarized(&closure, Shape::Tuple, next)
            }
            Value::TupleTy(_, Some(class)) => Ok(Sym::constant(class.into())),
            Value::TupleTy(closure, None) => self.summarized(&closure, Shape::Tuple, next),
            Value::TypeCon(id, args) => self.type_con(id, &args, next),
            // A variable a summary stands for, applied, projected or taken
            // apart, may reduce once it is put back, and so may a loop, a
            // binding or a form that holds one. A bare variable is read by
            // its class. A global or another variable stays stuck whatever
            // is put back, and what its type gives is read where it is.
            Value::Rigid(head, spine) => {
                if self.summary && !spine.is_empty() {
                    let reduces = match &head {
                        Head::Var(level) => self.param_of(*level).is_some(),
                        Head::Fix(_, env) | Head::Bound(_, env) => {
                            self.env_mentions(env, 0) || self.spine_mentions(&spine, 0)
                        }
                        Head::Form(_) => self.spine_mentions(&spine, 0),
                        Head::Global(_) | Head::Decided(_) => false,
                    };
                    self.observed |= reduces;
                }
                self.stuck(head, &spine, next)
            }
            // A type the elaborator has not found yet.
            Value::Flex(..) => {
                self.taint();
                Ok(self.taken(Class4::Unknown))
            }
            // What forcing leaves glued is a local function waiting for its
            // arguments, and nothing else here is a type: what is not known
            // is treated as owned.
            Value::Unfold(..)
            | Value::Lam(_)
            | Value::Tuple(..)
            | Value::Ctor(..)
            | Value::Nat(_)
            | Value::Integer(..)
            | Value::Str(_) => Ok(self.taken(Class4::One)),
            // `[T; n]` is the class of `T`, and `*` when it holds nothing.
            // Inside the computation of a former, a length that is one of its
            // parameters is not known: the class waits on it, as it does on
            // the class of `T`.
            Value::Array(parts) => {
                let (elem, len) = parts;
                let len = force_at(self.cx, *len, next)?;
                if let Value::Rigid(Head::Var(level), spine) = &len
                    && spine.is_empty()
                    && let Some(index) = self.param_of(*level)
                {
                    let elem = self.class(*elem, next)?;
                    return Ok(Sym::array(index, elem));
                }
                match len {
                    Value::Nat(len) if *len == BigUint::from(0u32) => {
                        Ok(Sym::constant(Class4::Many))
                    }
                    Value::Nat(_) => self.class(*elem, next),
                    // A length not known yet may be found `0`, and one that
                    // mentions a variable a summary stands for may be `0`
                    // once it is put back.
                    other => {
                        if matches!(other, Value::Flex(..)) {
                            self.taint();
                        }
                        self.observe(&other);
                        self.class(*elem, next)
                    }
                }
            }
        }
    }

    /// Whether the walk may read the class of a written type off its
    /// summary: it computes no structural class and no summary, reads no
    /// branch or field whose own type it stands inside, where a part met
    /// again adds nothing, and opens its variables past every local a branch
    /// defined, as a summary is made: a variable opened at the level of such
    /// a local would be read as the local (`lang.md` 2.6).
    fn may_summarize(&self) -> bool {
        self.fixpoint.is_none()
            && !self.summary
            && self.own.is_none()
            && self.matches.is_empty()
            && self.reading.is_empty()
            && self.level().0 >= self.cx.past_defs().0
    }

    /// The class of a written function or tuple type, read off its
    /// [`Summary`] with the classes of the values its environment holds for
    /// the variables it names. The summary is made the first time the type
    /// is met and kept while what it read stands.
    fn summarized(
        &mut self,
        closure: &Closure<'r>,
        shape: Shape,
        rec: u32,
    ) -> Result<Sym, CoreError> {
        if !self.may_summarize() {
            return self.written(closure, shape, rec);
        }
        let key = SummaryKey {
            telescope: closure.telescope,
            body: closure.body,
            function: shape == Shape::Function,
            held: self.held,
            known: self.known,
        };
        let kept = self.cx.classes.borrow_mut().get(self.cx, key);
        // A summary made less deep says nothing of the limit here.
        let kept = kept.filter(|kept| kept.as_ref().is_none_or(|summary| summary.depth >= rec));
        let summary = match kept {
            Some(summary) => summary,
            None => {
                let modes = (self.held, self.known);
                let (summary, stamp) = summarize(self.cx, closure, shape, modes, rec);
                if let Some(stamp) = stamp {
                    let kept = summary.clone();
                    self.cx.classes.borrow_mut().keep(self.cx, key, kept, stamp);
                }
                summary
            }
        };
        match summary {
            Some(summary) => match self.apply(&summary, &closure.env, rec)? {
                Some(found) => {
                    debug_assert!(
                        self.walks_to(closure, shape, &found, rec),
                        "the summary of a written type gives another class than its walk"
                    );
                    Ok(found)
                }
                None => self.written(closure, shape, rec),
            },
            None => self.written(closure, shape, rec),
        }
    }

    /// Whether walking a written type gives `found`, as its summary did. A
    /// walk that fails says nothing, and a walk inside such a check is not
    /// checked again.
    fn walks_to(&mut self, closure: &Closure<'r>, shape: Shape, found: &Sym, rec: u32) -> bool {
        if self.checking {
            return true;
        }
        self.checking = true;
        let walked = self.written(closure, shape, rec);
        self.checking = false;
        walked.is_err() || walked.as_ref().ok() == Some(found)
    }

    /// The class of a written function or tuple type, walked.
    fn written(&mut self, closure: &Closure<'r>, shape: Shape, rec: u32) -> Result<Sym, CoreError> {
        match shape {
            Shape::Function => self.function(closure, PiClass::Computed, rec),
            Shape::Tuple => self.tuple(closure, rec),
        }
    }

    /// A summary at the environment `env`: each parameter is the class of
    /// the value `env` holds for its variable, read as the walk reads now,
    /// and a `Takes` reads only what is known, as [`ClassFormula::Takes`]
    /// does. `None` when `env` holds no value for one.
    fn apply(
        &mut self,
        summary: &Summary,
        env: &Env<'r>,
        rec: u32,
    ) -> Result<Option<Sym>, CoreError> {
        let class = &summary.class;
        let value = |at: u32| {
            summary
                .names
                .get(at as usize)
                .and_then(|ix| env.lookup(*ix))
                .cloned()
        };
        if let Some(at) = summary.result {
            let Some(result) = value(at) else {
                return Ok(None);
            };
            if let Value::Sort(..) = force_at(self.cx, result, rec)? {
                return Ok(Some(Sym::zero()));
            }
        }
        let mut found = Sym::constant(class.base);
        for &at in &class.params {
            let Some(arg) = value(at) else {
                return Ok(None);
            };
            found = found.join(self.class(arg, rec)?);
        }
        for &at in &class.tagged {
            let Some(arg) = value(at) else {
                return Ok(None);
            };
            found = found.join(self.class(arg, rec)?.tag());
        }
        for &at in &class.runs {
            let Some(arg) = value(at) else {
                return Ok(None);
            };
            found = found.join(self.class(arg, rec)?.runs());
        }
        for &at in &class.takes {
            let Some(arg) = value(at) else {
                return Ok(None);
            };
            found = found.join(self.known_class(arg, rec)?.takes());
        }
        Ok(Some(found))
    }

    /// Whether a value of the type may hold a code address. `seen` are the
    /// formers the walk stands inside, so that a type that mentions itself
    /// is read once.
    fn holds_code(
        &mut self,
        ty: Value<'r>,
        seen: &mut Vec<TypeConId>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        match force_at(self.cx, ty, rec)? {
            // A function value that runs is a code address, always.
            Value::Pi(closure, class) => {
                Ok(self.function(&closure, class, next)? == Sym::constant(Class4::Many))
            }
            Value::TupleTy(closure, _) => {
                let binders = self
                    .cx
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                let mut pushed = 0;
                let found = self.fields_hold_code(&binders, closure.env, &mut pushed, seen, next);
                self.close(pushed);
                found
            }
            Value::TypeCon(id, args) => {
                if seen.contains(&id) {
                    return Ok(false);
                }
                let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                let params = self.cx.store().telescope_len(decl.params) as usize;
                let ctors = decl.ctors.clone();
                let Some(given) = args.get(..params) else {
                    return Ok(false);
                };
                seen.push(id);
                let mut found = false;
                for ctor in ctors {
                    let fields = self
                        .cx
                        .signature()
                        .ctor(ctor)
                        .and_then(|decl| self.cx.store().telescope(decl.fields))
                        .ok_or(CoreError::BadId)?
                        .to_vec();
                    let env = Env::empty().extend(self.cx.region(), given.iter().cloned());
                    let mut pushed = 0;
                    let held = self.fields_hold_code(&fields, env, &mut pushed, seen, next);
                    self.close(pushed);
                    if held? {
                        found = true;
                        break;
                    }
                }
                seen.pop();
                Ok(found)
            }
            Value::Array(parts) => self.holds_code(parts.0, seen, next),
            _ => Ok(false),
        }
    }

    /// Whether a field of a run of fields may hold a code address. A field
    /// written `0` or `tracked` is not in the program, and holds none.
    fn fields_hold_code(
        &mut self,
        binders: &[Binder],
        mut env: Env<'r>,
        pushed: &mut usize,
        seen: &mut Vec<TypeConId>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        for binder in binders {
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            let in_program = !matches!(binder.written, Written::Ghost | Written::Tracked);
            if in_program && self.holds_code(ty, seen, rec)? {
                return Ok(true);
            }
            env = env.push(self.cx.region(), Value::var(self.level()));
            self.inner.push(Some(ty));
            *pushed = pushed.saturating_add(1);
        }
        Ok(false)
    }

    /// A function type: its written kind, or `0` when its result is a sort,
    /// or is of class `0` and no binder is declared used once, and `*`
    /// otherwise (`lang.md` 1.2). A result that waits on a parameter of the
    /// former gives `Runs` of it, so that the function type is `0` at an
    /// instance where that parameter is `0`; a binder that waits on one
    /// gives `Takes` of it.
    fn function(
        &mut self,
        closure: &Closure<'r>,
        class: PiClass,
        rec: u32,
    ) -> Result<Sym, CoreError> {
        match class {
            // A tracked function emits no code, so nothing of it is in the
            // program, as nothing of an erased one is (`lang.md` 2.5).
            PiClass::Zero | PiClass::Tracked => return Ok(Sym::zero()),
            PiClass::Computed => {}
        }
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let fresh = self.open(closure, rec)?;
        let found = self.function_under(closure, &binders, &fresh, rec);
        self.close(fresh.len());
        found
    }

    /// The class of a function type with no written kind, once its binders
    /// are open. The binders are read only when the result leaves the
    /// answer to them.
    fn function_under(
        &mut self,
        closure: &Closure<'r>,
        binders: &[Binder],
        fresh: &[Value<'r>],
        rec: u32,
    ) -> Result<Sym, CoreError> {
        let result = force_at(self.cx, close_body(self.cx, closure, fresh, rec)?, rec)?;
        // A function whose result is a type is a type former: no code makes
        // a type, so it is erased whatever its binders are.
        if matches!(result, Value::Sort(..)) {
            return Ok(Sym::zero());
        }
        // A variable a summary stands for may be a sort once it is put back,
        // and then the binders are not read. The function type the summary
        // is of says so ([`Summary::result`]); one inside it cannot.
        let top = std::mem::take(&mut self.top);
        if let Value::Rigid(Head::Var(level), spine) = &result
            && self.summary
            && let Some(index) = self.param_of(*level)
        {
            match top && spine.is_empty() {
                true => self.result = Some(index),
                false => self.observed = true,
            }
        }
        let mut found = self.class(result, rec)?.runs();
        if found == Sym::constant(Class4::Many) {
            return Ok(found);
        }
        let first = self.inner.len().saturating_sub(fresh.len());
        for (at, binder) in binders.iter().enumerate() {
            let declared = match binder.written {
                Written::Ghost => continue,
                Written::Once => Sym::constant(Class4::One),
                Written::Tracked => Sym::constant(Class4::Tracked),
                // Only a class that is known is declared (`lang.md` 1.2).
                Written::None => {
                    let ty = self
                        .inner
                        .get(first.saturating_add(at))
                        .cloned()
                        .flatten()
                        .ok_or(CoreError::BadId)?;
                    self.known_class(ty, rec)?
                }
            };
            found = found.join(declared.takes());
        }
        Ok(found)
    }

    /// A tuple type with no written class: the class its fields give. A
    /// field written `0` adds nothing, one written `1` adds `1`, and one
    /// written `tracked` adds `tracked`. It has one constructor, so it needs
    /// no tag.
    fn tuple(&mut self, closure: &Closure<'r>, rec: u32) -> Result<Sym, CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut pushed = 0;
        let found = self.fields(&binders, closure.env, &mut pushed, rec);
        self.close(pushed);
        found
    }

    /// The class a run of fields gives, each opened for the ones after it.
    /// `pushed` counts the types it left in scope.
    fn fields(
        &mut self,
        binders: &[crate::term::Binder],
        mut env: Env<'r>,
        pushed: &mut usize,
        rec: u32,
    ) -> Result<Sym, CoreError> {
        let mut found = Sym::zero();
        for binder in binders {
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            found = found.join(self.field_class(binder.written, ty, rec)?);
            env = env.push(self.cx.region(), Value::var(self.level()));
            self.inner.push(Some(ty));
            *pushed = pushed.saturating_add(1);
        }
        Ok(found)
    }

    /// The class one field adds under the mark written on it: a field
    /// written `0` adds nothing, one written `1` adds `1`, and one written
    /// `tracked` adds what [`Walk::marked_tracked`] says.
    fn field_class(&mut self, written: Written, ty: Value<'r>, rec: u32) -> Result<Sym, CoreError> {
        match written {
            Written::Ghost => Ok(Sym::zero()),
            Written::Once => Ok(Sym::constant(Class4::One)),
            Written::Tracked => self.marked_tracked(ty, rec),
            Written::None => self.class(ty, rec),
        }
    }

    /// The class the fields of the constructor `ctor` give, during the
    /// structural computation of its former: as [`Walk::fields`] gives it,
    /// but a field whose class waits on a parameter itself adds the part
    /// that reads it at the instance (rule 2 of `lang.md` 1.3).
    fn ctor_fields(
        &mut self,
        ctor: CtorId,
        binders: &[Binder],
        mut env: Env<'r>,
        pushed: &mut usize,
    ) -> Result<Sym, CoreError> {
        let mut found = Sym::zero();
        for (place, binder) in binders.iter().enumerate() {
            let ty = eval_at(self.cx, &env, binder.ty, 0)?;
            let class = self.field_class(binder.written, ty, 0)?;
            found = found.join(match class.open {
                true => Sym::field(ctor, count(place)),
                false => class,
            });
            env = env.push(self.cx.region(), Value::var(self.level()));
            self.inner.push(Some(ty));
            *pushed = pushed.saturating_add(1);
        }
        Ok(found)
    }

    /// The class of the field at `place` of the constructor `ctor`, with its
    /// parameters given by `args` and each field before it a fresh variable
    /// of its type there (rule 2 of `lang.md` 1.3). A field met again while
    /// it is read adds nothing.
    ///
    /// # Cost
    ///
    /// One evaluation of the type of each field up to `place`, and one walk
    /// of the class of the last. It is paid at every class asked of an
    /// instance of a former whose formula holds the field, which only a
    /// field whose type waits on a parameter itself gives.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::class::Walk::field_at` checks this again: the class of a
    /// field read at the instance (`lang.md` 1.3).
    fn field_at(
        &mut self,
        ctor: CtorId,
        place: u32,
        args: &[Value<'r>],
        rec: u32,
    ) -> Result<Sym, CoreError> {
        if self.reading.contains(&(ctor, place)) {
            return Ok(Sym::zero());
        }
        let decl = *self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
        let former = self
            .cx
            .signature()
            .type_con(decl.type_con)
            .ok_or(CoreError::BadId)?;
        let params = self.cx.store().telescope_len(former.params) as usize;
        // A former short of a parameter is no type yet.
        let Some(given) = args.get(..params) else {
            return Ok(Sym::constant(Class4::One));
        };
        let fields = self
            .cx
            .store()
            .telescope(decl.fields)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let Some((last, before)) = fields.get(..=place as usize).and_then(<[_]>::split_last) else {
            return Err(CoreError::BadId);
        };
        let mut env = Env::empty().extend(self.cx.region(), given.iter().cloned());
        let mut pushed = 0;
        let mut found = Ok(());
        for binder in before {
            match eval_at(self.cx, &env, binder.ty, rec) {
                Ok(ty) => {
                    env = env.push(self.cx.region(), Value::var(self.level()));
                    self.inner.push(Some(ty));
                    pushed += 1;
                }
                Err(error) => {
                    found = Err(error);
                    break;
                }
            }
        }
        self.reading.push((ctor, place));
        let found = found
            .and_then(|()| eval_at(self.cx, &env, last.ty, rec))
            .and_then(|ty| self.field_class(last.written, ty, rec));
        self.reading.pop();
        self.close(pushed);
        found
    }

    /// What a field written `tracked` adds: `tracked`, and nothing where its
    /// type is of class `0` or `*` here. A mark is read at each instance:
    /// at `0` the field holds a fact, and at `*` it only mentions a value
    /// that has nothing to count (`lang.md` 1.2). A class that waits on a
    /// parameter is not known to be either, and counts as `tracked`. The
    /// mark says the field is used once, so the class its type counts as
    /// answers even where only what is known counts (rule 6 of `lang.md`
    /// 1.3).
    fn marked_tracked(&mut self, ty: Value<'r>, rec: u32) -> Result<Sym, CoreError> {
        let around = std::mem::replace(&mut self.held, true);
        let known = std::mem::replace(&mut self.known, false);
        let found = self.class(ty, rec);
        self.held = around;
        self.known = known;
        let found = found?;
        // What waits on a variable a summary stands for is `0` or `*` at
        // some values and not at others: the mark is read at each one.
        if self.summary && !found.is_constant() {
            self.observed = true;
        }
        Ok(
            match found == Sym::zero() || found == Sym::constant(Class4::Many) {
                true => Sym::zero(),
                false => Sym::constant(Class4::Tracked).opened(found.open),
            },
        )
    }

    /// A type former applied to its arguments: its declared class, or what
    /// its fields give at the arguments, in the program too when it is used
    /// once and needs a tag (`lang.md` 2.4).
    fn type_con(&mut self, id: TypeConId, args: &[Value<'r>], rec: u32) -> Result<Sym, CoreError> {
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        match decl.class {
            // A value held `tracked` reads a `0 type` by its fields.
            Some(Class::Zero) if self.held => {}
            Some(class) => return Ok(Sym::constant(class.into())),
            None => {}
        }
        // Only what is known counts: a field that only counts as a class, by
        // the sort of a parameter or of a field of one, adds nothing, so the
        // formula of every class does not answer (rule 2 of `lang.md` 1.3).
        let known = self.known;
        let kept = match (self.held, known) {
            (true, false) => self.cx.signature().held_formula(id),
            (false, false) => self.cx.signature().class_formula(id),
            (false, true) => self.cx.signature().known_formula(id),
            (true, true) => None,
        };
        let held = self.held;
        let formula = match kept {
            Some(kept) => {
                debug_assert!(
                    kept_formula_holds(self.cx, id, (self.held, known), kept),
                    "a kept class formula is not what computing it again gives"
                );
                kept.clone()
            }
            None => match self.fixpoint.as_deref_mut() {
                // Inside a structural computation the former joins it.
                Some(fixpoint) => match fixpoint.guesses.get(&id) {
                    Some(guess) => guess.formula(),
                    None => {
                        fixpoint.guesses.insert(id, Sym::zero());
                        fixpoint.changed = true;
                        ClassFormula::Constant(Class::Zero)
                    }
                },
                None => structural_as(self.cx, id, held, known)?,
            },
        };
        let found = self.instance(&formula, args, rec)?;
        // What is in the program already needs no tag to be there.
        if matches!(found.base, Class4::One | Class4::Many | Class4::Unknown)
            || found == Sym::zero()
        {
            return Ok(found);
        }
        // A former that mentions itself among its own fields is tagged once,
        // where it is applied: the tag of the whole covers the part. That
        // holds when the need of a tag does not wait on the parameters,
        // which it does not when no constructor refines an index.
        if self.own == Some(id) && !self.refines_an_index(id)? {
            return Ok(found);
        }
        if self.needs_tag(id, args, rec)? {
            return Ok(found.tag());
        }
        Ok(found)
    }

    /// Whether a constructor of the former writes a result index.
    fn refines_an_index(&self, id: TypeConId) -> Result<bool, CoreError> {
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        for ctor in &decl.ctors {
            let ctor = self.cx.signature().ctor(*ctor).ok_or(CoreError::BadId)?;
            if !ctor.result_indices.is_empty() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a former at these arguments needs a tag: it has more than one
    /// constructor whose result types unify or may unify, with the
    /// parameters replaced by the arguments and the fields of each as
    /// variables (`lang.md` 2.4 and 3.3), asked as in 2.6.
    fn needs_tag(
        &mut self,
        id: TypeConId,
        args: &[Value<'r>],
        rec: u32,
    ) -> Result<bool, CoreError> {
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let ctors = decl.ctors.clone();
        if ctors.len() < 2 {
            return Ok(false);
        }
        let params = self.cx.store().telescope_len(decl.params) as usize;
        // A former short of a parameter is no type yet.
        let Some(given) = args.get(..params) else {
            return Ok(true);
        };
        // The result indices are unified as values, which a variable a
        // summary stands for, or a definition given its body later, may
        // change: a summary does not keep what they decide.
        if self.summary && !self.observed && self.refines_an_index(id)? {
            self.observed = true;
        }
        let mut results: Vec<Vec<Value>> = Vec::with_capacity(ctors.len());
        // The fields of each constructor are variables of their own, above
        // every variable the walk has opened.
        let mut level = self.level().0;
        for ctor in ctors {
            let found = self.results_of(ctor, given, &mut level, rec)?;
            for other in &results {
                if self.may_unify(other, &found, Lvl(level), rec)? {
                    return Ok(true);
                }
            }
            results.push(found);
        }
        Ok(false)
    }

    /// The result indices of a constructor under the parameters `given`,
    /// with a fresh variable for each of its fields, the first at `level`.
    fn results_of(
        &self,
        ctor: CtorId,
        given: &[Value<'r>],
        level: &mut u32,
        rec: u32,
    ) -> Result<Vec<Value<'r>>, CoreError> {
        let decl = *self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
        let mut env = Env::empty().extend(self.cx.region(), given.iter().cloned());
        for _ in 0..self.cx.store().telescope_len(decl.fields) {
            env = env.push(self.cx.region(), Value::var(Lvl(*level)));
            *level = level.saturating_add(1);
        }
        let mut found = Vec::new();
        for index in self.cx.store().terms(decl.result_indices).to_vec() {
            found.push(eval_at(self.cx, &env, index, rec)?);
        }
        Ok(found)
    }

    /// Whether two lists of result indices unify or may unify, by the rules
    /// of `lang.md` 2.6, left to right: a variable against a term that does
    /// not mention it is solved, on either side; two applications of one
    /// constructor give an equation for each field; two different
    /// constructors, or a variable against a term that has it under a
    /// constructor, do not unify; two terms that are equal are dropped. An
    /// equation that no rule fits stops the unification, and that is "may
    /// unify". The variables stand below `depth`.
    ///
    /// Equal is read on what the rules read, constructors, numbers and
    /// variables: two other terms that only compute to one value are an
    /// equation no rule fits, which keeps a tag.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::size::may_unify` checks this again: the result indices of
    /// two constructors unify or may unify (`lang.md` 2.6).
    fn may_unify(
        &self,
        left: &[Value<'r>],
        right: &[Value<'r>],
        depth: Lvl,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let mut made: BTreeMap<Lvl, Value> = BTreeMap::new();
        let mut queue: std::collections::VecDeque<(Value, Value)> =
            left.iter().cloned().zip(right.iter().cloned()).collect();
        let mut steps = rec;
        while let Some((one, other)) = queue.pop_front() {
            if steps >= MAX_DEPTH {
                return Err(CoreError::TooDeep);
            }
            steps = steps.saturating_add(1);
            let one = self.put_in(&one, &made, steps)?;
            let other = self.put_in(&other, &made, steps)?;
            if self.equal(&one, &other, steps)? {
                continue;
            }
            let (level, against) = match (variable(&one), variable(&other)) {
                (Some(level), _) => (level, other),
                (None, Some(level)) => (level, one),
                (None, None) => {
                    if let (Value::Nat(_), Value::Nat(_)) = (&one, &other) {
                        return Ok(false);
                    }
                    let (Some(one), Some(other)) = (
                        crate::index_unify::as_constructor(self.cx, &one),
                        crate::index_unify::as_constructor(self.cx, &other),
                    ) else {
                        return Ok(true);
                    };
                    if one.ctor != other.ctor {
                        return Ok(false);
                    }
                    if one.fields.len() != other.fields.len() {
                        return Ok(true);
                    }
                    for pair in one.fields.into_iter().zip(other.fields).rev() {
                        queue.push_front(pair);
                    }
                    continue;
                }
            };
            // Two variables: the one bound later takes the definition.
            if let Some(theirs) = variable(&against) {
                match level.0 >= theirs.0 {
                    true => made.insert(level, against),
                    false => made.insert(theirs, Value::var(level)),
                };
                continue;
            }
            match crate::index_unify::occurs(self.cx, level, depth, &against, true, steps)? {
                crate::index_unify::Occurs::Absent => {
                    made.insert(level, against);
                }
                crate::index_unify::Occurs::UnderCtor => return Ok(false),
                crate::index_unify::Occurs::Elsewhere => return Ok(true),
            }
        }
        Ok(true)
    }

    /// A value with the definitions a unification made put in, through the
    /// constructors that hold them.
    fn put_in(
        &self,
        value: &Value<'r>,
        made: &BTreeMap<Lvl, Value<'r>>,
        rec: u32,
    ) -> Result<Value<'r>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        match force_at(self.cx, *value, next)? {
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() => match made.get(&level) {
                Some(defined) => self.put_in(defined, made, next),
                None => Ok(Value::var(level)),
            },
            Value::Ctor(id, args) => {
                let mut held = Vec::with_capacity(args.len());
                for arg in args.iter() {
                    held.push(self.put_in(arg, made, next)?);
                }
                Ok(Value::Ctor(id, self.cx.region().run(held)))
            }
            other => Ok(other),
        }
    }

    /// Whether two values are one by what the rules of `lang.md` 2.6 read: the
    /// same variable, the same number, or one constructor over fields that
    /// are. A closed number is read as its constructors (`lang.md` 2.11).
    fn equal(&self, left: &Value<'r>, right: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        match (left, right) {
            (Value::Nat(one), Value::Nat(other)) => Ok(one == other),
            (Value::Integer(ty, one), Value::Integer(same, other)) => {
                Ok(ty == same && one == other)
            }
            _ if variable(left).is_some() || variable(right).is_some() => {
                Ok(variable(left).is_some() && variable(left) == variable(right))
            }
            _ => {
                let (Some(one), Some(other)) = (
                    crate::index_unify::as_constructor(self.cx, left),
                    crate::index_unify::as_constructor(self.cx, right),
                ) else {
                    return Ok(false);
                };
                if one.ctor != other.ctor || one.fields.len() != other.fields.len() {
                    return Ok(false);
                }
                for (one, other) in one.fields.iter().zip(&other.fields) {
                    if !self.equal(one, other, next)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }

    /// A formula at the arguments it is applied to. An argument that is not
    /// there is a former not applied in full, which is no type.
    fn instance(
        &mut self,
        formula: &ClassFormula,
        args: &[Value<'r>],
        rec: u32,
    ) -> Result<Sym, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        match formula {
            ClassFormula::Constant(class) => Ok(Sym::constant((*class).into())),
            ClassFormula::Param(param) => match args.get(*param as usize) {
                Some(arg) => self.class(*arg, next),
                None => Ok(Sym::constant(Class4::One)),
            },
            ClassFormula::Max(parts) => {
                let mut found = Sym::zero();
                for part in parts {
                    found = found.join(self.instance(part, args, next)?);
                }
                Ok(found)
            }
            ClassFormula::Runs(inner) => Ok(self.instance(inner, args, next)?.runs()),
            ClassFormula::Tag(inner) => Ok(self.instance(inner, args, next)?.tag()),
            ClassFormula::Takes(inner) => {
                let around = std::mem::replace(&mut self.known, true);
                let found = self.instance(inner, args, next);
                self.known = around;
                Ok(found?.takes())
            }
            ClassFormula::NonEmpty(param, inner) => {
                let Some(length) = args.get(*param as usize) else {
                    return Ok(Sym::constant(Class4::One));
                };
                let length = force_at(self.cx, *length, next)?;
                if let Value::Rigid(Head::Var(level), spine) = &length
                    && spine.is_empty()
                    && let Some(index) = self.param_of(*level)
                {
                    let elem = self.instance(inner, args, next)?;
                    return Ok(Sym::array(index, elem));
                }
                match length {
                    Value::Nat(length) if *length == BigUint::from(0u32) => {
                        Ok(Sym::constant(Class4::Many))
                    }
                    Value::Nat(_) => self.instance(inner, args, next),
                    other => {
                        if matches!(other, Value::Flex(..)) {
                            self.taint();
                        }
                        self.observe(&other);
                        self.instance(inner, args, next)
                    }
                }
            }
            ClassFormula::Field { ctor, place } => self.field_at(*ctor, *place, args, next),
        }
    }

    /// A value stuck on a variable, a global with no body, or a definition
    /// that does not unfold.
    fn stuck(&mut self, head: Head<'r>, spine: &Spine<'r>, rec: u32) -> Result<Sym, CoreError> {
        // A parameter of the former being computed, applied, projected or
        // taken apart, is a type only once the parameter is given: what it
        // is here is only what it counts as, and the field that holds it is
        // read at the instance (rule 2 of `lang.md` 1.3).
        let waits =
            !spine.is_empty() && matches!(head, Head::Var(level) if self.param_of(level).is_some());
        Ok(self.stuck_here(head, spine, rec)?.opened(waits))
    }

    /// [`Walk::stuck`], as the value stands.
    fn stuck_here(
        &mut self,
        head: Head<'r>,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<Sym, CoreError> {
        // A `match` that does not reduce has the class its branches share.
        if let Some(Elim::Match(id, env)) = spine.last() {
            return self.branches(*id, env, rec);
        }
        // A projection to a field whose type is a marked sort has the class
        // that sort says; any other one is `1`.
        if spine.iter().any(|elim| !matches!(elim, Elim::App(_))) {
            return self.projection(head, spine, rec);
        }
        match head {
            Head::Var(level) => {
                if spine.is_empty()
                    && let Some(index) = self.param_of(level)
                {
                    return self.parameter(level, index, rec);
                }
                // The sort of a variable says what its class counts as, and
                // not what it is.
                if self.known {
                    return Ok(Sym::zero());
                }
                match self.type_of(level) {
                    Some(ty) => self.ending_sort(ty, spine, rec),
                    None => Ok(Sym::constant(Class4::Unknown)),
                }
            }
            Head::Global(id) => self.global(id, spine, rec),
            Head::Fix(..) | Head::Decided(_) | Head::Bound(..) => Ok(self.taken(Class4::One)),
            // The frame mark of a cell is a token: it is counted, and it is
            // not in the program (`lang.md` 2.10). No other form is a type.
            Head::Form(form) => match form {
                FormValue::Frame(_) => Ok(Sym::constant(Class4::Tracked)),
                _ => Ok(self.taken(Class4::One)),
            },
        }
    }

    /// A value stuck under a projection (rule 2 of `lang.md` 1.3). The
    /// type of the head is followed through each step of the spine: where
    /// it ends in a marked sort, the type counts as the class that sort
    /// says, as a type variable does, so `A.State` with `State: tracked
    /// Type` a field of `A` counts as `tracked`. A field of bare `Type`, a
    /// step whose type is not read and a `match` are `1`.
    fn projection(
        &mut self,
        head: Head<'r>,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<Sym, CoreError> {
        // The sort of a field says what the class counts as, and not what
        // it is.
        if self.known {
            return Ok(Sym::zero());
        }
        let ty = match &head {
            Head::Var(level) => self.type_of(*level),
            Head::Global(id) => {
                let decl = self.cx.signature().global(*id).ok_or(CoreError::BadId)?;
                Some(eval_at(self.cx, &Env::empty(), decl.ty, rec)?)
            }
            _ => None,
        };
        let Some(mut ty) = ty else {
            return Ok(self.taken(Class4::One));
        };
        for (at, elim) in spine.iter().enumerate() {
            ty = match elim {
                // Only a meta reads a scope, and a rigid head has none.
                Elim::Scope(_) => return Ok(self.taken(Class4::One)),
                Elim::App(args) => match force_at(self.cx, ty, rec)? {
                    Value::Pi(closure, _) => close_body(self.cx, &closure, args, rec)?,
                    other => {
                        if matches!(other, Value::Flex(..)) {
                            self.taint();
                        }
                        self.observe(&other);
                        return Ok(self.taken(Class4::One));
                    }
                },
                Elim::Proj(field, _) => {
                    let before = Spine::of(self.cx.region(), spine.get(..at).unwrap_or_default());
                    let base = Value::Rigid(head, before);
                    match field_type_at(self.cx, &base, &ty, *field, rec) {
                        Ok((_, found)) => found,
                        // The base is no record the core reads a field of.
                        Err(CoreError::Malformed) => {
                            self.observe(&ty);
                            return Ok(self.taken(Class4::One));
                        }
                        Err(other) => return Err(other),
                    }
                }
                Elim::Match(..) => return Ok(self.taken(Class4::One)),
            };
        }
        let ended = force_at(self.cx, ty, rec)?;
        if matches!(ended, Value::Flex(..)) {
            self.taint();
        }
        self.observe_unsorted(&ended);
        Ok(match ended {
            Value::Sort(_, SortClass::Zero) => Sym::zero(),
            Value::Sort(_, SortClass::One) => Sym::constant(Class4::One),
            Value::Sort(_, SortClass::Many) => Sym::constant(Class4::Many),
            Value::Sort(_, SortClass::Tracked) => Sym::constant(Class4::Tracked),
            _ => self.taken(Class4::One),
        })
    }

    /// A parameter of the former being computed. Its sort may already say
    /// its class: every argument of `0 Type` is `0` and every one of `* Type`
    /// is `*` (rule 2 of `lang.md` 1.3). Under `1 Type`, `tracked Type` or
    /// bare `Type` the class is the argument's.
    fn parameter(&mut self, level: Lvl, index: u32, rec: u32) -> Result<Sym, CoreError> {
        let Some(ty) = self.type_of(level) else {
            return Ok(Sym::param(index));
        };
        match force_at(self.cx, ty, rec)? {
            Value::Sort(_, SortClass::Zero) => Ok(Sym::zero()),
            Value::Sort(_, SortClass::Many) => Ok(Sym::constant(Class4::Many)),
            Value::Flex(..) => {
                self.taint();
                Ok(Sym::param(index))
            }
            _ => Ok(Sym::param(index)),
        }
    }

    /// A global applied to what the spine holds: `Str` by its
    /// rule, a declared former by its sort, a definition that does not
    /// unfold as `1`.
    fn global(&mut self, id: GlobalId, spine: &Spine<'r>, rec: u32) -> Result<Sym, CoreError> {
        let builtins = self.cx.signature().builtins();
        if builtins.global(Known::EffectsStr) == Some(id) {
            return Ok(Sym::constant(Class4::Many));
        }
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        if crate::watch::has_body(id, decl.body) {
            // A definition that never unfolds is a call that does not reduce.
            let declared = self.declared(id, spine, rec)?;
            return Ok(declared.unwrap_or_else(|| self.taken(Class4::One)));
        }
        if decl.kind == GlobalKind::Def {
            // A definition declared ahead of its body: once the body comes it
            // unfolds to a type of its own class.
            self.taint();
        }
        let ty = eval_at(self.cx, &Env::empty(), decl.ty, rec)?;
        self.ending_sort(ty, spine, rec)
    }

    /// The class of the sort that ends `ty` once it is applied to what the
    /// spine holds: `* Type` gives `*`, `tracked Type` counts as `tracked`,
    /// bare `Type` gives an unknown class.
    /// A head whose type ends in no sort there is no type, and is `1`.
    fn ending_sort(
        &mut self,
        ty: Value<'r>,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<Sym, CoreError> {
        let mut current = force_at(self.cx, ty, rec)?;
        for elim in spine {
            let Elim::App(args) = elim else {
                return Ok(self.taken(Class4::One));
            };
            let Value::Pi(closure, _) = &current else {
                if matches!(current, Value::Flex(..)) {
                    self.taint();
                }
                self.observe(&current);
                return Ok(self.taken(Class4::One));
            };
            let result = close_body(self.cx, closure, args, rec)?;
            current = force_at(self.cx, result, rec)?;
        }
        if matches!(current, Value::Flex(..)) {
            self.taint();
        }
        self.observe_unsorted(&current);
        Ok(match current {
            Value::Sort(_, SortClass::Any) => self.taken(Class4::Unknown),
            Value::Sort(_, SortClass::Zero) => Sym::zero(),
            Value::Sort(_, SortClass::One) => Sym::constant(Class4::One),
            Value::Sort(_, SortClass::Many) => Sym::constant(Class4::Many),
            Value::Sort(_, SortClass::Tracked) => Sym::constant(Class4::Tracked),
            _ => self.taken(Class4::One),
        })
    }

    /// The class of a call of a definition that does not reduce: the class
    /// of the sort its definition declares, as an application of a variable
    /// has (rule 2 of `lang.md` 1.3). `0 Type` and `* Type` say the class;
    /// `1 Type`, `tracked Type` and bare `Type` say what it counts as, which
    /// is not known. `None` when the declared type ends in no sort there.
    fn declared(
        &mut self,
        id: GlobalId,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<Option<Sym>, CoreError> {
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let ty = eval_at(self.cx, &Env::empty(), decl.ty, rec)?;
        let mut current = force_at(self.cx, ty, rec)?;
        for elim in spine {
            let (Elim::App(args), Value::Pi(closure, _)) = (elim, &current) else {
                self.observe(&current);
                return Ok(None);
            };
            let result = close_body(self.cx, closure, args, rec)?;
            current = force_at(self.cx, result, rec)?;
        }
        self.observe_unsorted(&current);
        Ok(match current {
            Value::Sort(_, SortClass::Any) => Some(self.taken(Class4::Unknown)),
            Value::Sort(_, SortClass::Zero) => Some(Sym::zero()),
            Value::Sort(_, SortClass::Many) => Some(Sym::constant(Class4::Many)),
            Value::Sort(_, SortClass::One) => Some(self.taken(Class4::One)),
            Value::Sort(_, SortClass::Tracked) => Some(self.taken(Class4::Tracked)),
            Value::Flex(..) => {
                self.taint();
                None
            }
            _ => None,
        })
    }

    /// The class of a `match` that does not reduce: the class its branches
    /// share, and where they differ a class that is not known, which counts
    /// as `1` (rule 2 of `lang.md` 1.3). A branch that is the same `match`
    /// again is read at the class the others share, so it adds nothing.
    fn branches(&mut self, id: MatchId, env: &Env<'r>, rec: u32) -> Result<Sym, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let mut shared: Option<Sym> = None;
        let mut differ = false;
        self.matches.push(id);
        let bodies = branch_bodies(self.cx, self.level(), id, env, next);
        let mut failed = None;
        for body in bodies? {
            let opened = body.under.len();
            self.inner.extend(body.under.iter().map(|_| None));
            let found = match self.is_open_match(&body.value, next) {
                Ok(true) => Ok(None),
                // A branch is read as it stands: whether the `match` waits on
                // a parameter, and is read again at the instance, is asked
                // of what it takes apart ([`Walk::stuck`]).
                Ok(false) => self.class(body.value, next).map(|class| {
                    Some(Sym {
                        open: false,
                        ..class
                    })
                }),
                Err(error) => Err(error),
            };
            self.close(opened);
            // Two branches that wait on a variable a summary stands for may
            // share a class at one value and not at another.
            if self.summary
                && let Ok(Some(class)) = &found
                && !class.is_constant()
            {
                self.observed = true;
            }
            match found {
                Ok(None) => {}
                Ok(Some(class)) => match &shared {
                    Some(other) if *other != class => differ = true,
                    Some(_) => {}
                    None => shared = Some(class),
                },
                Err(error) => {
                    failed = Some(error);
                    break;
                }
            }
        }
        self.matches.pop();
        if let Some(error) = failed {
            return Err(error);
        }
        Ok(match shared {
            Some(class) if !differ => class,
            _ => self.taken(Class4::Unknown),
        })
    }

    /// Whether a type is, once forced, one of the `match`es whose branches
    /// the walk is reading.
    fn is_open_match(&self, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
        Ok(match force_at(self.cx, *ty, rec)? {
            Value::Rigid(_, spine) => matches!(
                spine.last(),
                Some(Elim::Match(id, _)) if self.matches.contains(id)
            ),
            _ => false,
        })
    }

    /// The first type a sort does not hold, in `ty` (rules 2 of `lang.md`
    /// 1.3 and 1.4). A `match` that does not reduce and is no call of a
    /// definition belongs to the sort when each of its branches does, so it
    /// is read branch by branch, and what is given is the branch. `under`
    /// are the names of the variables the walk opened to reach `ty`, and
    /// `term` the branch it is the body of.
    fn misfit(
        &mut self,
        ty: Value<'r>,
        sort: SortClass,
        under: &[Name],
        term: Option<TermId>,
        rec: u32,
    ) -> Result<Option<Misfit<'r>>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let glued = force_at_with(self.cx, ty, rec, Unfolding::No)?;
        let call = a_call(&glued).is_some();
        let forced = force_at(self.cx, glued, rec)?;
        let (id, env) = match &forced {
            Value::Rigid(_, spine) if !call => match spine.last() {
                Some(Elim::Match(id, env)) => (*id, *env),
                _ => return self.whole_misfit(ty, sort, under, term, rec),
            },
            _ => return self.whole_misfit(ty, sort, under, term, rec),
        };
        self.matches.push(id);
        let bodies = branch_bodies(self.cx, self.level(), id, &env, next);
        let mut found = Ok(None);
        for body in bodies? {
            let mut names = under.to_vec();
            names.extend(body.under.iter().copied());
            let opened = body.under.len();
            self.inner.extend(body.under.iter().map(|_| None));
            found = match self.is_open_match(&body.value, next) {
                Ok(true) => Ok(None),
                Ok(false) => self.misfit(body.value, sort, &names, Some(body.term), next),
                Err(error) => Err(error),
            };
            self.close(opened);
            if !matches!(found, Ok(None)) {
                break;
            }
        }
        self.matches.pop();
        found
    }

    /// The type itself as what a sort does not hold, by its class.
    fn whole_misfit(
        &mut self,
        ty: Value<'r>,
        sort: SortClass,
        under: &[Name],
        term: Option<TermId>,
        rec: u32,
    ) -> Result<Option<Misfit<'r>>, CoreError> {
        let class = self.class(ty, rec)?.base;
        if fits(class, sort) {
            return Ok(None);
        }
        Ok(Some(Misfit {
            ty,
            class,
            under: under.to_vec(),
            term,
        }))
    }

    /// Opens a telescope over fresh variables, with the type of each in
    /// scope for the ones after it, and gives the variables. The caller
    /// closes as many as it got.
    fn open(&mut self, closure: &Closure<'r>, rec: u32) -> Result<Vec<Value<'r>>, CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut env = closure.env;
        let mut fresh = Vec::with_capacity(binders.len());
        for binder in &binders {
            let ty = match eval_at(self.cx, &env, binder.ty, rec) {
                Ok(ty) => ty,
                Err(error) => {
                    self.close(fresh.len());
                    return Err(error);
                }
            };
            let var = Value::var(self.level());
            env = env.push(self.cx.region(), var);
            fresh.push(var);
            self.inner.push(Some(ty));
        }
        Ok(fresh)
    }

    /// Drops the types of the last `opened` variables.
    fn close(&mut self, opened: usize) {
        let keep = self.inner.len().saturating_sub(opened);
        self.inner.truncate(keep);
    }
}

/// The body of one branch of a `match` under fresh variables.
pub(crate) struct Body<'r> {
    pub(crate) value: Value<'r>,
    /// The names of the variables the branch binds, the outermost first.
    pub(crate) under: Vec<Name>,
    /// The body as the `match` holds it.
    pub(crate) term: TermId,
}

/// The body of each branch of a `match`, and of its catch-all, each under
/// fresh variables for the fields of its constructor and then for its
/// hypotheses (`lang.md` 2.6), the first at `level`.
///
/// # Cost
///
/// One [`eval_at`] of the body of each branch, and of the catch-all, under the
/// environment of the `match` extended with fresh variables; the telescope of
/// the fields of each constructor is read once. Allocates a vector of the
/// branches.
///
/// # Called by
///
/// `crate::walk::Walk::branches`, [`Walk::branches`].
pub(crate) fn branch_bodies<'r>(
    cx: &Cx<'r>,
    level: Lvl,
    id: MatchId,
    env: &Env<'r>,
    rec: u32,
) -> Result<Vec<Body<'r>>, CoreError> {
    let data = cx.store().match_data(id).ok_or(CoreError::BadId)?;
    let branches: Vec<BranchData> = cx.store().branches(data.branches).to_vec();
    let mut found = Vec::with_capacity(branches.len().saturating_add(1));
    for branch in branches {
        let mut under: Vec<Name> = match branch.ctor {
            Some(ctor) => {
                let decl = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
                let fields = cx.store().telescope(decl.fields);
                let fields = fields.ok_or(CoreError::BadId)?;
                fields.iter().map(|binder| binder.name).collect()
            }
            None => cx.store().names(branch.names).to_vec(),
        };
        let mut level = level.0;
        let mut fresh = Vec::with_capacity(under.len());
        for _ in &under {
            fresh.push(Value::var(Lvl(level)));
            level = level.saturating_add(1);
        }
        let mut inner = env.extend(cx.region(), fresh.iter().cloned());
        let hypotheses = cx.store().telescope(branch.hypotheses);
        for binder in hypotheses.ok_or(CoreError::BadId)? {
            inner = inner.push(cx.region(), Value::var(Lvl(level)));
            level = level.saturating_add(1);
            under.push(binder.name);
        }
        found.push(Body {
            value: eval_at(cx, &inner, branch.body, rec)?,
            under,
            term: branch.body,
        });
    }
    // A catch-all stands under no binder.
    if let Some(body) = data.default {
        found.push(Body {
            value: eval_at(cx, env, body, rec)?,
            under: Vec::new(),
            term: body,
        });
    }
    Ok(found)
}

/// The definition a glued value is a call of, with its arguments, when
/// nothing but arguments waits on it.
fn a_call<'r>(glued: &Value<'r>) -> Option<(GlobalId, Spine<'r>)> {
    match glued {
        Value::Unfold(UnfoldHead::Global(id), spine, _)
            if spine.iter().all(|elim| matches!(elim, Elim::App(_))) =>
        {
            Some((*id, *spine))
        }
        _ => None,
    }
}

/// Whether what a call unfolded to did not reduce: it waits on a `match`,
/// or on a loop, a decided hole, a memory operation or a bound call, none
/// of which is a type.
fn does_not_reduce<'r>(forced: &Value<'r>) -> bool {
    match forced {
        Value::Rigid(head, spine) => {
            matches!(spine.last(), Some(Elim::Match(..)))
                || matches!(head, Head::Fix(..) | Head::Decided(_) | Head::Bound(..))
        }
        _ => false,
    }
}

/// The level of a variable with nothing applied to it, the one form the rules
/// of `lang.md` 2.6 solve.
fn variable<'r>(value: &Value<'r>) -> Option<Lvl> {
    match value {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => Some(*level),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_is_the_largest_class_and_an_unknown_one_comes_next() {
        use Class4::{Many, One, Tracked, Unknown, Zero};
        assert_eq!(Zero.join(Many), Many);
        assert_eq!(Many.join(Unknown), Unknown);
        assert_eq!(Unknown.join(One), One);
        assert_eq!(Zero.join(Zero), Zero);
        let all = [Zero, One, Many, Tracked, Unknown];
        for class in all {
            assert_eq!(class.join(class), class);
            assert_eq!(class.join(Zero), class);
            assert_eq!(class.join(One), One);
            for other in all {
                assert_eq!(class.join(other), other.join(class));
            }
        }
        // A token beside bytes, or beside what counts as `1`, is used once
        // and in the program.
        assert_eq!(Tracked.join(Many), One);
        assert_eq!(Tracked.join(Unknown), One);
    }

    /// The join of two classes that are known is the join of their answers.
    #[test]
    fn the_join_of_known_classes_is_the_join_of_their_answers() {
        for left in [Class::Zero, Class::One, Class::Many, Class::Tracked] {
            for right in [Class::Zero, Class::One, Class::Many, Class::Tracked] {
                let joined = Class4::from(left).join(Class4::from(right));
                assert_eq!(joined, Class4::from(left.join(right)), "{left:?} {right:?}");
            }
        }
    }

    #[test]
    fn an_unknown_class_counts_as_one() {
        assert_eq!(Class4::Unknown.counts_as(), Class::One);
        assert_eq!(Class4::Zero.counts_as(), Class::Zero);
        assert_eq!(Class4::Many.counts_as(), Class::Many);
        assert_eq!(Class4::One.counts_as(), Class::One);
        assert_eq!(Class4::Tracked.counts_as(), Class::Tracked);
    }

    #[test]
    fn a_class_on_type_selects_the_types_of_that_class() {
        use Class4::{Many, One, Tracked, Unknown, Zero};
        for class in [Zero, One, Many, Tracked, Unknown] {
            assert!(fits(class, SortClass::Any));
        }
        assert!(fits(Zero, SortClass::Zero));
        assert!(!fits(Many, SortClass::Zero));
        // A copyable value may be used once.
        assert!(fits(Many, SortClass::One));
        assert!(fits(One, SortClass::One));
        assert!(fits(Unknown, SortClass::One));
        assert!(!fits(Zero, SortClass::One));
        assert!(fits(Many, SortClass::Many));
        assert!(!fits(One, SortClass::Many));
        assert!(!fits(Unknown, SortClass::Many));
        // A token is in none of the sorts of what is in the program, and
        // `tracked Type` holds what is not: tokens and facts.
        assert!(!fits(Tracked, SortClass::Zero));
        assert!(!fits(Tracked, SortClass::One));
        assert!(!fits(Tracked, SortClass::Many));
        assert!(fits(Tracked, SortClass::Tracked));
        assert!(fits(Zero, SortClass::Tracked));
        assert!(!fits(One, SortClass::Tracked));
        assert!(!fits(Many, SortClass::Tracked));
        assert!(!fits(Unknown, SortClass::Tracked));
    }

    #[test]
    fn a_tag_puts_a_token_in_the_program_and_changes_nothing_else() {
        assert_eq!(
            Sym::constant(Class4::Tracked).tag(),
            Sym::constant(Class4::One)
        );
        for class in [Class4::Zero, Class4::Many, Class4::One, Class4::Unknown] {
            assert_eq!(Sym::constant(class).tag(), Sym::constant(class));
        }
        assert_eq!(
            Sym::param(0).tag().formula(),
            ClassFormula::Tag(Box::new(ClassFormula::Param(0)))
        );
        // Beside bytes the tag adds nothing.
        assert_eq!(
            Sym::param(0)
                .tag()
                .join(Sym::constant(Class4::Many))
                .formula(),
            ClassFormula::Max(vec![
                ClassFormula::Constant(Class::Many),
                ClassFormula::Param(0)
            ])
        );
    }

    #[test]
    fn a_binder_used_once_makes_a_function_run() {
        let many = Sym::constant(Class4::Many);
        assert_eq!(Sym::constant(Class4::Tracked).takes(), many);
        assert_eq!(Sym::constant(Class4::One).takes(), many);
        assert_eq!(Sym::constant(Class4::Many).takes(), Sym::zero());
        assert_eq!(Sym::constant(Class4::Zero).takes(), Sym::zero());
        // A class that is not known is not declared used once.
        assert_eq!(Sym::constant(Class4::Unknown).takes(), Sym::zero());
        assert_eq!(
            Sym::param(1).takes().formula(),
            ClassFormula::Takes(Box::new(ClassFormula::Param(1)))
        );
    }

    #[test]
    fn a_function_that_gives_a_token_runs() {
        assert_eq!(
            Sym::constant(Class4::Tracked).runs(),
            Sym::constant(Class4::Many)
        );
        assert_eq!(Sym::zero().runs(), Sym::zero());
    }

    #[test]
    fn a_formula_waits_only_on_parameters_below_one() {
        let sym = Sym::param(1).join(Sym::param(0));
        assert_eq!(
            sym.formula(),
            ClassFormula::Max(vec![ClassFormula::Param(0), ClassFormula::Param(1)])
        );
        let owned = sym.join(Sym::constant(Class4::One));
        assert_eq!(owned.formula(), ClassFormula::Constant(Class::One));
        assert_eq!(
            Sym::constant(Class4::Unknown).formula(),
            ClassFormula::Constant(Class::One)
        );
        assert_eq!(Sym::zero().formula(), ClassFormula::Constant(Class::Zero));
    }
}
