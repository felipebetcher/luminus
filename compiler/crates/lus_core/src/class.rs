//! The class of a type: `free`, `linear`, `tracked` or `ghost` (`lang.md` 1.1). A class
//! is two answers, whether a value of the type is in the program and whether
//! it is used once. A variable has the class of its type, so every pass that
//! counts asks here, on the type as it stands at the use.
//!
//! The rules, on a type in weak head normal form (rule 2 of `lang.md` 1.3):
//!
//! - A sort is `ghost`: a type never exists at runtime.
//! - A function type is `ghost` when it is written `ghost function` or `tracked
//!   function`, and otherwise `ghost` when its result is of class `ghost` or a sort and no binder is declared used once,
//!   and `free` when it is not: a function value that runs is a code address
//!   (`lang.md` 1.2).
//! - A tuple type is the class written in front of it, or the class its
//!   fields give: used once when a field is, in the program when a field is.
//!   A field written `tracked` whose type is of class `ghost` where the type
//!   stands holds a fact, and adds nothing (`lang.md` 1.2).
//! - A type former applied to its arguments is its declared class, or the
//!   structural fixed point over its constructors with the parameters
//!   replaced by the arguments. One that is used once and has more than one
//!   constructor whose result types unify needs a tag, and is in the program
//!   for it (`lang.md` 2.4).
//! - A variable, or a declared former, applied or not, is the class of the
//!   sort that ends its type: unknown for bare `Type`.
//! - `Text` is `free`.
//! - A call of a definition that does not reduce is the class of the sort
//!   its definition declares, and that comes before the `match` it unfolds
//!   to.
//! - A `match` that does not reduce is the class its branches share, and
//!   not known where they differ.
//! - Any other projection that does not reduce is `linear`: what is not known is
//!   treated as owned.
//!
//! A whole has both answers of its parts, so `linear` is above every class and
//! `ghost` below every class, and `free` with `tracked` gives `linear`. An unknown class
//! counts as `linear` wherever a count is made.
//!
//! Whether a function runs is asked of what is known (`lang.md` 1.2): a
//! binder is declared used once when its mark says so, or when its type is
//! of class `linear` or `tracked` with no variable deciding it. [`known_class_of`]
//! is the class read that way: a variable, and anything else whose class is
//! only taken to be `linear`, adds nothing there.
//!
//! A value held `tracked` reads a `ghost type` among its fields as what the
//! fields of that type give: the mark before `type` only states the class of
//! a binder with nothing written (`lang.md` 2.4). [`class_held_tracked`] is
//! the class read that way.
//!
//! The structural class of a type former is computed once, with the
//! parameters as unknowns, and kept in the signature as a [`ClassFormula`]:
//! a small expression over the classes of the arguments. The computation is
//! a fixed point: every former being computed starts at `ghost` and is raised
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

use std::collections::BTreeMap;

use crate::check::typing::field_type_at;
use crate::count;
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, Unfolding, close_body, eval_at, force_at, force_at_with};
use crate::ids::{Class, CtorId, GlobalId, Lvl, MatchId, Name, TermId, TypeConId};
use crate::library::Known;
use crate::nat::BigUint;
use crate::signature::GlobalKind;
use crate::term::{Binder, BranchData, PiClass, SortClass, Term, Written};
use crate::value::{Closure, Elim, Env, FormValue, Head, Spine, UnfoldHead, Value};

/// The class of a type, or `Unknown` when nothing says it: a variable whose
/// type ends in bare `Type`, or a type that is still an unknown of the
/// elaborator.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Class4 {
    /// `ghost`.
    Zero,
    /// `linear`.
    One,
    /// `free`.
    Many,
    /// `tracked`.
    Tracked,
    /// Not known here. It counts as `linear`.
    Unknown,
}

impl Class4 {
    /// The class a count is made at: an unknown class counts as `linear`, since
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

    /// The class of a whole that holds both, answer by answer. `linear` is above
    /// every class. A token beside bytes, or beside a part of unknown class,
    /// which counts as `linear`, is `linear`. An unknown class, which may be `linear`, is
    /// above `free`, and `ghost` adds nothing.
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
    /// `linear` when the inner formula is `tracked`, and its class otherwise: what
    /// a part that needs a tag adds to the type that holds it (`lang.md`
    /// 2.4).
    Tag(Box<ClassFormula>),
    /// `free` when the inner formula is a class that makes a function run, and
    /// `ghost` otherwise: the class of a function type with a fact for a result
    /// and a binder of that class (`lang.md` 1.2).
    Takes(Box<ClassFormula>),
    /// `ghost` when the inner formula is `ghost` and `free` otherwise: the class of a
    /// function type whose result waits on a parameter.
    Runs(Box<ClassFormula>),
    /// `free` when the argument at this parameter, a length, is the closed number
    /// `ghost`, and the class of the inner formula otherwise: the class of `[T; n]`
    /// (`lang.md` 2.10), which holds nothing when `n` is `ghost`.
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
/// (rule 2 of `lang.md` 1.3). `Type` holds every type, `ghost Type` the types of
/// class `ghost`, `linear Type` those of class `linear` or `free`, the types in the program,
/// `tracked Type` those of class `tracked` or `ghost`, the types that are not,
/// and `free Type` those of class `free`. An unknown class is taken as `linear`: it is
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
        // A claim is of class `ghost`; that it is a claim is asked apart
        // ([`is_claim`]), since a class does not say it.
        SortClass::Prop => class == Class4::Zero,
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
/// function type opens its binders and reads the result once, and each
/// binder's type once when the result does not settle the class. A tuple type
/// reads each field once. A type former reads its [`ClassFormula`], kept in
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

/// Whether the former `id` at the arguments `arguments`, under `locals`, needs a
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

/// Whether a type that stands under `locals` is a claim (rule 4 of
/// `lang.md` 1.3): a `proposition type`, `Equal` among them, a call of a former or a variable
/// whose type ends in `proposition Type`, a projection to a field whose type ends
/// so, a function type whose result is a claim, a tuple of claims, and a
/// `match` that does not reduce whose branches are claims. A cast of a type
/// is the type it casts. A type whose head is not known yet is no claim.
///
/// # Cost
///
/// One walk down the head of the type: a function type opens its binders
/// and reads its result, a tuple type reads each field, a `match` reads
/// each branch body, a variable or a global evaluates its type and follows
/// its spine.
///
/// # Mirrors
///
/// `lus_kernel::claims::is_claim` asks the same of a type from `lang.md`
/// alone.
pub fn is_claim<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
) -> Result<bool, CoreError> {
    let mut walk = Walk::new(cx, locals, None);
    walk.claim(*ty, 0)
}

/// Whether a type is a claim by its head as written, with no definition
/// unfolded: a former declared a proposition, `Equal` among them, or a call
/// of a definition whose type ends in `proposition Type` (rule 4 of
/// `lang.md` 1.3). For a reader that must not compute the type, as the
/// evaluation of a cast. A claim it does not see is no claim to it.
///
/// # Cost
///
/// One force of the type with nothing unfolded, and for a call the type of
/// its head read through its spine.
pub fn is_claim_by_head<'r>(cx: &Cx<'r>, ty: &Value<'r>) -> Result<bool, CoreError> {
    let glued = force_at_with(cx, *ty, 0, Unfolding::No)?;
    if let Value::TypeCon(id, _, ..) = glued {
        return Ok(cx.signature().type_con(id).ok_or(CoreError::BadId)?.claim);
    }
    let Some((id, spine)) = a_call(&glued) else {
        return Ok(false);
    };
    let mut walk = Walk::new(cx, Locals::closed_in(cx), None);
    Ok(
        walk.sort_ending(Head::Global(id, crate::region::Thin::empty()), &spine, 0)?
            == Some(SortClass::Prop),
    )
}

/// Whether a closed type is the type of a lemma: past its function types it
/// ends in a claim (`lang.md` 1.5). A type that is not read yet is no
/// lemma's.
///
/// # Cost
///
/// Evaluates the type, opens the binders of each function type it ends
/// through, and one [`Walk::claim`] of the end.
///
/// # Called by
///
/// `lus_elab::ctx::Ctx::declare_global`, `lus_elab::top::zonk_global_ty`.
pub fn lemma_by_type<'r>(cx: &Cx<'r>, ty: TermId) -> Result<bool, CoreError> {
    let mut walk = Walk::new(cx, Locals::closed_in(cx), None);
    let mut current = eval_at(cx, &Env::empty(), ty, 0)?;
    let mut opened = 0;
    let found = loop {
        match force_at(cx, current, 0) {
            Ok(Value::Pi(closure, _)) => {
                let fresh = match walk.open(&closure, 0) {
                    Ok(fresh) => fresh,
                    Err(error) => break Err(error),
                };
                opened += fresh.len();
                current = match close_body(cx, &closure, &fresh, 0) {
                    Ok(body) => body,
                    Err(error) => break Err(error),
                };
            }
            Ok(end) => break walk.claim(end, 0),
            Err(error) => break Err(error),
        }
    };
    walk.close(opened);
    found
}

/// Whether a proof of the claim `id` is taken apart wherever any value is
/// expected (rule 4 of `lang.md` 1.3), as Lean and Rocq eliminate a
/// singleton: the claim has at most one constructor, and each field of it is
/// a claim, or a value an index of the constructor's result fixes, whose type
/// does not name the claim. Any other claim is taken apart only where a claim
/// is expected, or where no constructor fits.
///
/// # Cost
///
/// For the one constructor, a look at its result indices, its fields opened
/// once over fresh variables, and one [`Walk::claim`] and one walk of the term
/// of each field type.
pub fn taken_apart_anywhere<'r>(cx: &Cx<'r>, id: TypeConId) -> Result<bool, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let ctor = match decl.ctors.as_slice() {
        [] => return Ok(true),
        [only] => *only,
        _ => return Ok(false),
    };
    let params = decl.own_params;
    let ctor_decl = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
    let fields = ctor_decl.own_fields;
    let binders = cx
        .store()
        .telescope(fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    // A field that an index of the result is, as written: its value is the
    // index, which the type of the proof says.
    let indices = cx.store().terms(ctor_decl.own_result_indices).to_vec();
    let fixed: Vec<bool> = (0..binders.len())
        .map(|place| {
            let ix = crate::count(binders.len().saturating_sub(place.saturating_add(1)));
            indices
                .iter()
                .any(|index| cx.store().term(*index) == Some(Term::Var(crate::ids::Ix(ix))))
        })
        .collect();
    for binder in &binders {
        if names_former(cx, binder.ty, id, 0)? {
            return Ok(false);
        }
    }
    let mut walk = Walk::new(cx, Locals::closed_in(cx), None);
    let opened = walk.open(
        &Closure {
            env: Env::empty(),
            telescope: params,
            body: binders.first().map_or(TermId::new(0), |binder| binder.ty),
        },
        0,
    )?;
    let env = Env::empty().extend(cx.region(), opened.iter().cloned());
    let mut count = opened.len();
    let fields_open = walk.open(
        &Closure {
            env,
            telescope: fields,
            body: TermId::new(0),
        },
        0,
    );
    let found = match fields_open {
        Ok(fresh) => {
            count += fresh.len();
            let first = walk.inner.len().saturating_sub(fresh.len());
            let types: Vec<Option<Value<'r>>> = walk.inner[first..].to_vec();
            let mut all = Ok(true);
            for (place, ty) in types.into_iter().enumerate() {
                if fixed.get(place).copied().unwrap_or(false) {
                    continue;
                }
                match ty.map(|ty| walk.claim(ty, 0)).unwrap_or(Ok(false)) {
                    Ok(true) => {}
                    other => {
                        all = other;
                        break;
                    }
                }
            }
            all
        }
        Err(error) => Err(error),
    };
    walk.close(count);
    found
}

/// Whether a term names the former `id`.
fn names_former<'r>(cx: &Cx<'r>, term: TermId, id: TypeConId, rec: u32) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    if matches!(node, crate::term::Term::TypeCon(found, _) if found == id) {
        return Ok(true);
    }
    for child in crate::children::children(cx.store(), cx.signature(), node)? {
        if names_former(cx, child.term, id, rec.saturating_add(1))? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The type of a value that does not compute, read off the type of its head
/// and through its spine: `None` where the head's type is not known, or the
/// spine holds a `match`.
///
/// # Cost
///
/// One evaluation of the head's type, and one step for each elimination of
/// the spine.
pub fn type_of_stuck<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    value: &Value<'r>,
) -> Result<Option<Value<'r>>, CoreError> {
    let (head, spine) = match force_at(cx, *value, 0)? {
        Value::Rigid(head, spine) => (head, spine),
        _ => return Ok(None),
    };
    let mut walk = Walk::new(cx, locals, None);
    walk.type_through(head, &spine, 0)
}

/// The one constructor of the `type` `id`, and whether the type has
/// indices: what eta reads a value of it as (`lang.md` 1.5). `None` for a
/// type of more or fewer constructors, and for a quotient, whose value only
/// a `match` reads (2.6). Conversion reads a record by eta where it has no
/// index (2.10); the row of `Equal` and the one value of a type of no field
/// read it whatever its indices.
///
/// # Cost
///
/// A look at the declaration.
pub fn only_constructor(cx: &Cx<'_>, id: TypeConId) -> Result<Option<(CtorId, bool)>, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let [only] = decl.ctors.as_slice() else {
        return Ok(None);
    };
    if crate::quotient::is_quotient(cx.signature(), id) {
        return Ok(None);
    }
    Ok(Some((
        *only,
        cx.store().telescope_len(decl.own_indices) != 0,
    )))
}

/// Whether the constructor `ctor` has no field.
fn fieldless(cx: &Cx<'_>, ctor: CtorId) -> Result<bool, CoreError> {
    let fields = cx
        .signature()
        .ctor(ctor)
        .ok_or(CoreError::BadId)?
        .own_fields;
    Ok(cx.store().telescope_len(fields) == 0)
}

/// Whether a type has exactly one value, the constructor or the tuple of no
/// field it names: a `type` of one constructor with no field, whatever its
/// indices, or a tuple type of no field. Eta makes any value of it that
/// value (`lang.md` 1.5).
///
/// # Cost
///
/// One force of the type, and for a `type` a look at its declaration.
pub fn one_value<'r>(cx: &Cx<'r>, ty: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
    Ok(match force_at(cx, *ty, 0)? {
        Value::TypeCon(id, args, ..) => {
            let Some((ctor, _)) = only_constructor(cx, id)? else {
                return Ok(None);
            };
            if !fieldless(cx, ctor)? {
                return Ok(None);
            }
            let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
            let params = cx.store().telescope_len(decl.own_params) as usize;
            Some(crate::make::ctor_value(
                cx,
                ctor,
                cx.region()
                    .run(args.iter().take(params).cloned().collect::<Vec<_>>()),
            ))
        }
        Value::TupleTy(closure, _) if cx.store().telescope_len(closure.telescope) == 0 => {
            Some(Value::Tuple(
                crate::value::Lazy::ready(cx.region(), Value::TupleTy(closure, None)),
                cx.region().run(Vec::new()),
            ))
        }
        _ => None,
    })
}

/// Whether a type is all there is of its values (`lang.md` 1.5): a claim,
/// a type of a declared former of `tracked Type` none of whose binders has
/// the sort `tracked Type`, a `type` of one constructor with no field, and
/// a tuple of such types. Two values of one such type are one value, and
/// conversion skips them where it reads their type.
///
/// # Cost
///
/// [`is_claim`], then one more walk down the head of the type.
pub fn all_there_is<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
) -> Result<bool, CoreError> {
    let mut walk = Walk::new(cx, locals, None);
    walk.singleton(*ty, 0)
}

/// The class of a type as far as it is known: what rule 2 of `lang.md` 1.3
/// gives with no variable deciding it. A type variable, whatever its sort, a
/// call that does not reduce and a type that is not found yet add nothing,
/// so `Thread(R)`, `Heap` and a `type` with such a field are known to be
/// used once, and a bare `T` is not. It is what "declared of class `linear` or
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
/// (`lang.md` 2.4). A `ghost type` states the class of a binder with nothing
/// written; a field is no such binder there, so the type has the class its
/// own fields give, at every depth: the tail of a `List(Entry)` held
/// `tracked` holds its tokens as the head does.
///
/// # Cost
///
/// The same walk as [`class_of`], reading each `ghost type` by its fields: the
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
/// evaluated and classified with [`class_of`] where it is not written `ghost`.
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
/// parameters of its former given by `arguments`, which stand under `locals`:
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
        return Ok(kept.clone());
    }
    structural(cx, id)
}

/// The structural class of a type former, whatever class it declares: what
/// the fields of its constructors give (`lang.md` 2.4). It is used once when
/// a field is and in the program when a field is, so it is `ghost` when no
/// constructor has a field of class `linear`, `tracked` or `free`. A field written
/// `ghost` adds nothing, one written `linear` adds `linear` and one written `tracked` adds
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
    let mut fixpoint = Fixpoint {
        held,
        known,
        ..Fixpoint::default()
    };
    fixpoint.guesses.insert(id, Sym::zero());
    // Every formula of the fixed point rests on what the whole of it read:
    // the formers its fields reach, their constructors and what the types
    // of the fields name.
    let (found, reads) = crate::read_set::capture(|| fixed_point(cx, &mut fixpoint));
    found?;
    // A formula that read an unknown of the elaborator, a global with no
    // body yet or an unset name may change with no change to the signature's
    // formers, so it is given but not kept.
    if !fixpoint.tainted {
        for (former, guess) in &fixpoint.guesses {
            let declared = cx.signature().type_con(*former).and_then(|decl| decl.class);
            match (held, known, declared) {
                (false, false, None) => {
                    cx.signature()
                        .keep_class_formula(*former, guess.formula(), reads);
                }
                (false, true, None) => {
                    cx.signature()
                        .keep_known_formula(*former, guess.formula(), reads);
                }
                (true, false, None | Some(Class::Zero)) => {
                    cx.signature()
                        .keep_held_formula(*former, guess.formula(), reads);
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

/// Raises the guesses of `fixpoint` until no field raises one.
fn fixed_point<'r>(cx: &Cx<'r>, fixpoint: &mut Fixpoint) -> Result<(), CoreError> {
    let mut rounds: u32 = 0;
    loop {
        rounds = rounds.saturating_add(1);
        if rounds >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        fixpoint.changed = false;
        let formers: Vec<TypeConId> = fixpoint.guesses.keys().copied().collect();
        for former in formers {
            let body = fields_class(cx, former, fixpoint)?;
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
            return Ok(());
        }
    }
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
        .telescope(decl.own_params)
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
            .and_then(|decl| cx.store().telescope(decl.own_fields))
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut pushed = 0;
        let class = walk.ctor_fields(ctor, &fields, env, &mut pushed);
        walk.close(pushed);
        found = found.join(class?);
    }
    Ok(found)
}

/// The places of some parameters of a former, a bit for each. A former may
/// have any number of parameters, so the set grows past one word; the first
/// 64 places are kept in place, since a set is made and dropped for every
/// type a field reads and nearly every former has fewer parameters.
///
/// # Invariants
///
/// `high` holds the places from 64 on, 64 to a word, and its last word is
/// not zero: two equal sets are equal field by field.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
struct Places {
    low: u64,
    high: Box<[u64]>,
}

impl Places {
    fn one(place: u32) -> Places {
        let mut places = Places::default();
        places.insert(place);
        places
    }

    fn is_empty(&self) -> bool {
        self.low == 0 && self.high.is_empty()
    }

    fn insert(&mut self, place: u32) {
        match place.checked_sub(64) {
            None => self.low |= 1 << place,
            Some(above) => {
                let word = above as usize / 64;
                if word >= self.high.len() {
                    let mut high = std::mem::take(&mut self.high).into_vec();
                    high.resize(word + 1, 0);
                    self.high = high.into_boxed_slice();
                }
                if let Some(bits) = self.high.get_mut(word) {
                    *bits |= 1 << (above % 64);
                }
            }
        }
    }

    /// Adds the places of `other`.
    #[inline]
    fn add(&mut self, other: &Places) {
        self.low |= other.low;
        if !other.high.is_empty() {
            self.add_high(&other.high);
        }
    }

    /// Adds places from 64 on: the rare side of [`Places::add`], kept apart
    /// so that the common one is a few instructions where it is used.
    #[cold]
    fn add_high(&mut self, other: &[u64]) {
        if other.len() > self.high.len() {
            let mut high = std::mem::take(&mut self.high).into_vec();
            high.resize(other.len(), 0);
            self.high = high.into_boxed_slice();
        }
        for (mine, theirs) in self.high.iter_mut().zip(other) {
            *mine |= *theirs;
        }
    }

    /// Takes out the places of `other`.
    #[inline]
    fn remove(&mut self, other: &Places) {
        self.low &= !other.low;
        if !self.high.is_empty() {
            self.remove_high(&other.high);
        }
    }

    /// Takes out places from 64 on, as [`Places::add_high`] adds them.
    #[cold]
    fn remove_high(&mut self, other: &[u64]) {
        for (mine, theirs) in self.high.iter_mut().zip(other) {
            *mine &= !*theirs;
        }
        let kept = self
            .high
            .iter()
            .rposition(|&bits| bits != 0)
            .map_or(0, |at| at + 1);
        if kept < self.high.len() {
            let mut high = std::mem::take(&mut self.high).into_vec();
            high.truncate(kept);
            self.high = high.into_boxed_slice();
        }
    }

    /// The places, the lowest first.
    fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        std::iter::once(self.low)
            .chain(self.high.iter().copied())
            .zip(0u32..)
            .flat_map(|(mut bits, word)| {
                std::iter::from_fn(move || {
                    if bits == 0 {
                        return None;
                    }
                    let at = bits.trailing_zeros();
                    bits &= bits - 1;
                    Some(word * 64 + at)
                })
            })
    }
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
    params: Places,
    tagged: Places,
    runs: Places,
    takes: Places,
    /// The class of the elements of an array whose length is the parameter at
    /// the key: `free` when that length is `0`, this class otherwise. Sorted by
    /// the key, with no key twice.
    arrays: Vec<(u32, Sym)>,
    /// The fields, by constructor and place, whose class is read at the
    /// instance ([`ClassFormula::Field`]). Sorted, with none twice.
    fields: Vec<(CtorId, u32)>,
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
            params: Places::default(),
            tagged: Places::default(),
            runs: Places::default(),
            takes: Places::default(),
            arrays: Vec::new(),
            fields: Vec::new(),
            open: false,
        }
    }

    /// True when it is the constant `base` and waits on nothing.
    fn is_constant(&self, base: Class4) -> bool {
        self.base == base
            && !self.open
            && self.params.is_empty()
            && self.tagged.is_empty()
            && self.runs.is_empty()
            && self.takes.is_empty()
            && self.arrays.is_empty()
            && self.fields.is_empty()
    }

    /// The class of `[T; n]` where `n` is the parameter at `length` and `elem`
    /// is the class of `T`.
    fn array(length: u32, elem: Sym) -> Sym {
        let mut sym = Sym::zero();
        sym.open = elem.open;
        sym.arrays.push((length, elem));
        sym
    }

    fn param(index: u32) -> Sym {
        Sym {
            params: Places::one(index),
            ..Sym::zero()
        }
    }

    /// The field at `place` of `ctor`, read at the instance.
    fn field(ctor: CtorId, place: u32) -> Sym {
        let mut sym = Sym::zero();
        sym.fields.push((ctor, place));
        sym
    }

    /// This class, marked as waiting on a parameter itself when `open` is.
    fn opened(mut self, open: bool) -> Sym {
        self.open |= open;
        self
    }

    fn join(mut self, other: Sym) -> Sym {
        self.base = self.base.join(other.base);
        self.params.add(&other.params);
        self.tagged.add(&other.tagged);
        self.runs.add(&other.runs);
        self.takes.add(&other.takes);
        self.open |= other.open;
        if !other.fields.is_empty() {
            self.fields.extend(other.fields);
            self.fields.sort_unstable();
            self.fields.dedup();
        }
        // Two arrays of one length are `free` at zero and the join of their
        // classes elsewhere.
        if !other.arrays.is_empty() {
            self.arrays = merge_arrays(std::mem::take(&mut self.arrays), other.arrays);
        }
        self.normal()
    }

    /// The class of a function type whose result has this class: `ghost` when
    /// the result is `ghost`, else `free`. What waits on a parameter waits on it
    /// through `Runs`, which is `ghost` or `free` and so is below `free`. A `Tag` is
    /// `ghost` only when what it holds is, and a `Takes` is `ghost` or `free` already.
    fn runs(self) -> Sym {
        if self.is_constant(Class4::Zero) {
            return self;
        }
        let open = self.open;
        if self.base != Class4::Zero || !self.arrays.is_empty() {
            // An array is `free` at length `0`.
            return Sym::constant(Class4::Many).opened(open);
        }
        let mut runs = self.runs;
        runs.add(&self.params);
        runs.add(&self.tagged);
        Sym {
            runs,
            takes: self.takes,
            open,
            ..Sym::zero()
        }
    }

    /// What a part of this class adds to a type that tells its constructors
    /// apart by a tag: `linear` where the class is `tracked`, since the tag is in
    /// the program, and the class itself elsewhere (`lang.md` 2.4). `Runs`
    /// and `Takes` are never `tracked`, and an array is tagged as
    /// its elements are.
    fn tag(mut self) -> Sym {
        if self.base == Class4::Tracked {
            return Sym::constant(Class4::One).opened(self.open);
        }
        let params = std::mem::take(&mut self.params);
        self.tagged.add(&params);
        for (_, elem) in &mut self.arrays {
            *elem = std::mem::replace(elem, Sym::zero()).tag();
        }
        self.normal()
    }

    /// The class of a function type with a fact for a result and a binder
    /// of this class: `free` when the binder is declared used once, which makes
    /// the function run, and `ghost` when it is not (`lang.md` 1.2). A binder
    /// declared `linear` or `tracked` is. A class that is not known is not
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
        found.takes.add(&self.tagged);
        // An array of no element is `free`, which takes nothing; at any other
        // length it is its elements. Reading it as its elements at every
        // length can only say that a function runs where it does not.
        for (_, elem) in self.arrays {
            found = found.join(elem.takes());
        }
        found
    }

    /// Drops what cannot raise the class: everything under `linear`, which is
    /// above every class; a `Runs` or a `Takes` under `free` or under an unknown
    /// class, both at least `free`; the tag of a parameter there too, since
    /// what is in the program needs none; the own class of a parameter whose
    /// tag is there; and a `Runs` of such a parameter, which is `free` only
    /// where the tag is in the program. A class that waits on a parameter
    /// itself stays marked so under `linear`: the `linear` may be what that part only
    /// counts as.
    fn normal(mut self) -> Sym {
        if self.base == Class4::One {
            return Sym::constant(Class4::One).opened(self.open);
        }
        if matches!(self.base, Class4::Many | Class4::Unknown) {
            self.runs = Places::default();
            self.takes = Places::default();
            let tagged = std::mem::take(&mut self.tagged);
            self.params.add(&tagged);
        }
        self.params.remove(&self.tagged);
        self.runs.remove(&self.tagged);
        self
    }

    /// The formula this stands for. A field of unknown class counts as `linear`.
    fn formula(&self) -> ClassFormula {
        let base = self.base.counts_as();
        if base == Class::One {
            return ClassFormula::Constant(Class::One);
        }
        let mut parts = Vec::new();
        if base != Class::Zero {
            parts.push(ClassFormula::Constant(base));
        }
        let param = |index: u32| Box::new(ClassFormula::Param(index));
        parts.extend(self.params.iter().map(ClassFormula::Param));
        parts.extend(
            self.tagged
                .iter()
                .map(|index| ClassFormula::Tag(param(index))),
        );
        parts.extend(
            self.runs
                .iter()
                .map(|index| ClassFormula::Runs(param(index))),
        );
        parts.extend(
            self.takes
                .iter()
                .map(|index| ClassFormula::Takes(param(index))),
        );
        parts.extend(
            self.arrays
                .iter()
                .map(|(length, elem)| ClassFormula::NonEmpty(*length, Box::new(elem.formula()))),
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

/// The arrays of two classes, by length: one length in both is the join of
/// the two classes of its elements. Both are sorted by length, and so is
/// what comes out.
fn merge_arrays(mine: Vec<(u32, Sym)>, theirs: Vec<(u32, Sym)>) -> Vec<(u32, Sym)> {
    let mut merged = Vec::with_capacity(mine.len() + theirs.len());
    let mut theirs = theirs.into_iter().peekable();
    for (length, elem) in mine {
        while let Some(pair) = theirs.next_if(|(other, _)| *other < length) {
            merged.push(pair);
        }
        let elem = match theirs.next_if(|(other, _)| *other == length) {
            Some((_, other)) => elem.join(other),
            None => elem,
        };
        merged.push((length, elem));
    }
    merged.extend(theirs);
    merged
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
    /// a `ghost type` is then the class its fields give (`lang.md` 2.4).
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
    /// starts at `ghost`.
    reading: Vec<(CtorId, u32)>,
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
        }
    }

    /// A class that is taken where nothing says it: `linear` for what does not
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
        if let Some(fixpoint) = self.fixpoint.as_deref_mut() {
            fixpoint.tainted = true;
        }
    }

    /// The parameter a variable stands for, when the walk computes the
    /// structural class of a former and the variable is one of its
    /// parameters.
    fn param_of(&self, level: Lvl) -> Option<u32> {
        let index = level.0.checked_sub(self.outer.depth())?;
        (self.fixpoint.is_some() && index < self.params).then_some(index)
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
        // the `match` it unfolds to.
        if let Some((id, spine)) = call
            && does_not_reduce(&forced)
            && let Some(found) = self.declared(id, &spine, next)?
        {
            return Ok(found);
        }
        match forced {
            Value::Sort(..) => Ok(Sym::zero()),
            Value::Pi(closure, class) => self.function(&closure, class, next),
            // A tuple type written `ghost` is read as a `ghost type` is.
            Value::TupleTy(closure, Some(Class::Zero)) if self.held => self.tuple(&closure, next),
            Value::TupleTy(_, Some(class)) => Ok(Sym::constant(class.into())),
            Value::TupleTy(closure, None) => self.tuple(&closure, next),
            Value::TypeCon(id, args, ..) => self.type_con(id, &args, next),
            Value::Rigid(head, spine) => self.stuck(head, &spine, next),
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
            // `[T; n]` is the class of `T`, and `free` when it holds nothing.
            // Inside the computation of a former, a length that is one of its
            // parameters is not known: the class waits on it, as it does on
            // the class of `T`.
            Value::Array(parts) => {
                let (elem, len) = &*parts;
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
                    _ => self.class(*elem, next),
                }
            }
        }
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
            Value::Pi(closure, class) => Ok(self
                .function(&closure, class, next)?
                .is_constant(Class4::Many)),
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
            Value::TypeCon(id, args, ..) => {
                if seen.contains(&id) {
                    return Ok(false);
                }
                let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                let params = self.cx.store().telescope_len(decl.own_params) as usize;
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
                        .and_then(|decl| self.cx.store().telescope(decl.own_fields))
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
    /// written `ghost` or `tracked` is not in the program, and holds none.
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

    /// A function type: its written kind, or `ghost` when its result is a sort,
    /// or is of class `ghost` and no binder is declared used once, and `free`
    /// otherwise (`lang.md` 1.2). A result that waits on a parameter of the
    /// former gives `Runs` of it, so that the function type is `ghost` at an
    /// instance where that parameter is `ghost`; a binder that waits on one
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
        let mut found = self.class(result, rec)?.runs();
        if found.is_constant(Class4::Many) {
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
    /// field written `ghost` adds nothing, one written `linear` adds `linear`, and one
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
    /// written `ghost` adds nothing, one written `linear` adds `linear`, and one written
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
    /// parameters given by `arguments` and each field before it a fresh variable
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
        let params = self.cx.store().telescope_len(former.own_params) as usize;
        // A former short of a parameter is no type yet.
        let Some(given) = args.get(..params) else {
            return Ok(Sym::constant(Class4::One));
        };
        let fields = self
            .cx
            .store()
            .telescope(decl.own_fields)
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
    /// type is of class `ghost` or `free` here. A mark is read at each instance:
    /// at `ghost` the field holds a fact, and at `free` it only mentions a value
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
        Ok(
            match found.is_constant(Class4::Zero) || found.is_constant(Class4::Many) {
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
            // A value held `tracked` reads a `ghost type` by its fields.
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
            Some(kept) => kept.clone(),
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
            || found.is_constant(Class4::Zero)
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
            if !ctor.own_result_indices.is_empty() {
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
        let params = self.cx.store().telescope_len(decl.own_params) as usize;
        // A former short of a parameter is no type yet.
        let Some(given) = args.get(..params) else {
            return Ok(true);
        };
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
        for _ in 0..self.cx.store().telescope_len(decl.own_fields) {
            env = env.push(self.cx.region(), Value::var(Lvl(*level)));
            *level = level.saturating_add(1);
        }
        let mut found = Vec::new();
        for index in self.cx.store().terms(decl.own_result_indices).to_vec() {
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
            Value::Ctor(id, args, ..) => {
                let mut held = Vec::with_capacity(args.len());
                for arg in args.iter() {
                    held.push(self.put_in(arg, made, next)?);
                }
                Ok(crate::make::ctor_value(
                    self.cx,
                    id,
                    self.cx.region().run(held),
                ))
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
                    _ => self.instance(inner, args, next),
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
        // that sort says; any other one is `linear`.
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
            Head::Global(id, ..) => self.global(id, spine, rec),
            Head::Fix(..) | Head::Decided(_) | Head::Bound(..) => Ok(self.taken(Class4::One)),
            // A cast of a type is the type it casts (`lang.md` 1.5).
            Head::Cast(cast) if spine.is_empty() => self.class(cast.value, rec),
            Head::Cast(_) => Ok(self.taken(Class4::One)),
            // A proof is no type.
            Head::Ap(_) => Ok(self.taken(Class4::One)),
            // The frame mark of a cell is a token: it is counted, and it is
            // not in the program (`lang.md` 2.10). No other form is a type.
            Head::Form(form) => match *form {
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
    /// step whose type is not read and a `match` are `linear`.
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
            Head::Global(id, ..) => {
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
                    _ => return Ok(self.taken(Class4::One)),
                },
                Elim::Proj(field, _) => {
                    let before = Spine::of(self.cx.region(), spine.get(..at).unwrap_or_default());
                    let base = Value::Rigid(head, before);
                    match field_type_at(self.cx, &base, &ty, *field, rec) {
                        Ok((_, found)) => found,
                        // The base is no record the core reads a field of.
                        Err(CoreError::Malformed) => return Ok(self.taken(Class4::One)),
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
        Ok(match ended {
            Value::Sort(_, SortClass::Zero | SortClass::Prop) => Sym::zero(),
            Value::Sort(_, SortClass::One) => Sym::constant(Class4::One),
            Value::Sort(_, SortClass::Many) => Sym::constant(Class4::Many),
            Value::Sort(_, SortClass::Tracked) => Sym::constant(Class4::Tracked),
            _ => self.taken(Class4::One),
        })
    }

    /// A parameter of the former being computed. Its sort may already say
    /// its class: every argument of `ghost Type` is `ghost` and every one of `free Type`
    /// is `free` (rule 2 of `lang.md` 1.3). Under `linear Type`, `tracked Type` or
    /// bare `Type` the class is the argument's.
    fn parameter(&mut self, level: Lvl, index: u32, rec: u32) -> Result<Sym, CoreError> {
        let Some(ty) = self.type_of(level) else {
            return Ok(Sym::param(index));
        };
        match force_at(self.cx, ty, rec)? {
            Value::Sort(_, SortClass::Zero | SortClass::Prop) => Ok(Sym::zero()),
            Value::Sort(_, SortClass::Many) => Ok(Sym::constant(Class4::Many)),
            Value::Flex(..) => {
                self.taint();
                Ok(Sym::param(index))
            }
            _ => Ok(Sym::param(index)),
        }
    }

    /// A global applied to what the spine holds: `Text` by its
    /// rule, a declared former by its sort, a definition that does not
    /// unfold as `linear`.
    fn global(&mut self, id: GlobalId, spine: &Spine<'r>, rec: u32) -> Result<Sym, CoreError> {
        let builtins = self.cx.signature().builtins();
        if builtins.global(Known::EffectsText) == Some(id) {
            return Ok(Sym::constant(Class4::Many));
        }
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        if decl.has_body() {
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
    /// spine holds: `free Type` gives `free`, `tracked Type` counts as `tracked`,
    /// bare `Type` gives an unknown class.
    /// A head whose type ends in no sort there is no type, and is `linear`.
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
                return Ok(self.taken(Class4::One));
            };
            let result = close_body(self.cx, closure, args, rec)?;
            current = force_at(self.cx, result, rec)?;
        }
        if matches!(current, Value::Flex(..)) {
            self.taint();
        }
        Ok(match current {
            Value::Sort(_, SortClass::Any) => self.taken(Class4::Unknown),
            Value::Sort(_, SortClass::Zero | SortClass::Prop) => Sym::zero(),
            Value::Sort(_, SortClass::One) => Sym::constant(Class4::One),
            Value::Sort(_, SortClass::Many) => Sym::constant(Class4::Many),
            Value::Sort(_, SortClass::Tracked) => Sym::constant(Class4::Tracked),
            _ => self.taken(Class4::One),
        })
    }

    /// The class of a call of a definition that does not reduce: the class
    /// of the sort its definition declares, as an application of a variable
    /// has (rule 2 of `lang.md` 1.3). `ghost Type` and `free Type` say the class;
    /// `linear Type`, `tracked Type` and bare `Type` say what it counts as, which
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
                return Ok(None);
            };
            let result = close_body(self.cx, closure, args, rec)?;
            current = force_at(self.cx, result, rec)?;
        }
        Ok(match current {
            Value::Sort(_, SortClass::Any) => Some(self.taken(Class4::Unknown)),
            Value::Sort(_, SortClass::Zero | SortClass::Prop) => Some(Sym::zero()),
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
    /// as `linear` (rule 2 of `lang.md` 1.3). A branch that is the same `match`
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

    /// [`is_claim`] of `ty`.
    fn claim(&mut self, ty: Value<'r>, rec: u32) -> Result<bool, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let glued = force_at_with(self.cx, ty, rec, Unfolding::No)?;
        // A call of a definition that declares `proposition Type` is a claim before
        // anything it unfolds to is read (rule 2 of `lang.md` 1.3).
        let declared = match a_call(&glued) {
            Some((id, spine)) => {
                self.sort_ending(Head::Global(id, crate::region::Thin::empty()), &spine, next)?
            }
            None => None,
        };
        if declared == Some(SortClass::Prop) {
            return Ok(true);
        }
        let forced = force_at(self.cx, glued, rec)?;
        // A call that unfolds to a `match` that does not reduce has the
        // class of the sort its definition declares, and not the class its
        // branches share (rule 2 of `lang.md` 1.3): one declared of another
        // sort is no claim, whatever its branches are.
        if declared.is_some()
            && let Value::Rigid(_, spine) = &forced
            && matches!(spine.last(), Some(Elim::Match(..)))
        {
            return Ok(false);
        }
        Ok(match forced {
            Value::TypeCon(id, _, ..) => {
                let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                decl.claim
            }
            Value::Pi(closure, _) => {
                let fresh = self.open(&closure, next)?;
                let found = close_body(self.cx, &closure, &fresh, next)
                    .and_then(|body| self.claim(body, next));
                self.close(fresh.len());
                found?
            }
            // A field at a time, each under the ones before: the first that
            // is no claim ends it, and the fields after it are not read.
            Value::TupleTy(closure, _) => {
                let binders = self
                    .cx
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                let mut env = closure.env;
                let mut opened = 0;
                let mut all = Ok(true);
                for binder in &binders {
                    let field = eval_at(self.cx, &env, binder.ty, next)
                        .and_then(|ty| self.claim(ty, next).map(|claim| (ty, claim)));
                    match field {
                        Ok((ty, true)) => {
                            let var = Value::var(self.level());
                            env = env.push(self.cx.region(), var);
                            self.inner.push(Some(ty));
                            opened += 1;
                        }
                        Ok((_, false)) => {
                            all = Ok(false);
                            break;
                        }
                        Err(error) => {
                            all = Err(error);
                            break;
                        }
                    }
                }
                self.close(opened);
                all?
            }
            Value::Rigid(head, spine) => match spine.last() {
                Some(Elim::Match(id, env)) => {
                    let (id, env) = (*id, *env);
                    self.claim_branches(id, &env, next)?
                }
                _ => match head {
                    Head::Cast(cast) if spine.is_empty() => self.claim(cast.value, next)?,
                    _ => self.sort_ending(head, &spine, next)? == Some(SortClass::Prop),
                },
            },
            _ => false,
        })
    }

    /// Whether every branch of a `match` that does not reduce is a claim. A
    /// branch that is the same `match` again adds nothing.
    fn claim_branches(&mut self, id: MatchId, env: &Env<'r>, rec: u32) -> Result<bool, CoreError> {
        self.matches.push(id);
        let bodies = branch_bodies(self.cx, self.level(), id, env, rec);
        let mut all = Ok(true);
        for body in bodies? {
            let opened = body.under.len();
            self.inner.extend(body.under.iter().map(|_| None));
            let found = match self.is_open_match(&body.value, rec) {
                Ok(true) => Ok(true),
                Ok(false) => self.claim(body.value, rec),
                Err(error) => Err(error),
            };
            self.close(opened);
            if !matches!(found, Ok(true)) {
                all = found;
                break;
            }
        }
        self.matches.pop();
        all
    }

    /// The sort the type of `head` ends in once the spine is applied and
    /// projected, where the walk reads it: `None` where the head has no type
    /// it knows, or the spine holds a `match`.
    fn sort_ending(
        &mut self,
        head: Head<'r>,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<Option<SortClass>, CoreError> {
        let Some(ty) = self.type_through(head, spine, rec)? else {
            return Ok(None);
        };
        Ok(match force_at(self.cx, ty, rec)? {
            Value::Sort(_, class) => Some(class),
            _ => None,
        })
    }

    /// The type of `head` once the spine is applied and projected, where
    /// the walk reads it: `None` where the head has no type it knows, or
    /// the spine holds a `match`.
    fn type_through(
        &mut self,
        head: Head<'r>,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let ty = match &head {
            Head::Var(level) => self.type_of(*level),
            Head::Global(id, ..) => {
                let decl = self.cx.signature().global(*id).ok_or(CoreError::BadId)?;
                Some(eval_at(self.cx, &Env::empty(), decl.ty, rec)?)
            }
            _ => None,
        };
        let Some(mut ty) = ty else {
            return Ok(None);
        };
        for (at, elim) in spine.iter().enumerate() {
            ty = match elim {
                Elim::Scope(_) | Elim::Match(..) => return Ok(None),
                // A call of other than every binder, as the decision of
                // `lang.md` 3.2 curries one, has no type read here.
                Elim::App(args) => match force_at(self.cx, ty, rec)? {
                    Value::Pi(closure, _)
                        if self.cx.store().telescope_len(closure.telescope) as usize
                            == args.len() =>
                    {
                        close_body(self.cx, &closure, args, rec)?
                    }
                    _ => return Ok(None),
                },
                Elim::Proj(field, _) => {
                    let before = Spine::of(self.cx.region(), spine.get(..at).unwrap_or_default());
                    let base = Value::Rigid(head, before);
                    match field_type_at(self.cx, &base, &ty, *field, rec) {
                        Ok((_, found)) => found,
                        Err(CoreError::Malformed) => return Ok(None),
                        Err(other) => return Err(other),
                    }
                }
            };
        }
        Ok(Some(ty))
    }

    /// [`all_there_is`] of `ty`.
    fn singleton(&mut self, ty: Value<'r>, rec: u32) -> Result<bool, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        if self.claim(ty, next)? {
            return Ok(true);
        }
        Ok(match force_at(self.cx, ty, rec)? {
            Value::TypeCon(id, _, ..) => match only_constructor(self.cx, id)? {
                Some((only, _)) => fieldless(self.cx, only)?,
                None => false,
            },
            Value::TupleTy(closure, _) => {
                let fresh = self.open(&closure, next)?;
                let opened = fresh.len();
                let first = self.inner.len().saturating_sub(opened);
                let types: Vec<Option<Value<'r>>> = self.inner[first..].to_vec();
                let mut all = Ok(true);
                for ty in types {
                    match ty.map(|ty| self.singleton(ty, next)).unwrap_or(Ok(false)) {
                        Ok(true) => {}
                        other => {
                            all = other;
                            break;
                        }
                    }
                }
                self.close(opened);
                all?
            }
            Value::Rigid(Head::Global(id, ..), spine) => self.token_former(id, &spine, next)?,
            _ => false,
        })
    }

    /// Whether a global applied to what `spine` holds is a type of a
    /// declared former of `tracked Type` none of whose binders has the sort
    /// `tracked Type`: a token whose type is all there is of it, as an
    /// `Access` is (`lang.md` 1.5).
    fn token_former(
        &mut self,
        id: GlobalId,
        spine: &Spine<'r>,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let decl = self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        if decl.body().is_some() || decl.kind == GlobalKind::Def {
            return Ok(false);
        }
        let mut ty = force_at(self.cx, eval_at(self.cx, &Env::empty(), decl.ty, rec)?, rec)?;
        for elim in spine {
            let (Elim::App(args), Value::Pi(closure, _)) = (elim, &ty) else {
                return Ok(false);
            };
            let opened = crate::eval::open_telescope(self.cx, closure, args, rec)?;
            for binder in &opened {
                if let Value::Sort(_, SortClass::Tracked) = force_at(self.cx, binder.ty, rec)? {
                    return Ok(false);
                }
            }
            ty = force_at(self.cx, close_body(self.cx, closure, args, rec)?, rec)?;
        }
        Ok(matches!(ty, Value::Sort(_, SortClass::Tracked)))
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
        // `proposition Type` holds the claims, which a class does not tell apart
        // from the other types of class `ghost` (rule 4 of `lang.md` 1.3).
        if fits(class, sort) && (sort != SortClass::Prop || self.claim(ty, rec)?) {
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
                let fields = cx.store().telescope(decl.own_fields);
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
        Value::Unfold(UnfoldHead::Global(id, ..), spine, _)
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
        // A token beside bytes, or beside what counts as `linear`, is used once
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

    #[test]
    fn a_set_of_places_holds_places_past_one_word() {
        let mut places = Places::one(3);
        places.insert(64);
        places.insert(200);
        assert_eq!(places.iter().collect::<Vec<_>>(), [3, 64, 200]);
        places.remove(&Places::one(200));
        let mut below = Places::one(64);
        below.add(&Places::one(3));
        assert_eq!(places, below);
        places.remove(&below);
        assert!(places.is_empty());
        assert_eq!(places, Places::default());
    }

    #[test]
    fn a_class_waits_on_a_parameter_past_the_first_word() {
        assert_eq!(
            Sym::param(70).join(Sym::param(1)).formula(),
            ClassFormula::Max(vec![ClassFormula::Param(1), ClassFormula::Param(70)])
        );
        // The tag of a parameter covers its own class, past the first word too.
        let tagged = Sym::param(70).tag();
        assert_eq!(tagged.clone().join(Sym::param(70)), tagged);
    }
}
