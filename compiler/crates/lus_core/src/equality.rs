//! The equality of `lang.md` 1.5: `Eq(a, b)` is a claim computed from the
//! type of its two sides once the head of that type is known.
//!
//! `Eq` stays the former of the prelude, applied to the type and the two
//! sides, and `.Refl` its constructor. What it computes to is asked where
//! it is needed, and never by evaluation: conversion asks it where an `Eq`
//! meets another form or another `Eq` it is not found equal to, and the
//! elaborator where a function, a tuple, a call or a field meets an `Eq`.
//! So a hypothesis `Eq(e, .C(fields))` stays an `Eq` wherever it is read.
//!
//! The rows, in the order they are tried, with `T` forced:
//!
//! - a claim: `Unit`;
//! - a function type `function (x: A) -> B`: `0 function (x: A) -> Eq(a(x),
//!   b(x))`, over the binders of `T` as they are written;
//! - `prop Type`, or any sort where both sides are claims: `(to: function
//!   (p: a) -> b, back: function (q: b) -> a)`;
//! - a tuple type: the tuple of the equalities of its fields, each field of
//!   a side its component where the side is written as a tuple and its
//!   projection otherwise;
//! - a `type`, both sides written with a constructor, a closed `Nat` as
//!   `.Zero` or `.Succ`: `Empty` for two constructors, and for one the tuple
//!   of the equalities of its fields; two closed numbers at once, `Unit`
//!   where they are one and `Empty` where not;
//! - `Type`, two sides of two different formers neither of which is a
//!   claim: `Empty`;
//! - two literals of an integer type that differ: `Empty`.
//!
//! A tuple or a constructor one of whose fields has a type that mentions an
//! earlier field does not compute: comparing such a field needs a cast
//! along the equalities of several earlier fields at once. Anything else
//! does not compute either, and is compared by its arguments.

use crate::class::{Locals, is_claim};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at, force_at, project};
use crate::ids::{GlobalId, Ix, Lvl, Name, Origin, TermId, TypeConId};
use crate::library::Known;
use crate::nat;
use crate::quote::{QuoteMode, quote};
use crate::signature::GlobalKind;
use crate::term::{Binder, PiClass, SortClass, Term, Written};
use crate::value::{Env, Head, Value};

/// The names the row of `prop Type` gives its binders: `to`, `back`, and
/// the two parameters. Conversion reads no name, so it passes any; the
/// elaborator passes the words, since a tuple written against the row
/// names its fields.
pub type EqNames = [Name; 4];

/// What `Eq(ty, left, right)` computes to at `depth`, or `None` where no
/// row of the table applies.
///
/// # Cost
///
/// Forces the type, and where a row applies quotes the sides it names at
/// the depth it writes them, builds the term of the row and evaluates it:
/// linear in the size of the two sides. A tuple type or a constructor reads
/// the type of each of its fields once more to see that it mentions no
/// earlier field.
///
/// # Mirrors
///
/// `lus_kernel` computes the same rows from `lang.md` 1.5.
///
/// # Called by
///
/// `crate::conv::Conversion::equalities`, `lus_elab::ctx::Ctx::unfold_equality`.
pub fn unfold_eq<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    (ty, left, right): (&Value<'r>, &Value<'r>, &Value<'r>),
    names: EqNames,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let builtins = *cx.signature().builtins();
    let (Some(eq), Some(unit), Some(empty)) = (
        builtins.type_con(Known::PreludeEq),
        builtins.type_con(Known::PreludeUnit),
        builtins.type_con(Known::PreludeEmpty),
    ) else {
        return Ok(None);
    };
    let ty = force_at(cx, *ty, rec)?;
    let none = |_: Lvl| None;
    if is_claim(cx, Locals::Lookup(depth, &none), &ty)? {
        return Ok(Some(Value::TypeCon(unit, cx.region().run(Vec::new()))));
    }
    let built = match ty {
        Value::Pi(..) => pointwise(cx, depth, eq, (&ty, left, right))?,
        Value::Sort(_, SortClass::Prop) => both_ways(cx, depth, (left, right), names)?,
        // Sorts are compared by level alone, so two claims at any sort are
        // equal when each implies the other, and a claim is no other former
        // than a type is (`lang.md` 1.4).
        Value::Sort(..)
            if is_claim(cx, Locals::Lookup(depth, &none), left)?
                || is_claim(cx, Locals::Lookup(depth, &none), right)? =>
        {
            let both = is_claim(cx, Locals::Lookup(depth, &none), left)?
                && is_claim(cx, Locals::Lookup(depth, &none), right)?;
            match both {
                true => both_ways(cx, depth, (left, right), names)?,
                false => None,
            }
        }
        Value::TupleTy(..) => {
            let quoted = quote(cx, depth, &ty, QuoteMode::Folded)?;
            let Some(Term::TupleTy(telescope, _)) = cx.store().term(quoted) else {
                return Ok(None);
            };
            let left = force_at(cx, *left, rec)?;
            let right = force_at(cx, *right, rec)?;
            let fields = |cx: &Cx<'r>, side: &Value<'r>, count: usize| match side {
                Value::Tuple(_, fields) => Ok(fields.to_vec()),
                _ => (0..count)
                    .map(|place| project(cx, *side, crate::count(place), Name(0)))
                    .collect(),
            };
            let count = cx.store().telescope_len(telescope) as usize;
            let (mine, theirs) = (fields(cx, &left, count)?, fields(cx, &right, count)?);
            field_equalities(cx, depth, eq, telescope, (&mine, &theirs))?
        }
        Value::TypeCon(..) => {
            // Two closed numbers are compared as numbers, not one `.Succ` at
            // a time (`lang.md` 2.11).
            if let (Value::Nat(one), Value::Nat(other)) =
                (force_at(cx, *left, rec)?, force_at(cx, *right, rec)?)
            {
                let former = if one == other { unit } else { empty };
                return Ok(Some(Value::TypeCon(former, cx.region().run(Vec::new()))));
            }
            let left = written(cx, *left, rec)?;
            let right = written(cx, *right, rec)?;
            match (left, right) {
                (Some((one, mine)), Some((two, theirs))) if one == two => {
                    constructor_equalities(cx, depth, eq, &ty, one, (&mine, &theirs))?
                }
                (Some(_), Some(_)) => Some(term_of_former(cx, empty)),
                _ => None,
            }
        }
        Value::Sort(..) => {
            let left = former(cx, *left, rec)?;
            let right = former(cx, *right, rec)?;
            match (left, right) {
                (Some(one), Some(two)) if one != two => Some(term_of_former(cx, empty)),
                _ => None,
            }
        }
        _ => match (force_at(cx, *left, rec)?, force_at(cx, *right, rec)?) {
            (Value::Integer(one, mine), Value::Integer(two, theirs))
                if one == two && mine != theirs =>
            {
                Some(term_of_former(cx, empty))
            }
            _ => None,
        },
    };
    let Some(term) = built else {
        return Ok(None);
    };
    let env = identity(cx, depth);
    eval_at(cx, &env, term, rec).map(Some)
}

/// The type of the field `field` of a proof of `Eq(ty, left, right)`, where
/// the equality computes to a tuple: the equality of that field of the two
/// sides, read without writing a term. `None` where it computes to no tuple,
/// or where the field's type mentions an earlier field.
///
/// # Cost
///
/// Forces the type and the two sides, evaluates the type of the field, and
/// walks the term of each earlier field type once to see that it mentions no
/// earlier field.
///
/// # Called by
///
/// `crate::check::typing::field_type_at`.
pub fn field_of_eq<'r>(
    cx: &Cx<'r>,
    (ty, left, right): (&Value<'r>, &Value<'r>, &Value<'r>),
    field: u32,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Some(eq) = cx.signature().builtins().type_con(Known::PreludeEq) else {
        return Ok(None);
    };
    let place = field as usize;
    let equation = |cx: &Cx<'r>, parts: Vec<Value<'r>>| Value::TypeCon(eq, cx.region().run(parts));
    match force_at(cx, *ty, rec)? {
        Value::TupleTy(closure, _) => {
            let binders = cx
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?;
            let Some(binder) = binders.get(place).copied() else {
                return Ok(None);
            };
            if mentions_below(cx, binder.ty, field, 0, 0)? {
                return Ok(None);
            }
            let side = |side: &Value<'r>| -> Result<Value<'r>, CoreError> {
                match force_at(cx, *side, rec)? {
                    Value::Tuple(_, fields) => {
                        fields.get(place).copied().ok_or(CoreError::Malformed)
                    }
                    other => project(cx, other, field, binder.name),
                }
            };
            let (one, other) = (side(left)?, side(right)?);
            let env = closure
                .env
                .extend(cx.region(), (0..place).map(|_| Value::var(Lvl(0))));
            let field_ty = eval_at(cx, &env, binder.ty, rec)?;
            Ok(Some(equation(cx, vec![field_ty, one, other])))
        }
        Value::TypeCon(id, args) => {
            let (Some((one, mine)), Some((two, theirs))) =
                (written(cx, *left, rec)?, written(cx, *right, rec)?)
            else {
                return Ok(None);
            };
            if one != two {
                return Ok(None);
            }
            let decl = cx.signature().ctor(one).ok_or(CoreError::BadId)?;
            let owner = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
            let params = cx.store().telescope_len(owner.params) as usize;
            let binders = cx.store().telescope(decl.fields).ok_or(CoreError::BadId)?;
            let Some(binder) = binders.get(place).copied() else {
                return Ok(None);
            };
            if mentions_below(cx, binder.ty, field, 0, 0)? {
                return Ok(None);
            }
            let env = Env::empty()
                .extend(cx.region(), args.iter().take(params).cloned())
                .extend(cx.region(), mine.iter().take(place).cloned());
            let field_ty = eval_at(cx, &env, binder.ty, rec)?;
            let (Some(a), Some(b)) = (mine.get(place), theirs.get(place)) else {
                return Ok(None);
            };
            Ok(Some(equation(cx, vec![field_ty, *a, *b])))
        }
        _ => Ok(None),
    }
}

/// The environment in which a term written at `depth` reads each variable
/// as itself.
fn identity<'r>(cx: &Cx<'r>, depth: Lvl) -> Env<'r> {
    Env::empty().extend(
        cx.region(),
        (0..depth.0).map(|level| Value::var(Lvl(level))),
    )
}

/// A former applied to nothing, as a term.
fn term_of_former(cx: &mut Cx<'_>, id: TypeConId) -> TermId {
    cx.store_mut().add(Term::TypeCon(id), Origin::CHECKER)
}

/// `Eq(ty, left, right)` as a term.
fn equation(cx: &mut Cx<'_>, eq: TypeConId, parts: [TermId; 3]) -> TermId {
    let head = cx.store_mut().add(Term::TypeCon(eq), Origin::CHECKER);
    let args = cx.store_mut().add_terms(&parts);
    cx.store_mut().add(Term::App(head, args), Origin::CHECKER)
}

/// The row of a function type: the equality of the two sides at every
/// argument, over the binders of the type as they are written.
fn pointwise<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    eq: TypeConId,
    (ty, left, right): (&Value<'r>, &Value<'r>, &Value<'r>),
) -> Result<Option<TermId>, CoreError> {
    let quoted = quote(cx, depth, ty, QuoteMode::Folded)?;
    let Some(Term::Pi(telescope, result, _)) = cx.store().term(quoted) else {
        return Ok(None);
    };
    let count = cx.store().telescope_len(telescope);
    let under = Lvl(depth.0.saturating_add(count));
    let vars: Vec<TermId> = (0..count)
        .rev()
        .map(|ix| cx.store_mut().add(Term::Var(Ix(ix)), Origin::CHECKER))
        .collect();
    let mut applied = [result; 3];
    for (place, side) in [left, right].into_iter().enumerate() {
        let head = quote(cx, under, side, QuoteMode::Folded)?;
        let args = cx.store_mut().add_terms(&vars);
        applied[place.saturating_add(1)] =
            cx.store_mut().add(Term::App(head, args), Origin::CHECKER);
    }
    let body = equation(cx, eq, applied);
    Ok(Some(cx.store_mut().add(
        Term::Pi(telescope, body, PiClass::Zero),
        Origin::CHECKER,
    )))
}

/// The row of `prop Type`: each claim implies the other.
fn both_ways<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    (left, right): (&Value<'r>, &Value<'r>),
    [to, back, p, q]: EqNames,
) -> Result<Option<TermId>, CoreError> {
    let one = Lvl(depth.0.saturating_add(1));
    let implies = |cx: &mut Cx<'r>, at: Lvl, name: Name, from: &Value<'r>, into: &Value<'r>| {
        let from = quote(cx, at, from, QuoteMode::Folded)?;
        let into = quote(cx, Lvl(at.0.saturating_add(1)), into, QuoteMode::Folded)?;
        let telescope =
            cx.store_mut()
                .add_telescope(&[Binder::new(name, from, Written::None, false)]);
        Ok::<_, CoreError>(cx.store_mut().add(
            Term::Pi(telescope, into, PiClass::Computed),
            Origin::CHECKER,
        ))
    };
    let forth = implies(cx, depth, p, left, right)?;
    let again = implies(cx, one, q, right, left)?;
    let telescope = cx.store_mut().add_telescope(&[
        Binder::new(to, forth, Written::None, false),
        Binder::new(back, again, Written::None, false),
    ]);
    Ok(Some(
        cx.store_mut()
            .add(Term::TupleTy(telescope, None), Origin::CHECKER),
    ))
}

/// The tuple of the equalities of the fields of a telescope, field by
/// field, each between the field of one side and the same of the other; or
/// `None` where a field's type mentions an earlier field.
fn field_equalities<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    eq: TypeConId,
    telescope: crate::ids::TelescopeId,
    (mine, theirs): (&[Value<'r>], &[Value<'r>]),
) -> Result<Option<TermId>, CoreError> {
    let binders = cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if mine.len() != binders.len() || theirs.len() != binders.len() {
        return Ok(None);
    }
    let mut made = Vec::with_capacity(binders.len());
    for (place, binder) in binders.iter().enumerate() {
        let earlier = crate::count(place);
        if mentions_below(cx, binder.ty, earlier, 0, 0)? {
            return Ok(None);
        }
        let at = Lvl(depth.0.saturating_add(earlier));
        let one = quote(cx, at, &mine[place], QuoteMode::Folded)?;
        let other = quote(cx, at, &theirs[place], QuoteMode::Folded)?;
        let ty = equation(cx, eq, [binder.ty, one, other]);
        made.push(Binder::new(binder.name, ty, Written::None, false));
    }
    let telescope = cx.store_mut().add_telescope(&made);
    Ok(Some(
        cx.store_mut()
            .add(Term::TupleTy(telescope, None), Origin::CHECKER),
    ))
}

/// The row of a `type` on two values of one constructor: the tuple of the
/// equalities of its fields, each at its type at the parameters of `ty`.
fn constructor_equalities<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    eq: TypeConId,
    ty: &Value<'r>,
    ctor: crate::ids::CtorId,
    (mine, theirs): (&[Value<'r>], &[Value<'r>]),
) -> Result<Option<TermId>, CoreError> {
    let Value::TypeCon(id, args) = ty else {
        return Ok(None);
    };
    let decl = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
    let owner = cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
    let params = cx.store().telescope_len(owner.params) as usize;
    let binders = cx
        .store()
        .telescope(decl.fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if mine.len() != binders.len() || theirs.len() != binders.len() {
        return Ok(None);
    }
    let at_params = Env::empty().extend(cx.region(), args.iter().take(params).cloned());
    let mut made = Vec::with_capacity(binders.len());
    for (place, binder) in binders.iter().enumerate() {
        let earlier = crate::count(place);
        if mentions_below(cx, binder.ty, earlier, 0, 0)? {
            return Ok(None);
        }
        // The type mentions no earlier field, so any value stands for them.
        let env = at_params.extend(cx.region(), mine.iter().take(place).cloned());
        let field_ty = eval_at(cx, &env, binder.ty, 0)?;
        let at = Lvl(depth.0.saturating_add(earlier));
        let field_ty = quote(cx, at, &field_ty, QuoteMode::Folded)?;
        let one = quote(cx, at, &mine[place], QuoteMode::Folded)?;
        let other = quote(cx, at, &theirs[place], QuoteMode::Folded)?;
        let ty = equation(cx, eq, [field_ty, one, other]);
        made.push(Binder::new(binder.name, ty, Written::None, false));
    }
    let telescope = cx.store_mut().add_telescope(&made);
    Ok(Some(
        cx.store_mut()
            .add(Term::TupleTy(telescope, None), Origin::CHECKER),
    ))
}

/// A value written with a constructor, as that constructor and its fields:
/// a closed `Nat` is `.Zero` or `.Succ` of the number before it.
fn written<'r>(
    cx: &Cx<'r>,
    value: Value<'r>,
    rec: u32,
) -> Result<Option<(crate::ids::CtorId, Vec<Value<'r>>)>, CoreError> {
    Ok(match force_at(cx, value, rec)? {
        Value::Ctor(id, args) => {
            let decl = cx.signature().ctor(id).ok_or(CoreError::BadId)?;
            let owner = cx
                .signature()
                .type_con(decl.type_con)
                .ok_or(CoreError::BadId)?;
            let params = cx.store().telescope_len(owner.params) as usize;
            let fields = cx.store().telescope_len(decl.fields) as usize;
            if args.len() != params.saturating_add(fields) {
                return Ok(None);
            }
            Some((id, args.iter().skip(params).cloned().collect()))
        }
        Value::Nat(number) => {
            let builtins = cx.signature().builtins();
            match nat::pred(number) {
                None => builtins
                    .ctor(Known::PreludeNatCtorZero)
                    .map(|zero| (zero, Vec::new())),
                Some(before) => builtins
                    .ctor(Known::PreludeNatCtorSucc)
                    .map(|succ| (succ, vec![Value::Nat(cx.region().nat(before))])),
            }
        }
        _ => None,
    })
}

/// The former a type is written with, where its head is one: a `type`, a
/// function type, a sort, a tuple type, an array, or a global with no body
/// whose type ends in a sort.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Former {
    Type(TypeConId),
    Function,
    Sort,
    Tuple,
    Array,
    Declared(GlobalId),
}

fn former<'r>(cx: &Cx<'r>, value: Value<'r>, rec: u32) -> Result<Option<Former>, CoreError> {
    Ok(match force_at(cx, value, rec)? {
        Value::TypeCon(id, _) => Some(Former::Type(id)),
        Value::Pi(..) => Some(Former::Function),
        Value::Sort(..) => Some(Former::Sort),
        Value::TupleTy(..) => Some(Former::Tuple),
        Value::Array(_) => Some(Former::Array),
        Value::Rigid(Head::Global(id), _) => {
            let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
            match decl.body.is_none() && decl.kind != GlobalKind::Def {
                true => Some(Former::Declared(id)),
                false => None,
            }
        }
        _ => None,
    })
}

/// Whether `term`, standing under `under` binders past a telescope, names
/// one of the `below` binders of the telescope just before it. An unknown
/// may name any, so it counts as one.
fn mentions_below(
    cx: &Cx<'_>,
    term: TermId,
    below: u32,
    under: u32,
    rec: u32,
) -> Result<bool, CoreError> {
    if below == 0 {
        return Ok(false);
    }
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    match node {
        Term::Var(Ix(ix)) => return Ok(ix >= under && ix < under.saturating_add(below)),
        Term::Meta(_) | Term::MetaIn(..) => return Ok(true),
        Term::Decided(_) => return Ok(false),
        _ => {}
    }
    for child in crate::children::children(cx.store(), cx.signature(), node)? {
        let deeper = under.saturating_add(child.binders);
        if mentions_below(cx, child.term, below, deeper, rec.saturating_add(1))? {
            return Ok(true);
        }
    }
    Ok(false)
}
