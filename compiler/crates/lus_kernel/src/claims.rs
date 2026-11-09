//! Claims, and the types that are all there is of their values (`lang.md`
//! 1.3 rule 4, 1.5). Two values of such a type are one value: conversion
//! skips two arguments, fields or items whose declared type is one, and a
//! function whose type ends in a claim is a lemma, which never unfolds.
//!
//! A claim is a `proposition type`, a variable or a call whose type ends in `proposition
//! Type`, a function type whose result is a claim, a tuple of claims, and a
//! `match` that does not reduce whose branches are all claims. A type that
//! is all there is of its values is a claim, a type of a former of `tracked
//! Type` none of whose binders is of the sort `tracked Type`, a `type` of
//! one constructor with no field and no index, or a tuple of such types.

use lus_term::store::Terms;

use lus_term::ids::{GlobalId, Lvl, Origin, TypeConId};
use lus_term::signature::GlobalKind;
use lus_term::term::{PiClass, SortClass};

use crate::class::{open_binders, type_after, waiting_match};
use crate::eval::{binder_type, binders, enter, leave, whnf};
use crate::typing::{Context, Local};
use crate::value::{Elim, Few, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// What a walk asks of a type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ask {
    /// Whether it is a claim.
    Claim,
    /// Whether it is a claim or a type of tokens that is all there is of
    /// them.
    AllOne,
}

/// True when `ty`, in `cx`, is a claim (`lang.md` 1.3, rule 4): two values
/// of it are one value, and a function whose type ends in it is a lemma.
///
/// # Cost
///
/// One `whnf` of the type, and one more walk for each binder of a function
/// type, each field of a tuple type, and each branch of a `match` that does
/// not reduce. A variable or a call reads the type of its head through its
/// spine. Nothing is kept.
///
/// # Mirrors
///
/// `lus_core::class::is_claim`, the same question asked by the checker.
pub fn is_claim<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<bool, Refusal> {
    walk(kernel, cx, ty, Ask::Claim)
}

/// True when two values of `ty`, in `cx`, are one value whatever they are
/// (`lang.md` 1.5): `ty` is a claim, or a type of tokens that is all there
/// is of them. Conversion reads it of the declared type of what it compares.
///
/// # Cost
///
/// As [`is_claim`], with a walk of the binders of the former for a type of
/// a declared former.
///
/// # Mirrors
///
/// `lus_core::index_unify::says_nothing`, the step of index unification
/// that a type of one value says nothing to (`lang.md` 2.6).
pub fn all_one<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
) -> Result<bool, Refusal> {
    walk(kernel, cx, ty, Ask::AllOne)
}

/// A context of `depth` variables whose types are not known: what a walk
/// is asked in where only the depth is, so that the binders it opens stand
/// past the variables of the type. A variable of it is no claim. Such a
/// context is the same for every global, so the kernel keeps each one it
/// builds for the whole check.
///
/// # Cost
///
/// A clone of a kept context, and one push for each variable past the
/// deepest kept.
///
/// # Called by
///
/// `crate::conv::scope_at`, `crate::eval::cast_step`,
/// `crate::matching::unify_typed`.
pub(crate) fn unknowns<S: Terms>(kernel: &mut Kernel<'_, S>, depth: Lvl) -> Context {
    let kept = &mut kernel.cache.unknowns;
    if kept.is_empty() {
        kept.push(Context::new());
    }
    while kept.len() <= depth.0 as usize {
        let Some(last) = kept.last() else {
            break;
        };
        let next = last.push(Local {
            ty: Value::new(ValueKind::Nat(num_bigint::BigUint::ZERO)),
            definition: None,
        });
        kept.push(next);
    }
    kept.get(depth.0 as usize).cloned().unwrap_or_default()
}

/// [`walk_type`], one step deeper: a type nested past the kernel's depth is
/// `Why::Limit`, as everywhere else.
fn walk<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    ask: Ask,
) -> Result<bool, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = walk_type(kernel, cx, ty, ask);
    leave(kernel);
    found
}

fn walk_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    ask: Ask,
) -> Result<bool, Refusal> {
    // A call of a definition declared to give `proposition Type` is a claim,
    // whatever it computes to: its body is checked against that sort.
    let call = matches!(ty.kind(), ValueKind::Global(id, spine, ..)
        if crate::eval::unfoldable(kernel, *id)
            && spine.iter().all(|elim| matches!(elim, Elim::App(_))));
    if call && ends_in_claims(kernel, cx, ty)? {
        return Ok(true);
    }
    let normal = whnf(kernel, ty)?;
    // A call that unfolds to a `match` that does not reduce has the class of
    // the sort its definition declares, and not the class its branches share
    // (rule 2 of `lang.md` 1.3). That sort is no `proposition Type`, or the
    // call was a claim above, so it is no claim and holds no token. Its
    // branches are not read: a definition by recursion stuck on a variable,
    // as `AllFull` on a list, would unfold into them without end.
    if call && waiting_match(kernel, cx, &normal)?.is_some() {
        return Ok(false);
    }
    match normal.kind() {
        // A function type is a claim when its result is one. A function to
        // tokens is no token: it is a value that runs or a tracked
        // function, and two of them may differ.
        ValueKind::Pi(telescope, closure, _) => {
            let (inner, vars) = open_binders(kernel, cx, telescope)?;
            let result = crate::eval::open(kernel, closure, &vars, Origin::CHECKER)?;
            walk(kernel, &inner, &result, Ask::Claim)
        }
        ValueKind::TupleTy(telescope, _) => {
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            let mut inner = cx.clone();
            let mut vars = Vec::with_capacity(list.len());
            let mut walked: Vec<Value> = Vec::with_capacity(list.len());
            for binder in &list {
                let field = binder_type(kernel, telescope, binder, &vars)?;
                // A field whose type is the same value as an earlier one's
                // answers as it did, whatever earlier fields it names: the
                // walk reads the type and the types of the levels it names,
                // and the context only grows, which keeps those. Walking it again would
                // double the work at each level of a type nested in its own
                // fields, as `(a: T, b: T)` is.
                if !walked.iter().any(|done| done.same(&field)) {
                    if !walk(kernel, &inner, &field, ask)? {
                        return Ok(false);
                    }
                    walked.push(field.clone());
                }
                vars.push(Value::var(inner.depth()));
                inner = inner.push(Local {
                    ty: field,
                    definition: None,
                });
            }
            Ok(true)
        }
        ValueKind::TypeCon(id, ..) => {
            Ok(declared_claim(kernel, *id) || (ask == Ask::AllOne && one_value(kernel, *id)))
        }
        ValueKind::Global(id, spine, ..) => {
            if let Some((_, bodies)) = waiting_match(kernel, cx, &normal)? {
                return branches(kernel, &bodies, ask);
            }
            if ends_in_claims(kernel, cx, &normal)? {
                return Ok(true);
            }
            Ok(ask == Ask::AllOne
                && spine.iter().all(|elim| matches!(elim, Elim::App(_)))
                && token_former(kernel, *id)?)
        }
        ValueKind::Var(..) => {
            if let Some((_, bodies)) = waiting_match(kernel, cx, &normal)? {
                return branches(kernel, &bodies, ask);
            }
            ends_in_claims(kernel, cx, &normal)
        }
        ValueKind::Fix(..) => ends_in_claims(kernel, cx, &normal),
        _ => Ok(false),
    }
}

/// True when the body of every branch of a `match` that does not reduce
/// answers `ask`: such a `match` has what its branches share (`lang.md` 1.3,
/// rule 2). A `match` with no branch shares nothing, and is no claim.
fn branches<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    bodies: &[(Context, Value)],
    ask: Ask,
) -> Result<bool, Refusal> {
    if bodies.is_empty() {
        return Ok(false);
    }
    for (inner, body) in bodies {
        if !walk(kernel, inner, body, ask)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// True when `value`, a variable, a global or a local function with what
/// waits on it, has a type that ends in `proposition Type` once given its spine
/// (`lang.md` 1.3, rule 2): a variable `P: proposition Type`, a call of a former
/// that declares `-> proposition Type`, a projection to a field of that sort.
fn ends_in_claims<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
) -> Result<bool, Refusal> {
    let (head, ty, spine) = match value.kind() {
        ValueKind::Var(lvl, spine) => {
            let Some(local) = cx.at_level(*lvl) else {
                return Ok(false);
            };
            (Value::var(*lvl), local.ty.clone(), spine)
        }
        ValueKind::Global(id, spine, instance) => {
            let ty = crate::eval::type_at(kernel, *id, instance, Origin::CHECKER)?;
            (
                Value::new(ValueKind::Global(*id, Few::new(), instance.clone())),
                ty,
                spine,
            )
        }
        ValueKind::Fix(id, env, spine) => {
            let Some(data) = kernel.store.fix_data(*id) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            let ty =
                crate::typing::self_name_type(env, data.telescope, data.result, PiClass::Computed);
            (
                Value::new(ValueKind::Fix(*id, env.clone(), Few::new())),
                ty,
                spine,
            )
        }
        _ => return Ok(false),
    };
    let Some(ty) = type_after(kernel, &head, &ty, spine)? else {
        return Ok(false);
    };
    Ok(matches!(whnf(kernel, &ty)?.kind(), ValueKind::Sort(_, sort) if claims(*sort)))
}

/// True for the sort of claims, `proposition Type`.
fn claims(sort: SortClass) -> bool {
    sort == SortClass::Prop
}

/// True when the former `id` declares its types claims: a `proposition type`, as
/// `Equal` of the prelude is (`lang.md` 1.3, rule 4; 1.5).
fn declared_claim<S: Terms>(kernel: &Kernel<'_, S>, id: TypeConId) -> bool {
    kernel.signature.type_con(id).is_some_and(|decl| decl.claim)
}

/// True when the former `id` has one constructor with no field, whatever
/// its indices: its one value is all there is of it, and at indices the
/// constructor does not fix there is no value (`lang.md` 1.5).
///
/// # Cost
///
/// Two lookups in the signature and one length of a telescope: constant time.
pub(crate) fn one_value<S: Terms>(kernel: &Kernel<'_, S>, id: TypeConId) -> bool {
    let (signature, store) = (kernel.signature, kernel.store);
    let Some(decl) = signature.type_con(id) else {
        return false;
    };
    let [only] = decl.ctors.as_slice() else {
        return false;
    };
    signature
        .ctor(*only)
        .is_some_and(|ctor| store.telescope_len(ctor.own_fields) == 0)
}

/// True when `id` is a former of tokens that states all there is of them: a
/// global with no body whose type is `tracked Type`, or a function type
/// ending in it, none of whose binders is of the sort `tracked Type`
/// (`lang.md` 1.5). A binder of that sort may hold any token, and two
/// values that hold two tokens differ.
fn token_former<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<bool, Refusal> {
    let declared = kernel.signature.global(id).copied();
    let Some(decl) = declared else {
        return Ok(false);
    };
    if decl.kind != GlobalKind::Extern || decl.body().is_some() {
        return Ok(false);
    }
    let mut ty = crate::eval::declared_type(kernel, id, Origin::CHECKER)?;
    let mut cx = Context::new();
    loop {
        let normal = whnf(kernel, &ty)?;
        match normal.kind() {
            ValueKind::Sort(_, sort) => return Ok(*sort == SortClass::Tracked),
            ValueKind::Pi(telescope, closure, _) => {
                let list = binders(kernel, telescope, Origin::CHECKER)?;
                let mut vars = Vec::with_capacity(list.len());
                for binder in &list {
                    let binder_ty = binder_type(kernel, telescope, binder, &vars)?;
                    let binder_ty = whnf(kernel, &binder_ty)?;
                    if matches!(binder_ty.kind(), ValueKind::Sort(_, SortClass::Tracked)) {
                        return Ok(false);
                    }
                    vars.push(Value::var(Lvl(cx.depth().0)));
                    cx = cx.push(Local {
                        ty: binder_ty,
                        definition: None,
                    });
                }
                ty = crate::eval::open(kernel, closure, &vars, Origin::CHECKER)?;
            }
            _ => return Ok(false),
        }
    }
}
