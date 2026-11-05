//! `depth`, the largest bound of a `Mask` that a type reaches (`lang.md`
//! 3.6). A goal `NaturalLess(depth(P), level)` is one `NaturalLess(bound, level)` for each
//! bound that `P` reaches, so what is computed here is the list of those
//! bounds, in the order the type gives them.
//!
//! A bound may stand under binders the goal does not have, a field of a
//! `type` after the fields before it, so each bound comes with the context
//! it is read in.

use crate::eval::whnf;
use crate::formation::{Judgment, Walk};
use crate::typing::Context;
use crate::value::few;
use crate::value::{Elim, Value, ValueKind};
use crate::{Kernel, Refusal};
use lus_core::library::Known;
use lus_core::store::Terms;

/// `(P, level)` when `goal` is `NaturalLess(depth(P), level)`, which computes to
/// `NaturalLessOrEqual(.Successor(depth(P)), level)`.
///
/// # Cost
///
/// Three [`crate::eval::whnf`] calls, one each on the goal, on its first
/// argument and on the argument of `.Successor`; it clones two values. It does not
/// walk a term.
///
/// # Called by
///
/// `crate::arith::prove_depth`.
pub(crate) fn goal_on_depth<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    goal: &Value,
) -> Result<Option<(Value, Value)>, Refusal> {
    let builtins = lus_core::signature::Signature::builtins(kernel.signature);
    let (Some(le), Some(succ), Some(depth)) = (
        builtins.type_con(Known::PreludeLe),
        builtins.ctor(Known::PreludeNatCtorSucc),
        builtins.global(Known::PreludeDepth),
    ) else {
        return Ok(None);
    };
    let normal = whnf(kernel, goal)?;
    let (above, level) = match normal.kind() {
        ValueKind::TypeCon(id, args) if *id == le => match args.as_slice() {
            [above, level] => (above.clone(), level.clone()),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let above = whnf(kernel, &above)?;
    let of = match above.kind() {
        ValueKind::Ctor(id, args) if *id == succ => match args.as_slice() {
            [of] => whnf(kernel, of)?,
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    Ok(match of.kind() {
        ValueKind::Global(id, spine) if *id == depth => match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [content] => Some((content.clone(), level)),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    })
}

/// `NaturalLess(bound, level)`, as it computes: `NaturalLessOrEqual(.Successor(bound), level)`. `None`
/// when the prelude does not define `NaturalLessOrEqual` or `Natural`.
///
/// # Cost
///
/// Constant time: builds two values.
///
/// # Called by
///
/// `crate::arith::prove_depth`.
pub(crate) fn below<S: Terms>(kernel: &Kernel<'_, S>, bound: Value, level: Value) -> Option<Value> {
    let builtins = kernel.signature.builtins();
    let (le, succ) = (
        builtins.type_con(Known::PreludeLe)?,
        builtins.ctor(Known::PreludeNatCtorSucc)?,
    );
    let above = Value::new(ValueKind::Ctor(succ, few![bound]));
    Some(Value::new(ValueKind::TypeCon(le, few![above, level])))
}

/// The bounds the type `ty`, under the locals of `cx`, reaches by the rules
/// of `lang.md` 3.6, in the order the type gives them, each with the context
/// it stands in. A part of the type that nothing computes reaches what a
/// fact on its depth among `known` bounds it by, and `depth` of itself where
/// none does.
///
/// # Cost
///
/// One [`Walk::read`] of `ty` under the rules of `depth`: it reads the formation
/// of the type once, so a type with many fields reads each, and a `type` met again
/// at other parameters is read again where it stands. Each bound it meets clones
/// the context (shared, constant time) and the bound.
///
/// # Mirrors
///
/// [`lus_core::depth::reaches`], the depth bound of `lang.md` 3.6.
///
/// # Called by
///
/// `crate::arith::prove_depth`, `crate::arith::Translation::depth`.
pub fn reaches<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    known: &[Value],
) -> Result<Vec<(Context, Value)>, Refusal> {
    let mut walk = Walk::new(Judgment::Depth(known));
    walk.read(kernel, cx, ty)?;
    Ok(walk.bounds)
}
