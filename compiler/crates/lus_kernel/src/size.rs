//! Whether a type has a size (`lang.md` 3.3): a field occupies a cell when
//! it is in the program and its type has a size (2.10). A token, a value of
//! a type of class `tracked`, has none.

use std::collections::BTreeMap;

use lus_core::ids::{Class, CtorId, GlobalId, Lvl, Origin, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::Binder;

use crate::eval::{self, binders, enter, eval, fresh, leave, open, whnf};
use crate::matching::{self, Unified};
use crate::typing::{Context, Local};
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why, class};

/// True when the type `ty`, under the locals of `cx`, has no size by the
/// judgment of `lang.md` 3.3. `known` are the facts in scope that say a type
/// has none: each is the type of such a fact, `NoSize(T)`, or a function type
/// whose result is `NoSize(S)`, which covers every type its parameters make
/// from `S`.
pub fn no_size(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    known: &[Value],
) -> Result<bool, Refusal> {
    let mut assumed = Vec::new();
    judge(kernel, cx, ty, known, &mut assumed)
}

/// True when a declared type has a size: it is one of the types whose layout
/// the backend gives, `u64`, `Ptr`, and `Ref`, one word whatever it points to
/// (`lang.md` 2.2, 2.10, 3.3). Every other declared type is a token or an
/// opaque type, with no bytes the program handles.
pub fn in_table(kernel: &Kernel, id: GlobalId) -> bool {
    let builtins = kernel.signature.builtins();
    builtins.u64_type == Some(id) || builtins.ptr == Some(id) || builtins.ref_type == Some(id)
}

/// True when a field or a binder of type `ty`, with `written` at the head of
/// its type, is not in the program that runs: it is held at `0` or
/// `tracked` (`lang.md` 1.1).
pub fn is_erased(
    kernel: &mut Kernel,
    cx: &Context,
    binder: &Binder,
    ty: &Value,
) -> Result<bool, Refusal> {
    Ok(matches!(
        class::counting(kernel, cx, binder.written, ty)?,
        Class::Zero | Class::Tracked
    ))
}

/// True when the type is `Str`, the bytes of a string.
fn is_str(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
    let normal = whnf(kernel, ty)?;
    Ok(matches!(
        normal.kind(),
        ValueKind::Global(id, spine)
            if Some(*id) == kernel.signature.builtins().str_type && spine.is_empty()
    ))
}

/// A type former being looked at, with the parameters that make `Self`: the
/// ones of type `Type` or of a family type. The others are `None`, since a
/// size cannot depend on an erased value (`lang.md` 3.3).
struct Assumed {
    type_con: TypeConId,
    params: Vec<Option<Value>>,
}

fn judge(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<bool, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = judge_type(kernel, cx, ty, known, assumed);
    leave(kernel);
    found
}

fn judge_type(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<bool, Refusal> {
    let depth = cx.depth();
    let normal = whnf(kernel, ty)?;
    // A token has no size: a type of class `tracked`, and a type variable
    // whose sort is `tracked Type`, which holds only types that are not in
    // the program (`lang.md` 3.3).
    if matches!(normal.kind(), ValueKind::Var(..) | ValueKind::TypeCon(..))
        && matches!(
            class::class_of(kernel, cx, &normal)?,
            class::Class4::Tracked | class::Class4::Absent
        )
    {
        return Ok(true);
    }
    let by_rules = match normal.kind() {
        // A declared type has a size when it is in the backend's table, and
        // none otherwise: the global itself, or applied to arguments
        // (`lang.md` 2.2, 3.3). A value stuck on a `match` or a projection of it
        // is not a type so declared, and a definition that stays stuck says
        // nothing.
        ValueKind::Global(id, spine) if spine.iter().all(|elim| matches!(elim, Elim::App(_))) => {
            match kernel.signature.global(*id).map(|decl| decl.kind) {
                Some(GlobalKind::Extern) => Some(!in_table(kernel, *id)),
                Some(GlobalKind::Def) | None => None,
            }
        }
        // A type is erased, so a type of types occupies nothing.
        ValueKind::Sort(..) => Some(true),
        ValueKind::Pi(..) => Some(false),
        ValueKind::TupleTy(telescope, _) => {
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            let fields = fresh(depth, list.len());
            let mut inner = cx.clone();
            let mut none = true;
            for (at, binder) in list.iter().enumerate() {
                let before = fields.get(..at).unwrap_or(&[]);
                let field = eval::binder_type(kernel, telescope, binder, before)?;
                let erased = is_erased(kernel, &inner, binder, &field)?;
                inner = inner.push(Local {
                    ty: field.clone(),
                    definition: None,
                });
                if erased {
                    continue;
                }
                if !judge(kernel, &inner, &field, known, assumed)? {
                    none = false;
                    break;
                }
            }
            Some(none)
        }
        ValueKind::TypeCon(id, args) => type_con(kernel, cx, *id, args, known, assumed)?,
        // `n` values of `T` side by side have no size when `T` has none
        // (`lang.md` 2.10, 3.3).
        ValueKind::Array(elem, _) => Some(judge(kernel, cx, elem, known, assumed)?),
        // A frame mark is a token (`lang.md` 2.10).
        ValueKind::Frame(_) => Some(true),
        // A lend is one word, the address, and none for a `T` with no size:
        // a lend of a token is nothing. `Str` has no size of its own, but its
        // bytes lie behind a lend, so a lend of one is a word (`lang.md`
        // 3.3).
        ValueKind::Ref(held, _) | ValueKind::Mut(held, _) => {
            if is_str(kernel, held)? {
                Some(false)
            } else {
                Some(judge(kernel, cx, held, known, assumed)?)
            }
        }
        _ => None,
    };
    if by_rules == Some(true) {
        return Ok(true);
    }
    // A fact in scope counts: of the type as written, or as it computes.
    if covered(kernel, depth, ty, known)? || covered(kernel, depth, &normal, known)? {
        return Ok(true);
    }
    Ok(false)
}

/// The rule of a `type` (`lang.md` 3.3): every runtime field of every
/// constructor has no size, with the type itself and the types of a cycle
/// being looked at counting as having none, and no two constructors have
/// result types that unify. `None` when the former is short of arguments.
fn type_con(
    kernel: &mut Kernel,
    cx: &Context,
    id: TypeConId,
    args: &[Value],
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<Option<bool>, Refusal> {
    let store = kernel.store;
    let depth = cx.depth();
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (param_telescope, ctors) = (decl.params, decl.ctors.clone());
    let Some(param_binders) = store.telescope(param_telescope).map(<[Binder]>::to_vec) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let arity = param_binders.len() + store.telescope_len(decl.indices) as usize;
    if args.len() != arity {
        return Ok(None);
    }
    let params = args.get(..param_binders.len()).unwrap_or(&[]).to_vec();
    let mut key = Vec::with_capacity(params.len());
    for (at, binder) in param_binders.iter().enumerate() {
        let before = params.get(..at).unwrap_or(&[]);
        let ty = eval(kernel, &Env::new().extend(before), binder.ty)?;
        let keeps = of_types(kernel, depth, &ty)?;
        key.push(keeps.then(|| params.get(at).cloned()).flatten());
    }
    for entry in assumed.iter() {
        if entry.type_con == id && same_key(kernel, depth, &entry.params, &key)? {
            return Ok(Some(true));
        }
    }
    assumed.push(Assumed {
        type_con: id,
        params: key,
    });
    let answer = type_con_rule(kernel, cx, &params, &ctors, known, assumed);
    assumed.pop();
    answer.map(Some)
}

fn type_con_rule(
    kernel: &mut Kernel,
    cx: &Context,
    params: &[Value],
    ctors: &[CtorId],
    known: &[Value],
    assumed: &mut Vec<Assumed>,
) -> Result<bool, Refusal> {
    let depth = cx.depth();
    let env = Env::new().extend(params);
    for &ctor in ctors {
        let list = ctor_fields(kernel, ctor)?;
        let fields = fresh(depth, list.len());
        let mut inner = cx.clone();
        for (at, binder) in list.iter().enumerate() {
            let before = fields.get(..at).unwrap_or(&[]);
            let field = eval(kernel, &env.extend(before), binder.ty)?;
            let erased = is_erased(kernel, &inner, binder, &field)?;
            inner = inner.push(Local {
                ty: field.clone(),
                definition: None,
            });
            if erased {
                continue;
            }
            if !judge(kernel, &inner, &field, known, assumed)? {
                return Ok(false);
            }
        }
    }
    for (at, &first) in ctors.iter().enumerate() {
        for &second in ctors.iter().skip(at + 1) {
            if may_unify(kernel, depth, params, first, second)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Whether the result types of two constructors unify, as `lang.md` 2.6 asks
/// it, with the fields of both as the only variables. An equation left open
/// counts as "may unify".
pub(crate) fn may_unify(
    kernel: &mut Kernel,
    depth: Lvl,
    params: &[Value],
    first: CtorId,
    second: CtorId,
) -> Result<bool, Refusal> {
    let one = ctor_fields(kernel, first)?.len();
    let two = ctor_fields(kernel, second)?.len();
    let total = u32::try_from(one + two).unwrap_or(u32::MAX);
    let start = kernel.cache.placeholders(total);
    let vars = fresh(start, one + two);
    let (first_fields, second_fields) = vars.split_at(one);
    let left = matching::result_indices(kernel, first, params, first_fields)?;
    let right = matching::result_indices(kernel, second, params, second_fields)?;
    if left.len() != right.len() {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    }
    let end = start.0.saturating_add(total);
    let solvable = |lvl: Lvl| lvl.0 >= start.0 && lvl.0 < end;
    let equations = left.into_iter().zip(right).collect();
    match matching::unify(kernel, depth, equations, &solvable)? {
        Unified::Solved(_) => Ok(true),
        Unified::Clash => Ok(false),
    }
}

/// True when a parameter of type `ty` is a type or a family of types: `Type`,
/// or a function type whose result is `Type`.
pub(crate) fn of_types(kernel: &mut Kernel, depth: Lvl, ty: &Value) -> Result<bool, Refusal> {
    let ty = whnf(kernel, ty)?;
    match ty.kind() {
        ValueKind::Sort(..) => Ok(true),
        ValueKind::Pi(telescope, closure, _) => {
            let count = binders(kernel, telescope, Origin::CHECKER)?.len();
            let result = open(kernel, closure, &fresh(depth, count), Origin::CHECKER)?;
            let result = whnf(kernel, &result)?;
            Ok(matches!(result.kind(), ValueKind::Sort(..)))
        }
        _ => Ok(false),
    }
}

/// True when two sets of `Self` parameters are the same: the same ones kept,
/// each convertible with the other.
pub(crate) fn same_key(
    kernel: &mut Kernel,
    depth: Lvl,
    one: &[Option<Value>],
    other: &[Option<Value>],
) -> Result<bool, Refusal> {
    if one.len() != other.len() {
        return Ok(false);
    }
    for (a, b) in one.iter().zip(other) {
        match (a, b) {
            (None, None) => {}
            (Some(a), Some(b)) => {
                if !crate::conv::conv(kernel, depth, a, b)? {
                    return Ok(false);
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// The fields of a constructor.
fn ctor_fields(kernel: &Kernel, ctor: CtorId) -> Result<Vec<Binder>, Refusal> {
    let store = kernel.store;
    let found = kernel
        .signature
        .ctor(ctor)
        .and_then(|decl| store.telescope(decl.fields));
    match found {
        Some(list) => Ok(list.to_vec()),
        None => Err(kernel.refuse(Origin::CHECKER, Why::Malformed)),
    }
}

// ---- the facts in scope ---------------------------------------------------------

/// True when one of `known` says `ty` has no size: a fact `NoSize(T)` with `T`
/// convertible with it, or a fact `function (x: A, ..) -> NoSize(S)` whose `S`
/// matches it, first order, with the parameters of the fact as the only
/// unknowns and every one of them bound (`lang.md` 3.3).
fn covered(kernel: &mut Kernel, depth: Lvl, ty: &Value, known: &[Value]) -> Result<bool, Refusal> {
    for fact in known {
        if let Some(of) = no_size_of(kernel, fact)? {
            if crate::conv::conv(kernel, depth, &of, ty)? {
                return Ok(true);
            }
            continue;
        }
        let fact = whnf(kernel, fact)?;
        let ValueKind::Pi(telescope, closure, _) = fact.kind() else {
            continue;
        };
        let count = binders(kernel, telescope, Origin::CHECKER)?.len();
        let start = kernel
            .cache
            .placeholders(u32::try_from(count).unwrap_or(u32::MAX));
        let vars = fresh(start, count);
        let result = open(kernel, closure, &vars, Origin::CHECKER)?;
        let Some(pattern) = no_size_of(kernel, &result)? else {
            continue;
        };
        let mut unknowns: BTreeMap<Lvl, Option<Value>> = vars
            .iter()
            .filter_map(|var| match var.kind() {
                ValueKind::Var(lvl, _) => Some((*lvl, None)),
                _ => None,
            })
            .collect();
        if matches(kernel, depth, &pattern, ty, &mut unknowns)?
            && unknowns.values().all(Option::is_some)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// True when `ty` is the type of a hypothesis about sizes that `no_size` takes
/// in its `known` list (`lang.md` 3.3): `NoSize(T)`, or a function type,
/// through any number of parameter lists, whose result is `NoSize(S)`.
pub fn is_hypothesis(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
    let mut at = ty.clone();
    // A type function may give a function type again at every step, so the
    // lists opened are counted as the depth of a term is.
    for _ in 0..HYPOTHESIS_LISTS {
        if no_size_of(kernel, &at)?.is_some() {
            return Ok(true);
        }
        let normal = whnf(kernel, &at)?;
        let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
            return Ok(false);
        };
        let count = binders(kernel, telescope, Origin::CHECKER)?.len();
        let start = kernel
            .cache
            .placeholders(u32::try_from(count).unwrap_or(u32::MAX));
        let vars = fresh(start, count);
        at = open(kernel, closure, &vars, Origin::CHECKER)?;
    }
    Err(kernel.refuse(Origin::CHECKER, Why::Limit))
}

/// How many parameter lists a hypothesis about sizes is opened through before
/// the kernel refuses with `Why::Limit`: the depth the core itself allows.
const HYPOTHESIS_LISTS: u32 = 10_000;

/// `T` when `fact` is `NoSize(T)`.
pub(crate) fn no_size_of(kernel: &mut Kernel, fact: &Value) -> Result<Option<Value>, Refusal> {
    let Some(no_size) = kernel.signature.builtins().no_size else {
        return Ok(None);
    };
    let read = |value: &Value| match value.kind() {
        ValueKind::Global(id, spine) if *id == no_size => match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [of] => Some(of.clone()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    };
    if let Some(of) = read(fact) {
        return Ok(Some(of));
    }
    let fact = whnf(kernel, fact)?;
    Ok(read(&fact))
}

/// First-order matching of `pattern` against `target`: the variables of
/// `unknowns` are bound, and nothing else is solved.
fn matches(
    kernel: &mut Kernel,
    depth: Lvl,
    pattern: &Value,
    target: &Value,
    unknowns: &mut BTreeMap<Lvl, Option<Value>>,
) -> Result<bool, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = matches_value(kernel, depth, pattern, target, unknowns, true);
    leave(kernel);
    found
}

fn matches_value(
    kernel: &mut Kernel,
    depth: Lvl,
    pattern: &Value,
    target: &Value,
    unknowns: &mut BTreeMap<Lvl, Option<Value>>,
    may_unfold: bool,
) -> Result<bool, Refusal> {
    use ValueKind as V;
    if let V::Var(lvl, spine) = pattern.kind()
        && spine.is_empty()
        && let Some(slot) = unknowns.get(lvl).cloned()
    {
        return match slot {
            Some(bound) => crate::conv::conv(kernel, depth, &bound, target),
            None => {
                unknowns.insert(*lvl, Some(target.clone()));
                Ok(true)
            }
        };
    }
    if !unknowns.keys().any(|lvl| matching::mentions(pattern, *lvl)) {
        return crate::conv::conv(kernel, depth, pattern, target);
    }
    let answer = match (pattern.kind(), target.kind()) {
        (V::Var(one, s), V::Var(other, t)) if one == other => {
            Some(spines(kernel, depth, s, t, unknowns)?)
        }
        (V::Global(one, s), V::Global(other, t)) if one == other => {
            Some(spines(kernel, depth, s, t, unknowns)?)
        }
        (V::TypeCon(one, a), V::TypeCon(other, b)) if one == other => {
            Some(all(kernel, depth, a, b, unknowns)?)
        }
        (V::Ctor(one, a), V::Ctor(other, b)) if one == other => {
            Some(all(kernel, depth, a, b, unknowns)?)
        }
        (V::Tuple(a), V::Tuple(b)) => Some(all(kernel, depth, a, b, unknowns)?),
        _ => None,
    };
    match answer {
        Some(true) => Ok(true),
        _ if may_unfold => {
            let pattern = whnf(kernel, pattern)?;
            let target = whnf(kernel, target)?;
            matches_value(kernel, depth, &pattern, &target, unknowns, false)
        }
        _ => Ok(false),
    }
}

fn all(
    kernel: &mut Kernel,
    depth: Lvl,
    patterns: &[Value],
    targets: &[Value],
    unknowns: &mut BTreeMap<Lvl, Option<Value>>,
) -> Result<bool, Refusal> {
    if patterns.len() != targets.len() {
        return Ok(false);
    }
    for (pattern, target) in patterns.iter().zip(targets) {
        if !matches(kernel, depth, pattern, target, unknowns)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn spines(
    kernel: &mut Kernel,
    depth: Lvl,
    patterns: &[Elim],
    targets: &[Elim],
    unknowns: &mut BTreeMap<Lvl, Option<Value>>,
) -> Result<bool, Refusal> {
    if patterns.len() != targets.len() {
        return Ok(false);
    }
    for (pattern, target) in patterns.iter().zip(targets) {
        let same = match (pattern, target) {
            (Elim::App(a), Elim::App(b)) => all(kernel, depth, a, b, unknowns)?,
            (Elim::Proj(a), Elim::Proj(b)) => a == b,
            _ => false,
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(true)
}
