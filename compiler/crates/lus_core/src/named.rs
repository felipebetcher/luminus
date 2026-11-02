//! A constant where a type names it (`lang.md` 2.10). A constant is a value
//! in hand that is closed, so a type keeps its name, and the name stands for
//! the list of the contents of its cells, every one full. Unfolding the name
//! gives its value form named so: an array in it is the list of its full
//! cells, `[a, b]` is `contents([a, b])` and `[e; n]` is `[.Init(e); n]`, at
//! any depth of a record, a tuple or a literal written out.

use crate::class::{self, Class4, class_of};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, Unfolding, apply_at, eval_at, force_at, force_at_with, global_value};
use crate::ids::{CtorId, GlobalId, TypeConId};
use crate::library::Known;
use crate::term::{Binder, Term};
use crate::thin::ThinRc;
use crate::value::{Args, Closure, Elim, Env, Head, UnfoldHead, Value};

/// The value of the constant `id` as a type reads it: `value`, its value
/// form, named at its type. A function names nothing, and neither does a
/// value whose type holds no array.
///
/// # Cost
///
/// Evaluates the type of the global once, then walks `value` through that type
/// once, in [`named`]: an array forces its list spine and names each element;
/// a record or a tuple evaluates each field type under the fields before it. So
/// it is linear in the cells of the value that sit under an array, a record or a
/// tuple, times the cost of the forces and evaluations it makes. A function, or
/// a type that holds no array, returns the value untouched after the type is
/// evaluated. The result is kept by the [`crate::value::Lazy`] that asked, so a
/// global is named once.
///
/// # Called by
///
/// [`crate::value::Lazy::run`].
pub(crate) fn named_constant(
    cx: &Cx,
    id: GlobalId,
    value: Value,
    depth: u32,
) -> Result<Value, CoreError> {
    crate::watch::body(id);
    let Some(decl) = cx.signature().global(id) else {
        return Ok(value);
    };
    let (Some(body), Some(_)) = (
        decl.body,
        cx.signature().builtins().global(Known::PreludeContents),
    ) else {
        return Ok(value);
    };
    if matches!(cx.store().term(body), Some(Term::Lam(..) | Term::Fix(_))) {
        return Ok(value);
    }
    let ty = eval_at(cx, &Env::empty(), decl.ty, depth)?;
    Ok(named(cx, &ty, &value, depth)?.unwrap_or(value))
}

/// `value` named at `ty`, or `None` when it stands as it is: a type with no
/// array in it names nothing, and a list of contents is one already.
///
/// # Mirrors
///
/// `lus_kernel::cells::named` checks this again: a value as a type names it
/// (`lang.md` 2.10).
fn named(cx: &Cx, ty: &Value, value: &Value, depth: u32) -> Result<Option<Value>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let deeper = depth.saturating_add(1);
    let forced = force_at(cx, ty.clone(), depth)?;
    match &forced {
        Value::Array(parts) => named_cells(cx, &parts.0, value, deeper),
        Value::TypeCon(former, args) => {
            // A value of a type of class `0` is no value the program has.
            if class_of(cx, class::Locals::Types(&[]), &forced)? == Class4::Zero {
                return Ok(None);
            }
            named_record(cx, *former, args, value, deeper)
        }
        Value::TupleTy(closure, _) => {
            if class_of(cx, class::Locals::Types(&[]), &forced)? == Class4::Zero {
                return Ok(None);
            }
            named_tuple(cx, closure, value, deeper)
        }
        _ => Ok(None),
    }
}

/// A value of `Array(elem, n)`: the list of its full cells.
fn named_cells(
    cx: &Cx,
    elem: &Value,
    value: &Value,
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(contents), Some(content), Some(init), Some(replicate)) = (
        builtins.global(Known::PreludeContents),
        builtins.type_con(Known::PreludeContent),
        builtins.ctor(Known::PreludeContentCtorInit),
        builtins.global(Known::PreludeReplicate),
    ) else {
        return Ok(None);
    };
    // A repeat is read as it is written, before it unfolds.
    let seen = force_at_with(cx, value.clone(), depth, Unfolding::No)?;
    if let Value::Rigid(Head::Global(id), spine) | Value::Unfold(UnfoldHead::Global(id), spine, _) =
        &seen
        && *id == replicate
        && let [Elim::App(args)] = spine.as_slice()
        && let [of, count, item] = args.as_ref()
    {
        if is_content(cx, of, content, depth)? {
            return Ok(None);
        }
        let item = named(cx, elem, item, depth)?.unwrap_or_else(|| item.clone());
        let cell = Value::TypeCon(content, ThinRc::from(vec![elem.clone()]));
        let full = Value::Ctor(init, ThinRc::from(vec![elem.clone(), item]));
        let head = global_value(cx, replicate)?;
        let args = Args::from([cell, count.clone(), full]);
        return Ok(Some(apply_at(cx, head, args, depth)?));
    }
    let list = force_at(cx, value.clone(), depth)?;
    let of = match &list {
        Value::Ctor(id, args)
            if Some(*id) == builtins.ctor(Known::PreludeListCtorCons)
                || Some(*id) == builtins.ctor(Known::PreludeListCtorNil) =>
        {
            args.first().cloned()
        }
        _ => None,
    };
    let Some(of) = of else {
        return Ok(None);
    };
    if is_content(cx, &of, content, depth)? {
        return Ok(None);
    }
    let items = named_items(cx, elem, &list, depth)?;
    let head = global_value(cx, contents)?;
    Ok(Some(apply_at(
        cx,
        head,
        Args::from([elem.clone(), items]),
        depth,
    )?))
}

/// True when `of` is `Content(T)`: a list of it is a list of contents.
fn is_content(cx: &Cx, of: &Value, content: TypeConId, depth: u32) -> Result<bool, CoreError> {
    Ok(matches!(force_at(cx, of.clone(), depth)?, Value::TypeCon(id, _) if id == content))
}

/// The list `list`, each element named at `elem`.
fn named_items(cx: &Cx, elem: &Value, list: &Value, depth: u32) -> Result<Value, CoreError> {
    let Some(cons) = cx.signature().builtins().ctor(Known::PreludeListCtorCons) else {
        return Ok(list.clone());
    };
    if !may_hold_an_array(cx, elem, depth)? {
        return Ok(list.clone());
    }
    let mut heads = Vec::new();
    let mut rest = list.clone();
    let end = loop {
        match force_at(cx, rest.clone(), depth)? {
            Value::Ctor(id, args) if id == cons => {
                let [of, head, tail] = args.as_ref() else {
                    return Ok(list.clone());
                };
                let head = named(cx, elem, head, depth)?.unwrap_or_else(|| head.clone());
                heads.push((of.clone(), head));
                rest = tail.clone();
            }
            other => break other,
        }
    };
    Ok(heads.into_iter().rev().fold(end, |tail, (of, head)| {
        Value::Ctor(cons, ThinRc::from(vec![of, head, tail]))
    }))
}

/// True when a value of `ty` may hold an array: an array, a record or a
/// tuple.
fn may_hold_an_array(cx: &Cx, ty: &Value, depth: u32) -> Result<bool, CoreError> {
    Ok(matches!(
        force_at(cx, ty.clone(), depth)?,
        Value::Array(_) | Value::TypeCon(..) | Value::TupleTy(..)
    ))
}

/// A value of the `type` `former` at `args`: the constructor it is written
/// with, applied to its fields, each named at its type.
fn named_record(
    cx: &Cx,
    former: TypeConId,
    args: &[Value],
    value: &Value,
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let Value::Ctor(ctor, values) = force_at(cx, value.clone(), depth)? else {
        return Ok(None);
    };
    let Some(decl) = cx.signature().type_con(former) else {
        return Ok(None);
    };
    let params = cx.store().telescope_len(decl.params) as usize;
    let fields = ctor_fields(cx, ctor)?;
    let (Some(given), Some(head), Some(written)) = (
        args.get(..params),
        values.get(..params),
        values.get(params..),
    ) else {
        return Ok(None);
    };
    if written.len() != fields.len() {
        return Ok(None);
    }
    let env = Env::empty().extend(given.iter().cloned());
    let Some(named) = named_fields(cx, &fields, env, written, depth)? else {
        return Ok(None);
    };
    let mut all = head.to_vec();
    all.extend(named);
    Ok(Some(Value::Ctor(ctor, ThinRc::from(all))))
}

/// The binders of the fields of the constructor `ctor`.
fn ctor_fields(cx: &Cx, ctor: CtorId) -> Result<Vec<Binder>, CoreError> {
    let decl = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
    Ok(cx
        .store()
        .telescope(decl.fields)
        .ok_or(CoreError::BadId)?
        .to_vec())
}

/// A tuple written out, each field named at its type.
fn named_tuple(
    cx: &Cx,
    closure: &Closure,
    value: &Value,
    depth: u32,
) -> Result<Option<Value>, CoreError> {
    let Value::Tuple(stated, fields) = force_at(cx, value.clone(), depth)? else {
        return Ok(None);
    };
    let binders = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if binders.len() != fields.len() {
        return Ok(None);
    }
    let named = named_fields(cx, &binders, closure.env.clone(), &fields, depth)?;
    Ok(named.map(|fields| Value::Tuple(stated, ThinRc::from(fields))))
}

/// The fields of a value written out, each named at its type, or `None`
/// when every one stands as it is. A field's type sees the fields before it
/// as named.
fn named_fields(
    cx: &Cx,
    binders: &[Binder],
    mut env: Env,
    values: &[Value],
    depth: u32,
) -> Result<Option<Vec<Value>>, CoreError> {
    let mut changed = false;
    let mut out = Vec::with_capacity(values.len());
    for (binder, value) in binders.iter().zip(values) {
        let ty = eval_at(cx, &env, binder.ty, depth)?;
        let field = match named(cx, &ty, value, depth)? {
            Some(named) => {
                changed = true;
                named
            }
            None => value.clone(),
        };
        env = env.push(field.clone());
        out.push(field);
    }
    Ok(changed.then_some(out))
}
