//! A constant where a type names it (`lang.md` 2.10). A constant is a value
//! in hand that is closed, so a type keeps its name, and the name stands for
//! the list of the contents of its cells, every one full. Unfolding the name
//! gives its value form named so: an array in it is the list of its full
//! cells, `[a, b]` is `contents([a, b])` and `[e; n]` is `[.Initialized(e); n]`, at
//! any depth of a record, a tuple or a literal written out.

use crate::class::{self, Class4, class_of};
use crate::eval::{Cx, Unfolding, apply_at, eval_at, force_at, force_at_with};
use crate::value::{Closure, Elim, Env, Head, UnfoldHead, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, TypeConId};
use lus_term::library::Known;
use lus_term::term::Binder;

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
pub(crate) fn named_constant<'r>(
    cx: &Cx<'r>,
    id: GlobalId,
    value: Value<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    // A function names nothing, and that is all its body is read for.
    if cx.signature().body_is_function(cx.store(), id) != Some(false) {
        return Ok(value);
    }
    let Some(decl) = cx.signature().global(id) else {
        return Ok(value);
    };
    if cx
        .signature()
        .builtins()
        .global(Known::PreludeContents)
        .is_none()
    {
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
fn named<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    if depth >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let deeper = depth.saturating_add(1);
    let forced = force_at(cx, *ty, depth)?;
    match &forced {
        Value::Array(parts) => named_cells(cx, &parts.0, value, deeper),
        Value::TypeCon(former, args, ..) => {
            // A value of a type of class `ghost` is no value the program has.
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
fn named_cells<'r>(
    cx: &Cx<'r>,
    elem: &Value<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(contents), Some(content), Some(init), Some(replicate)) = (
        builtins.global(Known::PreludeContents),
        builtins.type_con(Known::PreludeContent),
        builtins.ctor(Known::PreludeContentInitialized),
        builtins.global(Known::PreludeReplicate),
    ) else {
        return Ok(None);
    };
    // A repeat is read as it is written, before it unfolds.
    let seen = force_at_with(cx, *value, depth, Unfolding::No)?;
    if let Value::Rigid(Head::Global(id, ..), spine)
    | Value::Unfold(UnfoldHead::Global(id, ..), spine, _) = &seen
        && *id == replicate
        && let [Elim::App(args)] = spine.as_slice()
        && let [of, count, item] = args.as_ref()
    {
        if is_content(cx, of, content, depth)? {
            return Ok(None);
        }
        let item = named(cx, elem, item, depth)?.unwrap_or(*item);
        let cell = crate::make::type_con_value(cx, content, cx.region().run(vec![*elem]));
        let full = crate::make::ctor_value(cx, init, cx.region().run(vec![*elem, item]));
        let head = crate::make::global_value(cx, replicate)?;
        let args = cx.region().run([cell, *count, full]);
        return Ok(Some(apply_at(cx, head, args, depth)?));
    }
    let list = force_at(cx, *value, depth)?;
    let of = match &list {
        Value::Ctor(id, args, ..)
            if Some(*id) == builtins.ctor(Known::PreludeListPrepend)
                || Some(*id) == builtins.ctor(Known::PreludeListNil) =>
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
    let head = crate::make::global_value(cx, contents)?;
    Ok(Some(apply_at(
        cx,
        head,
        cx.region().run([*elem, items]),
        depth,
    )?))
}

/// True when `of` is `Content(T)`: a list of it is a list of contents.
fn is_content<'r>(
    cx: &Cx<'r>,
    of: &Value<'r>,
    content: TypeConId,
    depth: u32,
) -> Result<bool, CoreError> {
    Ok(matches!(force_at(cx, *of, depth)?, Value::TypeCon(id, _, ..) if id == content))
}

/// The list `list`, each element named at `elem`.
fn named_items<'r>(
    cx: &Cx<'r>,
    elem: &Value<'r>,
    list: &Value<'r>,
    depth: u32,
) -> Result<Value<'r>, CoreError> {
    let Some(cons) = cx.signature().builtins().ctor(Known::PreludeListPrepend) else {
        return Ok(*list);
    };
    if !may_hold_an_array(cx, elem, depth)? {
        return Ok(*list);
    }
    let mut heads = Vec::new();
    let mut rest = *list;
    let end = loop {
        match force_at(cx, rest, depth)? {
            Value::Ctor(id, args, ..) if id == cons => {
                let [of, head, tail] = args.as_ref() else {
                    return Ok(*list);
                };
                let head = named(cx, elem, head, depth)?.unwrap_or(*head);
                heads.push((*of, head));
                rest = *tail;
            }
            other => break other,
        }
    };
    Ok(heads.into_iter().rev().fold(end, |tail, (of, head)| {
        crate::make::ctor_value(cx, cons, cx.region().run(vec![of, head, tail]))
    }))
}

/// True when a value of `ty` may hold an array: an array, a record or a
/// tuple.
fn may_hold_an_array<'r>(cx: &Cx<'r>, ty: &Value<'r>, depth: u32) -> Result<bool, CoreError> {
    Ok(matches!(
        force_at(cx, *ty, depth)?,
        Value::Array(_) | Value::TypeCon(..) | Value::TupleTy(..)
    ))
}

/// A value of the `type` `former` at `arguments`: the constructor it is written
/// with, applied to its fields, each named at its type.
fn named_record<'r>(
    cx: &Cx<'r>,
    former: TypeConId,
    args: &[Value<'r>],
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Value::Ctor(ctor, values, levels) = force_at(cx, *value, depth)? else {
        return Ok(None);
    };
    let Some(decl) = cx.signature().type_con(former) else {
        return Ok(None);
    };
    let params = cx.store().telescope_len(decl.own_params) as usize;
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
    let env =
        crate::eval::former_env(cx, former, levels).extend(cx.region(), given.iter().cloned());
    let Some(named) = named_fields(cx, &fields, env, written, depth)? else {
        return Ok(None);
    };
    let mut all = head.to_vec();
    all.extend(named);
    Ok(Some(crate::make::ctor_value(
        cx,
        ctor,
        cx.region().run(all),
    )))
}

/// The binders of the fields of the constructor `ctor`.
fn ctor_fields<'r>(cx: &Cx<'r>, ctor: CtorId) -> Result<Vec<Binder>, CoreError> {
    let decl = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
    Ok(cx
        .store()
        .telescope(decl.own_fields)
        .ok_or(CoreError::BadId)?
        .to_vec())
}

/// A tuple written out, each field named at its type.
fn named_tuple<'r>(
    cx: &Cx<'r>,
    closure: &Closure<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Value::Tuple(stated, fields) = force_at(cx, *value, depth)? else {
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
    let named = named_fields(cx, &binders, closure.env, &fields, depth)?;
    Ok(named.map(|fields| Value::Tuple(stated, cx.region().run(fields))))
}

/// The fields of a value written out, each named at its type, or `None`
/// when every one stands as it is. A field's type sees the fields before it
/// as named.
fn named_fields<'r>(
    cx: &Cx<'r>,
    binders: &[Binder],
    mut env: Env<'r>,
    values: &[Value<'r>],
    depth: u32,
) -> Result<Option<Vec<Value<'r>>>, CoreError> {
    let mut changed = false;
    let mut out = Vec::with_capacity(values.len());
    for (binder, value) in binders.iter().zip(values) {
        let ty = eval_at(cx, &env, binder.ty, depth)?;
        let field = match named(cx, &ty, value, depth)? {
            Some(named) => {
                changed = true;
                named
            }
            None => *value,
        };
        env = env.push(cx.region(), field);
        out.push(field);
    }
    Ok(changed.then_some(out))
}
