//! The names of the prelude that the checker builds terms with: the
//! content of a cell and the list of the contents of an array (`lang.md`
//! 2.10).
//!
//! A `T` where a `Content(T)` is asked is its `.Initialized`, and a `List(T)` where
//! a `List(Content(T))` is asked is `contents` of it: [`coercion`] says
//! which, and the two terms are built here.

use lus_core::error::CoreError;
use lus_core::eval::Unfolding;
use lus_core::ids::{GlobalId, Name, Origin, TermId};
use lus_core::library::Known;
use lus_core::term::{Binder, Term};
use lus_core::value::{Elim, Env, Head, UnfoldHead, Value};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// The name of a binder the checker made, which the printer writes `_`.
pub const HIDDEN: Name = Name(0);

/// A builtin the checker needs, or LUS9003 when the prelude sets none.
fn builtin<'r, X>(found: Option<X>) -> Elab<'r, X> {
    found.ok_or(ElabError::Core(CoreError::BadId))
}

/// A global applied to values, evaluated.
fn apply<'r>(ctx: &mut Ctx<'_, 'r>, global: GlobalId, args: &[Value<'r>]) -> Elab<'r, Value<'r>> {
    let head = ctx.add_mention(lus_core::make::Head::Global(global), Origin::CHECKER);
    let mut terms = Vec::with_capacity(args.len());
    for arg in args {
        terms.push(ctx.quote(arg)?);
    }
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    let app = ctx.add(Term::App(head, range), Origin::CHECKER);
    ctx.eval(app)
}

/// `Natural` of the prelude.
pub fn nat_type<'r>(ctx: &Ctx<'_, 'r>) -> Elab<'r, Value<'r>> {
    let nat = builtin(
        ctx.cx()
            .signature()
            .builtins()
            .type_con(Known::PreludeNatural),
    )?;
    Ok(lus_core::make::type_con_value(
        ctx.cx(),
        nat,
        ctx.cx().region().run(Vec::new()),
    ))
}

/// `List(T)`.
pub fn list_type<'r>(ctx: &Ctx<'_, 'r>, elem: Value<'r>) -> Elab<'r, Value<'r>> {
    let list = builtin(ctx.cx().signature().builtins().type_con(Known::PreludeList))?;
    Ok(lus_core::make::type_con_value(
        ctx.cx(),
        list,
        ctx.cx().region().run([elem]),
    ))
}

/// `contents(T, items)`: a list of values as a list of full contents.
pub fn contents<'r>(
    ctx: &mut Ctx<'_, 'r>,
    elem: Value<'r>,
    items: Value<'r>,
) -> Elab<'r, Value<'r>> {
    let id = builtin(
        ctx.cx()
            .signature()
            .builtins()
            .global(Known::PreludeContents),
    )?;
    apply(ctx, id, &[elem, items])
}

/// The value given to a binder, or bound to a name, as the types after it
/// name it (`lang.md` 2.10). An `Array(T, n)` in a type is the list of the
/// contents of its cells. A value of it that is a list of values of `T`, an
/// array written out, `[a, b]` or `[e; n]`, or a constant whose value is
/// one, is a literal there: `[a, b]` is `contents([a, b])` and `[e; n]` is
/// `[.Initialized(e); n]`, every cell full. The rule reaches into the fields of a
/// record and of a tuple written out, and into the elements of a literal,
/// at any depth. Any other value is a list of contents already, and stands
/// as it is: a name of an array the program has in hand is the list of the
/// contents of its cells, every one full.
pub fn as_named<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    value: Value<'r>,
) -> Elab<'r, Value<'r>> {
    // A library with no `contents` names no content of a cell.
    if ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeContents)
        .is_none()
    {
        return Ok(value);
    }
    Ok(named(ctx, Way::Named, ty, &value, 0)?.unwrap_or(value))
}

/// [`as_named`] of a value whose type holds an array, or `None` when it
/// stands as it is: a type with no array names nothing.
pub fn named_cells_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    value: &Value<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    if ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeContents)
        .is_none()
    {
        return Ok(None);
    }
    named(ctx, Way::Named, ty, value, 0)
}

/// Which way a value is read: as the types name it, or as the program
/// has it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Way {
    /// As a type names it: an array of values is the list of its full
    /// cells.
    Named,
    /// As the program has it, the inverse: the list of the full cells of
    /// an array is the array of their values.
    Written,
}

/// A value as the program has it, where [`as_named`] gave it as the types
/// name it (`lang.md` 2.10, 2.15). At an `Array(T, n)`, `contents(items)` is
/// `items` and `[.Initialized(e); n]` is `[e; n]`, at any depth of a record, a
/// tuple or a literal written out: what the checker computes for a key is
/// the array's values, the value form the code receives, and never the
/// list of contents a type reads, which no program holds.
pub fn as_written<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    value: Value<'r>,
) -> Elab<'r, Value<'r>> {
    if ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeContents)
        .is_none()
    {
        return Ok(value);
    }
    Ok(named(ctx, Way::Written, ty, &value, 0)?.unwrap_or(value))
}

/// A value of `Array(elem, n)` as the program has it, or `None` when it is
/// no list of full cells and stands as it is.
fn written_cells<'r>(
    ctx: &mut Ctx<'_, 'r>,
    elem: &Value<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Elab<'r, Option<Value<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let contents = builtin(builtins.global(Known::PreludeContents))?;
    let replicate = builtin(builtins.global(Known::PreludeReplicate))?;
    let init = builtin(builtins.ctor(Known::PreludeContentInitialized))?;
    // A list that carries its length is the list.
    let mut seen = lus_core::eval::force_at_with(ctx.cx(), *value, 0, Unfolding::No)?;
    if let Value::Rigid(Head::Form(form), spine) = &seen
        && spine.is_empty()
        && let lus_core::value::FormValue::Sized(list, _) = &**form
    {
        let list = *list;
        seen = lus_core::eval::force_at_with(ctx.cx(), list, 0, Unfolding::No)?;
    }
    let (Value::Rigid(Head::Global(id, ..), spine)
    | Value::Unfold(UnfoldHead::Global(id, ..), spine, _)) = &seen
    else {
        return Ok(None);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    if *id == contents
        && let [_, items] = args.as_ref()
    {
        let items = match may_hold_literals(ctx, elem)? {
            true => named_items(ctx, Way::Written, elem, items, depth)?,
            false => *items,
        };
        return Ok(Some(items));
    }
    if *id == replicate
        && let [_, count, cell] = args.as_ref()
        && let Value::Ctor(made, fields, ..) = ctx.force(cell)?
        && made == init
        && let [_, item] = fields.as_ref()
    {
        let item = named(ctx, Way::Written, elem, item, depth)?.unwrap_or(*item);
        let args = [*elem, *count, item];
        return Ok(Some(apply(ctx, replicate, &args)?));
    }
    Ok(None)
}

/// [`as_named`], or `None` when the value stands as it is.
fn named<'r>(
    ctx: &mut Ctx<'_, 'r>,
    way: Way,
    ty: &Value<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Elab<'r, Option<Value<'r>>> {
    if depth >= lus_core::error::MAX_DEPTH {
        return Err(ElabError::Core(CoreError::TooDeep));
    }
    let deeper = depth.saturating_add(1);
    let forced = ctx.force(ty)?;
    // A value of a type of class `ghost` is no value the program has: a list
    // there is no array.
    let record = matches!(forced, Value::TypeCon(..) | Value::TupleTy(..));
    if !record && !matches!(forced, Value::Array(_)) {
        return Ok(None);
    }
    if record && crate::roles::class_here(ctx, &forced)? == lus_core::class::Class4::Zero {
        return Ok(None);
    }
    if let Some(cast) = named_cast(ctx, way, value, deeper)? {
        return Ok(Some(cast));
    }
    // Only a value written out has fields to name.
    if record && !matches!(written(ctx, value)?, Value::Ctor(..) | Value::Tuple(..)) {
        return Ok(None);
    }
    match forced {
        Value::Array(parts) => match way {
            Way::Named => named_cells(ctx, &parts.0, value, deeper),
            Way::Written => written_cells(ctx, &parts.0, value, deeper),
        },
        Value::TypeCon(former, args, ..) => named_record(ctx, way, former, &args, value, deeper),
        Value::TupleTy(closure, _) => {
            let Value::Tuple(stated, fields) = written(ctx, value)? else {
                return Ok(None);
            };
            let binders = ctx.cx().store().telescope(closure.telescope);
            let binders = binders.ok_or(CoreError::BadId)?.to_vec();
            if binders.len() != fields.len() {
                return Ok(None);
            }
            let fields = named_fields(ctx, way, &binders, closure.env, &fields, deeper)?;
            Ok(fields.map(|fields| Value::Tuple(stated, ctx.cx().region().run(fields))))
        }
        _ => Ok(None),
    }
}

/// A `cast` whose value is named, or `None` when `value` is no cast or what
/// it wraps stands as it is. The checker gives a value
/// the type its place asks by a cast (`lang.md` 3.4), and a type names the
/// cast as the call it is. The value it wraps is given at `Family(from)`,
/// so it is named at that type, as an argument of any other call is
/// (`lang.md` 2.10): `[a, b]` cast to `Array(T, n)` is the cast of
/// `contents([a, b])`.
fn named_cast<'r>(
    ctx: &mut Ctx<'_, 'r>,
    way: Way,
    value: &Value<'r>,
    depth: u32,
) -> Elab<'r, Option<Value<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let seen = lus_core::eval::force_at_with(ctx.cx(), *value, 0, Unfolding::No)?;
    let (Value::Rigid(Head::Global(id, ..), spine)
    | Value::Unfold(UnfoldHead::Global(id, ..), spine, _)) = &seen
    else {
        return Ok(None);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    // Where the value wrapped is among the arguments, and the family with
    // what it is applied to there.
    let (at, family, family_args) = if builtins.global(Known::PreludeCast) == Some(*id)
        && let [_, from, _, family, _, _] = args.as_ref()
    {
        (4, family, vec![*from])
    } else {
        return Ok(None);
    };
    let ty = lus_core::eval::apply(ctx.cx(), *family, ctx.cx().region().run(family_args))?;
    let Some(wrapped) = args.get(at) else {
        return Ok(None);
    };
    let Some(wrapped) = named(ctx, way, &ty, wrapped, depth)? else {
        return Ok(None);
    };
    let mut args = args.to_vec();
    if let Some(slot) = args.get_mut(at) {
        *slot = wrapped;
    }
    Ok(Some(apply(ctx, *id, &args)?))
}

/// A value as it is written, a constant read as its value: a call is not
/// computed to look for a value written out in what it gives.
fn written<'r>(ctx: &mut Ctx<'_, 'r>, value: &Value<'r>) -> Elab<'r, Value<'r>> {
    Ok(lus_core::eval::force_written(ctx.cx(), *value, 0)?)
}

/// A value of `Array(elem, n)` where a type names it.
fn named_cells<'r>(
    ctx: &mut Ctx<'_, 'r>,
    elem: &Value<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Elab<'r, Option<Value<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    // A repeat is read as it is written, before it unfolds.
    let seen = lus_core::eval::force_at_with(ctx.cx(), *value, 0, Unfolding::No)?;
    if let Value::Rigid(Head::Global(id, ..), spine)
    | Value::Unfold(UnfoldHead::Global(id, ..), spine, _) = &seen
        && builtins.global(Known::PreludeReplicate) == Some(*id)
        && let [Elim::App(args)] = spine.as_slice()
        && let [of, count, item] = args.as_ref()
    {
        if !of_values(ctx, of, elem)? {
            return Ok(None);
        }
        let content = builtin(builtins.type_con(Known::PreludeContent))?;
        let init = builtin(builtins.ctor(Known::PreludeContentInitialized))?;
        let replicate = builtin(builtins.global(Known::PreludeReplicate))?;
        let item = named(ctx, Way::Named, elem, item, depth)?.unwrap_or(*item);
        let cell =
            lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![*elem]));
        let full =
            lus_core::make::ctor_value(ctx.cx(), init, ctx.cx().region().run(vec![*elem, item]));
        let args = [cell, *count, full];
        let list = apply(ctx, replicate, &args)?;
        // A count that is no number leaves the length to a proof, which the
        // list carries where it stands for the array (`lang.md` 2.10).
        if matches!(ctx.force(count)?, Value::Nat(_)) {
            return Ok(Some(list));
        }
        let length = builtin(builtins.global(Known::PreludeLengthOfReplicateIsCount))?;
        let proof = apply(ctx, length, &args)?;
        return Ok(Some(lus_core::eval::form_value(
            ctx.cx().region(),
            lus_core::value::FormValue::Sized(list, proof),
        )));
    }
    // The list as it computes: a constant whose value is a literal is that
    // literal, and its name is no list of values (`lang.md` 2.10).
    let list = ctx.force(value)?;
    let of = match &list {
        Value::Ctor(id, args, ..)
            if builtins.ctor(Known::PreludeListPrepend) == Some(*id)
                || builtins.ctor(Known::PreludeListNil) == Some(*id) =>
        {
            args.first().cloned()
        }
        _ => None,
    };
    let Some(of) = of else {
        return Ok(None);
    };
    if !of_values(ctx, &of, elem)? {
        return Ok(None);
    }
    let items = match may_hold_literals(ctx, elem)? {
        true => named_items(ctx, Way::Named, elem, &list, depth)?,
        false => list,
    };
    Ok(Some(contents(ctx, *elem, items)?))
}

/// True when a list whose elements are of `of` is a list of values of
/// `elem`, and no list of contents of it.
fn of_values<'r>(ctx: &mut Ctx<'_, 'r>, of: &Value<'r>, elem: &Value<'r>) -> Elab<'r, bool> {
    crate::call::converts_as_is(ctx, of, elem)
}

/// True when a value of `ty` may hold an array that a literal writes out:
/// an array, a record or a tuple.
fn may_hold_literals<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    Ok(matches!(
        ctx.force(ty)?,
        Value::Array(_) | Value::TypeCon(..) | Value::TupleTy(..)
    ))
}

/// The list of values `list`, each named at `elem`.
fn named_items<'r>(
    ctx: &mut Ctx<'_, 'r>,
    way: Way,
    elem: &Value<'r>,
    list: &Value<'r>,
    depth: u32,
) -> Elab<'r, Value<'r>> {
    let builtins = *ctx.cx().signature().builtins();
    let mut heads = Vec::new();
    let mut rest = *list;
    let end = loop {
        match ctx.force(&rest)? {
            Value::Ctor(id, args, ..) if builtins.ctor(Known::PreludeListPrepend) == Some(id) => {
                let [of, head, tail] = args.as_ref() else {
                    return Ok(*list);
                };
                let head = named(ctx, way, elem, head, depth)?.unwrap_or(*head);
                heads.push((*of, head));
                rest = *tail;
            }
            other => break other,
        }
        if heads.len() > MAX_ITEMS {
            return Err(ElabError::Core(CoreError::TooDeep));
        }
    };
    let cons = builtin(builtins.ctor(Known::PreludeListPrepend))?;
    Ok(heads.into_iter().rev().fold(end, |tail, (of, head)| {
        lus_core::make::ctor_value(ctx.cx(), cons, ctx.cx().region().run(vec![of, head, tail]))
    }))
}

/// The most elements of a literal whose elements are named one by one.
const MAX_ITEMS: usize = 1 << 16;

/// A value of the `type` `former` at `arguments` where a type names it: a
/// constructor applied to its fields, each named at its type.
fn named_record<'r>(
    ctx: &mut Ctx<'_, 'r>,
    way: Way,
    former: lus_core::ids::TypeConId,
    args: &[Value<'r>],
    value: &Value<'r>,
    depth: u32,
) -> Elab<'r, Option<Value<'r>>> {
    let Value::Ctor(ctor, values, at) = written(ctx, value)? else {
        return Ok(None);
    };
    let Some(decl) = ctx.cx().signature().type_con(former) else {
        return Ok(None);
    };
    let params = ctx.cx().store().telescope_len(decl.own_params) as usize;
    let fields = ctx
        .cx()
        .signature()
        .ctor(ctor)
        .and_then(|decl| ctx.cx().store().telescope(decl.own_fields))
        .ok_or(CoreError::BadId)?
        .to_vec();
    let (Some(given), Some(written), Some(head)) = (
        args.get(..params),
        values.get(params..),
        values.get(..params),
    ) else {
        return Ok(None);
    };
    if written.len() != fields.len() {
        return Ok(None);
    }
    let env = lus_core::eval::former_env(ctx.cx(), former, at)
        .extend(ctx.cx().region(), given.iter().cloned());
    let Some(named) = named_fields(ctx, way, &fields, env, written, depth)? else {
        return Ok(None);
    };
    let mut all = head.to_vec();
    all.extend(named);
    Ok(Some(lus_core::make::ctor_value(
        ctx.cx(),
        ctor,
        ctx.cx().region().run(all),
    )))
}

/// The fields of a value written out, each named at its type, or `None`
/// when every one stands as it is. A field's type sees the earlier fields
/// as named.
fn named_fields<'r>(
    ctx: &mut Ctx<'_, 'r>,
    way: Way,
    binders: &[Binder],
    mut env: Env<'r>,
    values: &[Value<'r>],
    depth: u32,
) -> Elab<'r, Option<Vec<Value<'r>>>> {
    let mut changed = false;
    let mut fields = Vec::with_capacity(values.len());
    for (binder, value) in binders.iter().zip(values) {
        let ty = ctx.eval_in(&env, binder.ty)?;
        let field = match named(ctx, way, &ty, value, depth)? {
            Some(field) => {
                changed = true;
                field
            }
            None => *value,
        };
        env = env.push(ctx.cx().region(), field);
        fields.push(field);
    }
    Ok(changed.then_some(fields))
}

/// `T` when a type is `Content(T)`.
pub fn content_elem<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Value<'r>>> {
    let content = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeContent);
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, args, ..) if Some(id) == content => args.first().cloned(),
        _ => None,
    })
}

/// `T` when a type is `List(T)`.
pub fn list_elem<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Value<'r>>> {
    let list = ctx.cx().signature().builtins().type_con(Known::PreludeList);
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, args, ..) if Some(id) == list => args.first().cloned(),
        _ => None,
    })
}

/// How a value stands where another type is asked (`lang.md` 2.10): as
/// itself, as `.Initialized(v)` where a `Content(T)` is asked, or as
/// `contents(items)` where a `List(Content(T))` is asked.
#[derive(Clone, Debug)]
pub enum Coercion<'r> {
    /// The value as it is.
    Itself,
    /// A `T` where a `Content(T)` is asked: its `.Initialized`, with `T`.
    Init(Value<'r>),
    /// A `List(T)` where a `List(Content(T))` is asked: `contents` of it,
    /// with `T`.
    Contents(Value<'r>),
}

/// True when a type is still an unknown, or is a `Content` already: no
/// coercion is made from it.
fn content_or_unknown<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let forced = ctx.force(ty)?;
    Ok(matches!(forced, Value::Flex(..)) || content_elem(ctx, &forced)?.is_some())
}

/// The coercion from a value of type `found` to the type `expected`. An
/// unknown on the side of the value is left to unification, so that a
/// `Content` value is never wrapped twice.
pub fn coercion<'r>(
    ctx: &mut Ctx<'_, 'r>,
    found: &Value<'r>,
    expected: &Value<'r>,
) -> Elab<'r, Coercion<'r>> {
    if let Some(elem) = content_elem(ctx, expected)? {
        if content_or_unknown(ctx, found)? {
            return Ok(Coercion::Itself);
        }
        return Ok(Coercion::Init(elem));
    }
    if let Some(item) = list_elem(ctx, expected)?
        && let Some(elem) = content_elem(ctx, &item)?
        && let Some(found_item) = list_elem(ctx, found)?
        && !content_or_unknown(ctx, &found_item)?
    {
        return Ok(Coercion::Contents(elem));
    }
    Ok(Coercion::Itself)
}

/// The term `.Initialized(value)` of `Content(elem)`.
pub fn init_term<'r>(
    ctx: &mut Ctx<'_, 'r>,
    elem: &Value<'r>,
    value: TermId,
    origin: Origin,
) -> Elab<'r, TermId> {
    let id = builtin(
        ctx.cx()
            .signature()
            .builtins()
            .ctor(Known::PreludeContentInitialized),
    )?;
    let head = ctx.add_mention(lus_core::make::Head::Ctor(id), origin);
    let elem = ctx.quote(elem)?;
    let range = ctx.cx_mut().store_mut().add_terms(&[elem, value]);
    Ok(ctx.add(Term::App(head, range), origin))
}

/// The term `contents(elem, items)` of `List(Content(elem))`.
pub fn contents_term<'r>(
    ctx: &mut Ctx<'_, 'r>,
    elem: &Value<'r>,
    items: TermId,
    origin: Origin,
) -> Elab<'r, TermId> {
    let id = builtin(
        ctx.cx()
            .signature()
            .builtins()
            .global(Known::PreludeContents),
    )?;
    let head = ctx.add_mention(lus_core::make::Head::Global(id), origin);
    let elem = ctx.quote(elem)?;
    let range = ctx.cx_mut().store_mut().add_terms(&[elem, items]);
    Ok(ctx.add(Term::App(head, range), origin))
}
