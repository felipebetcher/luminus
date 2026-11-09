//! Arrays and the lists that are their contents (`lang.md` 2.10, 2.11): the
//! type of an array, of a list literal and of a repeat; a literal checked
//! against an array; and, in an erased position, a list of contents that
//! stands for an array once its length is decided.

use lus_term::check::Kind;
use lus_term::ids::{GlobalId, Origin, TermId};
use lus_term::library::Known;
use lus_term::store::Terms;
use lus_term::term::{SortClass, Term};

use crate::class::{self, Class4};
use crate::conv::conv;
use crate::eval::whnf;
use crate::eval::{binder_type, binders, eval};
use crate::typing::{Context, Local, Position, check, is_type, type_of};
use crate::value::Few;
use crate::value::few;
use crate::value::{Elim, Value, ValueKind};
use crate::{Kernel, Refusal, Why, arith};

/// `Natural`, as a value.
fn nat_type<S: Terms>(kernel: &Kernel<'_, S>, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().type_con(Known::PreludeNatural) {
        Some(nat) => Ok(Value::new(ValueKind::type_con(nat, Few::new()))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

// ---- the terms ---------------------------------------------------------------------

/// The type of `Array(elem, count)`: `elem` is a type of class `linear` or `free`, and
/// `count` is a `Natural` (`lang.md` 2.10).
///
/// # Cost
///
/// One [`is_type`] and one [`eval`] of `elem`, one [`class::class_of`] of its
/// value, and one [`check`] of `count` against `Natural`: each of the terms is checked
/// once, and the cost is that of those calls.
///
/// # Called by
///
/// `crate::typing::type_of_term`.
pub(crate) fn array_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    elem: TermId,
    len: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let level = is_type(kernel, &cx.erased(), elem)?;
    let elem_ty = eval(kernel, cx.env(), elem)?;
    if class::class_of(kernel, cx, &elem_ty)? == Class4::Zero {
        return Err(kernel.refuse(at, Why::Class));
    }
    let nat = nat_type(kernel, at)?;
    check(kernel, &cx.erased(), len, &nat)?;
    Ok(Value::new(ValueKind::Sort(level, SortClass::One)))
}

/// The type of `[a, b]`: a `List` of `elem`.
///
/// # Cost
///
/// One [`is_type`] and one [`eval`] of `elem`, then one [`check`] of each item
/// against it: linear in the number of items, plus the cost of each check.
///
/// # Called by
///
/// `crate::typing::type_of_term`.
pub(crate) fn list_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    elem: TermId,
    items: &[TermId],
    at: Origin,
) -> Result<Value, Refusal> {
    is_type(kernel, &cx.erased(), elem)?;
    let elem_ty = eval(kernel, cx.env(), elem)?;
    for &item in items {
        check(kernel, cx, item, &elem_ty)?;
    }
    list_of(kernel, elem_ty, at)
}

/// The type of `[item; count]`: a `List` of `elem`, with `count` a `Natural`.
///
/// # Cost
///
/// One [`is_type`] and one [`eval`] of `elem`, one [`check`] of `item` and one of
/// `count`.
///
/// # Called by
///
/// `crate::typing::type_of_term`.
pub(crate) fn repeat_type<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    elem: TermId,
    item: TermId,
    count: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    is_type(kernel, &cx.erased(), elem)?;
    let elem_ty = eval(kernel, cx.env(), elem)?;
    check(kernel, cx, item, &elem_ty)?;
    let nat = nat_type(kernel, at)?;
    check(kernel, &cx.erased(), count, &nat)?;
    list_of(kernel, elem_ty, at)
}

/// Checks `[a, b]` or `[item; count]` against `Array(T, n)`, and says
/// whether `term` was one of them against an array. The literal is a value
/// of the array when its element type converts with `T` and the number of
/// its items, or its count, converts with `n` (`lang.md` 2.10); otherwise it
/// is a `List`, typed as one.
///
/// # Cost
///
/// Copies the list of items, then one [`whnf`] of `expected`, one [`is_type`],
/// [`eval`] and [`conv`] of the element type, one [`check`] of each item
/// against `T` (linear in the number of items) and one [`conv`] of the length
/// with `n`.
///
/// # Mirrors
///
/// `lus_elab::expr::check_array`, an array literal against an array type,
/// `lang.md` 2.10.
///
/// # Called by
///
/// `crate::typing::check_in`.
pub(crate) fn array_value<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    let literal = match store.term(term) {
        Some(Term::List(elem, items)) => (elem, Shape::Items(store.terms(items).to_vec())),
        Some(Term::Repeat(elem, item, count)) => (elem, Shape::Repeat(item, count)),
        _ => return Ok(false),
    };
    let expected = whnf(kernel, expected)?;
    let ValueKind::Array(elem_ty, len) = expected.kind() else {
        return Ok(false);
    };
    let at = store.origin(term).unwrap_or(Origin::CHECKER);
    let (elem, shape) = literal;
    is_type(kernel, &cx.erased(), elem)?;
    let written = eval(kernel, cx.env(), elem)?;
    if !conv(kernel, cx.depth(), &written, elem_ty)? {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    let length = match shape {
        Shape::Repeat(item, count) => {
            check(kernel, cx, item, elem_ty)?;
            let nat = nat_type(kernel, at)?;
            check(kernel, &cx.erased(), count, &nat)?;
            eval(kernel, cx.env(), count)?
        }
        Shape::Items(items) => {
            for &item in &items {
                check(kernel, cx, item, elem_ty)?;
            }
            Value::new(ValueKind::Nat(items.len().into()))
        }
    };
    if !conv(kernel, cx.depth(), &length, len)? {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    Ok(true)
}

/// `value`, of the type `expected`, as a type names it (`lang.md` 2.10). An
/// `Array(T, n)` in a type is the list of the contents of its cells, and a
/// value of it that is a list of values of `T` is a literal, whose cells
/// are full: `[a, b]` is `contents([a, b])`, and `[e; n]` is
/// `[.Initialized(e); n]`. The rule reaches into the fields of a record and of a
/// tuple written out, and into the elements of a literal, at any depth. Any
/// other value stands as it is: a list of contents given for an array is
/// that list already, and a name in hand, a constant's too, is the list of
/// its full cells.
///
/// # Cost
///
/// Walks the whole value written out on every call, with nothing kept: a list
/// literal is read cell by cell, one [`whnf`] and one naming of the element for
/// each, up to `MAX_ITEMS` (65536) cells before it refuses with [`Why::Limit`];
/// a record or a tuple evaluates the type of each field under the fields before
/// it ([`binder_type`], so quadratic in the fields); and each element that is
/// itself an array, a record or a tuple is walked the same way. A value of a type
/// that holds no array costs one [`whnf`] of the type and one class.
///
/// # Mirrors
///
/// `lus_core::named::named`, a value as a type names it, `lang.md` 2.10.
///
/// # Called by
///
/// `crate::forms::type_of_form`, `crate::typing::read_held_paths`,
/// `crate::typing::value_at`, `crate::statics::check_cell`.
pub(crate) fn named<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
    expected: &Value,
) -> Result<Value, Refusal> {
    let at = Origin::CHECKER;
    crate::eval::enter(kernel, at)?;
    let found = named_at(kernel, cx, value, expected);
    crate::eval::leave(kernel);
    Ok(found?.unwrap_or_else(|| value.clone()))
}

/// [`named`], or `None` when the value stands as it is.
fn named_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
    expected: &Value,
) -> Result<Option<Value>, Refusal> {
    let ty = whnf(kernel, expected)?;
    // A value of a type of class `ghost` is none the program has, and a proof
    // is not computed to look for a literal in it.
    let holds = match ty.kind() {
        ValueKind::Array(..) => true,
        ValueKind::TypeCon(..) | ValueKind::TupleTy(..) => {
            class::class_of(kernel, cx, &ty)? != Class4::Zero
        }
        _ => false,
    };
    if !holds {
        return Ok(None);
    }
    // A constant is a value in hand that is closed, so a type names it by
    // its name: the name stands as it is, and unfolds to its value form,
    // named so, only where a step needs what the constant holds.
    if crate::eval::names_constant(kernel, value)? {
        return Ok(None);
    }
    if let Some(cast) = named_cast(kernel, cx, value)? {
        return Ok(Some(cast));
    }
    match ty.kind() {
        ValueKind::Array(elem, _) => named_cells(kernel, cx, value, elem),
        ValueKind::TypeCon(id, args, ..) => {
            let written = whnf(kernel, value)?;
            let ValueKind::Ctor(ctor, values, ..) = written.kind() else {
                return Ok(None);
            };
            let Some((params, _)) = crate::size::constructors(kernel, *id, args)? else {
                return Ok(None);
            };
            let (Some(head), Some(fields)) =
                (values.get(..params.len()), values.get(params.len()..))
            else {
                return Ok(None);
            };
            let binders = crate::size::ctor_fields(kernel, *ctor)?;
            if binders.len() != fields.len() {
                return Ok(None);
            }
            let types = Types::Env(crate::value::Env::new().extend(&params));
            let Some(fields) = named_fields(kernel, cx, &binders, types, fields)? else {
                return Ok(None);
            };
            let mut all = head.to_vec();
            all.extend(fields);
            Ok(Some(Value::new(ValueKind::ctor(*ctor, all.into()))))
        }
        ValueKind::TupleTy(telescope, _) => {
            let written = whnf(kernel, value)?;
            let ValueKind::Tuple(fields) = written.kind() else {
                return Ok(None);
            };
            let binders = binders(kernel, telescope, Origin::CHECKER)?;
            if binders.len() != fields.len() {
                return Ok(None);
            }
            let types = Types::Telescope(telescope);
            let fields = named_fields(kernel, cx, &binders, types, fields)?;
            Ok(fields.map(|fields| Value::new(ValueKind::Tuple(fields.into()))))
        }
        _ => Ok(None),
    }
}

/// A call of `cast` with the value it wraps named, or `None` when `value`
/// is no cast or what it wraps stands as it is. A cast gives a value the type its place asks (`lang.md` 3.4) and compiles to
/// that value, so a type that names the cast names the value: a literal
/// there is the list of its cells, every one full (`lang.md` 2.10). The
/// value is given at `Family(from)`, and named at that type.
fn named_cast<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let cast = builtins.global(Known::PreludeCast);
    if cast.is_none() {
        return Ok(None);
    }
    let head = crate::eval::whnf_to(kernel, value, &[cast])?;
    let ValueKind::Global(id, spine, ..) = head.kind() else {
        return Ok(None);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    // Where the value wrapped is among the arguments, and the family with
    // what it is applied to there.
    let (at, family, given) = if cast == Some(*id)
        && let [_, from, _, family, _, _] = args.as_slice()
    {
        (4, family, vec![from.clone()])
    } else {
        return Ok(None);
    };
    let ty = crate::eval::apply(kernel, family, given, Origin::CHECKER)?;
    let Some(wrapped) = args.get(at) else {
        return Ok(None);
    };
    let Some(wrapped) = named_at(kernel, cx, wrapped, &ty)? else {
        return Ok(None);
    };
    let mut args = args.clone();
    if let Some(slot) = args.get_mut(at) {
        *slot = wrapped;
    }
    Ok(Some(Value::new(ValueKind::Global(
        *id,
        few![Elim::App(args)],
        None,
    ))))
}

/// Where the types of the fields of a value written out are read: the
/// fields of a constructor under the parameters of its type, or the
/// binders of a tuple type.
enum Types<'t> {
    Env(crate::value::Env),
    Telescope(&'t crate::value::Telescope),
}

/// The fields of a value written out, each named at its type, or `None`
/// when every one stands as it is. The type of a field is read with the
/// fields before it as they are named.
fn named_fields<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    binders: &[lus_term::term::Binder],
    types: Types<'_>,
    values: &[Value],
) -> Result<Option<Vec<Value>>, Refusal> {
    let mut changed = false;
    let mut fields: Vec<Value> = Vec::with_capacity(values.len());
    for (binder, value) in binders.iter().zip(values) {
        let ty = match &types {
            Types::Env(env) => eval(kernel, &env.extend(&fields), binder.ty)?,
            Types::Telescope(telescope) => binder_type(kernel, telescope, binder, &fields)?,
        };
        let field = match named_at(kernel, cx, value, &ty)? {
            Some(field) => {
                changed = true;
                field
            }
            None => value.clone(),
        };
        fields.push(field);
    }
    Ok(changed.then_some(fields))
}

/// A value of `Array(elem, n)` as a type names it.
fn named_cells<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
    elem: &Value,
) -> Result<Option<Value>, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let (Some(contents), Some(replicate), Some(content), Some(init)) = (
        builtins.global(Known::PreludeContents),
        builtins.global(Known::PreludeReplicate),
        builtins.type_con(Known::PreludeContent),
        builtins.ctor(Known::PreludeContentInitialized),
    ) else {
        return Ok(None);
    };
    let call = |function: GlobalId, args: Vec<Value>| {
        Value::new(ValueKind::Global(
            function,
            few![Elim::App(args.into())],
            None,
        ))
    };
    let head = crate::eval::whnf_to(kernel, value, &[Some(replicate), Some(contents)])?;
    let of = match head.kind() {
        // `[e; n]`: each cell is the full content of `e`.
        ValueKind::Global(id, spine, ..) if *id == replicate => match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [of, count, item] => {
                    if !conv(kernel, cx.depth(), of, elem)? {
                        return Ok(None);
                    }
                    let item = named_at(kernel, cx, item, elem)?.unwrap_or_else(|| item.clone());
                    let cell = Value::new(ValueKind::type_con(content, few![elem.clone()]));
                    let full = Value::new(ValueKind::ctor(init, few![elem.clone(), item]));
                    return Ok(Some(call(replicate, vec![cell, count.clone(), full])));
                }
                _ => return Ok(None),
            },
            _ => return Ok(None),
        },
        ValueKind::Ctor(id, args, ..)
            if Some(*id) == builtins.ctor(Known::PreludeListPrepend)
                || Some(*id) == builtins.ctor(Known::PreludeListNil) =>
        {
            match args.first() {
                Some(of) => of.clone(),
                None => return Ok(None),
            }
        }
        _ => return Ok(None),
    };
    // A list of values of `T`, and no list of contents of it.
    if !conv(kernel, cx.depth(), &of, elem)? {
        return Ok(None);
    }
    let element = whnf(kernel, elem)?;
    let items = match element.kind() {
        ValueKind::Array(..) | ValueKind::TypeCon(..) | ValueKind::TupleTy(..) => {
            named_items(kernel, cx, &head, elem)?
        }
        _ => head,
    };
    Ok(Some(call(contents, vec![elem.clone(), items])))
}

/// The most elements of a literal named one by one.
const MAX_ITEMS: usize = 1 << 16;

/// The list of values `list`, each element named at `elem`.
fn named_items<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    list: &Value,
    elem: &Value,
) -> Result<Value, Refusal> {
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let Some(cons) = builtins.ctor(Known::PreludeListPrepend) else {
        return Ok(list.clone());
    };
    let mut heads = Vec::new();
    let mut rest = list.clone();
    let end = loop {
        let cell = whnf(kernel, &rest)?;
        match cell.kind() {
            ValueKind::Ctor(id, args, ..) if *id == cons => {
                let [of, head, tail] = args.as_slice() else {
                    return Ok(list.clone());
                };
                let head = named_at(kernel, cx, head, elem)?.unwrap_or_else(|| head.clone());
                heads.push((of.clone(), head));
                rest = tail.clone();
            }
            _ => break cell,
        }
        if heads.len() > MAX_ITEMS {
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        }
    };
    Ok(heads.into_iter().rev().fold(end, |tail, (of, head)| {
        Value::new(ValueKind::ctor(cons, few![of, head, tail]))
    }))
}

/// Whether a term stands for an array where a list of contents is asked, or
/// the other way (`lang.md` 2.10).
pub(crate) enum Stands {
    /// It does, and is checked.
    Checked,
    /// It does not, and was not typed.
    No,
    /// It does not. Its type was found on the way, and is given so that the
    /// term is not typed again.
    Typed(Value),
}

/// Checks a list of contents against `Array(T, n)` in an erased position,
/// and says whether `term` was one. There an array is the list of the
/// contents of its cells, a `List(Content(T))` of length `n` (`lang.md`
/// 2.10): a term of that type stands for the array when its length is
/// decided equal to `n`. The length is the prelude `length` of the list,
/// decided by [`length_decided`], and the
/// equality goes to conversion and then to the arithmetic of 3.1 with the
/// facts in scope. A list whose length is not decided is `Why::Mismatch`.
///
/// Any other term does not stand for the array: one of another type, one in
/// a position that runs or is tracked, where a list of class `ghost` is no
/// array.
///
/// # Cost
///
/// Types the whole term with [`type_of`], one [`whnf`] of the type and of its
/// cell, one [`conv`] of the element type, and evaluates the term once
/// ([`crate::action::value_of`]). Deciding the length costs one [`conv`], then,
/// for each of the two directions of the equality, one [`conv`] for each local in
/// scope; and when that fails one call of [`arith::decides`]. So a call is
/// linear in the number of locals, and the typing of the term is done again
/// by the caller when this says it is not a list of contents.
///
/// # Mirrors
///
/// `lus_elab::expr::array_of_length`, a list that stands for an array has its
/// length, `lang.md` 2.10.
///
/// # Called by
///
/// `crate::typing::check_in`.
pub(crate) fn array_content<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<Stands, Refusal> {
    if cx.position() != Position::Erased {
        return Ok(Stands::No);
    }
    let expected = whnf(kernel, expected)?;
    let ValueKind::Array(elem_ty, len) = expected.kind() else {
        return Ok(Stands::No);
    };
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let (Some(content), Some(list)) = (
        builtins.type_con(Known::PreludeContent),
        builtins.type_con(Known::PreludeList),
    ) else {
        return Ok(Stands::No);
    };
    // What cannot be typed is refused where the term is typed against the
    // array itself.
    let Ok(typed) = type_of(kernel, cx, term) else {
        return Ok(Stands::No);
    };
    let found = whnf(kernel, &typed)?;
    let ValueKind::TypeCon(outer, args, ..) = found.kind() else {
        return Ok(Stands::Typed(typed));
    };
    let [cell] = args.as_slice() else {
        return Ok(Stands::Typed(typed));
    };
    if *outer != list {
        return Ok(Stands::Typed(typed));
    }
    let cell = whnf(kernel, cell)?;
    let held = match cell.kind() {
        ValueKind::TypeCon(inner, args, ..) if *inner == content => args.first().cloned(),
        _ => None,
    };
    let Some(held) = held else {
        return Ok(Stands::Typed(typed));
    };
    if !conv(kernel, cx.depth(), &held, elem_ty)? {
        return Ok(Stands::Typed(typed));
    }
    // The list is as long as the array by conversion, or by the facts in
    // scope. Any other list given for an array carries the proof of its
    // length, a `Sized` form, which is typed as an array.
    let at = kernel.store.origin(term).unwrap_or(Origin::CHECKER);
    let decided = match builtins.global(Known::PreludeLength) {
        Some(length) => {
            let items = crate::action::value_of(kernel, cx, term)?;
            let long = Value::new(ValueKind::Global(
                length,
                few![Elim::App(few![cell, items])],
                None,
            ));
            length_decided(kernel, cx, &long, len)? || {
                let same = nat_type(kernel, at)
                    .ok()
                    .zip(builtins.type_con(Known::PreludeEqual))
                    .map(|(nat, eq)| {
                        Value::new(ValueKind::type_con(eq, few![nat, long, len.clone()]))
                    });
                match same {
                    Some(same) => arith::decides(kernel, cx, &same)?,
                    None => false,
                }
            }
        }
        None => false,
    };
    if !decided {
        return Err(kernel.refuse(at, Why::Mismatch));
    }
    Ok(Stands::Checked)
}

/// Checks a term of an array type against `List(Content(T))` in an erased
/// position, and says whether `term` was one. There an `Array(T, n)` is the
/// list of the contents of its cells (`lang.md` 2.10), so a term of that
/// type stands where that list is asked, whatever `n` is.
///
/// Any other term does not stand for the list, and none does in a position
/// that runs or is tracked.
///
/// # Cost
///
/// Two [`whnf`] of the expected type, one [`type_of`] of the whole term, one
/// [`whnf`] of that type and one [`conv`] of the element types.
///
/// # Called by
///
/// `crate::typing::check_in`.
pub(crate) fn content_list<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<Stands, Refusal> {
    if cx.position() != Position::Erased {
        return Ok(Stands::No);
    }
    let builtins = lus_term::signature::Signature::builtins(kernel.signature);
    let (Some(content), Some(list)) = (
        builtins.type_con(Known::PreludeContent),
        builtins.type_con(Known::PreludeList),
    ) else {
        return Ok(Stands::No);
    };
    let expected = whnf(kernel, expected)?;
    let ValueKind::TypeCon(outer, args, ..) = expected.kind() else {
        return Ok(Stands::No);
    };
    let [cell] = args.as_slice() else {
        return Ok(Stands::No);
    };
    if *outer != list {
        return Ok(Stands::No);
    }
    let cell = whnf(kernel, cell)?;
    let held = match cell.kind() {
        ValueKind::TypeCon(inner, args, ..) if *inner == content => args.first().cloned(),
        _ => None,
    };
    let Some(held) = held else {
        return Ok(Stands::No);
    };
    // What cannot be typed is refused where the term is typed against the
    // list itself.
    let Ok(typed) = type_of(kernel, cx, term) else {
        return Ok(Stands::No);
    };
    let found = whnf(kernel, &typed)?;
    let ValueKind::Array(elem_ty, _) = found.kind() else {
        return Ok(Stands::Typed(typed));
    };
    Ok(match conv(kernel, cx.depth(), elem_ty, &held)? {
        true => Stands::Checked,
        false => Stands::Typed(typed),
    })
}

/// What a literal of an array is made of: its items, or one item and a count.
enum Shape {
    Items(Vec<TermId>),
    Repeat(TermId, TermId),
}

fn list_of<S: Terms>(kernel: &Kernel<'_, S>, elem: Value, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().type_con(Known::PreludeList) {
        Some(list) => Ok(Value::new(ValueKind::type_con(list, few![elem]))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// True when a local in scope has a type convertible with `fact`: a proof of
/// it that is in scope.
fn has_proof<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    fact: &Value,
) -> Result<bool, Refusal> {
    let types: Vec<Value> = cx.locals().map(|local| local.ty.clone()).collect();
    for ty in types {
        if conv(kernel, cx.depth(), &ty, fact)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// True when two array lengths are decided equal: they convert, or a proof of
/// `Equal(Natural, n, m)` is in scope (`lang.md` 3.1).
fn length_decided<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    n: &Value,
    m: &Value,
) -> Result<bool, Refusal> {
    let Some(nat) = kernel.signature.builtins().type_con(Known::PreludeNatural) else {
        return Ok(false);
    };
    let nat = Value::new(ValueKind::type_con(nat, Few::new()));
    decided_equal(kernel, cx, &nat, n, m)
}

/// True when two values of the type `ty` are decided equal: they convert, or
/// a proof of `Equal(ty, n, m)` either way round is in scope (`lang.md` 3.1).
fn decided_equal<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    n: &Value,
    m: &Value,
) -> Result<bool, Refusal> {
    if conv(kernel, cx.depth(), n, m)? {
        return Ok(true);
    }
    let Some(eq) = kernel.signature.builtins().type_con(Known::PreludeEqual) else {
        return Ok(false);
    };
    for (left, right) in [(n, m), (m, n)] {
        let same = Value::new(ValueKind::type_con(
            eq,
            few![ty.clone(), left.clone(), right.clone()],
        ));
        if has_proof(kernel, cx, &same)? {
            return Ok(true);
        }
    }
    Ok(false)
}

// ---- a value in hand -----------------------------------------------------------------

/// True when `value` is one the program has in hand (`lang.md` 2.10): a
/// variable held in the program, the value a call that is no term gave, a
/// top-level constant, a call that is a term and is given values, or a
/// field in the program of one. A tuple or a constructor of such values is
/// read with its type, by [`in_hand_typed`].
///
/// # Cost
///
/// One reading of the head by `held_by_name`, which unfolds the head one step at
/// a time until it meets a constant or a call that is given values; a call of a
/// function adds a [`binders`] and one [`binder_type`] per binder, and an
/// [`in_hand`] on each argument that stands for a binder held in the program, so
/// it recurses over the arguments. Each projection of the spine costs one
/// [`whnf`] of the type of what holds it and, for a tuple, a [`binder_type`] and a
/// [`crate::eval::project`] for every field before it, so quadratic in the fields
/// of the record.
///
/// # Mirrors
///
/// `lus_core::filled::in_hand`, a value the program has in hand, `lang.md` 2.10.
///
/// # Called by
///
/// `crate::typing::app_type`, `crate::typing::Context::held_in_program`,
/// `crate::matching::held_at_zero`.
pub(crate) fn in_hand<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
) -> Result<bool, Refusal> {
    let Some(Named {
        mut base,
        spine,
        ty,
    }) = held_by_name(kernel, cx, value)?
    else {
        return Ok(false);
    };
    if spine.is_empty() {
        return Ok(true);
    }
    // A field is read through the type of what holds it.
    let Some(mut ty) = ty else {
        return Ok(false);
    };
    for elim in &spine {
        // A call of a function that runs, given values, gives values,
        // whatever its head: a global, a local function, a function value
        // or a field of a key. Its type says it runs (`lang.md` 2.10).
        let field = match elim {
            Elim::Proj(field) => field,
            Elim::App(args) => {
                let Some(given) = given_values(kernel, cx, &ty, args)? else {
                    return Ok(false);
                };
                base = crate::eval::apply(kernel, &base, args.clone(), Origin::CHECKER)?;
                ty = given;
                continue;
            }
            _ => return Ok(false),
        };
        let normal = whnf(kernel, &ty)?;
        let (list, types) = match normal.kind() {
            ValueKind::TupleTy(telescope, _) => {
                let list = binders(kernel, telescope, Origin::CHECKER)?;
                let mut types = Vec::with_capacity(list.len());
                let mut earlier = Vec::new();
                for (at, binder) in list.iter().enumerate() {
                    types.push(binder_type(kernel, telescope, binder, &earlier)?);
                    let number = u32::try_from(at).unwrap_or(u32::MAX);
                    earlier.push(crate::eval::project(
                        kernel,
                        &base,
                        number,
                        Origin::CHECKER,
                    )?);
                }
                (list, types)
            }
            ValueKind::TypeCon(id, args, ..) => {
                let Some((params, ctors)) = crate::size::constructors(kernel, *id, args)? else {
                    return Ok(false);
                };
                let [ctor] = ctors.as_slice() else {
                    return Ok(false);
                };
                crate::size::ctor_types(kernel, cx, &params, *ctor)?
            }
            _ => return Ok(false),
        };
        let at = *field as usize;
        let (Some(binder), Some(field_ty)) = (list.get(at), types.get(at)) else {
            return Ok(false);
        };
        if crate::size::is_erased(kernel, cx, binder, field_ty)? {
            return Ok(false);
        }
        base = crate::eval::project(kernel, &base, *field, Origin::CHECKER)?;
        ty = field_ty.clone();
    }
    Ok(true)
}

/// A name a value is read off, and the fields read from it.
struct Named {
    /// The variable or the constant.
    base: Value,
    /// The projections on it.
    spine: Few<Elim>,
    /// Its type, where it is known.
    ty: Option<Value>,
}

/// What `value` is read off when it is a name in hand. The head is computed
/// up to a top-level constant and no further: a type names a constant by its
/// name, and the name is a value in hand, closed, when the constant is a
/// value in the program, of class `linear` or `free` (`lang.md` 2.10, 2.15). It
/// stops too at a call that is a term and is given values ([`given_values`]).
/// A variable is in hand when it is held in the program. `None` for any
/// other value.
fn held_by_name<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
) -> Result<Option<Named>, Refusal> {
    crate::eval::enter(kernel, Origin::CHECKER)?;
    crate::eval::begin(kernel);
    let found = held_by_name_at(kernel, cx, value);
    crate::eval::end(kernel);
    crate::eval::leave(kernel);
    found
}

/// True when `value`, of the type `ty`, is one the program has in hand
/// (`lang.md` 2.10): what [`in_hand`] says, or a tuple or a constructor
/// whose fields in the program are each in hand, a number or a function,
/// each read at the type of its field. The type says which fields are in
/// the program, which a value does not.
///
/// # Cost
///
/// One [`in_hand`], then one `whnf` of the value and of the type, and for
/// each field a [`binder_type`], one [`crate::size::is_erased`] and one
/// [`in_hand_typed`] of the field, so it recurses over the parts.
///
/// # Mirrors
///
/// `lus_core::filled::in_hand_typed`, a tuple or a constructor of values
/// in hand (`lang.md` 2.10).
///
/// # Called by
///
/// `crate::typing::app_type`, `crate::typing::Context::held_in_program`.
pub(crate) fn in_hand_typed<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
    ty: &Value,
) -> Result<bool, Refusal> {
    if in_hand(kernel, cx, value)? {
        return Ok(true);
    }
    let normal = whnf(kernel, value)?;
    let shape = whnf(kernel, ty)?;
    let (telescope, parts) = match (normal.kind(), shape.kind()) {
        (ValueKind::Tuple(parts), ValueKind::TupleTy(telescope, _)) => {
            (telescope.clone(), parts.to_vec())
        }
        (ValueKind::Ctor(id, args, ..), ValueKind::TypeCon(of, ..)) => {
            let store = kernel.store;
            // A constructor of another type than the one it is read at, as a
            // list of contents read at an array type, is no value of it.
            if kernel.signature.ctor(*id).map(|decl| decl.type_con) != Some(*of) {
                return Ok(false);
            }
            let (Some(decl), Some(former)) = (
                kernel.signature.ctor(*id),
                kernel
                    .signature
                    .ctor(*id)
                    .and_then(|decl| kernel.signature.type_con(decl.type_con)),
            ) else {
                return Ok(false);
            };
            let count = store.telescope_len(former.own_params) as usize;
            let (Some(params), Some(fields)) = (args.get(..count), args.get(count..)) else {
                return Ok(false);
            };
            let env = crate::value::Env::new().extend(params);
            (
                crate::value::Telescope::of_term(env, decl.own_fields),
                fields.to_vec(),
            )
        }
        _ => return Ok(false),
    };
    let list = binders(kernel, &telescope, Origin::CHECKER)?;
    if list.len() != parts.len() {
        return Ok(false);
    }
    let mut earlier = Vec::with_capacity(parts.len());
    for (binder, part) in list.iter().zip(&parts) {
        let part_ty = binder_type(kernel, &telescope, binder, &earlier)?;
        earlier.push(part.clone());
        // A field that is erased is no value of the program, as an argument
        // for a binder held at `ghost` is not, in [`given_values`].
        if crate::size::is_erased(kernel, cx, binder, &part_ty)?
            || is_integer_type(kernel, &part_ty)?
        {
            continue;
        }
        if matches!(whnf(kernel, &part_ty)?.kind(), ValueKind::Pi(..)) {
            continue;
        }
        if !in_hand_typed(kernel, cx, part, &part_ty)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// [`held_by_name`], inside the count of its steps.
fn held_by_name_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    value: &Value,
) -> Result<Option<Named>, Refusal> {
    let mut value = value.clone();
    loop {
        if crate::eval::names_constant(kernel, &value)?
            && let ValueKind::Global(id, spine, instance) = value.kind()
        {
            let ty = crate::eval::type_at(kernel, *id, instance, Origin::CHECKER)?;
            if !matches!(
                class::class_of(kernel, cx, &ty)?,
                Class4::One | Class4::Many
            ) {
                return Ok(None);
            }
            return Ok(Some(Named {
                base: Value::new(ValueKind::Global(*id, Few::new(), instance.clone())),
                spine: spine.clone(),
                ty: Some(ty),
            }));
        }
        // A global applied is a call of a function, read in [`in_hand`] by
        // its type.
        if let ValueKind::Global(id, spine, instance) = value.kind()
            && matches!(spine.first(), Some(Elim::App(_)))
        {
            let ty = crate::eval::type_at(kernel, *id, instance, Origin::CHECKER)?;
            return Ok(Some(Named {
                base: Value::new(ValueKind::Global(*id, Few::new(), instance.clone())),
                spine: spine.clone(),
                ty: Some(ty),
            }));
        }
        match crate::eval::step_through(kernel, &value)? {
            Some(next) => value = next,
            None => break,
        }
    }
    let ValueKind::Var(lvl, spine) = value.kind() else {
        return Ok(None);
    };
    let ty = match cx.at_level(*lvl) {
        Some(local) => {
            let ty = local.ty.clone();
            if !cx.held_in_program(kernel, *lvl)? {
                return Ok(None);
            }
            Some(ty)
        }
        None => match kernel.given.get(lvl) {
            Some(ty) => ty.clone(),
            None => return Ok(None),
        },
    };
    Ok(Some(Named {
        base: Value::var(*lvl),
        spine: spine.clone(),
        ty,
    }))
}

/// The type of what a call of a function of the type `ty` gives, where
/// the call is a term given values (`lang.md` 2.10): `ty` is a function type
/// that runs, whose result is declared at `linear` or `free`, and every
/// argument for a binder held in the program is a value in hand or of an
/// integer type. An argument for a binder held at `ghost` is not looked at.
/// `None` for any other call: `absurd` and `cast` give a result of a class
/// not known.
fn given_values<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    args: &Few<Value>,
) -> Result<Option<Value>, Refusal> {
    if class::kind_of_function(kernel, cx, ty)? != Some(Kind::Runs) {
        return Ok(None);
    }
    let ty = whnf(kernel, ty)?;
    let ValueKind::Pi(telescope, closure, _) = ty.kind() else {
        return Ok(None);
    };
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    if list.len() != args.len() {
        return Ok(None);
    }
    // The class of the result as declared, over the callee's own binders:
    // `absurd` at an array type gives an array, and is still out.
    let mut own = Context::new();
    let mut vars = Vec::with_capacity(list.len());
    for binder in &list {
        let ty = binder_type(kernel, telescope, binder, &vars)?;
        vars.push(Value::var(own.depth()));
        own = own.push(Local {
            ty,
            definition: None,
        });
    }
    let declared = crate::eval::open(kernel, closure, &vars, Origin::CHECKER)?;
    if !matches!(
        class::class_of(kernel, &own, &declared)?,
        Class4::One | Class4::Many
    ) {
        return Ok(None);
    }
    let mut earlier = Vec::with_capacity(args.len());
    for (binder, arg) in list.iter().zip(args.iter()) {
        let binder_ty = binder_type(kernel, telescope, binder, &earlier)?;
        let given = crate::size::is_erased(kernel, cx, binder, &binder_ty)?
            || is_integer_type(kernel, &binder_ty)?
            || in_hand(kernel, cx, arg)?;
        if !given {
            return Ok(None);
        }
        earlier.push(arg.clone());
    }
    Ok(Some(crate::eval::open(
        kernel,
        closure,
        &earlier,
        Origin::CHECKER,
    )?))
}

/// True when `ty` is an integer type, `FixedInteger(sign, width)` (`lang.md`
/// 2.11).
fn is_integer_type<S: Terms>(kernel: &mut Kernel<'_, S>, ty: &Value) -> Result<bool, Refusal> {
    let Some(integer) = kernel
        .signature
        .builtins()
        .global(Known::FixedIntegersFixedInteger)
    else {
        return Ok(false);
    };
    let normal = whnf(kernel, ty)?;
    Ok(matches!(normal.kind(), ValueKind::Global(id, ..) if *id == integer))
}
