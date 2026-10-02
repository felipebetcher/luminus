//! Cells, places and the terms that use them (`lang.md` 2.10, 4.6): the type
//! of a place, of a lend, of a read, of a write and of an array; the twin
//! map's rule for a twin keyed by an index; and `same_layout`, the one
//! question a write that changes the type of a cell asks.
//!
//! A place names a cell, and a cell holds a content. The kernel gives every
//! place the type of that content, and a lend the type that names its cell.
//! `.deref` of a lend is the place its type names, so a place is read by the
//! type of the variable that holds the lend and never by its value.

use lus_core::ids::{GlobalId, Lvl, Origin, PlaceId, TermId, TypeConId};
use std::rc::Rc;

use lus_core::term::{LendKind, Place, SortClass, Term, Written};

use crate::class::{self, Class4};
use crate::conv::conv;
use crate::eval::whnf;
use crate::eval::{binder_type, binders, enter, eval, eval_place_node, leave};
use crate::matching::mentions;
use crate::typing::{Closedness, Context, Local, Position, check, is_type, type_of};
use crate::value::{Elim, Env, MemoryHead, PlaceValue, Telescope, Value, ValueKind, same_index};
use crate::{Kernel, Refusal, Why, arith};

/// What a place stands for, by its type.
#[derive(Clone, Debug)]
pub(crate) enum Held {
    /// A cell, and the type its content has.
    Cell(Value),
    /// An identity of a cell that nothing writes: a variable of type `Place`,
    /// or a `match` of places. It has no content type.
    Named,
    /// The place of static data.
    Static,
}

/// The type of `Place` of the prelude, as a value.
fn place_type(kernel: &Kernel, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().place {
        Some(place) => Ok(Value::new(ValueKind::Global(place, Vec::new()))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// `Nat`, as a value.
fn nat_type(kernel: &Kernel, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().nat {
        Some(nat) => Ok(Value::new(ValueKind::TypeCon(nat, Vec::new()))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// Whether a place is checked for an operation that runs on its cell (a
/// read, a write, a lend, a twin), or only named in a type or in the content.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Runs,
    Named,
}

/// The place `id`, checked in `cx`: every part is well typed, and it says
/// what the place stands for.
pub(crate) fn check_place(
    kernel: &mut Kernel,
    cx: &Context,
    id: PlaceId,
    at: Origin,
) -> Result<Held, Refusal> {
    Ok(place_of(kernel, cx, id, Use::Named, at)?.0)
}

/// The place `id`, checked in `cx` for `usage`, with the cell it names as the
/// twin map keys it.
fn place_of(
    kernel: &mut Kernel,
    cx: &Context,
    id: PlaceId,
    usage: Use,
    at: Origin,
) -> Result<(Held, PlaceValue), Refusal> {
    let Some(node) = kernel.store.place(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    place_node(kernel, cx, node, usage, at)
}

/// The place `node`, checked in `cx` for `usage`, as [`place_of`] checks one
/// of the store.
fn place_node(
    kernel: &mut Kernel,
    cx: &Context,
    node: Place,
    usage: Use,
    at: Origin,
) -> Result<(Held, PlaceValue), Refusal> {
    enter(kernel, at)?;
    let found = place_step(kernel, cx, node, usage, at);
    leave(kernel);
    found
}

/// One step of a place. The key of a `.deref` of a lend is the cell its type
/// names, read after `whnf`; that of a `.deref` of a pointer is the pointee.
/// A cell's type is what its twin holds when it has one, since a write may
/// change the type of a cell; without a twin it is the declared type
/// (`lang.md` 2.10, 4.6).
fn place_step(
    kernel: &mut Kernel,
    cx: &Context,
    node: Place,
    usage: Use,
    at: Origin,
) -> Result<(Held, PlaceValue), Refusal> {
    match node {
        Place::Cell(ix) => {
            let Some(local) = cx.at_index(ix) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let declared = local.ty.clone();
            let key = eval_place_node(kernel, cx.env(), node, at)?;
            let ty = follow(kernel, cx, &key, declared, at)?;
            Ok((Held::Cell(ty), key))
        }
        Place::Abstract(ix) => {
            let Some(local) = cx.at_index(ix) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let ty = local.ty.clone();
            let expected = place_type(kernel, at)?;
            if !conv(kernel, cx.depth(), &ty, &expected)? {
                return Err(kernel.refuse(at, Why::Mismatch));
            }
            let key = eval_place_node(kernel, cx.env(), node, at)?;
            Ok((Held::Named, key))
        }
        Place::Val(inner) => {
            let (Held::Cell(ty), base) = place_of(kernel, cx, inner, usage, at)? else {
                return Err(kernel.refuse(at, Why::Cell));
            };
            let lent = whnf(kernel, &ty)?;
            let key = match lent.kind() {
                ValueKind::Ref(_, named) | ValueKind::Mut(_, named) => cx.env().resolve(named),
                _ => cx.env().resolve(&PlaceValue::Val(Rc::new(base))),
            };
            let declared = pointee(kernel, &ty, at)?;
            let held = follow(kernel, cx, &key, declared, at)?;
            Ok((Held::Cell(held), key))
        }
        Place::Proj(inner, field, _) => {
            let (Held::Cell(ty), base) = place_of(kernel, cx, inner, usage, at)? else {
                return Err(kernel.refuse(at, Why::Cell));
            };
            let declared = field_type(kernel, &ty, &base, field, at)?;
            let key = PlaceValue::Proj(Rc::new(base), field);
            let held = follow(kernel, cx, &key, declared, at)?;
            Ok((Held::Cell(held), key))
        }
        Place::Index(inner, index) => {
            let (Held::Cell(ty), base) = place_of(kernel, cx, inner, usage, at)? else {
                return Err(kernel.refuse(at, Why::Cell));
            };
            index_type(kernel, cx, index, usage, at)?;
            let number = eval(kernel, cx.env(), index)?;
            let array = whnf(kernel, &ty)?;
            let ValueKind::Array(elem, len) = array.kind() else {
                return Err(kernel.refuse(at, Why::Mismatch));
            };
            if usage == Use::Runs {
                let counted = nat_of(kernel, &number, at)?;
                in_bounds(kernel, cx, &counted, len, at)?;
            }
            let key = PlaceValue::Index(Rc::new(base), number);
            let held = follow(kernel, cx, &key, elem.clone(), at)?;
            Ok((Held::Cell(held), key))
        }
        Place::Term(term) => {
            let ty = type_of(kernel, &cx.erased(), term)?;
            let expected = place_type(kernel, at)?;
            if !conv(kernel, cx.depth(), &ty, &expected)? {
                return Err(kernel.refuse(at, Why::Mismatch));
            }
            let key = eval_place_node(kernel, cx.env(), node, at)?;
            Ok((Held::Named, key))
        }
        Place::Static => Ok((Held::Static, PlaceValue::Static)),
    }
}

/// The index of a place is a `u64`, the number the address is computed
/// from; a place that is only named, and never runs, may also count its
/// index in `Nat` (`lang.md` 2.10).
fn index_type(
    kernel: &mut Kernel,
    cx: &Context,
    index: TermId,
    usage: Use,
    at: Origin,
) -> Result<(), Refusal> {
    let erased = cx.erased();
    let ty = type_of(kernel, &erased, index)?;
    let Some(word) = kernel.signature.builtins().u64_type else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let word = Value::new(ValueKind::Global(word, Vec::new()));
    if conv(kernel, erased.depth(), &ty, &word)? {
        return Ok(());
    }
    if usage == Use::Named {
        let nat = nat_type(kernel, at)?;
        if conv(kernel, erased.depth(), &ty, &nat)? {
            return Ok(());
        }
    }
    Err(kernel.refuse(at, Why::Mismatch))
}

/// `nat(i)` of the `u64` index `i` of a place that runs: the number that
/// bounds and apartness are asked of (`lang.md` 2.10).
fn nat_of(kernel: &mut Kernel, index: &Value, at: Origin) -> Result<Value, Refusal> {
    let Some(nat) = kernel.signature.builtins().nat_of_u64 else {
        return Err(kernel.refuse(at, Why::Cell));
    };
    let counted = Value::new(ValueKind::Global(nat, vec![Elim::App(vec![index.clone()])]));
    whnf(kernel, &counted)
}

/// The type of the cell at `key`: what its twin holds when a twin of it is
/// in scope, and `declared` otherwise. A twin holds `Content(U)`, or
/// `List(Content(U))` for an array, whose length stays the declared one
/// (`lang.md` 2.10, 4.6).
fn follow(
    kernel: &mut Kernel,
    cx: &Context,
    key: &PlaceValue,
    declared: Value,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some((lvl, _)) = cx.env().twin_at(key) else {
        return Ok(declared);
    };
    let Some(local) = cx.at_level(lvl) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let twin = local.ty.clone();
    let builtins = *kernel.signature.builtins();
    let twin = whnf(kernel, &twin)?;
    let content_of = |kernel: &mut Kernel, value: &Value| -> Result<Option<Value>, Refusal> {
        let value = whnf(kernel, value)?;
        Ok(match value.kind() {
            ValueKind::TypeCon(id, args) if Some(*id) == builtins.content => args.first().cloned(),
            _ => None,
        })
    };
    let array = whnf(kernel, &declared)?;
    if let ValueKind::Array(_, len) = array.kind() {
        if let ValueKind::TypeCon(id, args) = twin.kind()
            && Some(*id) == builtins.list
            && let Some(one) = args.first()
            && let Some(elem) = content_of(kernel, one)?
        {
            return Ok(Value::new(ValueKind::Array(elem, len.clone())));
        }
        return Ok(declared);
    }
    Ok(content_of(kernel, &twin)?.unwrap_or(declared))
}

/// An index step that runs stays inside its array: `nat(i)` of its index and
/// the length are two numbers in order, or a proof of `Lt(nat(i), n)` is in
/// scope (`lang.md` 2.10, 3.1).
fn in_bounds(
    kernel: &mut Kernel,
    cx: &Context,
    index: &Value,
    len: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    let number = whnf(kernel, index)?;
    let length = whnf(kernel, len)?;
    if let (ValueKind::Nat(i), ValueKind::Nat(n)) = (number.kind(), length.kind()) {
        return if i < n {
            Ok(())
        } else {
            Err(kernel.refuse(at, Why::Cell))
        };
    }
    let Some(lt) = kernel.signature.builtins().lt else {
        return Err(kernel.refuse(at, Why::Cell));
    };
    let fact = Value::new(ValueKind::Global(
        lt,
        vec![Elim::App(vec![index.clone(), len.clone()])],
    ));
    if has_proof(kernel, cx, &fact)? {
        return Ok(());
    }
    // A proof of `Lt(nat(i), m)` with `m` decided equal to the length bounds
    // the index as well (`lang.md` 3.1).
    let types: Vec<Value> = cx.locals().map(|local| local.ty.clone()).collect();
    for ty in types {
        let ValueKind::Global(id, spine) = ty.kind() else {
            continue;
        };
        let (true, [Elim::App(args)]) = (*id == lt, spine.as_slice()) else {
            continue;
        };
        let [below, bound] = args.as_slice() else {
            continue;
        };
        if conv(kernel, cx.depth(), below, index)? && length_decided(kernel, cx, bound, len)? {
            return Ok(());
        }
    }
    Err(kernel.refuse(at, Why::Cell))
}

/// The type of the cell that a pointer or a lend of type `ty` points to: what
/// a `Ptr` holds, or what a lend says its cell holds (`lang.md` 2.10, 4.6).
fn pointee(kernel: &mut Kernel, ty: &Value, at: Origin) -> Result<Value, Refusal> {
    let ty = whnf(kernel, ty)?;
    match ty.kind() {
        ValueKind::Ref(held, _) | ValueKind::Mut(held, _) => Ok(held.clone()),
        ValueKind::Global(id, spine) if Some(*id) == kernel.signature.builtins().ptr => {
            match spine.as_slice() {
                [Elim::App(args)] if !args.is_empty() => match args.first() {
                    Some(held) => Ok(held.clone()),
                    None => Err(kernel.refuse(at, Why::Malformed)),
                },
                _ => Err(kernel.refuse(at, Why::Malformed)),
            }
        }
        _ => Err(kernel.refuse(at, Why::Mismatch)),
    }
}

/// The type of the field `field` of the record in the cell `base`, whose
/// content has type `ty`: a type with one constructor, or a tuple. A field
/// that an earlier one names is that earlier field's own cell read.
fn field_type(
    kernel: &mut Kernel,
    ty: &Value,
    base: &PlaceValue,
    field: u32,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    let ty = whnf(kernel, ty)?;
    let earlier = |number: u32| -> Vec<Value> {
        (0..number)
            .map(|k| {
                let cell = PlaceValue::Proj(std::rc::Rc::new(base.clone()), k);
                Value::new(ValueKind::Memory(MemoryHead::Read(cell), Vec::new()))
            })
            .collect()
    };
    match ty.kind() {
        ValueKind::TupleTy(telescope, _) => {
            let list = binders(kernel, telescope, at)?;
            let Some(binder) = list.get(field as usize) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            binder_type(kernel, telescope, binder, &earlier(field))
        }
        ValueKind::TypeCon(id, args) => {
            let Some(decl) = kernel.signature.type_con(*id) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let &[ctor] = decl.ctors.as_slice() else {
                return Err(kernel.refuse(at, Why::Mismatch));
            };
            let params = store.telescope_len(decl.params) as usize;
            let Some(ctor) = kernel.signature.ctor(ctor) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let Some(list) = store.telescope(ctor.fields) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let Some(binder) = list.get(field as usize) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let mut values: Vec<Value> = args.iter().take(params).cloned().collect();
            values.extend(earlier(field));
            eval(kernel, &Env::new().extend(&values), binder.ty)
        }
        _ => Err(kernel.refuse(at, Why::Mismatch)),
    }
}

/// The type of the content of a cell that holds `ty`: `Content(ty)`, or
/// `List(Content(elem))` for an array of `elem` (`lang.md` 2.10).
pub(crate) fn content_type(kernel: &mut Kernel, ty: &Value, at: Origin) -> Result<Value, Refusal> {
    let builtins = *kernel.signature.builtins();
    let (Some(content), Some(list)) = (builtins.content, builtins.list) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let held = whnf(kernel, ty)?;
    Ok(match held.kind() {
        ValueKind::Array(elem, _) => {
            let one = Value::new(ValueKind::TypeCon(content, vec![elem.clone()]));
            Value::new(ValueKind::TypeCon(list, vec![one]))
        }
        _ => Value::new(ValueKind::TypeCon(content, vec![ty.clone()])),
    })
}

// ---- the terms ---------------------------------------------------------------------

/// The type of `Array(elem, len)`: `elem` is a type of class `1` or `*`, and
/// `len` is a `Nat` (`lang.md` 2.10).
pub(crate) fn array_type(
    kernel: &mut Kernel,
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

/// The type of `Ref(ty, cell)` or `Mut(ty, cell)`: `cell` names a cell that
/// holds a `ty`, or is an identity of one, or, for a reader, is static data
/// (`lang.md` 4.6).
pub(crate) fn lend_type(
    kernel: &mut Kernel,
    cx: &Context,
    ty: TermId,
    cell: PlaceId,
    kind: LendKind,
    at: Origin,
) -> Result<Value, Refusal> {
    let level = is_type(kernel, &cx.erased(), ty)?;
    let named = eval(kernel, cx.env(), ty)?;
    match check_place(kernel, &cx.erased(), cell, at)? {
        Held::Cell(held) => {
            if !conv(kernel, cx.depth(), &held, &named)? {
                return Err(kernel.refuse(at, Why::Mismatch));
            }
        }
        Held::Named => {}
        Held::Static => {
            if kind == LendKind::Mut {
                return Err(kernel.refuse(at, Why::Cell));
            }
        }
    }
    let class = match kind {
        LendKind::Ref => SortClass::Many,
        LendKind::Mut => SortClass::One,
    };
    Ok(Value::new(ValueKind::Sort(level, class)))
}

/// The type of `ref cell` or `mut cell`: the lend type of the cell, naming
/// the cell and the type it holds (`lang.md` 4.6).
pub(crate) fn lend_value_type(
    kernel: &mut Kernel,
    cx: &Context,
    kind: LendKind,
    cell: PlaceId,
    at: Origin,
) -> Result<Value, Refusal> {
    let (Held::Cell(held), named) = place_of(kernel, cx, cell, Use::Runs, at)? else {
        return Err(kernel.refuse(at, Why::Cell));
    };
    Ok(Value::new(match kind {
        LendKind::Ref => ValueKind::Ref(held, named),
        LendKind::Mut => ValueKind::Mut(held, named),
    }))
}

/// The type of a read of `cell`: what the cell holds now (`lang.md` 2.10).
pub(crate) fn read_type(
    kernel: &mut Kernel,
    cx: &Context,
    cell: PlaceId,
    at: Origin,
) -> Result<Value, Refusal> {
    match place_of(kernel, cx, cell, Use::Runs, at)?.0 {
        Held::Cell(held) => Ok(held),
        Held::Named | Held::Static => Err(kernel.refuse(at, Why::Cell)),
    }
}

/// The type of a write of `value` into `cell`: `Unit`. The value has the type
/// the cell holds, or one of the same layout, since a write may change the
/// type of a cell (`lang.md` 2.10, 4.6).
pub(crate) fn write_type(
    kernel: &mut Kernel,
    cx: &Context,
    cell: PlaceId,
    value: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let (Held::Cell(held), _) = place_of(kernel, cx, cell, Use::Runs, at)? else {
        return Err(kernel.refuse(at, Why::Cell));
    };
    let given = type_of(kernel, cx, value)?;
    let fits = conv(kernel, cx.depth(), &given, &held)?;
    if !fits && !same_layout(kernel, cx, &held, &given)? {
        return Err(kernel.refuse(at, Why::Layout));
    }
    match kernel.signature.builtins().unit {
        Some(unit) => Ok(Value::new(ValueKind::TypeCon(unit, Vec::new()))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// The type of `Val(pointer)`: the content of the cell the pointer or the
/// lend in `pointer` points to, of the type that cell holds now (`lang.md`
/// 2.10).
pub(crate) fn val_type(
    kernel: &mut Kernel,
    cx: &Context,
    pointer: PlaceId,
    at: Origin,
) -> Result<Value, Refusal> {
    let place = Place::Val(pointer);
    let (Held::Cell(held), _) = place_node(kernel, &cx.erased(), place, Use::Named, at)? else {
        return Err(kernel.refuse(at, Why::Cell));
    };
    content_type(kernel, &held, at)
}

/// The type of a place written as a term: `Place`.
pub(crate) fn place_term_type(
    kernel: &mut Kernel,
    cx: &Context,
    cell: PlaceId,
    at: Origin,
) -> Result<Value, Refusal> {
    check_place(kernel, &cx.erased(), cell, at)?;
    place_type(kernel, at)
}

/// The type of `[a, b]`: a `List` of `elem`.
pub(crate) fn list_type(
    kernel: &mut Kernel,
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

/// The type of `[item; count]`: a `List` of `elem`, with `count` a `Nat`.
pub(crate) fn repeat_type(
    kernel: &mut Kernel,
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
pub(crate) fn array_value(
    kernel: &mut Kernel,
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

/// Checks a list of contents against `Array(T, n)` in an erased position,
/// and says whether `term` was one. There an array is the list of the
/// contents of its cells, a `List(Content(T))` of length `n` (`lang.md`
/// 2.10): a term of that type stands for the array when its length is
/// decided equal to `n`. The length is read by [`list_length`], and the
/// equality goes to conversion and then to the arithmetic of 3.1 with the
/// facts in scope. A list whose length is not decided is `Why::Mismatch`.
///
/// False for any other term: one of another type, one in a position that
/// runs or is tracked, where a list of class `0` is no array.
pub(crate) fn array_content(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<bool, Refusal> {
    if cx.position() != Position::Erased {
        return Ok(false);
    }
    let expected = whnf(kernel, expected)?;
    let ValueKind::Array(elem_ty, len) = expected.kind() else {
        return Ok(false);
    };
    let builtins = *kernel.signature.builtins();
    let (Some(content), Some(list)) = (builtins.content, builtins.list) else {
        return Ok(false);
    };
    // What cannot be typed is refused where the term is typed against the
    // array itself.
    let Ok(found) = type_of(kernel, cx, term) else {
        return Ok(false);
    };
    let found = whnf(kernel, &found)?;
    let ValueKind::TypeCon(outer, args) = found.kind() else {
        return Ok(false);
    };
    let [cell] = args.as_slice() else {
        return Ok(false);
    };
    if *outer != list {
        return Ok(false);
    }
    let cell = whnf(kernel, cell)?;
    let held = match cell.kind() {
        ValueKind::TypeCon(inner, args) if *inner == content => args.first().cloned(),
        _ => None,
    };
    let Some(held) = held else {
        return Ok(false);
    };
    if !conv(kernel, cx.depth(), &held, elem_ty)? {
        return Ok(false);
    }
    let at = kernel.store.origin(term).unwrap_or(Origin::CHECKER);
    let decided = match term_length(kernel, cx, &cell, term)? {
        Some(length) => {
            length_decided(kernel, cx, &length, len)? || {
                let same = nat_type(kernel, at).ok().zip(builtins.eq).map(|(nat, eq)| {
                    Value::new(ValueKind::TypeCon(eq, vec![nat, length, len.clone()]))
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
    Ok(true)
}

/// Checks a term of an array type against `List(Content(T))` in an erased
/// position, and says whether `term` was one. There an `Array(T, n)` is the
/// list of the contents of its cells (`lang.md` 2.10), so a term of that
/// type stands where that list is asked, whatever `n` is.
///
/// False for any other term, and in a position that runs or is tracked.
pub(crate) fn content_list(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<bool, Refusal> {
    if cx.position() != Position::Erased {
        return Ok(false);
    }
    let builtins = *kernel.signature.builtins();
    let (Some(content), Some(list)) = (builtins.content, builtins.list) else {
        return Ok(false);
    };
    let expected = whnf(kernel, expected)?;
    let ValueKind::TypeCon(outer, args) = expected.kind() else {
        return Ok(false);
    };
    let [cell] = args.as_slice() else {
        return Ok(false);
    };
    if *outer != list {
        return Ok(false);
    }
    let cell = whnf(kernel, cell)?;
    let held = match cell.kind() {
        ValueKind::TypeCon(inner, args) if *inner == content => args.first().cloned(),
        _ => None,
    };
    let Some(held) = held else {
        return Ok(false);
    };
    // What cannot be typed is refused where the term is typed against the
    // list itself.
    let Ok(found) = type_of(kernel, cx, term) else {
        return Ok(false);
    };
    let found = whnf(kernel, &found)?;
    let ValueKind::Array(elem_ty, _) = found.kind() else {
        return Ok(false);
    };
    conv(kernel, cx.depth(), elem_ty, &held)
}

/// The length of the list `value`, whose items are of type `elem`, as a
/// number the arithmetic of 3.1 reads (`lang.md` 2.10). `None` where the
/// library declares no `length`.
///
/// A list written out is read by the computation of `length`: `.Nil` is 0
/// and `.Cons` one more than its tail. A variable whose type is
/// `Array(T, m)` is `m` long, which `array_len` of `memory.lus` states. A
/// call of a list function of the prelude is read by the equation the
/// prelude proves of its length, where the library declares that equation
/// ([`Law`]):
///
/// | The list | Its length | The equation |
/// |---|---|---|
/// | `replicate(k, e)` | `k` | `length_replicate` |
/// | `append(a, b)` | `add` of the two lengths | `length_append` |
/// | `take(k, a)`, where `k` is decided at most the length of `a` | `k` | `length_take` |
/// | any other `take(k, a)` | `sub(n, sub(n, k))`, with `n` the length of `a` | `length_take_any` |
/// | `drop(k, a)` | `sub(length(a), k)`: it truncates | `length_drop` |
/// | `update(a, i, c)` | the length of `a` | `length_update` |
/// | `set_nth(a, i, v)` | the length of `a` | `length_set_nth` |
/// | `contents(a)` | the length of `a` | `length_contents` |
///
/// Any other list is `length(value)` as it stands, an atom of 3.1: only a
/// fact in scope says what it is.
fn list_length(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = read_length(kernel, cx, elem, value);
    leave(kernel);
    found
}

fn read_length(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let Some(length) = builtins.length else {
        return Ok(None);
    };
    // A call of a list function is read as it stands: at arguments that are
    // no constructors its body is a `match` that waits, which names no
    // function.
    if let ValueKind::Global(id, spine) = value.kind()
        && let [Elim::App(args)] = spine.as_slice()
    {
        let mut inner = |kernel: &mut Kernel, at: usize, elem: &Value| match args.get(at) {
            Some(items) => list_length(kernel, cx, elem, items),
            None => Ok(None),
        };
        if let Some(read) = call_length(kernel, cx, *id, args, &mut inner)? {
            return Ok(read);
        }
    }
    // A variable of an array type is the list of the contents of that
    // array.
    if let ValueKind::Var(lvl, spine) = value.kind()
        && spine.is_empty()
        && let Some(local) = cx.at_level(*lvl)
    {
        let ty = local.ty.clone();
        if let ValueKind::Array(_, len) = whnf(kernel, &ty)?.kind() {
            return Ok(Some(len.clone()));
        }
    }
    let unread = call(length, vec![elem.clone(), value.clone()]);
    let mut items = 0u64;
    let mut rest = whnf(kernel, value)?;
    loop {
        let tail = match rest.kind() {
            ValueKind::Ctor(ctor, args) if Some(*ctor) == builtins.nil && args.len() == 1 => {
                return Ok(Some(Value::new(ValueKind::Nat(items.into()))));
            }
            ValueKind::Ctor(ctor, args) if Some(*ctor) == builtins.cons => match args.as_slice() {
                [_, _, tail] => tail.clone(),
                _ => break,
            },
            _ => break,
        };
        items = items.saturating_add(1);
        rest = tail;
        // The tail of a list that is written out may be a call again, read
        // as it stands.
        if matches!(rest.kind(), ValueKind::Global(..) | ValueKind::Var(..)) {
            break;
        }
        rest = whnf(kernel, &rest)?;
    }
    if items == 0 {
        return Ok(Some(unread));
    }
    let (Some(add), Some(tail)) = (builtins.add, list_length(kernel, cx, elem, &rest)?) else {
        return Ok(None);
    };
    let front = Value::new(ValueKind::Nat(items.into()));
    Ok(Some(call(add, vec![front, tail])))
}

/// The length of the list the term `term` is, whose items are of type
/// `elem`: [`list_length`] of its value, where a term whose type is
/// `Array(T, m)` is `m` long, whatever its shape, itself or as an argument
/// of a list function (`lang.md` 2.10).
fn term_length(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    term: TermId,
) -> Result<Option<Value>, Refusal> {
    let at = kernel.store.origin(term).unwrap_or(Origin::CHECKER);
    enter(kernel, at)?;
    let found = read_term_length(kernel, cx, elem, term);
    leave(kernel);
    found
}

fn read_term_length(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    term: TermId,
) -> Result<Option<Value>, Refusal> {
    let store = kernel.store;
    if let Some(Term::App(fun, args)) = store.term(term)
        && let Some(Term::Global(id)) = store.term(fun)
    {
        let terms = store.terms(args).to_vec();
        let mut values = Vec::with_capacity(terms.len());
        for &arg in &terms {
            values.push(eval(kernel, cx.env(), arg)?);
        }
        let mut inner = |kernel: &mut Kernel, at: usize, elem: &Value| match terms.get(at) {
            Some(&items) => term_length(kernel, cx, elem, items),
            None => Ok(None),
        };
        if let Some(read) = call_length(kernel, cx, id, &values, &mut inner)? {
            return Ok(read);
        }
    }
    // A literal is as long as it is written: `[a, b]` has its items, and
    // `[e; k]` has `k` of them (`lang.md` 2.11).
    match store.term(term) {
        Some(Term::Repeat(_, _, count)) => return eval(kernel, cx.env(), count).map(Some),
        Some(Term::List(_, items)) => {
            let items = store.terms(items).len();
            return Ok(Some(Value::new(ValueKind::Nat(items.into()))));
        }
        _ => {}
    }
    // What cannot be typed is refused where the whole list is typed.
    if let Ok(ty) = type_of(kernel, cx, term)
        && let ValueKind::Array(_, len) = whnf(kernel, &ty)?.kind()
    {
        return Ok(Some(len.clone()));
    }
    let value = eval(kernel, cx.env(), term)?;
    list_length(kernel, cx, elem, &value)
}

/// Reads the length of a list given to a call: the argument of that number,
/// whose items are of that type.
type Inner<'a> = dyn FnMut(&mut Kernel, usize, &Value) -> Result<Option<Value>, Refusal> + 'a;

/// The length of the call of `id` with `args`, when `id` is a list function
/// of the prelude whose equation the library states: `Some` of what
/// [`list_length`] gives for it. `None` for any other call, which is read
/// as any list is.
fn call_length(
    kernel: &mut Kernel,
    cx: &Context,
    id: GlobalId,
    args: &[Value],
    inner: &mut Inner<'_>,
) -> Result<Option<Option<Value>>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let Some(content) = builtins.content else {
        return Ok(None);
    };
    let id = Some(id);
    let read = match args {
        [_, count, _] if id == builtins.replicate => {
            if !law_stated(kernel, cx, Law::Replicate)? {
                return Ok(None);
            }
            Some(count.clone())
        }
        [of, _, _] if id == builtins.append => {
            let Some(add) = builtins.add else {
                return Ok(None);
            };
            if !law_stated(kernel, cx, Law::Append)? {
                return Ok(None);
            }
            match (inner(kernel, 1, of)?, inner(kernel, 2, of)?) {
                (Some(left), Some(right)) => Some(call(add, vec![left, right])),
                _ => None,
            }
        }
        [of, count, _] if id == builtins.take => {
            let Some(whole) = inner(kernel, 2, of)? else {
                return Ok(None);
            };
            // The prelude proves that a `take` that fits is as long as its
            // count, so the count has to be decided at most the length
            // taken from.
            if let Some(le) = builtins.le
                && law_stated(kernel, cx, Law::Take)?
            {
                let fits = Value::new(ValueKind::TypeCon(le, vec![count.clone(), whole.clone()]));
                if arith::decides(kernel, cx, &fits)? {
                    return Ok(Some(Some(count.clone())));
                }
            }
            // And of any `take`, that it is as long as its list less what
            // the count leaves of it: the smaller of the two, in the
            // truncated `sub` that 3.1 reads.
            let Some(sub) = builtins.sub else {
                return Ok(None);
            };
            if !law_stated(kernel, cx, Law::TakeAny)? {
                return Ok(None);
            }
            let left = call(sub, vec![whole.clone(), count.clone()]);
            Some(call(sub, vec![whole, left]))
        }
        [of, count, _] if id == builtins.drop => {
            let Some(sub) = builtins.sub else {
                return Ok(None);
            };
            if !law_stated(kernel, cx, Law::Drop)? {
                return Ok(None);
            }
            inner(kernel, 2, of)?.map(|whole| call(sub, vec![whole, count.clone()]))
        }
        [of, _, _, _] if id == builtins.update => {
            if !law_stated(kernel, cx, Law::Update)? {
                return Ok(None);
            }
            let cell = Value::new(ValueKind::TypeCon(content, vec![of.clone()]));
            inner(kernel, 1, &cell)?
        }
        [of, _, _, _] if id == builtins.set_nth => {
            if !law_stated(kernel, cx, Law::SetNth)? {
                return Ok(None);
            }
            inner(kernel, 1, of)?
        }
        [of, _] if id == builtins.contents => {
            if !law_stated(kernel, cx, Law::Contents)? {
                return Ok(None);
            }
            inner(kernel, 1, of)?
        }
        _ => return Ok(None),
    };
    Ok(Some(read))
}

/// A call of the global `id` with those arguments, not unfolded.
fn call(id: GlobalId, args: Vec<Value>) -> Value {
    Value::new(ValueKind::Global(id, vec![Elim::App(args)]))
}

/// An equation of the prelude about the length of a list, which the reading
/// of a length uses (`lang.md` 2.10).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Law {
    /// `length(replicate(count, item))` is `count`.
    Replicate,
    /// `length(append(left, right))` is `add(length(left), length(right))`.
    Append,
    /// `length(take(count, items))` is `count`, given
    /// `Le(count, length(items))`.
    Take,
    /// `length(take(count, items))` is
    /// `sub(length(items), sub(length(items), count))`.
    TakeAny,
    /// `length(drop(count, items))` is `sub(length(items), count)`.
    Drop,
    /// `length(update(c, i, value))` is `length(c)`.
    Update,
    /// `length(set_nth(items, i, value))` is `length(items)`.
    SetNth,
    /// `length(contents(items))` is `length(items)`.
    Contents,
}

/// What the binder of a law is, by its type.
#[derive(Clone, Copy)]
enum Of {
    /// `T: Type`, a type of any class.
    Type,
    /// A `Nat`.
    Nat,
    /// A `T`.
    Item,
    /// A `Content(T)`.
    Cell,
    /// A `List(T)`.
    Items,
    /// A `List(Content(T))`.
    Cells,
    /// The proof `Le(count, length(items))` that `length_take` asks, with
    /// `items` and `count` its second and third binders.
    Fits,
}

/// True when the library states `law`: the declaration it names for that
/// equation has exactly the binders of the equation and gives exactly it.
/// The kernel reads a length by an equation only where a declaration of the
/// library says it: a lemma, which the kernel checks as it checks every
/// definition, or an `extern`, which is the trust boundary of the language.
/// The answer is the same for the whole run.
fn law_stated(kernel: &mut Kernel, cx: &Context, law: Law) -> Result<bool, Refusal> {
    if let Some(&stated) = kernel.laws.get(&law) {
        return Ok(stated);
    }
    let stated = read_law(kernel, cx.depth(), law)?;
    kernel.laws.insert(law, stated);
    Ok(stated)
}

fn read_law(kernel: &mut Kernel, depth: Lvl, law: Law) -> Result<bool, Refusal> {
    let builtins = *kernel.signature.builtins();
    let (Some(length), Some(nat), Some(list), Some(content), Some(eq)) = (
        builtins.length,
        builtins.nat,
        builtins.list,
        builtins.content,
        builtins.eq,
    ) else {
        return Ok(false);
    };
    let (lemma, function, binders_of): (_, _, &[Of]) = match law {
        Law::Replicate => (
            builtins.length_replicate,
            builtins.replicate,
            &[Of::Type, Of::Nat, Of::Item],
        ),
        Law::Append => (
            builtins.length_append,
            builtins.append,
            &[Of::Type, Of::Items, Of::Items],
        ),
        Law::Take => (
            builtins.length_take,
            builtins.take,
            &[Of::Type, Of::Items, Of::Nat, Of::Fits],
        ),
        Law::TakeAny => (
            kernel.named.length_take_any,
            builtins.take,
            &[Of::Type, Of::Items, Of::Nat],
        ),
        Law::Drop => (
            builtins.length_drop,
            builtins.drop,
            &[Of::Type, Of::Items, Of::Nat],
        ),
        Law::Update => (
            builtins.length_update,
            builtins.update,
            &[Of::Type, Of::Cells, Of::Nat, Of::Cell],
        ),
        Law::SetNth => (
            builtins.length_set_nth,
            builtins.set_nth,
            &[Of::Type, Of::Items, Of::Nat, Of::Item],
        ),
        Law::Contents => (
            builtins.length_contents,
            builtins.contents,
            &[Of::Type, Of::Items],
        ),
    };
    let (Some(lemma), Some(function)) = (lemma, function) else {
        return Ok(false);
    };
    let Some(decl) = kernel.signature.global(lemma) else {
        return Ok(false);
    };
    let at = kernel.store.origin(decl.ty).unwrap_or(Origin::CHECKER);
    let ty = eval(kernel, &Env::new(), decl.ty)?;
    let ty = whnf(kernel, &ty)?;
    let ValueKind::Pi(telescope, closure, _) = ty.kind() else {
        return Ok(false);
    };
    let list_binders = binders(kernel, telescope, at)?;
    if list_binders.len() != binders_of.len() {
        return Ok(false);
    }
    let vars = crate::eval::fresh(depth, list_binders.len());
    let under = Lvl(depth
        .0
        .saturating_add(u32::try_from(vars.len()).unwrap_or(u32::MAX)));
    // Every law has a type and a list or a count after it, and every one
    // but that of `contents` a third binder.
    let [of, first, ..] = vars.as_slice() else {
        return Ok(false);
    };
    let second = vars.get(2).unwrap_or(first);
    let nat_ty = Value::new(ValueKind::TypeCon(nat, Vec::new()));
    let cell_ty = Value::new(ValueKind::TypeCon(content, vec![of.clone()]));
    let items_ty = Value::new(ValueKind::TypeCon(list, vec![of.clone()]));
    let cells_ty = Value::new(ValueKind::TypeCon(list, vec![cell_ty.clone()]));
    let length_of = |elem: &Value, items: &Value| call(length, vec![elem.clone(), items.clone()]);
    // Each binder has the type the equation gives it.
    for (number, (binder, kind)) in list_binders.iter().zip(binders_of).enumerate() {
        let found = binder_type(kernel, telescope, binder, &vars[..number])?;
        let wanted = match kind {
            Of::Type => {
                let found = whnf(kernel, &found)?;
                if !matches!(found.kind(), ValueKind::Sort(_, SortClass::Any)) {
                    return Ok(false);
                }
                continue;
            }
            Of::Nat => nat_ty.clone(),
            Of::Item => of.clone(),
            Of::Cell => cell_ty.clone(),
            Of::Items => items_ty.clone(),
            Of::Cells => cells_ty.clone(),
            Of::Fits => {
                let Some(le) = builtins.le else {
                    return Ok(false);
                };
                Value::new(ValueKind::TypeCon(
                    le,
                    vec![second.clone(), length_of(of, first)],
                ))
            }
        };
        if !conv(kernel, under, &found, &wanted)? {
            return Ok(false);
        }
    }
    let third = vars.get(3);
    // The two sides of the equation, over the binders.
    let (elem, list_value, long) = match law {
        Law::Replicate => (
            of.clone(),
            call(function, vec![of.clone(), first.clone(), second.clone()]),
            first.clone(),
        ),
        Law::Append => {
            let Some(add) = builtins.add else {
                return Ok(false);
            };
            (
                of.clone(),
                call(function, vec![of.clone(), first.clone(), second.clone()]),
                call(add, vec![length_of(of, first), length_of(of, second)]),
            )
        }
        Law::Take => (
            of.clone(),
            call(function, vec![of.clone(), second.clone(), first.clone()]),
            second.clone(),
        ),
        Law::TakeAny => {
            let Some(sub) = builtins.sub else {
                return Ok(false);
            };
            let whole = length_of(of, first);
            let left = call(sub, vec![whole.clone(), second.clone()]);
            (
                of.clone(),
                call(function, vec![of.clone(), second.clone(), first.clone()]),
                call(sub, vec![whole, left]),
            )
        }
        Law::Drop => {
            let Some(sub) = builtins.sub else {
                return Ok(false);
            };
            (
                of.clone(),
                call(function, vec![of.clone(), second.clone(), first.clone()]),
                call(sub, vec![length_of(of, first), second.clone()]),
            )
        }
        Law::Update | Law::SetNth => {
            let Some(third) = third else {
                return Ok(false);
            };
            let elem = if law == Law::Update {
                cell_ty.clone()
            } else {
                of.clone()
            };
            let changed = vec![of.clone(), first.clone(), second.clone(), third.clone()];
            (
                elem.clone(),
                call(function, changed),
                length_of(&elem, first),
            )
        }
        Law::Contents => (
            cell_ty.clone(),
            call(function, vec![of.clone(), first.clone()]),
            length_of(of, first),
        ),
    };
    let result = crate::eval::open(kernel, closure, &vars, at)?;
    let result = whnf(kernel, &result)?;
    let ValueKind::TypeCon(id, args) = result.kind() else {
        return Ok(false);
    };
    let [over, left, right] = args.as_slice() else {
        return Ok(false);
    };
    Ok(*id == eq
        && conv(kernel, under, over, &nat_ty)?
        && conv(kernel, under, left, &length_of(&elem, &list_value))?
        && conv(kernel, under, right, &long)?)
}

/// What a literal of an array is made of: its items, or one item and a count.
enum Shape {
    Items(Vec<TermId>),
    Repeat(TermId, TermId),
}

fn list_of(kernel: &Kernel, elem: Value, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().list {
        Some(list) => Ok(Value::new(ValueKind::TypeCon(list, vec![elem]))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

// ---- twins ---------------------------------------------------------------------------

/// `cx` with one more local, bound last. When the local is the twin of a
/// place (`twin_of`), the place is checked and read where the local's type
/// is, the twin has the layout of the cell it is the content of, and a twin
/// keyed by an index is refused where no proof in scope decides its index
/// apart from that of another twin of the same array (`lang.md` 2.10, 3.1).
pub(crate) fn push_binder(
    kernel: &mut Kernel,
    cx: &Context,
    local: Local,
    closedness: Closedness,
    twin_of: Option<Place>,
    at: Origin,
) -> Result<Context, Refusal> {
    let local = lend_noted(kernel, local)?;
    let Some(place) = twin_of else {
        return Ok(cx.push_as(local, closedness));
    };
    let (Held::Cell(held), key) = place_node(kernel, &cx.erased(), place, Use::Runs, at)? else {
        return Err(kernel.refuse(at, Why::Cell));
    };
    // Static data is no cell: nothing writes it, so it has no twin
    // (`lang.md` 4.6).
    if matches!(key.root(), PlaceValue::Static) {
        return Err(kernel.refuse(at, Why::Cell));
    }
    // Nor is a cell behind a `Ptr` into static memory: hardware may change
    // it with no write, and no fact is read from it (`lang.md` 2.10).
    if let Some((_, true)) = walk_key(kernel, cx, &key, at)? {
        return Err(kernel.refuse(at, Why::Cell));
    }
    check_twin_key(kernel, cx, &key, at)?;
    // A binder that holds the value of a full cell, a state a loop carries
    // a full content by, stands for `.Init` of its value (`lang.md` 2.14).
    let value = Value::var(cx.depth());
    if local.definition.is_none()
        && let Some(content) = crate::eval::held_content(kernel, &local.ty, &value)?
    {
        let ty = whnf(kernel, &local.ty)?;
        let kept = whnf(kernel, &held)?;
        if matches!(kept.kind(), ValueKind::Array(..)) {
            return Err(kernel.refuse(at, Why::Mismatch));
        }
        if !same_layout(kernel, cx, &kept, &ty)? {
            return Err(kernel.refuse(at, Why::Layout));
        }
        return Ok(cx.push_twin_holding(local, key, closedness, content));
    }
    twin_layout(kernel, cx, &held, &local.ty, at)?;
    Ok(cx.push_twin_as(local, key, closedness))
}

/// The type of the content of the cell at `key`, and whether the path to it
/// goes through a `Ptr` into static memory. The key is resolved, so each of
/// its `.deref` steps is through a pointer or a lend of a variable. `None`
/// when a step names no cell of a known type: an identity, or a place a
/// stuck term computes.
fn walk_key(
    kernel: &mut Kernel,
    cx: &Context,
    key: &PlaceValue,
    at: Origin,
) -> Result<Option<(Value, bool)>, Refusal> {
    enter(kernel, at)?;
    let found = walk_key_step(kernel, cx, key, at);
    leave(kernel);
    found
}

fn walk_key_step(
    kernel: &mut Kernel,
    cx: &Context,
    key: &PlaceValue,
    at: Origin,
) -> Result<Option<(Value, bool)>, Refusal> {
    let (declared, through) = match key {
        PlaceValue::Cell(lvl) => match cx.at_level(*lvl) {
            Some(local) => (local.ty.clone(), false),
            None => return Ok(None),
        },
        PlaceValue::Proj(inner, field) => {
            let Some((ty, through)) = walk_key(kernel, cx, inner, at)? else {
                return Ok(None);
            };
            (field_type(kernel, &ty, inner, *field, at)?, through)
        }
        PlaceValue::Index(inner, _) => {
            let Some((ty, through)) = walk_key(kernel, cx, inner, at)? else {
                return Ok(None);
            };
            let array = whnf(kernel, &ty)?;
            let ValueKind::Array(elem, _) = array.kind() else {
                return Ok(None);
            };
            (elem.clone(), through)
        }
        PlaceValue::Val(inner) => {
            let Some((ty, through)) = walk_key(kernel, cx, inner, at)? else {
                return Ok(None);
            };
            let fixed = into_static(kernel, &ty)?;
            (pointee(kernel, &ty, at)?, through || fixed)
        }
        PlaceValue::Abstract(_) | PlaceValue::Term(_) | PlaceValue::Static => return Ok(None),
    };
    Ok(Some((follow(kernel, cx, key, declared, at)?, through)))
}

/// The allocation the pointer held in the cell at `key` names, when its type
/// names it by a variable or a place: the cell behind the pointer is that
/// allocation, whatever path reaches the pointer (`lang.md` 2.10, 4.6).
/// `None` when the type of the cell is not known from its path, or names no
/// allocation.
pub(crate) fn allocation_at(
    kernel: &mut Kernel,
    cx: &Context,
    key: &PlaceValue,
    at: Origin,
) -> Result<Option<PlaceValue>, Refusal> {
    let Some((ty, _)) = walk_key(kernel, cx, key, at)? else {
        return Ok(None);
    };
    let Some(ptr) = kernel.signature.builtins().ptr else {
        return Ok(None);
    };
    let ty = whnf(kernel, &ty)?;
    let ValueKind::Global(id, spine) = ty.kind() else {
        return Ok(None);
    };
    let (true, [Elim::App(args)]) = (*id == ptr, spine.as_slice()) else {
        return Ok(None);
    };
    let Some(allocation) = args.get(3) else {
        return Ok(None);
    };
    let allocation = whnf(kernel, allocation)?;
    Ok(match allocation.kind() {
        ValueKind::Place(named) => Some(cx.env().resolve(named)),
        ValueKind::Var(_, spine) if spine.is_empty() => {
            Some(PlaceValue::Abstract(allocation.clone()))
        }
        _ => None,
    })
}

/// True when `ty` is `Ptr(T, static)`: a pointer into static memory or a
/// device register (`lang.md` 2.10).
fn into_static(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
    let builtins = *kernel.signature.builtins();
    let (Some(ptr), Some(region)) = (builtins.ptr, builtins.static_region) else {
        return Ok(false);
    };
    let ty = whnf(kernel, ty)?;
    let ValueKind::Global(id, spine) = ty.kind() else {
        return Ok(false);
    };
    let (true, [Elim::App(args)]) = (*id == ptr, spine.as_slice()) else {
        return Ok(false);
    };
    let Some(named) = args.get(1) else {
        return Ok(false);
    };
    let named = whnf(kernel, named)?;
    Ok(matches!(named.kind(), ValueKind::Global(id, spine) if *id == region && spine.is_empty()))
}

/// The local with its type in weak head normal form when that form is a
/// lend, so that the environment notes the cell the lend names and `.deref`
/// of the local finds it (`lang.md` 4.6).
fn lend_noted(kernel: &mut Kernel, mut local: Local) -> Result<Local, Refusal> {
    if matches!(local.ty.kind(), ValueKind::Ref(..) | ValueKind::Mut(..)) {
        return Ok(local);
    }
    let ty = whnf(kernel, &local.ty)?;
    if matches!(ty.kind(), ValueKind::Ref(..) | ValueKind::Mut(..)) {
        local.ty = ty;
    }
    Ok(local)
}

/// A twin holds `Content(U)`, or `List(Content(U))` for an array, and `U` has
/// the layout of what the cell held: a write may change the type of a cell,
/// never its layout (`lang.md` 4.6).
fn twin_layout(
    kernel: &mut Kernel,
    cx: &Context,
    held: &Value,
    twin: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    let builtins = *kernel.signature.builtins();
    let held = whnf(kernel, held)?;
    let twin = whnf(kernel, twin)?;
    let content_of = |value: &Value| match value.kind() {
        ValueKind::TypeCon(id, args) if Some(*id) == builtins.content => args.first().cloned(),
        _ => None,
    };
    let (kept, now) = match (held.kind(), twin.kind()) {
        (ValueKind::Array(elem, _), ValueKind::TypeCon(id, args)) if Some(*id) == builtins.list => {
            let inner = args.first().and_then(content_of);
            match inner {
                Some(now) => (elem.clone(), now),
                None => return Err(kernel.refuse(at, Why::Mismatch)),
            }
        }
        (ValueKind::Array(..), _) => return Err(kernel.refuse(at, Why::Mismatch)),
        _ => match content_of(&twin) {
            Some(now) => (held.clone(), now),
            None => return Err(kernel.refuse(at, Why::Mismatch)),
        },
    };
    if !same_layout(kernel, cx, &kept, &now)? {
        return Err(kernel.refuse(at, Why::Layout));
    }
    Ok(())
}

/// Twins of the cells of one array sit side by side in the twin map, so a
/// twin whose key has an index step is made only where that index is
/// decided apart from the index of every step on the same array in the key
/// of another twin: two closed numbers that differ, or a proof in scope of
/// `Not(Eq(Nat, nat(i), nat(j)))` (`lang.md` 2.10, 3.1). A twin keys a cell
/// that runs, so each index of its key is a `u64`.
fn check_twin_key(
    kernel: &mut Kernel,
    cx: &Context,
    key: &PlaceValue,
    at: Origin,
) -> Result<(), Refusal> {
    for (array, index) in key.index_steps() {
        for other in cx.env().index_twins(&array) {
            if same_index(&index, &other) {
                continue;
            }
            if !words_apart(kernel, cx, &index, &other)? {
                return Err(kernel.refuse(at, Why::Cell));
            }
        }
    }
    Ok(())
}

/// True when two `u64` indices of places that run are decided apart: `nat(i)`
/// and `nat(j)` are two closed numbers that differ, or a local in scope has
/// the type `Not(Eq(Nat, nat(i), nat(j)))` either way round (`lang.md` 2.10,
/// 3.1).
pub(crate) fn words_apart(
    kernel: &mut Kernel,
    cx: &Context,
    one: &Value,
    other: &Value,
) -> Result<bool, Refusal> {
    let Some(nat) = kernel.signature.builtins().nat_of_u64 else {
        return Ok(false);
    };
    let count =
        |word: &Value| Value::new(ValueKind::Global(nat, vec![Elim::App(vec![word.clone()])]));
    decided_apart(kernel, cx, &count(one), &count(other))
}

/// True when two numbers are decided apart: two closed numbers that differ,
/// or a local in scope whose type is `Not(Eq(Nat, i, j))` either way round.
fn decided_apart(
    kernel: &mut Kernel,
    cx: &Context,
    one: &Value,
    other: &Value,
) -> Result<bool, Refusal> {
    let first = whnf(kernel, one)?;
    let second = whnf(kernel, other)?;
    if let (ValueKind::Nat(a), ValueKind::Nat(b)) = (first.kind(), second.kind()) {
        return Ok(a != b);
    }
    let builtins = *kernel.signature.builtins();
    let (Some(nat), Some(eq), Some(not)) = (builtins.nat, builtins.eq, builtins.not) else {
        return Ok(false);
    };
    for (left, right) in [(one, other), (other, one)] {
        let same = Value::new(ValueKind::TypeCon(
            eq,
            vec![
                Value::new(ValueKind::TypeCon(nat, Vec::new())),
                left.clone(),
                right.clone(),
            ],
        ));
        let apart = Value::new(ValueKind::Global(not, vec![Elim::App(vec![same])]));
        if has_proof(kernel, cx, &apart)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// True when a local in scope has a type convertible with `fact`: a proof of
/// it that is in scope.
fn has_proof(kernel: &mut Kernel, cx: &Context, fact: &Value) -> Result<bool, Refusal> {
    let types: Vec<Value> = cx.locals().map(|local| local.ty.clone()).collect();
    for ty in types {
        if conv(kernel, cx.depth(), &ty, fact)? {
            return Ok(true);
        }
    }
    Ok(false)
}

// ---- layout --------------------------------------------------------------------------

/// True when a cell that holds a `left` may come to hold a `right`: the same
/// type once the erased indices are removed, with every array length in it
/// that is not behind a `Ptr` decided equal (`lang.md` 4.6, "Layout"). A
/// length is decided equal when the two convert, or a proof of their equality
/// is in scope. What a `Ptr` points to is no layout: the pointer is one word.
pub fn same_layout(
    kernel: &mut Kernel,
    cx: &Context,
    left: &Value,
    right: &Value,
) -> Result<bool, Refusal> {
    layout(kernel, cx, left, right, false)
}

fn layout(
    kernel: &mut Kernel,
    cx: &Context,
    left: &Value,
    right: &Value,
    behind_ptr: bool,
) -> Result<bool, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let same = layout_step(kernel, cx, left, right, behind_ptr);
    leave(kernel);
    same
}

fn layout_step(
    kernel: &mut Kernel,
    cx: &Context,
    left: &Value,
    right: &Value,
    behind_ptr: bool,
) -> Result<bool, Refusal> {
    let left = whnf(kernel, left)?;
    let right = whnf(kernel, right)?;
    if left.same(&right) {
        return Ok(true);
    }
    let builtins = *kernel.signature.builtins();
    let store = kernel.store;
    match (left.kind(), right.kind()) {
        (ValueKind::Array(one, n), ValueKind::Array(other, m)) => {
            if !layout(kernel, cx, one, other, behind_ptr)? {
                return Ok(false);
            }
            if behind_ptr {
                return Ok(true);
            }
            length_decided(kernel, cx, n, m)
        }
        // A pointer is one word whatever it points to, and what it points to
        // is a type argument that may differ in its lengths.
        (ValueKind::Global(one, s), ValueKind::Global(other, t))
            if Some(*one) == builtins.ptr && Some(*other) == builtins.ptr =>
        {
            match (s.as_slice(), t.as_slice()) {
                ([Elim::App(a)], [Elim::App(b)]) => match (a.first(), b.first()) {
                    (Some(a), Some(b)) => layout(kernel, cx, a, b, true),
                    _ => Ok(false),
                },
                _ => Ok(false),
            }
        }
        (ValueKind::Ref(one, _), ValueKind::Ref(other, _))
        | (ValueKind::Mut(one, _), ValueKind::Mut(other, _)) => {
            layout(kernel, cx, one, other, true)
        }
        (ValueKind::TypeCon(one, a), ValueKind::TypeCon(other, b)) => {
            if one != other {
                return Ok(false);
            }
            // Only the parameters the layout depends on decide it: a type
            // by its layout, and a value, such as a length, decided equal.
            // The other parameters and every index are erased.
            let Some(decl) = kernel.signature.type_con(*one) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            let own = decl.params;
            let Some(params) = store.telescope(own) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            let params = params.to_vec();
            let relevant = layout_params(kernel, *one, &mut Vec::new())?;
            let telescope = Telescope::of_term(Env::new(), own);
            for (at, binder) in params.iter().enumerate() {
                let (Some(x), Some(y)) = (a.get(at), b.get(at)) else {
                    return Ok(false);
                };
                if !relevant.get(at).copied().unwrap_or(true) {
                    continue;
                }
                let same = if ends_in_sort(kernel, binder.ty) {
                    layout(kernel, cx, x, y, behind_ptr)?
                } else if behind_ptr {
                    true
                } else {
                    let ty = binder_type(kernel, &telescope, binder, a.get(..at).unwrap_or(&[]))?;
                    decided_equal(kernel, cx, &ty, x, y)?
                };
                if !same {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (ValueKind::TupleTy(one, _), ValueKind::TupleTy(other, _)) => {
            // An erased field has no layout, so the fields that stay are
            // compared once the erased ones are removed on each side. A
            // binder stands for the same variable on both sides only where
            // it has the same position in both.
            let left_kept = runtime_fields(kernel, cx, one)?;
            let right_kept = runtime_fields(kernel, cx, other)?;
            if left_kept.len() != right_kept.len() {
                return Ok(false);
            }
            for (a, b) in left_kept.iter().zip(&right_kept) {
                if !layout(kernel, cx, a, b, behind_ptr)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (ValueKind::Sort(..), ValueKind::Sort(..)) => Ok(true),
        _ => conv(kernel, cx.depth(), &left, &right),
    }
}

/// The types of the fields of a tuple type that have a layout, in order: a
/// field is erased when it is written `0` or its type is of class `0`
/// (`lang.md` 2.12, 4.6). Each binder is the variable of its position, below
/// `cx`, so that two tuple types read field by field name the same variable
/// for a binder at the same position.
fn runtime_fields(
    kernel: &mut Kernel,
    cx: &Context,
    telescope: &Telescope,
) -> Result<Vec<Value>, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let (inner, _) = class::open_binders(kernel, cx, telescope)?;
    let mut kept = Vec::new();
    for (at, binder) in list.iter().enumerate() {
        let lvl = Lvl(cx
            .depth()
            .0
            .saturating_add(u32::try_from(at).unwrap_or(u32::MAX)));
        let Some(ty) = inner.at_level(lvl).map(|local| local.ty.clone()) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        if binder.written == Written::Ghost || class::class_of(kernel, &inner, &ty)? == Class4::Zero
        {
            continue;
        }
        kept.push(ty);
    }
    Ok(kept)
}

/// Which parameters of the type `id` its layout depends on, by position: a
/// parameter that occurs in the type of a runtime field of a constructor
/// outside a `Ptr`, directly or as an argument that another type's layout
/// depends on (`lang.md` 4.6, "Layout"). A type met again inside its own
/// fields, in `in_progress`, depends on all of its parameters.
fn layout_params(
    kernel: &mut Kernel,
    id: TypeConId,
    in_progress: &mut Vec<TypeConId>,
) -> Result<Vec<bool>, Refusal> {
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (params, ctors) = (decl.params, decl.ctors.clone());
    let Some(count) = kernel.store.telescope(params).map(<[_]>::len) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if in_progress.contains(&id) {
        return Ok(vec![true; count]);
    }
    in_progress.push(id);
    let mut relevant = vec![false; count];
    for ctor in ctors {
        let Some(fields) = kernel.signature.ctor(ctor).map(|decl| decl.fields) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let telescope = Telescope {
            env: Env::new(),
            id: params,
            rest: Some(fields),
            implicit_first: true,
            made: None,
        };
        // The parameters are the variables of the first levels, and the
        // fields those after them.
        for ty in runtime_fields(kernel, &Context::new(), &telescope)? {
            let mut walk = Relevant {
                count,
                relevant: &mut relevant,
                in_progress,
            };
            walk.in_layout(kernel, &Context::new(), &ty)?;
        }
    }
    in_progress.pop();
    Ok(relevant)
}

/// The walk of [`layout_params`] over the type of one field.
struct Relevant<'a> {
    /// How many parameters there are: the variables below it.
    count: usize,
    /// For each parameter, whether the layout depends on it so far.
    relevant: &'a mut Vec<bool>,
    /// The types whose parameters are being found.
    in_progress: &'a mut Vec<TypeConId>,
}

impl Relevant<'_> {
    /// Marks the parameters that the layout of the type `ty` depends on.
    fn in_layout(&mut self, kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<(), Refusal> {
        enter(kernel, Origin::CHECKER)?;
        let done = self.in_layout_step(kernel, cx, ty);
        leave(kernel);
        done
    }

    fn in_layout_step(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        ty: &Value,
    ) -> Result<(), Refusal> {
        let ty = whnf(kernel, ty)?;
        let ptr = kernel.signature.builtins().ptr;
        match ty.kind() {
            ValueKind::Array(elem, len) => {
                self.in_layout(kernel, cx, elem)?;
                self.anywhere(len);
                Ok(())
            }
            // A pointer and a lend are one word whatever they point to, a
            // function is a code address, and a sort has no bits.
            ValueKind::Global(id, _) if Some(*id) == ptr => Ok(()),
            ValueKind::Ref(..) | ValueKind::Mut(..) | ValueKind::Pi(..) | ValueKind::Sort(..) => {
                Ok(())
            }
            ValueKind::Var(lvl, spine) if spine.is_empty() => {
                if let Some(slot) = self.relevant.get_mut(lvl.0 as usize) {
                    *slot = true;
                }
                Ok(())
            }
            ValueKind::TypeCon(other, args) => {
                let Some(decl) = kernel.signature.type_con(*other) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                let Some(params) = kernel.store.telescope(decl.params).map(<[_]>::to_vec) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                let inner = layout_params(kernel, *other, self.in_progress)?;
                for ((binder, arg), used) in params.iter().zip(args).zip(inner) {
                    if !used {
                        continue;
                    }
                    if ends_in_sort(kernel, binder.ty) {
                        self.in_layout(kernel, cx, arg)?;
                    } else {
                        self.anywhere(arg);
                    }
                }
                Ok(())
            }
            ValueKind::TupleTy(telescope, _) => {
                for field in runtime_fields(kernel, cx, telescope)? {
                    self.in_layout(kernel, cx, &field)?;
                }
                Ok(())
            }
            // Anything else the layout may depend on as a whole.
            _ => {
                self.anywhere(&ty);
                Ok(())
            }
        }
    }

    /// Marks every parameter that occurs in `value`.
    fn anywhere(&mut self, value: &Value) {
        for at in 0..self.count {
            let lvl = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
            if let Some(slot) = self.relevant.get_mut(at)
                && !*slot
                && mentions(value, lvl)
            {
                *slot = true;
            }
        }
    }
}

/// True when the type `ty` is a sort once its parameters are taken: a type,
/// or a family of types such as `function (Nat) -> Type`.
fn ends_in_sort(kernel: &Kernel, ty: TermId) -> bool {
    let store = kernel.store;
    let mut current = ty;
    // A chain of function types is as long as the store is deep; the bound
    // keeps a malformed store from looping.
    for _ in 0..1024 {
        match store.term(current) {
            Some(Term::Sort(..)) => return true,
            Some(Term::Pi(_, body, _)) => current = body,
            _ => return false,
        }
    }
    false
}

/// True when two numbers that index an array are decided equal: they
/// convert, or a proof of `Eq(Nat, n, m)` is in scope (`lang.md` 3.1).
pub(crate) fn nats_equal(
    kernel: &mut Kernel,
    cx: &Context,
    n: &Value,
    m: &Value,
) -> Result<bool, Refusal> {
    length_decided(kernel, cx, n, m)
}

/// True when two array lengths are decided equal: they convert, or a proof of
/// `Eq(Nat, n, m)` is in scope (`lang.md` 3.1).
fn length_decided(
    kernel: &mut Kernel,
    cx: &Context,
    n: &Value,
    m: &Value,
) -> Result<bool, Refusal> {
    let Some(nat) = kernel.signature.builtins().nat else {
        return Ok(false);
    };
    let nat = Value::new(ValueKind::TypeCon(nat, Vec::new()));
    decided_equal(kernel, cx, &nat, n, m)
}

/// True when two values of the type `ty` are decided equal: they convert, or
/// a proof of `Eq(ty, n, m)` either way round is in scope (`lang.md` 3.1).
fn decided_equal(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    n: &Value,
    m: &Value,
) -> Result<bool, Refusal> {
    if conv(kernel, cx.depth(), n, m)? {
        return Ok(true);
    }
    let Some(eq) = kernel.signature.builtins().eq else {
        return Ok(false);
    };
    for (left, right) in [(n, m), (m, n)] {
        let same = Value::new(ValueKind::TypeCon(
            eq,
            vec![ty.clone(), left.clone(), right.clone()],
        ));
        if has_proof(kernel, cx, &same)? {
            return Ok(true);
        }
    }
    Ok(false)
}
