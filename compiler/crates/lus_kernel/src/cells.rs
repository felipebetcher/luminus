//! Cells, places and the terms that use them (`lang.md` 2.10, 4.6): the type
//! of a place, of a lend, of a read, of a write and of an array; the twin
//! map's rule for a twin keyed by an index; and `same_layout`, the one
//! question a write that changes the type of a cell asks.
//!
//! A place names a cell, and a cell holds a content. The kernel gives every
//! place the type of that content, and a lend the type that names its cell.
//! `.deref` of a lend is the place its type names, so a place is read by the
//! type of the variable that holds the lend and never by its value.

use lus_core::ids::{Origin, PlaceId, TermId};
use lus_core::term::{LendKind, Place, SortClass, Term, Written};

use crate::class::{self, Class4};
use crate::conv::conv;
use crate::eval::{binder_type, binders, enter, eval, eval_place, eval_place_node, leave};
use crate::eval::{fresh, whnf};
use crate::typing::{Closedness, Context, Local, check, is_type, type_of};
use crate::value::{Elim, Env, MemoryHead, PlaceValue, Value, ValueKind, same_index};
use crate::{Kernel, Refusal, Why};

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

/// The place `id`, checked in `cx`: every part is well typed, and it says
/// what the place stands for.
pub(crate) fn check_place(
    kernel: &mut Kernel,
    cx: &Context,
    id: PlaceId,
    at: Origin,
) -> Result<Held, Refusal> {
    let Some(node) = kernel.store.place(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    check_place_node(kernel, cx, node, at)
}

/// The place `node`, checked in `cx`, as [`check_place`] checks one of the
/// store.
pub(crate) fn check_place_node(
    kernel: &mut Kernel,
    cx: &Context,
    node: Place,
    at: Origin,
) -> Result<Held, Refusal> {
    enter(kernel, at)?;
    let found = check_place_step(kernel, cx, node, at);
    leave(kernel);
    found
}

fn check_place_step(
    kernel: &mut Kernel,
    cx: &Context,
    node: Place,
    at: Origin,
) -> Result<Held, Refusal> {
    match node {
        Place::Cell(ix) => match cx.at_index(ix) {
            Some(local) => Ok(Held::Cell(local.ty.clone())),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
        Place::Abstract(ix) => {
            let Some(local) = cx.at_index(ix) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let ty = local.ty.clone();
            let expected = place_type(kernel, at)?;
            if !conv(kernel, cx.depth(), &ty, &expected)? {
                return Err(kernel.refuse(at, Why::Mismatch));
            }
            Ok(Held::Named)
        }
        Place::Val(inner) => {
            let Held::Cell(ty) = check_place(kernel, cx, inner, at)? else {
                return Err(kernel.refuse(at, Why::Cell));
            };
            Ok(Held::Cell(pointee(kernel, &ty, at)?))
        }
        Place::Proj(inner, field, _) => {
            let Held::Cell(ty) = check_place(kernel, cx, inner, at)? else {
                return Err(kernel.refuse(at, Why::Cell));
            };
            let base = eval_place(kernel, cx.env(), inner, at)?;
            Ok(Held::Cell(field_type(kernel, &ty, &base, field, at)?))
        }
        Place::Index(inner, index) => {
            let Held::Cell(ty) = check_place(kernel, cx, inner, at)? else {
                return Err(kernel.refuse(at, Why::Cell));
            };
            let nat = nat_type(kernel, at)?;
            check(kernel, &cx.erased(), index, &nat)?;
            match whnf(kernel, &ty)?.kind() {
                ValueKind::Array(elem, _) => Ok(Held::Cell(elem.clone())),
                _ => Err(kernel.refuse(at, Why::Mismatch)),
            }
        }
        Place::Term(term) => {
            let ty = type_of(kernel, &cx.erased(), term)?;
            let expected = place_type(kernel, at)?;
            if !conv(kernel, cx.depth(), &ty, &expected)? {
                return Err(kernel.refuse(at, Why::Mismatch));
            }
            Ok(Held::Named)
        }
        Place::Static => Ok(Held::Static),
    }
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
    let Held::Cell(held) = check_place(kernel, cx, cell, at)? else {
        return Err(kernel.refuse(at, Why::Cell));
    };
    let named = eval_place(kernel, cx.env(), cell, at)?;
    Ok(Value::new(match kind {
        LendKind::Ref => ValueKind::Ref(held, named),
        LendKind::Mut => ValueKind::Mut(held, named),
    }))
}

/// The type of a read of `cell`: what the cell holds.
pub(crate) fn read_type(
    kernel: &mut Kernel,
    cx: &Context,
    cell: PlaceId,
    at: Origin,
) -> Result<Value, Refusal> {
    match check_place(kernel, cx, cell, at)? {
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
    let Held::Cell(held) = check_place(kernel, cx, cell, at)? else {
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
/// lend in `pointer` points to (`lang.md` 2.10).
pub(crate) fn val_type(
    kernel: &mut Kernel,
    cx: &Context,
    pointer: PlaceId,
    at: Origin,
) -> Result<Value, Refusal> {
    let Held::Cell(ty) = check_place(kernel, &cx.erased(), pointer, at)? else {
        return Err(kernel.refuse(at, Why::Cell));
    };
    let held = pointee(kernel, &ty, at)?;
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
    let Some(place) = twin_of else {
        return Ok(cx.push_as(local, closedness));
    };
    let Held::Cell(held) = check_place_node(kernel, &cx.erased(), place, at)? else {
        return Err(kernel.refuse(at, Why::Cell));
    };
    twin_layout(kernel, cx, &held, &local.ty, at)?;
    let key = eval_place_node(kernel, cx.env(), place, at)?;
    let key = cx.env().resolve(&key);
    check_twin_key(kernel, cx, &key, at)?;
    Ok(cx.push_twin_as(local, key, closedness))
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
/// twin keyed by an index is made only where its index is decided apart from
/// the index of every other such twin: two closed numbers that differ, or a
/// proof in scope of `Not(Eq(Nat, i, j))` (`lang.md` 2.10, 3.1).
fn check_twin_key(
    kernel: &mut Kernel,
    cx: &Context,
    key: &PlaceValue,
    at: Origin,
) -> Result<(), Refusal> {
    let PlaceValue::Index(array, index) = key else {
        return Ok(());
    };
    for other in cx.env().index_twins(array) {
        if same_index(index, &other) {
            continue;
        }
        if !decided_apart(kernel, cx, index, &other)? {
            return Err(kernel.refuse(at, Why::Cell));
        }
    }
    Ok(())
}

/// True when two indices are decided apart: two closed numbers that differ,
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
            // Only the parameters that are types decide the layout: the
            // other parameters and every index are erased.
            let Some(decl) = kernel.signature.type_con(*one) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            let Some(params) = store.telescope(decl.params) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            let params = params.to_vec();
            for (at, binder) in params.iter().enumerate() {
                let (Some(x), Some(y)) = (a.get(at), b.get(at)) else {
                    return Ok(false);
                };
                let is_type = matches!(store.term(binder.ty), Some(Term::Sort(..)));
                if is_type && !layout(kernel, cx, x, y, behind_ptr)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (ValueKind::TupleTy(one, _), ValueKind::TupleTy(other, _)) => {
            let first = binders(kernel, one, Origin::CHECKER)?;
            let second = binders(kernel, other, Origin::CHECKER)?;
            if first.len() != second.len() {
                return Ok(false);
            }
            let vars = fresh(cx.depth(), first.len());
            for (at, (x, y)) in first.iter().zip(&second).enumerate() {
                if x.written == Written::Ghost && y.written == Written::Ghost {
                    continue;
                }
                let before = vars.get(..at).unwrap_or(&[]);
                let a = binder_type(kernel, one, x, before)?;
                let b = binder_type(kernel, other, y, before)?;
                if !layout(kernel, cx, &a, &b, behind_ptr)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (ValueKind::Sort(..), ValueKind::Sort(..)) => Ok(true),
        _ => conv(kernel, cx.depth(), &left, &right),
    }
}

/// True when two array lengths are decided equal: they convert, or a proof of
/// `Eq(Nat, n, m)` is in scope (`lang.md` 3.1).
fn length_decided(
    kernel: &mut Kernel,
    cx: &Context,
    n: &Value,
    m: &Value,
) -> Result<bool, Refusal> {
    if conv(kernel, cx.depth(), n, m)? {
        return Ok(true);
    }
    let builtins = *kernel.signature.builtins();
    let (Some(nat), Some(eq)) = (builtins.nat, builtins.eq) else {
        return Ok(false);
    };
    for (left, right) in [(n, m), (m, n)] {
        let same = Value::new(ValueKind::TypeCon(
            eq,
            vec![
                Value::new(ValueKind::TypeCon(nat, Vec::new())),
                left.clone(),
                right.clone(),
            ],
        ));
        if has_proof(kernel, cx, &same)? {
            return Ok(true);
        }
    }
    Ok(false)
}
