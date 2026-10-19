//! Arrays and the lists that are their contents (`lang.md` 2.10, 2.11): the
//! type of an array, of a list literal and of a repeat; a literal checked
//! against an array; and, in an erased position, a list of contents that
//! stands for an array once its length is decided.

use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::term::{SortClass, Term};

use crate::class::{self, Class4};
use crate::conv::conv;
use crate::eval::whnf;
use crate::eval::{binder_type, binders, eval};
use crate::typing::{Context, Position, check, is_type, type_of};
use crate::value::{Elim, Value, ValueKind};
use crate::{Kernel, Refusal, Why, arith};

/// `Nat`, as a value.
fn nat_type(kernel: &Kernel, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().nat {
        Some(nat) => Ok(Value::new(ValueKind::TypeCon(nat, Vec::new()))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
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

/// The value of `term` where a type names it, when `term` is a list literal
/// or a repeat that was checked as a value of the array type `expected`. An
/// `Array(T, n)` in an erased position is the list of the contents of its
/// cells (`lang.md` 2.10), and the cells of a literal are full: `[a, b]` is
/// `contents([a, b])`, and `[e; n]` is `[.Init(e); n]`. `None` for any other
/// term, which is what it evaluates to: a list of contents given for an array
/// is that list already.
pub(crate) fn array_literal(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<Option<Value>, Refusal> {
    let store = kernel.store;
    let (elem, repeat) = match store.term(term) {
        Some(Term::List(elem, _)) => (elem, None),
        Some(Term::Repeat(elem, item, count)) => (elem, Some((item, count))),
        _ => return Ok(None),
    };
    let expected = whnf(kernel, expected)?;
    let ValueKind::Array(elem_ty, _) = expected.kind() else {
        return Ok(None);
    };
    let written = eval(kernel, cx.env(), elem)?;
    if !conv(kernel, cx.depth(), &written, elem_ty)? {
        return Ok(None);
    }
    let builtins = *kernel.signature.builtins();
    let call = |function: GlobalId, args: Vec<Value>| {
        Value::new(ValueKind::Global(function, vec![Elim::App(args)]))
    };
    match repeat {
        None => {
            let Some(contents) = builtins.contents else {
                return Ok(None);
            };
            let items = eval(kernel, cx.env(), term)?;
            Ok(Some(call(contents, vec![written, items])))
        }
        Some((item, count)) => {
            let (Some(replicate), Some(content), Some(init)) =
                (builtins.replicate, builtins.content, builtins.init)
            else {
                return Ok(None);
            };
            let item = eval(kernel, cx.env(), item)?;
            let count = eval(kernel, cx.env(), count)?;
            let cell = Value::new(ValueKind::TypeCon(content, vec![written.clone()]));
            let full = Value::new(ValueKind::Ctor(init, vec![written, item]));
            Ok(Some(call(replicate, vec![cell, count, full])))
        }
    }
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
/// decided equal to `n`. The length is read by [`list_length`], and the
/// equality goes to conversion and then to the arithmetic of 3.1 with the
/// facts in scope. A list whose length is not decided is `Why::Mismatch`.
///
/// Any other term does not stand for the array: one of another type, one in
/// a position that runs or is tracked, where a list of class `0` is no
/// array.
pub(crate) fn array_content(
    kernel: &mut Kernel,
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
    let builtins = *kernel.signature.builtins();
    let (Some(content), Some(list)) = (builtins.content, builtins.list) else {
        return Ok(Stands::No);
    };
    // What cannot be typed is refused where the term is typed against the
    // array itself.
    let Ok(typed) = type_of(kernel, cx, term) else {
        return Ok(Stands::No);
    };
    let found = whnf(kernel, &typed)?;
    let ValueKind::TypeCon(outer, args) = found.kind() else {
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
        ValueKind::TypeCon(inner, args) if *inner == content => args.first().cloned(),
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
    let decided = match builtins.length {
        Some(length) => {
            let items = crate::action::value_of(kernel, cx, term)?;
            let long = Value::new(ValueKind::Global(
                length,
                vec![Elim::App(vec![cell, items])],
            ));
            length_decided(kernel, cx, &long, len)? || {
                let same = nat_type(kernel, at).ok().zip(builtins.eq).map(|(nat, eq)| {
                    Value::new(ValueKind::TypeCon(eq, vec![nat, long, len.clone()]))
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
pub(crate) fn content_list(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<Stands, Refusal> {
    if cx.position() != Position::Erased {
        return Ok(Stands::No);
    }
    let builtins = *kernel.signature.builtins();
    let (Some(content), Some(list)) = (builtins.content, builtins.list) else {
        return Ok(Stands::No);
    };
    let expected = whnf(kernel, expected)?;
    let ValueKind::TypeCon(outer, args) = expected.kind() else {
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
        ValueKind::TypeCon(inner, args) if *inner == content => args.first().cloned(),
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

fn list_of(kernel: &Kernel, elem: Value, at: Origin) -> Result<Value, Refusal> {
    match kernel.signature.builtins().list {
        Some(list) => Ok(Value::new(ValueKind::TypeCon(list, vec![elem]))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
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

// ---- a value in hand -----------------------------------------------------------------

/// True when `value` is one the program has in hand (`lang.md` 2.10): a
/// variable held in the program, the value a call that is no term gave, or
/// a field in the program of one.
pub(crate) fn in_hand(kernel: &mut Kernel, cx: &Context, value: &Value) -> Result<bool, Refusal> {
    let normal = whnf(kernel, value)?;
    let ValueKind::Var(lvl, spine) = normal.kind() else {
        return Ok(false);
    };
    let ty = match cx.at_level(*lvl) {
        Some(local) => {
            let ty = local.ty.clone();
            if !cx.held_in_program(kernel, *lvl)? {
                return Ok(false);
            }
            Some(ty)
        }
        None => match kernel.given.get(lvl) {
            Some(ty) => ty.clone(),
            None => return Ok(false),
        },
    };
    if spine.is_empty() {
        return Ok(true);
    }
    // A field is read through the type of what holds it.
    let Some(mut ty) = ty else {
        return Ok(false);
    };
    let mut base = Value::var(*lvl);
    for elim in spine {
        let Elim::Proj(field) = elim else {
            return Ok(false);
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
            ValueKind::TypeCon(id, args) => {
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
