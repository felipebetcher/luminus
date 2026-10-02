//! The size and the alignment of a closed type, as 3.1 reads `size(T)` and
//! `align(T)` (`lang.md` 2.10 and 3.1).
//!
//! The types read here are the ones whose layout needs no walk of a
//! declaration (`lang.md` section 5): an integer, a `Byte`, a `Ref`, an
//! `Array` of a closed length and an `Unaligned`, each with no local in it.
//! A type that mentions a local has no layout, and neither has a declared
//! type outside that list, a type of no constructor or a function type: its
//! `size` and its `align` are atoms. A `type` with a constructor or a tuple
//! type that mentions no local is left unsure: its layout is the walk of
//! its fields, which is not made here.

use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, force_at};
use crate::integer::closed_width_at;
use crate::nat::BigUint;
use crate::signature::Builtins;
use crate::value::{Elim, Head, Value};

/// What is known of the layout of a type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Layout {
    /// Its size and its alignment in bytes.
    Known(BigUint, BigUint),
    /// It has none: it mentions a local, or section 5 states no layout of
    /// its kind.
    None,
    /// It may have one that is not read here.
    Unsure,
}

/// Whether a value mentions a local.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Closed {
    /// It mentions none.
    Yes,
    /// It mentions one.
    No,
    /// It was not read whole.
    Unsure,
}

impl Closed {
    /// Two parts of one value: a local in either is a local in the value.
    fn and(self, other: Closed) -> Closed {
        match (self, other) {
            (Closed::No, _) | (_, Closed::No) => Closed::No,
            (Closed::Unsure, _) | (_, Closed::Unsure) => Closed::Unsure,
            _ => Closed::Yes,
        }
    }
}

/// The bytes of one word: what an address takes.
const WORD: u32 = 8;

/// The number that `size(T)` or `align(T)` is, when the layout of `T` is
/// known.
pub(crate) fn number(
    cx: &Cx,
    builtins: &Builtins,
    ty: &Value,
    size: bool,
) -> Result<Option<BigUint>, CoreError> {
    Ok(match layout(cx, builtins, ty)? {
        Layout::Known(bytes, align) => Some(match size {
            true => bytes,
            false => align,
        }),
        Layout::None | Layout::Unsure => None,
    })
}

/// What is known of the layout of a type.
pub fn layout(cx: &Cx, builtins: &Builtins, ty: &Value) -> Result<Layout, CoreError> {
    lay(cx, builtins, ty, 0)
}

fn lay(cx: &Cx, builtins: &Builtins, ty: &Value, rec: u32) -> Result<Layout, CoreError> {
    if rec >= MAX_DEPTH {
        return Ok(Layout::Unsure);
    }
    let next = rec.saturating_add(1);
    let forced = force_at(cx, ty.clone(), 0)?;
    let (id, args) = match &forced {
        Value::Array(parts) => return array(cx, builtins, &parts.0, &parts.1, next),
        Value::Rigid(Head::Global(id), spine) => match spine.as_slice() {
            [] => (*id, Vec::new()),
            [Elim::App(args)] => (*id, args.to_vec()),
            _ => return Ok(unread(closed(cx, &forced, next)?)),
        },
        Value::Rigid(Head::Var(_), _) => return Ok(Layout::None),
        // A type of no constructor and a function type have no layout. Any
        // other `type` is the walk of its fields.
        Value::TypeCon(id, _) => {
            let ctors = cx
                .signature()
                .type_con(*id)
                .map_or(0, |decl| decl.ctors.len());
            return Ok(match ctors {
                0 => Layout::None,
                _ => unread(closed(cx, &forced, next)?),
            });
        }
        Value::Pi(..) | Value::Sort(..) => return Ok(Layout::None),
        _ => return Ok(unread(closed(cx, &forced, next)?)),
    };
    let some = Some(id);
    if some == builtins.u64_type && args.is_empty() {
        return Ok(Layout::Known(BigUint::from(WORD), BigUint::from(WORD)));
    }
    if some == builtins.byte && args.is_empty() {
        return Ok(Layout::Known(BigUint::from(1u8), BigUint::from(1u8)));
    }
    // An integer has as many bytes as its width says, whatever its sign, and
    // its alignment is its size.
    if some == builtins.integer
        && let [sign, _] = args.as_slice()
    {
        return Ok(
            match (closed(cx, sign, next)?, closed_width_at(cx, &forced, 0)?) {
                (Closed::Yes, Some(width)) => {
                    let bytes = BigUint::from(width.bytes());
                    Layout::Known(bytes.clone(), bytes)
                }
                (found, _) => unread(found.and(closed(cx, &forced, next)?)),
            },
        );
    }
    // An address is one word whatever it points to.
    if some == builtins.ref_type
        && let [_] = args.as_slice()
    {
        return Ok(match closed(cx, &forced, next)? {
            Closed::Yes => Layout::Known(BigUint::from(WORD), BigUint::from(WORD)),
            other => unread(other),
        });
    }
    if some == builtins.array
        && let [elem, length] = args.as_slice()
    {
        return array(cx, builtins, elem, length, next);
    }
    // `Unaligned(T)` is the layout of `T` at alignment 1.
    if some == builtins.unaligned
        && let [inner] = args.as_slice()
    {
        return Ok(match lay(cx, builtins, inner, next)? {
            Layout::Known(size, _) => Layout::Known(size, BigUint::from(1u8)),
            other => other,
        });
    }
    // Any other declared type has no layout stated, and neither has a call
    // that is stuck.
    Ok(match closed(cx, &forced, next)? {
        Closed::Unsure => Layout::Unsure,
        _ => Layout::None,
    })
}

/// What is known of a layout that was not read: none where the type
/// mentions a local, and unsure otherwise.
fn unread(closed: Closed) -> Layout {
    match closed {
        Closed::No => Layout::None,
        _ => Layout::Unsure,
    }
}

/// `Array(T, n)` is `n` times the layout of `T`, with the alignment of `T`.
fn array(
    cx: &Cx,
    builtins: &Builtins,
    elem: &Value,
    length: &Value,
    rec: u32,
) -> Result<Layout, CoreError> {
    let of_one = lay(cx, builtins, elem, rec)?;
    Ok(match (force_at(cx, length.clone(), 0)?, of_one) {
        (_, Layout::None) => Layout::None,
        (Value::Nat(count), Layout::Known(size, align)) => Layout::Known(size * count, align),
        (Value::Nat(_), Layout::Unsure) => Layout::Unsure,
        (other, _) => unread(closed(cx, &other, rec)?),
    })
}

/// Whether a value mentions a local, read through what is applied.
fn closed(cx: &Cx, value: &Value, rec: u32) -> Result<Closed, CoreError> {
    if rec >= MAX_DEPTH {
        return Ok(Closed::Unsure);
    }
    let next = rec.saturating_add(1);
    let all = |list: &[Value]| -> Result<Closed, CoreError> {
        let mut found = Closed::Yes;
        for one in list {
            found = found.and(closed(cx, one, next)?);
            if found == Closed::No {
                break;
            }
        }
        Ok(found)
    };
    Ok(match force_at(cx, value.clone(), 0)? {
        Value::Nat(_) | Value::U64(_) | Value::Integer(..) | Value::Str(_) => Closed::Yes,
        Value::TypeCon(_, list) | Value::Ctor(_, list) => all(&list)?,
        Value::Array(parts) => closed(cx, &parts.0, next)?.and(closed(cx, &parts.1, next)?),
        Value::Rigid(Head::Var(_), _) => Closed::No,
        Value::Rigid(Head::Global(_), spine) => {
            let mut found = Closed::Yes;
            for elim in &spine {
                found = found.and(match elim {
                    Elim::App(list) => all(list)?,
                    Elim::Proj(..) => Closed::Yes,
                    Elim::Match(..) => Closed::Unsure,
                });
            }
            found
        }
        _ => Closed::Unsure,
    })
}
