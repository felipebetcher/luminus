//! The size and the alignment of a closed type, as 3.1 reads `size(T)` and
//! `align(T)` (`lang.md` 2.10 and 3.1).
//!
//! The layout is the one of `lang.md` section 5, by the walk that `Valid`
//! reads bytes at: the checker has one computation of a layout. A type that
//! mentions a local has no layout here, and neither has a declared type
//! outside the table, a type of no constructor or a function type: its
//! `size` and its `align` are atoms. A `type` or a tuple type that mentions
//! no local and whose walk finds no layout is left unsure.

use crate::class::Locals;
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, force_at, open_telescope};
use crate::ids::Lvl;
use crate::nat::BigUint;
use crate::signature::Builtins;
use crate::valid::size_align;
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

/// The level of the first variable that stands for a field of a tuple type
/// while the type is read. No local is that deep.
const FIELDS: u32 = 1 << 31;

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
    // What a walk that finds no layout says of the type: a declared type
    // outside the table and a call that is stuck have none, and a `type` or
    // a tuple type may have one that the walk did not reach.
    let unlaid = match &forced {
        // An array is read here, so that its size is not held to a word:
        // `Array(Byte, pow2(64))` has a size, which is a `Nat`.
        Value::Array(parts) => return array(cx, builtins, &parts.0, &parts.1, next),
        Value::Rigid(Head::Global(id), spine) => match spine.as_slice() {
            [Elim::App(args)] if Some(*id) == builtins.array => {
                if let [elem, length] = &args[..] {
                    return array(cx, builtins, elem, length, next);
                }
                Layout::None
            }
            [] | [Elim::App(_)] => Layout::None,
            _ => return Ok(unread(closed(cx, &forced, next)?)),
        },
        Value::Rigid(Head::Var(_), _) => return Ok(Layout::None),
        // A type of no constructor and a function type have no layout.
        Value::TypeCon(id, _) => {
            let ctors = cx
                .signature()
                .type_con(*id)
                .map_or(0, |decl| decl.ctors.len());
            if ctors == 0 {
                return Ok(Layout::None);
            }
            Layout::Unsure
        }
        Value::Pi(..) | Value::Sort(..) => return Ok(Layout::None),
        Value::TupleTy(..) => Layout::Unsure,
        _ => return Ok(unread(closed(cx, &forced, next)?)),
    };
    match closed(cx, &forced, next)? {
        Closed::No => return Ok(Layout::None),
        Closed::Unsure => return Ok(Layout::Unsure),
        Closed::Yes => {}
    }
    // The layout of section 5, by the walk that `Valid` reads bytes at.
    Ok(match size_align(cx, Locals::closed_in(cx), &forced)? {
        Some((size, align)) => Layout::Known(BigUint::from(size), BigUint::from(align)),
        None => unlaid,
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
        // A tuple type is closed when the type of each field is, the fields
        // before it standing as variables that are no local.
        Value::TupleTy(closure, _) => {
            let arity = cx.store().telescope_len(closure.telescope);
            let fresh: Vec<Value> = (0..arity)
                .map(|step| Value::var(Lvl(FIELDS.saturating_add(step))))
                .collect();
            let mut found = Closed::Yes;
            for binder in open_telescope(cx, &closure, &fresh, next)? {
                found = found.and(closed(cx, &binder.ty, next)?);
                if found == Closed::No {
                    break;
                }
            }
            found
        }
        Value::Rigid(Head::Var(level), _) if level.0 >= FIELDS => Closed::Yes,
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
