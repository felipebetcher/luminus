//! The layout of a type, as data (`lang.md` 2.10, section 5).
//!
//! `layout(T)` of the prelude is declared with no body. This is its rule:
//! the value of `Layout` that section 5 gives `T`, read one former at a
//! time. An array and an `Unaligned` give the layout of what they hold as a
//! call of `layout`, whatever it is; a `Ref`, a `Thread`, a byte, an integer
//! of a closed sign and width, and a function, are a scalar whatever their
//! arguments; a type not in the program has no byte. A record is laid out
//! where the layout of each of its fields is known, and a `type` of several
//! constructors where its parameters name no variable too.
//! `size(T)` and `align(T)` are definitions over it, so this is the one
//! computation of a layout the checker has: conversion, 3.1 and `Valid`
//! read it.

use std::rc::Rc;

use crate::class::{Class4, Locals, class_of, needs_tag};
use crate::count;
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at, force_at, number_of};
use crate::float::{Float, float_at};
use crate::ids::{CtorId, GlobalId, Lvl, TypeConId};
use crate::integer::{Integer, Sign, integer_at};
use crate::library::Known;
use crate::nat::BigUint;
use crate::signature::GlobalKind;
use crate::term::{Binder, Written};
use crate::value::{Elim, Env, FormValue, Head, Spine, Value};

/// What the bits of a scalar are, as `Scalar` of the prelude names them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scalar {
    /// An integer, signed when it says so.
    Number(bool),
    /// A byte.
    Byte,
    /// The address of a cell, a `Ref`.
    Address,
    /// The address of the block of a thread, a `Thread`. It is written as
    /// an address.
    Handle,
    /// The address of a function.
    Code,
}

/// The layout of a type with every number of it known.
#[derive(Clone, Debug)]
pub enum Laid {
    /// A scalar of this size, at an alignment that is its size, and its
    /// type.
    Scalar(Scalar, u32),
    /// `n` elements side by side.
    Array(Box<Laid>, BigUint),
    /// A layout at alignment 1.
    Unaligned(Box<Laid>),
    /// The fields in the order they are declared, each at its offset with
    /// its layout or `None` where it has no bytes, then the size and the
    /// alignment.
    Record(Vec<Option<(BigUint, Laid)>>, BigUint, BigUint),
    /// A tag word at offset 0, and each constructor as a record from the
    /// offset given; then the size and the alignment.
    Tagged(Vec<Laid>, BigUint, BigUint, BigUint),
    /// Each constructor as a record at offset 0; then the size and the
    /// alignment.
    Untagged(Vec<Laid>, BigUint, BigUint),
    /// One word: the address that the record of the constructor at the
    /// second place holds, and zero for the one at the first. Then the
    /// record of that empty constructor, which takes no byte but may keep
    /// a field held at `0` or `tracked`, and the record that holds the
    /// address.
    OneWord(usize, usize, Box<Laid>, Box<Laid>),
}

/// One word, in bytes.
const WORD: u32 = 8;

impl Laid {
    /// Its size in bytes, padding included.
    ///
    /// # Cost
    ///
    /// Copies the stored size. An array multiplies the size of its element by
    /// its count, and an `Unaligned` asks what it holds, so it goes down a
    /// chain of arrays and `Unaligned` only, as deep as they nest, and never
    /// into the fields of a record.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::size::Laid::numbers` checks this again: the size of a
    /// layout (`lang.md` 5).
    pub fn size(&self) -> BigUint {
        match self {
            Laid::Scalar(_, bytes) => BigUint::from(*bytes),
            Laid::Array(element, count) => element.size() * count,
            Laid::Unaligned(inner) => inner.size(),
            Laid::Record(_, size, _) | Laid::Tagged(_, _, size, _) | Laid::Untagged(_, size, _) => {
                size.clone()
            }
            Laid::OneWord(..) => BigUint::from(WORD),
        }
    }

    /// Its alignment in bytes.
    ///
    /// # Cost
    ///
    /// Copies the stored alignment. An array asks its element and an
    /// `Unaligned` is 1, so it goes down a chain of arrays only and never into
    /// the fields of a record.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::size::Laid::numbers` checks this again: the alignment of a
    /// layout (`lang.md` 5).
    pub fn align(&self) -> BigUint {
        match self {
            Laid::Scalar(_, bytes) => BigUint::from(*bytes),
            Laid::Array(element, _) => element.align(),
            Laid::Unaligned(_) => BigUint::from(1u32),
            Laid::Record(_, _, align)
            | Laid::Tagged(_, _, _, align)
            | Laid::Untagged(_, _, align) => align.clone(),
            Laid::OneWord(..) => BigUint::from(WORD),
        }
    }

    /// No byte, at alignment 1.
    fn nothing() -> Laid {
        Laid::Record(Vec::new(), BigUint::ZERO, BigUint::from(1u32))
    }

    /// The layout of a type of class `0` or `tracked`: no byte, at
    /// alignment 1, as a record whose one field has none. Bytes fix no
    /// value of it, so its layout is not whole (`lang.md` 3.5, section 5).
    fn erased() -> Laid {
        Laid::Record(vec![None], BigUint::ZERO, BigUint::from(1u32))
    }

    /// What it holds, as the one-word shape asks: its leaves are the
    /// scalars it is made of, and a layout of no byte has none.
    fn holds(&self) -> Holds {
        if self.size() == BigUint::ZERO {
            return Holds::Nothing;
        }
        match self {
            Laid::Scalar(Scalar::Address | Scalar::Handle, _) => Holds::Address,
            Laid::Array(element, count) if *count == BigUint::from(1u32) => element.holds(),
            Laid::Unaligned(inner) => inner.holds(),
            Laid::Record(fields, _, _) => {
                let mut found = Holds::Nothing;
                for (_, field) in fields.iter().flatten() {
                    found = match (found, field.holds()) {
                        (found, Holds::Nothing) => found,
                        (Holds::Nothing, here) => here,
                        _ => return Holds::More,
                    };
                }
                found
            }
            _ => Holds::More,
        }
    }
}

/// The leaves of a constructor, as far as the one-word shape asks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Holds {
    Nothing,
    Address,
    More,
}

/// The rounding of `offset` up to the next multiple of `align`.
///
/// # Mirrors
///
/// `lus_kernel::size::rounded_up` checks this again: an offset rounded up to a
/// multiple of the alignment (`lang.md` 5).
fn round_up(offset: &BigUint, align: &BigUint) -> BigUint {
    let rest = offset % align;
    if rest == BigUint::ZERO {
        offset.clone()
    } else {
        offset + align - rest
    }
}

/// The declared types whose layout section 5 states. Every other declared
/// type is of class `0` or `tracked`: the kernel refuses one of class `*`
/// or `1` (LUS6009).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Declared {
    Integer,
    Float,
    Byte,
    Ref,
    Array,
    Unaligned,
    Thread,
    /// The bytes of a string: no size of their own, held behind a `Ref`.
    Str,
}

/// Which declared type of section 5 the global `id` is.
///
/// # Cost
///
/// Compares `id` with each of the eight declared types in turn: constant time.
///
/// # Mirrors
///
/// `lus_kernel::size::laid_out` checks this again: section 5 states the layout
/// of a declared type (`lang.md` 2.2).
///
/// # Called by
///
/// [`crate::check::nosize::in_table`], `crate::valid::Walk::layout`.
pub fn declared(cx: &Cx, id: GlobalId) -> Option<Declared> {
    let builtins = cx.signature().builtins();
    [
        (builtins.global(Known::MachineInteger), Declared::Integer),
        (builtins.global(Known::FloatsFloat), Declared::Float),
        (builtins.global(Known::PreludeByte), Declared::Byte),
        (builtins.global(Known::MemoryRef), Declared::Ref),
        (builtins.global(Known::PreludeArray), Declared::Array),
        (builtins.global(Known::BytesUnaligned), Declared::Unaligned),
        (builtins.global(Known::ThreadsThread), Declared::Thread),
        (builtins.global(Known::EffectsStr), Declared::Str),
    ]
    .into_iter()
    .find(|(known, _)| *known == Some(id))
    .map(|(_, declared)| declared)
}

/// `layout(of)` in conversion: the value of `Layout` section 5 gives the
/// type, or `None` where the call is stuck.
///
/// The layout of a declared type reads the types of its fields, and one of
/// them may ask the layout of the type itself. Such a type holds itself and
/// has no layout, so the call asked inside its own layout is stuck.
///
/// # Cost
///
/// One [`force_at`] of `of`. A local, an array and an `Unaligned` are answered
/// in constant time: the last two give a call of `layout` on what they hold.
/// Any other type costs one [`closed_laid`], and then one pass over the layout
/// it found to write it as a value.
///
/// # Invariants
///
/// Leaves `cx.sizing` as it found it, as [`closed_laid`] does.
///
/// # Mirrors
///
/// `lus_kernel::size::layout_value` checks this again: layout(ty) as conversion
/// computes it (`lang.md` 2.10).
///
/// # Called by
///
/// `crate::eval::builtin_call`.
pub fn value(cx: &Cx, of: &Value, depth: u32) -> Result<Option<Value>, CoreError> {
    let forced = force_at(cx, of.clone(), depth)?;
    // A local has no type in a closed layout, so its class is not known
    // and the call is stuck. Evaluation asks this of a `layout(T)` of a
    // type parameter each time it forces the call, so it is answered
    // before anything is set up.
    if let Value::Rigid(Head::Var(_), spine) = &forced
        && spine.is_empty()
    {
        return Ok(None);
    }
    let Some(writer) = Writer::new(cx) else {
        return Ok(None);
    };
    // What an array and an `Unaligned` hold is laid out where it is asked.
    match &forced {
        Value::Array(parts) => {
            return Ok(Some(writer.array(writer.call(&parts.0), parts.1.clone())));
        }
        Value::Rigid(Head::Global(id), spine) => {
            let args: &[Value] = match spine.as_slice() {
                [Elim::App(args)] => args,
                _ => &[],
            };
            match (declared(cx, *id), args) {
                (Some(Declared::Array), [elem, length]) => {
                    return Ok(Some(writer.array(writer.call(elem), length.clone())));
                }
                (Some(Declared::Unaligned), [inner]) => {
                    return Ok(Some(writer.unaligned(writer.call(inner))));
                }
                _ => {}
            }
        }
        _ => {}
    }
    Ok(closed_laid(cx, &forced)?.map(|laid| writer.write(&laid)))
}

/// The layout of a forced type that `layout` computes whole: every part of
/// it known, under no local. A local it names has no type here, so a part
/// whose layout reads one is not known, and the call is stuck; a type of
/// several constructors is laid out only where its parameters name no
/// variable, since whether it needs a tag is read by unification.
///
/// # Cost
///
/// One [`Walk::lay`] with no count of the types it reads: only the depth of the
/// walk is bounded, by `MAX_DEPTH`. Each type read costs one [`force_at`], one
/// [`integer_at`] and one [`float_at`], which force the type again at their own
/// keys, and a class, [`crate::class::class_of`]. A record costs one
/// [`eval_at`] for each field. A type of several constructors with parameters
/// that name no variable also costs [`crate::class::needs_tag`], which is
/// pairwise over its constructors and so quadratic in them, and
/// [`built_alone`], which is constructors times fields.
///
/// # Invariants
///
/// Pushes the former of the type on `cx.sizing` and pops it, an error included,
/// so a type that is asked again inside its own layout holds itself and has
/// none.
///
/// # Mirrors
///
/// `lus_kernel::size::closed_laid` checks this again: the layout of a type with
/// every number known, under no local (`lang.md` 5).
///
/// # Called by
///
/// [`value`], [`rep`].
pub(crate) fn closed_laid(cx: &Cx, forced: &Value) -> Result<Option<Laid>, CoreError> {
    let former = match forced {
        Value::TypeCon(id, _) => Some(*id),
        _ => None,
    };
    if let Some(id) = former {
        if cx.sizing.borrow().contains(&id) {
            cx.cut_layout();
            return Ok(None);
        }
        cx.sizing.borrow_mut().push(id);
    }
    let mut walk = Walk {
        outer: Locals::closed_in(cx),
        inner: Vec::new(),
        formers: Vec::new(),
        closed: true,
    };
    let found = walk.lay(cx, forced, 0);
    if former.is_some() {
        cx.sizing.borrow_mut().pop();
    }
    found
}

/// `rep(of, value)` in conversion: `value` seen through the layout of `of`
/// (`lang.md` 2.10), or `None` where the call is stuck. An array gives
/// `rep_cells` of its cells, and an `Unaligned` what `pack` was given. A
/// scalar is the value itself. A record is the chain of its fields in the
/// program, each `rep` of its projection, so it computes on a value that is
/// not written. A type of several constructors computes on a constructor
/// alone: which one it is, and its record.
///
/// # Cost
///
/// One [`force_at`] of `of`. An array and an `Unaligned` are constant time. Any
/// other type costs one [`closed_laid`], then [`record_fields`] or
/// [`ctor_fields_of`], which is one [`eval_at`] and one projection for each
/// field. A type of several constructors wraps the record once for each
/// constructor before the chosen one, and each wrapper writes the layouts of
/// the constructors after it, so it is quadratic in the constructors.
///
/// # Mirrors
///
/// `lus_kernel::size::rep_value` checks this again: rep(ty, value) as
/// conversion computes it (`lang.md` 2.10).
///
/// # Called by
///
/// `crate::eval::builtin_call`.
pub fn rep(cx: &Cx, of: &Value, value: &Value, depth: u32) -> Result<Option<Value>, CoreError> {
    let (Some(writer), Some(reps)) = (Writer::new(cx), Reps::new(cx)) else {
        return Ok(None);
    };
    let forced = force_at(cx, of.clone(), depth)?;
    match &forced {
        Value::Array(parts) => return Ok(Some(reps.cells(cx, &parts.0, value)?)),
        Value::Rigid(Head::Global(id), spine) => {
            let args: &[Value] = match spine.as_slice() {
                [Elim::App(args)] => args,
                _ => &[],
            };
            match (declared(cx, *id), args) {
                (Some(Declared::Array), [elem, _]) => {
                    return Ok(Some(reps.cells(cx, elem, value)?));
                }
                (Some(Declared::Unaligned), [inner]) => {
                    let pack = cx.signature().builtins().global(Known::BytesPack);
                    return Ok(match force_at(cx, value.clone(), depth)? {
                        Value::Rigid(Head::Global(id), spine) if Some(id) == pack => {
                            match spine.as_slice() {
                                [Elim::App(args)] => match args.as_ref() {
                                    [_, item] => Some(reps.call(inner, item)),
                                    _ => None,
                                },
                                _ => None,
                            }
                        }
                        _ => None,
                    });
                }
                _ => {}
            }
        }
        _ => {}
    }
    let Some(laid) = closed_laid(cx, &forced)? else {
        return Ok(None);
    };
    match &laid {
        Laid::Scalar(..) => scalar_bytes(cx, &forced, value),
        Laid::Array(..) | Laid::Unaligned(..) => Ok(None),
        Laid::Record(fields, _, _) => {
            let Some((types, values)) = record_fields(cx, &forced, value, depth)? else {
                return Ok(None);
            };
            Ok(Some(reps.record(cx, &writer, fields, &types, &values)?))
        }
        Laid::Tagged(records, ..) | Laid::Untagged(records, ..) => {
            let Some((at, (types, values))) = ctor_fields_of(cx, &forced, value, depth)? else {
                return Ok(None);
            };
            let Some(Laid::Record(fields, _, _)) = records.get(at) else {
                return Ok(None);
            };
            let mut chosen = reps.record(cx, &writer, fields, &types, &values)?;
            let side = |from: usize| -> Result<Option<(Value, Value)>, CoreError> {
                let Some(one) = records.get(from) else {
                    return Ok(None);
                };
                let one = reps.of(cx, &writer.write(one))?;
                let rest = writer.choices(records.get(from + 1..).unwrap_or(&[]));
                Ok(Some((one, reps.of(cx, &rest)?)))
            };
            if at + 1 < records.len() {
                let Some((one, rest)) = side(at)? else {
                    return Ok(None);
                };
                chosen = reps.ctor(reps.results[0], vec![one, rest, chosen]);
            }
            for before in (0..at).rev() {
                let Some((one, rest)) = side(before)? else {
                    return Ok(None);
                };
                chosen = reps.ctor(reps.results[1], vec![one, rest, chosen]);
            }
            Ok(Some(chosen))
        }
        Laid::OneWord(_, full, _, held) => {
            let of = reps.of(cx, &writer.write(held))?;
            let Some((at, (types, values))) = ctor_fields_of(cx, &forced, value, depth)? else {
                return Ok(None);
            };
            if at != *full {
                return Ok(Some(reps.ctor(reps.options[0], vec![of])));
            }
            let Laid::Record(fields, _, _) = held.as_ref() else {
                return Ok(None);
            };
            let record = reps.record(cx, &writer, fields, &types, &values)?;
            Ok(Some(reps.ctor(reps.options[1], vec![of, record])))
        }
    }
}

/// A scalar seen through its layout (`lang.md` 2.10): `integer_bytes` of an
/// integer, `digits` of the bits of a float, the one byte of a `Byte`, and
/// `address_rep` of an address `Ref(T)`. Any other scalar is stuck.
fn scalar_bytes(cx: &Cx, forced: &Value, value: &Value) -> Result<Option<Value>, CoreError> {
    let builtins = cx.signature().builtins();
    let Value::Rigid(Head::Global(id), spine) = forced else {
        return Ok(None);
    };
    let args: &[Value] = match spine.as_slice() {
        [Elim::App(args)] => args,
        _ => &[],
    };
    let (Some(byte), Some(nil), Some(cons)) = (
        builtins.global(Known::PreludeByte),
        builtins.ctor(Known::PreludeListCtorNil),
        builtins.ctor(Known::PreludeListCtorCons),
    ) else {
        return Ok(None);
    };
    let byte = crate::eval::global_value(cx, byte)?;
    let list = |bytes: Vec<Value>| {
        let nil = Value::Ctor(nil, Rc::from([byte.clone()]));
        bytes.into_iter().rev().fold(nil, |tail, head| {
            Value::Ctor(cons, Rc::from([byte.clone(), head, tail]))
        })
    };
    Ok(match (declared(cx, *id), args) {
        (Some(Declared::Integer), [sign, width]) => match builtins.global(Known::BytesIntegerBytes)
        {
            Some(bytes) => {
                let args = vec![sign.clone(), width.clone(), value.clone()];
                Some(Reps::defined(cx, bytes, args)?)
            }
            None => None,
        },
        // A float is seen as the bytes of its bits, those of the unsigned
        // integer of its width.
        (Some(Declared::Float), [precision]) => match (
            crate::float::precision_at(cx, precision, 0)?,
            builtins.global(Known::BytesDigits),
            builtins.global(Known::FloatsBitsOf),
        ) {
            (Some(closed), Some(digits), Some(bits_of)) => {
                let bits = Reps::defined(cx, bits_of, vec![precision.clone(), value.clone()])?;
                let count = Value::Nat(BigUint::from(closed.width().bytes()));
                Some(Reps::defined(cx, digits, vec![bits, count])?)
            }
            _ => None,
        },
        (Some(Declared::Byte), []) => Some(list(vec![value.clone()])),
        (Some(Declared::Ref), [of]) => match builtins.global(Known::BytesAddressRep) {
            Some(view) => Some(Reps::defined(cx, view, vec![of.clone(), value.clone()])?),
            None => None,
        },
        _ => None,
    })
}

/// The types of some fields, each read under the fields before it, and the
/// fields.
type Fields = (Vec<Value>, Vec<Value>);

/// The types of the fields of a record type, a tuple type or a type of one
/// constructor, each read under the projections of `value` before it, and
/// those projections.
fn record_fields(
    cx: &Cx,
    forced: &Value,
    value: &Value,
    depth: u32,
) -> Result<Option<Fields>, CoreError> {
    let (binders, env) = match forced {
        Value::TupleTy(closure, _) => {
            let binders = cx.store().telescope(closure.telescope);
            (
                binders.ok_or(CoreError::BadId)?.to_vec(),
                closure.env.clone(),
            )
        }
        Value::TypeCon(id, args) => {
            let decl = cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
            let params = cx.store().telescope_len(decl.params) as usize;
            let [ctor] = decl.ctors.as_slice() else {
                return Ok(None);
            };
            let Some(given) = args.get(..params) else {
                return Ok(None);
            };
            (
                ctor_fields(cx, *ctor)?,
                Env::empty().extend(given.iter().cloned()),
            )
        }
        _ => return Ok(None),
    };
    let mut env = env;
    let mut types = Vec::with_capacity(binders.len());
    let mut values = Vec::with_capacity(binders.len());
    for (at, binder) in binders.iter().enumerate() {
        types.push(eval_at(cx, &env, binder.ty, depth)?);
        let at = u32::try_from(at).map_err(|_| CoreError::Malformed)?;
        let field = crate::eval::project(cx, value.clone(), at, binder.name)?;
        env = env.push(field.clone());
        values.push(field);
    }
    Ok(Some((types, values)))
}

/// Which constructor of the `type` `forced` the value is, by its place, the
/// types of its fields and the fields. `None` where it is no constructor.
fn ctor_fields_of(
    cx: &Cx,
    forced: &Value,
    value: &Value,
    depth: u32,
) -> Result<Option<(usize, Fields)>, CoreError> {
    let Value::TypeCon(id, args) = forced else {
        return Ok(None);
    };
    let Value::Ctor(ctor, written) = force_at(cx, value.clone(), depth)? else {
        return Ok(None);
    };
    let decl = cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
    let params = cx.store().telescope_len(decl.params) as usize;
    let Some(at) = decl.ctors.iter().position(|known| *known == ctor) else {
        return Ok(None);
    };
    let binders = ctor_fields(cx, ctor)?;
    let (Some(given), Some(fields)) = (args.get(..params), written.get(params..)) else {
        return Ok(None);
    };
    if fields.len() != binders.len() {
        return Ok(None);
    }
    let mut env = Env::empty().extend(given.iter().cloned());
    let mut types = Vec::with_capacity(binders.len());
    for (binder, field) in binders.iter().zip(fields) {
        types.push(eval_at(cx, &env, binder.ty, depth)?);
        env = env.push(field.clone());
    }
    Ok(Some((at, (types, fields.to_vec()))))
}

/// What writes a value seen through a layout: the names of the prelude it
/// is written with.
struct Reps {
    rep: GlobalId,
    rep_type: GlobalId,
    rep_cells: GlobalId,
    unit: CtorId,
    options: [CtorId; 2],
    results: [CtorId; 2],
}

impl Reps {
    fn new(cx: &Cx) -> Option<Reps> {
        let builtins = cx.signature().builtins();
        let [none, some] = builtins.ctors(Known::OPTIONS);
        let [ok, error] = builtins.ctors(Known::RESULTS);
        Some(Reps {
            rep: builtins.global(Known::PreludeRep)?,
            rep_type: builtins.global(Known::PreludeRepOf)?,
            rep_cells: builtins.global(Known::PreludeRepCells)?,
            unit: builtins.ctor(Known::PreludeUnitCtorUnit)?,
            options: [none?, some?],
            results: [ok?, error?],
        })
    }

    fn global(id: GlobalId, args: Vec<Value>) -> Value {
        Value::Rigid(Head::Global(id), Spine::one(Elim::App(Rc::from(args))))
    }

    /// A call of a definition, which unfolds where it is forced.
    fn defined(cx: &Cx, id: GlobalId, args: Vec<Value>) -> Result<Value, CoreError> {
        let head = crate::eval::global_value(cx, id)?;
        crate::eval::apply(cx, head, crate::value::Args::from(args))
    }

    fn ctor(&self, ctor: CtorId, args: Vec<Value>) -> Value {
        Value::Ctor(ctor, Rc::from(args))
    }

    /// The call `rep(of, value)`, which computes where it is forced.
    fn call(&self, of: &Value, value: &Value) -> Value {
        Reps::global(self.rep, vec![of.clone(), value.clone()])
    }

    /// `Rep(layout)`, the type of a value seen through `layout`.
    fn of(&self, cx: &Cx, layout: &Value) -> Result<Value, CoreError> {
        Reps::defined(cx, self.rep_type, vec![layout.clone()])
    }

    fn cells(&self, cx: &Cx, elem: &Value, cells: &Value) -> Result<Value, CoreError> {
        Reps::defined(cx, self.rep_cells, vec![elem.clone(), cells.clone()])
    }

    /// The chain of the fields in the program of a record, each `rep` of its
    /// value at its type, to `()`. Each link keeps its type, `Rep` of the
    /// chain from its field on.
    fn record(
        &self,
        cx: &Cx,
        writer: &Writer,
        fields: &[Option<(BigUint, Laid)>],
        types: &[Value],
        values: &[Value],
    ) -> Result<Value, CoreError> {
        let mut chain = self.ctor(self.unit, Vec::new());
        for (at, ((field, ty), value)) in fields.iter().zip(types).zip(values).enumerate().rev() {
            if field.is_some() {
                let of = self.of(cx, &writer.fields(fields.get(at..).unwrap_or(&[])))?;
                chain = Value::Tuple(
                    crate::value::Lazy::ready(of),
                    Rc::from(vec![self.call(ty, value), chain]),
                );
            }
        }
        Ok(chain)
    }
}

/// The first level of the variables that stand for the fields of a tuple
/// type while [`closed`] reads it. No local is that deep.
const FIELDS: u32 = 1 << 31;

/// Whether a type names no variable as it is written: in an argument, a
/// parameter of a `type` but not an index, in the element or the length of
/// an array, or in the type of a field of a tuple type, the fields before it
/// standing as variables that are no local. A part not read through, and an
/// unknown, count as a variable.
fn closed(cx: &Cx, value: &Value, rec: u32) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Ok(false);
    }
    let next = rec.saturating_add(1);
    let all = |list: &[Value]| -> Result<bool, CoreError> {
        for one in list {
            if !closed(cx, one, next)? {
                return Ok(false);
            }
        }
        Ok(true)
    };
    Ok(match force_at(cx, value.clone(), next)? {
        Value::Nat(_) | Value::Integer(..) | Value::Str(_) | Value::Sort(..) => true,
        // An index is erased, and no layout reads it (`lang.md` section 5).
        Value::TypeCon(id, list) => {
            let params = cx
                .signature()
                .type_con(id)
                .map_or(0, |decl| cx.store().telescope_len(decl.params) as usize);
            all(list.get(..params).unwrap_or(&list))?
        }
        Value::Ctor(_, list) => all(&list)?,
        Value::TupleTy(closure, _) => {
            let arity = cx.store().telescope_len(closure.telescope);
            let fresh: Vec<Value> = (0..arity)
                .map(|step| Value::var(Lvl(FIELDS.saturating_add(step))))
                .collect();
            let opened = crate::eval::open_telescope(cx, &closure, &fresh, next)?;
            let types: Vec<Value> = opened.into_iter().map(|binder| binder.ty).collect();
            all(&types)?
        }
        Value::Array(parts) => closed(cx, &parts.0, next)? && closed(cx, &parts.1, next)?,
        Value::Rigid(Head::Var(level), spine) => level.0 >= FIELDS && spine.is_empty(),
        Value::Rigid(Head::Global(_), spine) => {
            let mut found = true;
            for elim in &spine {
                found = found
                    && match elim {
                        Elim::App(list) => all(list)?,
                        _ => false,
                    };
            }
            found
        }
        _ => false,
    })
}

/// The layout of a type that stands under `locals`, with every number of it
/// known, or `None`.
///
/// # Cost
///
/// One [`Walk::lay`] with no memo: the same type asked twice is read twice.
/// Each type read costs what [`closed_laid`] says, and the depth of the walk is
/// bounded by `MAX_DEPTH`.
///
/// # Mirrors
///
/// `lus_kernel::size::laid` checks this again: the layout of a type under the
/// locals of a context (`lang.md` 5).
///
/// # Called by
///
/// [`no_byte`], [`size_align`], `crate::valid::Walk::former`.
pub fn laid(cx: &Cx, locals: Locals<'_>, ty: &Value) -> Result<Option<Laid>, CoreError> {
    let mut walk = Walk {
        outer: locals,
        inner: Vec::new(),
        formers: Vec::new(),
        closed: false,
    };
    walk.lay(cx, ty, 0)
}

/// Whether a type that stands under `locals` has no byte: its layout, read
/// with the classes of those locals, is known and of size 0 (`lang.md` 3.3).
/// A value of it holds no tag.
///
/// # Cost
///
/// One [`laid`], which reads the whole layout of the type to find only whether
/// its size is 0.
///
/// # Mirrors
///
/// `lus_kernel::size::no_byte` checks this again: a type has no byte: its
/// layout is known and of size 0 (`lang.md` 3.3).
///
/// # Called by
///
/// `crate::check::usage::Walk::no_tag`.
pub fn no_byte(cx: &Cx, locals: Locals<'_>, ty: &Value) -> Result<bool, CoreError> {
    Ok(laid(cx, locals, ty)?.is_some_and(|laid| laid.size() == BigUint::ZERO))
}

/// The size and the alignment of a type that stands under `locals`, where
/// its layout is known.
///
/// # Cost
///
/// One [`laid`].
///
/// # Called by
///
/// `crate::valid::Walk::target`, `crate::valid::Judge::bound`.
pub fn size_align(
    cx: &Cx,
    locals: Locals<'_>,
    ty: &Value,
) -> Result<Option<(BigUint, BigUint)>, CoreError> {
    Ok(laid(cx, locals, ty)?.map(|laid| (laid.size(), laid.align())))
}

/// One reading of a layout: the fields it opened, each with its type, and
/// the formers whose fields it is reading.
struct Walk<'a> {
    outer: Locals<'a>,
    inner: Vec<Value>,
    formers: Vec<TypeConId>,
    /// True where the walk is `layout` in conversion, under no local.
    closed: bool,
}

impl Walk<'_> {
    fn level(&self) -> Lvl {
        let opened = count(self.inner.len());
        Lvl(self.outer.depth().saturating_add(opened))
    }

    fn class(&self, cx: &Cx, ty: &Value) -> Result<Class4, CoreError> {
        let depth = self.outer.depth();
        let lookup = |level: Lvl| match level.0.checked_sub(depth) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).cloned(),
        };
        class_of(cx, Locals::Lookup(self.level(), &lookup), ty)
    }

    /// Whether a type is in the program, or `None` where its class is not
    /// known (`lang.md` 3.3, section 5).
    fn in_program(&self, cx: &Cx, ty: &Value) -> Result<Option<bool>, CoreError> {
        Ok(match self.class(cx, ty)? {
            Class4::One | Class4::Many => Some(true),
            Class4::Zero | Class4::Tracked => Some(false),
            Class4::Unknown => None,
        })
    }

    fn lay(&mut self, cx: &Cx, ty: &Value, rec: u32) -> Result<Option<Laid>, CoreError> {
        if rec >= MAX_DEPTH {
            return Ok(None);
        }
        let next = rec.saturating_add(1);
        let forced = force_at(cx, ty.clone(), next)?;
        match integer_at(cx, &forced, next)? {
            Integer::Closed(integer) => {
                let signed = integer.sign == Sign::Signed;
                return Ok(Some(Laid::Scalar(
                    Scalar::Number(signed),
                    integer.width.bytes(),
                )));
            }
            Integer::Open => return Ok(None),
            Integer::Other => {}
        }
        // A float is a number of the bits of its width, unsigned: its bytes
        // are those of its bits (`lang.md` section 5).
        match float_at(cx, &forced, next)? {
            Float::Closed(precision) => {
                return Ok(Some(Laid::Scalar(
                    Scalar::Number(false),
                    precision.width().bytes(),
                )));
            }
            Float::Open => return Ok(None),
            Float::Other => {}
        }
        match &forced {
            Value::Array(parts) => self.array(cx, &parts.0, &parts.1, next),
            Value::Rigid(Head::Global(id), spine) => {
                let args: &[Value] = match spine.as_slice() {
                    [] => &[],
                    [Elim::App(args)] => args,
                    _ => return Ok(None),
                };
                match (declared(cx, *id), args) {
                    (Some(Declared::Byte), []) => Ok(Some(Laid::Scalar(Scalar::Byte, 1))),
                    (Some(Declared::Ref), [_]) => Ok(Some(Laid::Scalar(Scalar::Address, WORD))),
                    (Some(Declared::Thread), [_]) => Ok(Some(Laid::Scalar(Scalar::Handle, WORD))),
                    (Some(Declared::Array), [elem, length]) => self.array(cx, elem, length, next),
                    (Some(Declared::Unaligned), [inner]) => Ok(self
                        .lay(cx, inner, next)?
                        .map(|inner| Laid::Unaligned(Box::new(inner)))),
                    // A declared type outside the table of class `0` or
                    // `tracked` has no byte; one of class `*` or `1` has no
                    // layout, and its declaration is refused. A definition
                    // that is stuck says nothing.
                    (None, _) => {
                        let decl = cx.signature().global(*id).ok_or(CoreError::BadId)?;
                        if decl.kind != GlobalKind::Extern {
                            return Ok(None);
                        }
                        Ok(match self.in_program(cx, &forced)? {
                            Some(false) => Some(Laid::erased()),
                            _ => None,
                        })
                    }
                    _ => Ok(None),
                }
            }
            Value::Rigid(Head::Form(form), _) if matches!(form.as_ref(), FormValue::Frame(_)) => {
                Ok(Some(Laid::erased()))
            }
            Value::Sort(..) => Ok(Some(Laid::erased())),
            // A type variable of a sort of class `0` or `tracked` holds types
            // that have no byte (`lang.md` 3.3, section 5).
            Value::Rigid(Head::Var(_), spine) if spine.is_empty() => {
                Ok(match self.in_program(cx, &forced)? {
                    Some(false) => Some(Laid::erased()),
                    _ => None,
                })
            }
            Value::Pi(..) => Ok(match self.in_program(cx, &forced)? {
                Some(true) => Some(Laid::Scalar(Scalar::Code, WORD)),
                Some(false) => Some(Laid::erased()),
                None => None,
            }),
            Value::TupleTy(closure, _) => {
                match self.in_program(cx, &forced)? {
                    Some(true) => {}
                    Some(false) => return Ok(Some(Laid::erased())),
                    None => return Ok(None),
                }
                let binders = cx
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                self.record(cx, &binders, closure.env.clone(), next)
            }
            Value::TypeCon(id, args) => self.former(cx, *id, args, &forced, next),
            _ => Ok(None),
        }
    }

    /// `Array(T, n)`: `n` times the layout of `T`, at its alignment.
    fn array(
        &mut self,
        cx: &Cx,
        elem: &Value,
        length: &Value,
        rec: u32,
    ) -> Result<Option<Laid>, CoreError> {
        let Some(count) = number_of(cx, length.clone(), rec)? else {
            return Ok(None);
        };
        Ok(self
            .lay(cx, elem, rec)?
            .map(|element| Laid::Array(Box::new(element), count)))
    }

    /// A `type` at its arguments: a record with one constructor, and with
    /// several one record each, under a tag, in one word, or with no tag.
    fn former(
        &mut self,
        cx: &Cx,
        id: TypeConId,
        args: &[Value],
        whole: &Value,
        rec: u32,
    ) -> Result<Option<Laid>, CoreError> {
        // A record holds the address of its own type and never the type.
        if self.formers.contains(&id) {
            return Ok(None);
        }
        let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let params = cx.store().telescope_len(decl.params) as usize;
        let indices = cx.store().telescope_len(decl.indices) as usize;
        let ctors = decl.ctors.clone();
        if args.len() != params.saturating_add(indices) {
            return Ok(None);
        }
        // A type of no constructor has no value, and no byte.
        if ctors.is_empty() {
            return Ok(Some(Laid::nothing()));
        }
        // Conversion lays out a type of several constructors only where
        // its parameters name no variable: whether it needs a tag is read
        // by unification, and may change once a variable has a value.
        if self.closed && ctors.len() > 1 && !closed(cx, whole, rec)? {
            return Ok(None);
        }
        match self.in_program(cx, whole)? {
            Some(true) => {}
            Some(false) => return Ok(Some(Laid::erased())),
            None => return Ok(None),
        }
        let given = args.get(..params).ok_or(CoreError::Malformed)?;
        let env = Env::empty().extend(given.iter().cloned());
        self.formers.push(id);
        let mut records = Vec::with_capacity(ctors.len());
        for ctor in &ctors {
            let fields = ctor_fields(cx, *ctor)?;
            match self.record(cx, &fields, env.clone(), rec)? {
                Some(record) => records.push(record),
                None => {
                    self.formers.pop();
                    return Ok(None);
                }
            }
        }
        self.formers.pop();
        if let [only] = records.as_slice() {
            return Ok(Some(only.clone()));
        }
        if let Some(alone) = built_alone(cx, id, args, self.level().0)?
            && let Some(record) = ctors
                .iter()
                .position(|ctor| *ctor == alone)
                .and_then(|at| records.get(at))
        {
            return Ok(Some(record.clone()));
        }
        let depth = self.outer.depth();
        let lookup = |level: Lvl| match level.0.checked_sub(depth) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).cloned(),
        };
        let tagged = needs_tag(cx, Locals::Lookup(self.level(), &lookup), id, args)?;
        Ok(Some(several(records, tagged)))
    }

    /// The fields of a record, laid out as a C struct: each field in the
    /// program at the next offset its alignment divides, and the size
    /// rounded up to the largest alignment. A field held at `0` or
    /// `tracked` has no bytes.
    fn record(
        &mut self,
        cx: &Cx,
        binders: &[Binder],
        env: Env,
        rec: u32,
    ) -> Result<Option<Laid>, CoreError> {
        let before = self.inner.len();
        let found = self.record_in(cx, binders, env, rec);
        self.inner.truncate(before);
        found
    }

    fn record_in(
        &mut self,
        cx: &Cx,
        binders: &[Binder],
        mut env: Env,
        rec: u32,
    ) -> Result<Option<Laid>, CoreError> {
        let mut fields = Vec::with_capacity(binders.len());
        let mut end = BigUint::ZERO;
        let mut largest = BigUint::from(1u32);
        for binder in binders {
            let ty = eval_at(cx, &env, binder.ty, rec)?;
            let class = match binder.written {
                Written::Ghost => Class4::Zero,
                Written::Tracked => Class4::Tracked,
                Written::Once | Written::None => self.class(cx, &ty)?,
            };
            let field = match class {
                Class4::Zero | Class4::Tracked => None,
                Class4::One | Class4::Many | Class4::Unknown => {
                    let Some(field) = self.lay(cx, &ty, rec)? else {
                        return Ok(None);
                    };
                    let offset = round_up(&end, &field.align());
                    end = &offset + field.size();
                    largest = largest.max(field.align());
                    Some((offset, field))
                }
            };
            fields.push(field);
            env = env.push(Value::var(self.level()));
            self.inner.push(ty);
        }
        let size = round_up(&end, &largest);
        Ok(Some(Laid::Record(fields, size, largest)))
    }
}

/// The one constructor a type of several is laid out as, where every other
/// has a field of a type of no constructor: no value holds such a field, so
/// such a constructor is never built, and the type is that one alone, a
/// record with no tag (`lang.md` section 5). `None` where it has one
/// constructor, or two or more that may be built. `args` are its
/// parameters, then its indices, and `depth` the binders they stand under.
///
/// # Cost
///
/// For each constructor, one [`eval_at`] of each field type in order and one
/// [`force_at`] of it, until one field has no constructor: constructors times
/// fields.
///
/// # Mirrors
///
/// `lus_kernel::size::built_alone` checks this again: the one constructor a
/// type is laid out as when the others are never built (`lang.md` 5).
///
/// # Called by
///
/// [`Walk::former`], `crate::check::usage::Walk::no_tag`.
pub fn built_alone(
    cx: &Cx,
    id: TypeConId,
    args: &[Value],
    depth: u32,
) -> Result<Option<CtorId>, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    if decl.ctors.len() < 2 {
        return Ok(None);
    }
    let params = cx.store().telescope_len(decl.params) as usize;
    let given = args.get(..params).ok_or(CoreError::Malformed)?;
    let mut alone = None;
    for &ctor in &decl.ctors {
        let mut env = Env::empty().extend(given.iter().cloned());
        let mut built = true;
        for (at, binder) in ctor_fields(cx, ctor)?.iter().enumerate() {
            let ty = eval_at(cx, &env, binder.ty, depth)?;
            if let Value::TypeCon(of, _) = force_at(cx, ty, depth)?
                && cx
                    .signature()
                    .type_con(of)
                    .is_some_and(|decl| decl.ctors.is_empty())
            {
                built = false;
                break;
            }
            let at = u32::try_from(at).map_err(|_| CoreError::Malformed)?;
            env = env.push(Value::var(Lvl(depth.saturating_add(at))));
        }
        match (built, alone) {
            (false, _) => {}
            (true, None) => alone = Some(ctor),
            (true, Some(_)) => return Ok(None),
        }
    }
    Ok(alone)
}

/// A type of several constructors whose fields are laid out as `records`
/// (`lang.md` 3.3, section 5). One that needs no tag has each at offset 0.
/// One that needs a tag is one word where it has two constructors, one with
/// no leaf and one whose one leaf is an address; any other has the tag, one
/// word at offset 0, and every record at the first offset after it that the
/// largest alignment among them divides.
fn several(records: Vec<Laid>, tagged: bool) -> Laid {
    let word = BigUint::from(WORD);
    let among = records
        .iter()
        .map(Laid::align)
        .max()
        .unwrap_or_else(|| BigUint::from(1u32));
    let largest = records
        .iter()
        .map(Laid::size)
        .max()
        .unwrap_or(BigUint::ZERO);
    if !tagged {
        let size = round_up(&largest, &among);
        return Laid::Untagged(records, size, among);
    }
    let holds: Vec<Holds> = records.iter().map(Laid::holds).collect();
    let one_word = match holds.as_slice() {
        [Holds::Nothing, Holds::Address] => Some((0, 1)),
        [Holds::Address, Holds::Nothing] => Some((1, 0)),
        _ => None,
    };
    if let Some((empty, full)) = one_word
        && let (Some(none), Some(held)) = (records.get(empty), records.get(full))
    {
        return Laid::OneWord(empty, full, Box::new(none.clone()), Box::new(held.clone()));
    }
    let start = round_up(&word, &among);
    let align = among.max(word);
    let size = round_up(&(&start + largest), &align);
    Laid::Tagged(records, start, size, align)
}

/// The fields of a constructor.
///
/// # Cost
///
/// Copies the fields of the constructor: linear in their number.
///
/// # Called by
///
/// [`Walk::former`], `crate::valid::Walk::former`.
pub(crate) fn ctor_fields(cx: &Cx, ctor: CtorId) -> Result<Vec<Binder>, CoreError> {
    let fields = cx
        .signature()
        .ctor(ctor)
        .and_then(|decl| cx.store().telescope(decl.fields))
        .ok_or(CoreError::BadId)?;
    Ok(fields.to_vec())
}

/// What writes a layout as a value of `Layout` of the prelude.
struct Writer {
    layout: GlobalId,
    layouts: [CtorId; 12],
    scalars: [CtorId; 4],
    yes: CtorId,
    no: CtorId,
}

impl Writer {
    /// `None` when the prelude declares no `Layout`, and `layout` never
    /// computes.
    fn new(cx: &Cx) -> Option<Writer> {
        let builtins = cx.signature().builtins();
        let all = |list: &[Option<CtorId>]| list.iter().copied().collect::<Option<Vec<_>>>();
        Some(Writer {
            layout: builtins.global(Known::PreludeLayoutOf)?,
            layouts: all(&builtins.ctors(Known::LAYOUTS))?.try_into().ok()?,
            scalars: all(&builtins.ctors(Known::SCALARS))?.try_into().ok()?,
            yes: builtins.ctor(Known::PreludeBoolCtorYes)?,
            no: builtins.ctor(Known::PreludeBoolCtorNo)?,
        })
    }

    fn ctor(&self, ctor: CtorId, args: Vec<Value>) -> Value {
        Value::Ctor(ctor, Rc::from(args))
    }

    fn number(&self, n: &BigUint) -> Value {
        Value::Nat(n.clone())
    }

    /// The call `layout(of)`, which computes where it is forced.
    fn call(&self, of: &Value) -> Value {
        Value::Rigid(
            Head::Global(self.layout),
            Spine::one(Elim::App(Rc::from([of.clone()]))),
        )
    }

    fn array(&self, element: Value, count: Value) -> Value {
        self.ctor(self.layouts[1], vec![element, count])
    }

    fn unaligned(&self, inner: Value) -> Value {
        self.ctor(self.layouts[2], vec![inner])
    }

    /// The records of several constructors, `.Choice` to `.Last`.
    fn choices(&self, ctors: &[Laid]) -> Value {
        let mut written: Vec<Value> = ctors.iter().map(|laid| self.write(laid)).collect();
        let Some(last) = written.pop() else {
            return self.ctor(self.layouts[6], Vec::new());
        };
        let mut chain = self.ctor(self.layouts[10], vec![last]);
        while let Some(record) = written.pop() {
            chain = self.ctor(self.layouts[9], vec![record, chain]);
        }
        chain
    }

    /// The chain of the fields of a record, `.Field` and `.Erased` to `.End`.
    fn fields(&self, fields: &[Option<(BigUint, Laid)>]) -> Value {
        let mut chain = self.ctor(self.layouts[6], Vec::new());
        for field in fields.iter().rev() {
            chain = match field {
                Some((offset, laid)) => self.ctor(
                    self.layouts[4],
                    vec![self.number(offset), self.write(laid), chain],
                ),
                None => self.ctor(self.layouts[5], vec![chain]),
            };
        }
        chain
    }

    fn write(&self, laid: &Laid) -> Value {
        match laid {
            Laid::Scalar(kind, bytes) => {
                let kind = match kind {
                    Scalar::Number(signed) => {
                        let sign = self.ctor(if *signed { self.yes } else { self.no }, Vec::new());
                        self.ctor(self.scalars[0], vec![sign])
                    }
                    Scalar::Byte => self.ctor(self.scalars[1], Vec::new()),
                    Scalar::Address | Scalar::Handle => self.ctor(self.scalars[2], Vec::new()),
                    Scalar::Code => self.ctor(self.scalars[3], Vec::new()),
                };
                let bytes = self.number(&BigUint::from(*bytes));
                self.ctor(self.layouts[0], vec![kind, bytes.clone(), bytes])
            }
            Laid::Array(element, count) => self.array(self.write(element), self.number(count)),
            Laid::Unaligned(inner) => self.unaligned(self.write(inner)),
            Laid::Record(fields, size, align) => self.ctor(
                self.layouts[3],
                vec![self.fields(fields), self.number(size), self.number(align)],
            ),
            Laid::Tagged(ctors, start, size, align) => self.ctor(
                self.layouts[7],
                vec![
                    self.choices(ctors),
                    self.number(start),
                    self.number(size),
                    self.number(align),
                ],
            ),
            Laid::Untagged(ctors, size, align) => self.ctor(
                self.layouts[8],
                vec![self.choices(ctors), self.number(size), self.number(align)],
            ),
            Laid::OneWord(empty, full, none, held) => {
                let place = |n: usize| self.number(&BigUint::from(n));
                self.ctor(
                    self.layouts[11],
                    vec![
                        place(*empty),
                        place(*full),
                        self.write(none),
                        self.write(held),
                    ],
                )
            }
        }
    }
}
