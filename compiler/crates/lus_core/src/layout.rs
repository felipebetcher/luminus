//! The layout of a type, as data (`lang.md` 2.10, section 5).
//!
//! `layout(T)` of the prelude is declared with no body. This is its rule:
//! the value of `Layout` that section 5 gives `T`, read one former at a
//! time. An array and an `Unaligned` give the layout of what they hold as a
//! call of `layout`, whatever it is; a `Pointer`, a `Thread`, a byte, an integer
//! of a closed sign and width, and a function, are a scalar whatever their
//! arguments; a type not in the program has no byte. A record is laid out
//! where the layout of each of its fields is known, and a `type` of several
//! constructors where its tag and the constructors it builds are the same
//! whatever the variables its parameters name too ([`decided`]). The rule
//! is one in and out of conversion.
//! `size(T)` and `align(T)` are definitions over it, so this is the one
//! computation of a layout the checker has: conversion, 3.1 and `Valid`
//! read it.

use crate::region::Region;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::class::{Class4, Locals, Unified, class_of, needs_tag, unify_fields};
use crate::count;
use crate::eval::{Cx, eval_at, force_at, number_of};
use crate::float::{Float, float_at};
use crate::integer::{Integer, integer_at};
use crate::nat::BigUint;
use crate::simd::{Vector, vector_at};
use crate::value::{Closure, Elim, Env, FormValue, Head, Spine, UnfoldHead, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, CtorId, GlobalId, Ix, Lvl, TypeConId};
use lus_term::integer::{IntegerType, Sign};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, Written};

/// What the bits of a scalar are, as `Scalar` of the prelude names them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scalar {
    /// An integer, signed when it says so.
    Number(bool),
    /// A byte.
    Byte,
    /// The address of a cell, a `Pointer`.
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
    /// A scalar of this size and its type, at an alignment that is its
    /// size up to 16 bytes, [`scalar_align`].
    Scalar(Scalar, u32),
    /// An unsigned integer of this size that holds only the values from the
    /// first number to the second, as proofs beside it in its record say
    /// (`lang.md` 5). It is laid out as the integer is.
    Bounded(u32, BigUint, BigUint),
    /// `n` elements side by side.
    Array(Box<Laid>, BigUint),
    /// A layout at alignment 1.
    Unaligned(Box<Laid>),
    /// The fields in the order they are declared, each at its offset with
    /// its layout or `None` where it has no bytes, then the size and the
    /// alignment.
    Record(Vec<Option<(BigUint, Laid)>>, BigUint, BigUint),
    /// The tag shape: a tag of the bytes given at offset 0, and each
    /// constructor as a record from the offset given; then the size and the
    /// alignment.
    Tagged(Vec<Laid>, u32, BigUint, BigUint, BigUint),
    /// Each constructor as a record at offset 0; then the size and the
    /// alignment.
    Untagged(Vec<Laid>, BigUint, BigUint),
    /// The niche shape: each constructor as a record at offset 0, the one at
    /// the place given held as its record, and the `j`-th other the value
    /// `lo + j` of the niche of that record, whose valid values are then
    /// `lo ..= hi`; then the size and the alignment.
    Niche(Vec<Laid>, usize, Free, BigUint, BigUint),
}

/// The niche of a layout (`lang.md` section 5): the scalar at `at`, of
/// `width` bytes, whose valid values are `lo ..= hi`, a range that may wrap
/// past `2^(8 width)`. The values outside it are the ones the type never
/// holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Free {
    /// The offset of the scalar.
    pub at: BigUint,
    /// Its bytes.
    pub width: u32,
    /// Whether it is an address, whose only value left out is zero.
    pub address: bool,
    /// The lowest valid value.
    pub lo: BigUint,
    /// The highest valid value.
    pub hi: BigUint,
}

impl Free {
    /// `2^(8 width)`: how many values the scalar has.
    fn values(&self) -> BigUint {
        BigUint::from(1u32) << (8 * self.width as usize)
    }

    /// How many values it leaves out.
    pub fn left_out(&self) -> BigUint {
        let all = self.values();
        let span = ((&self.hi + &all - &self.lo) % &all) + BigUint::from(1u32);
        all - span
    }

    /// The same niche with `count` more values taken, the ones just below
    /// `lo`, counting down and wrapping: `None` where it leaves out fewer.
    fn take(&self, count: usize) -> Option<Free> {
        let count = BigUint::from(count);
        if self.left_out() < count {
            return None;
        }
        let all = self.values();
        Some(Free {
            lo: (&self.lo + &all - count) % all,
            ..self.clone()
        })
    }

    /// The same niche, `offset` bytes further.
    fn moved(&self, offset: &BigUint) -> Free {
        Free {
            at: &self.at + offset,
            ..self.clone()
        }
    }
}

/// One word, in bytes.
const WORD: u32 = 8;

/// The most a scalar is aligned to: what `malloc` gives on both targets, so
/// a block `allocate` gives holds any scalar at its alignment (`lang.md`
/// section 5). Only a vector is larger.
pub const MOST_SCALAR_ALIGN: u32 = 16;

/// The alignment of a scalar of this size: the size, up to
/// [`MOST_SCALAR_ALIGN`].
pub fn scalar_align(bytes: u32) -> u32 {
    bytes.min(MOST_SCALAR_ALIGN)
}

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
            Laid::Scalar(_, bytes) | Laid::Bounded(bytes, _, _) => BigUint::from(*bytes),
            Laid::Array(element, count) => element.size() * count,
            Laid::Unaligned(inner) => inner.size(),
            Laid::Record(_, size, _)
            | Laid::Tagged(_, _, _, size, _)
            | Laid::Untagged(_, size, _)
            | Laid::Niche(_, _, _, size, _) => size.clone(),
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
            Laid::Scalar(_, bytes) | Laid::Bounded(bytes, _, _) => {
                BigUint::from(scalar_align(*bytes))
            }
            Laid::Array(element, _) => element.align(),
            Laid::Unaligned(_) => BigUint::from(1u32),
            Laid::Record(_, _, align)
            | Laid::Tagged(_, _, _, _, align)
            | Laid::Untagged(_, _, align)
            | Laid::Niche(_, _, _, _, align) => align.clone(),
        }
    }

    /// No byte, at alignment 1.
    fn nothing() -> Laid {
        Laid::Record(Vec::new(), BigUint::ZERO, BigUint::from(1u32))
    }

    /// The layout of a type of class `ghost` or `tracked`: no byte, at
    /// alignment 1, as a record whose one field has none. Bytes fix no
    /// value of it, so its layout is not whole (`lang.md` 3.5, section 5).
    fn erased() -> Laid {
        Laid::Record(vec![None], BigUint::ZERO, BigUint::from(1u32))
    }

    /// Its niche (`lang.md` section 5): of an address its zero, of the tag
    /// shape its tag, of the niche shape its scalar with the values taken,
    /// of a record the niche of its field that leaves the most values out,
    /// the first of those, and of an `Unaligned` that of what it holds. An
    /// integer, a byte, a code address, an array and a type that needs no
    /// tag have none.
    ///
    /// # Cost
    ///
    /// Walks the fields of records and what an `Unaligned` holds, as deep as
    /// they nest, once each; it never goes into an array or a constructor.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::size::niche` checks this again: the niche of a layout
    /// (`lang.md` 5).
    pub fn free(&self) -> Option<Free> {
        match self {
            Laid::Scalar(Scalar::Address | Scalar::Handle, bytes) => {
                let all = BigUint::from(1u32) << (8 * *bytes as usize);
                Some(Free {
                    at: BigUint::ZERO,
                    width: *bytes,
                    address: true,
                    lo: BigUint::from(1u32),
                    hi: all - BigUint::from(1u32),
                })
            }
            Laid::Bounded(bytes, lo, hi) => Some(Free {
                at: BigUint::ZERO,
                width: *bytes,
                address: false,
                lo: lo.clone(),
                hi: hi.clone(),
            }),
            Laid::Scalar(..) | Laid::Array(..) | Laid::Untagged(..) => None,
            Laid::Unaligned(inner) => inner.free(),
            Laid::Record(fields, _, _) => {
                let mut best: Option<Free> = None;
                for (offset, field) in fields.iter().flatten() {
                    if let Some(here) = field.free()
                        && best
                            .as_ref()
                            .is_none_or(|best| here.left_out() > best.left_out())
                    {
                        best = Some(here.moved(offset));
                    }
                }
                best
            }
            Laid::Tagged(records, tag, _, _, _) => Some(Free {
                at: BigUint::ZERO,
                width: *tag,
                address: false,
                lo: BigUint::ZERO,
                hi: BigUint::from(records.len().saturating_sub(1)),
            }),
            Laid::Niche(_, _, free, _, _) => Some(free.clone()),
        }
    }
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
/// type is of class `ghost` or `tracked`: the kernel refuses one of class `free`
/// or `linear` (LUS6009).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Declared {
    Integer,
    Float,
    Vector,
    Byte,
    Ref,
    Array,
    Unaligned,
    Thread,
    /// The bytes of a string: no size of their own, held behind a `Pointer`.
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
pub fn declared<'r>(cx: &Cx<'r>, id: GlobalId) -> Option<Declared> {
    let builtins = cx.signature().builtins();
    [
        (
            builtins.global(Known::FixedIntegersFixedInteger),
            Declared::Integer,
        ),
        (builtins.global(Known::FloatsFloat), Declared::Float),
        (builtins.global(Known::SimdVector), Declared::Vector),
        (builtins.global(Known::PreludeByte), Declared::Byte),
        (builtins.global(Known::MemoryPointer), Declared::Ref),
        (builtins.global(Known::PreludeArray), Declared::Array),
        (builtins.global(Known::BytesUnaligned), Declared::Unaligned),
        (builtins.global(Known::ThreadsThread), Declared::Thread),
        (builtins.global(Known::EffectsText), Declared::Str),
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
pub fn value<'r>(cx: &Cx<'r>, of: &Value<'r>, depth: u32) -> Result<Option<Value<'r>>, CoreError> {
    let forced = force_at(cx, *of, depth)?;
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
            return Ok(Some(writer.array(writer.call(cx, &parts.0), parts.1)));
        }
        Value::Rigid(Head::Global(id, ..), spine) => {
            let args: &[Value] = match spine.as_slice() {
                [Elim::App(args)] => args,
                _ => &[],
            };
            match (declared(cx, *id), args) {
                (Some(Declared::Array), [elem, length]) => {
                    return Ok(Some(writer.array(writer.call(cx, elem), *length)));
                }
                (Some(Declared::Unaligned), [inner]) => {
                    return Ok(Some(writer.unaligned(writer.call(cx, inner))));
                }
                _ => {}
            }
        }
        _ => {}
    }
    Ok(closed_laid(cx, &forced)?.map(|laid| writer.write(&laid)))
}

/// One piece of the shape of a type, the key its layout is kept under: the
/// type written out in prefix order, each argument forced.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Piece {
    TypeCon(TypeConId, usize),
    Ctor(CtorId, usize),
    Global(GlobalId, usize),
    Array,
    Nat(BigUint),
    Integer(IntegerType, u64),
    /// The level past the locals a branch defined, where the walk opens the
    /// binders of the type: the first piece of every shape.
    Past(u32),
    /// A local, which has no type in a closed layout, by its level, then
    /// what is taken of it: a field, or an application to so many arguments.
    Local(u32),
    Field(u32),
    Applied(usize),
    /// A tuple type, by the closure it is: [`Closure::identity`].
    Tuple(usize, usize, usize, Option<Class>),
}

/// The shape of a forced type made of formers, constructors, declared types,
/// numbers, locals and tuple types alone; or `None` where any part is
/// something else: an unknown, a function. A layout holds numbers alone, so
/// it is the same for every type of one shape.
///
/// # Cost
///
/// One [`force_at`] of each argument, and a walk over the type. A tuple type
/// is one piece, whatever it holds.
fn shape_of<'r>(
    cx: &Cx<'r>,
    forced: &Value<'r>,
    depth: u32,
) -> Result<Option<Vec<Piece>>, CoreError> {
    let mut shape = vec![Piece::Past(cx.past_defs().0)];
    Ok(shape_into(cx, forced, depth, &mut shape)?.then_some(shape))
}

/// Writes the shape of `forced` after `shape`: false where it has none.
fn shape_into<'r>(
    cx: &Cx<'r>,
    forced: &Value<'r>,
    depth: u32,
    shape: &mut Vec<Piece>,
) -> Result<bool, CoreError> {
    let next = depth.saturating_add(1);
    if next >= MAX_DEPTH {
        return Ok(false);
    }
    let args: &[Value] = match forced {
        Value::TypeCon(id, args, ..) => {
            shape.push(Piece::TypeCon(*id, args.len()));
            args
        }
        Value::Ctor(id, args, ..) => {
            shape.push(Piece::Ctor(*id, args.len()));
            args
        }
        Value::Rigid(Head::Global(id, ..), spine) => match spine.as_slice() {
            [] => {
                shape.push(Piece::Global(*id, 0));
                &[]
            }
            [Elim::App(args)] => {
                shape.push(Piece::Global(*id, args.len()));
                args
            }
            _ => return Ok(false),
        },
        Value::Array(parts) => {
            shape.push(Piece::Array);
            for part in [&parts.0, &parts.1] {
                let part = force_at(cx, *part, next)?;
                if !shape_into(cx, &part, next, shape)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Value::Nat(n) => {
            shape.push(Piece::Nat((**n).clone()));
            return Ok(true);
        }
        Value::Integer(..) => {
            let (ty, n) = forced.as_integer().ok_or(CoreError::Malformed)?;
            shape.push(Piece::Integer(ty, n));
            return Ok(true);
        }
        Value::Rigid(Head::Var(level), spine) => {
            shape.push(Piece::Local(level.0));
            for elim in spine.iter() {
                match elim {
                    Elim::Proj(field, _) => shape.push(Piece::Field(*field)),
                    Elim::App(args) => {
                        shape.push(Piece::Applied(args.len()));
                        for arg in args.iter() {
                            let arg = force_at(cx, *arg, next)?;
                            if !shape_into(cx, &arg, next, shape)? {
                                return Ok(false);
                            }
                        }
                    }
                    Elim::Match(..) | Elim::Scope(..) => return Ok(false),
                }
            }
            return Ok(true);
        }
        Value::TupleTy(closure, class) => {
            let (env, telescope, body) = closure.identity();
            shape.push(Piece::Tuple(env, telescope, body, *class));
            return Ok(true);
        }
        _ => return Ok(false),
    };
    for arg in args {
        let arg = force_at(cx, *arg, next)?;
        if !shape_into(cx, &arg, next, shape)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The layout of a forced type that `layout` computes whole: every part of
/// it known, under no local. A local it names has no type here, so a part
/// whose layout reads one is not known, and the call is stuck; a type of
/// several constructors is laid out only where [`decided`] says so, as out
/// of conversion.
///
/// # Cost
///
/// First the shape of the type, one [`force_at`] of each argument: a type of
/// that shape laid out before since the metas and the terms last changed, that
/// read no former being laid out now, is answered from [`Cx::kept_layout`].
/// Otherwise one [`Walk::lay`] with no count of the types it reads: only the
/// depth of the walk is bounded, by `MAX_DEPTH`. Each type read costs one [`force_at`], one
/// [`integer_at`] and one [`float_at`], which force the type again at their own
/// keys, and a class, [`crate::class::class_of`]. A record costs one
/// [`eval_at`] for each field. A type of several constructors also costs
/// [`decided`], and where it is decided [`crate::class::needs_tag`], both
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
pub(crate) fn closed_laid<'r>(cx: &Cx<'r>, forced: &Value<'r>) -> Result<Option<Laid>, CoreError> {
    // The layout of a type is the same at each mention, and conversion and
    // a reading of the facts ask it of the same types again and again. Under
    // another layout a type that reads a former being laid out holds itself
    // and is cut: a layout is kept with the formers it read, and only one
    // that cut nothing is kept.
    // The shape of a value of the region is found once under the same
    // local definitions: a walk forces each argument, and costs more than
    // the layout it finds again.
    let key = forced
        .identity()
        .map(|identity| (identity, cx.past_defs().0, cx.def_stamp()));
    let shape = match key.as_ref().and_then(|key| cx.kept_shape(key)) {
        Some(shape) => shape,
        None => {
            let Some(shape) = shape_of(cx, forced, 0)? else {
                return laid_now(cx, forced);
            };
            if let Some(key) = key {
                cx.keep_shape(key, &shape);
            }
            shape
        }
    };
    if let Some(kept) = cx.kept_layout(&shape) {
        return Ok(kept);
    }
    // Outside every layout nothing reads the formers laid before.
    let outermost = cx.sizing.borrow().is_empty();
    if outermost {
        cx.laid.borrow_mut().clear();
    }
    let start = cx.laid.borrow().len();
    let cuts = cx.layout_cuts();
    let (found, reads) = lus_term::read_set::capture(|| laid_now(cx, forced));
    let mut read: Vec<TypeConId> = cx.laid.borrow().get(start..).unwrap_or_default().to_vec();
    if outermost {
        cx.laid.borrow_mut().truncate(start);
    }
    let found = found?;
    if cx.layout_cuts() == cuts {
        read.sort_unstable();
        read.dedup();
        cx.keep_layout(shape, (found.clone(), *forced), (Rc::from(read), reads));
    }
    Ok(found)
}

/// [`closed_laid`] of a type not kept.
fn laid_now<'r>(cx: &Cx<'r>, forced: &Value<'r>) -> Result<Option<Laid>, CoreError> {
    let former = match forced {
        Value::TypeCon(id, _, ..) => Some(*id),
        _ => None,
    };
    if let Some(id) = former {
        if cx.sizing.borrow().contains(&id) {
            cx.cut_layout();
            return Ok(None);
        }
        cx.sizing.borrow_mut().push(id);
        cx.laid.borrow_mut().push(id);
    }
    let mut walk = Walk {
        outer: Locals::closed_in(cx),
        inner: Vec::new(),
        formers: Vec::new(),
        again: AGAIN,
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
pub fn rep<'r>(
    cx: &Cx<'r>,
    of: &Value<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let (Some(writer), Some(reps)) = (Writer::new(cx), Reps::new(cx)) else {
        return Ok(None);
    };
    let forced = force_at(cx, *of, depth)?;
    match &forced {
        Value::Array(parts) => return Ok(Some(reps.cells(cx, &parts.0, value)?)),
        Value::Rigid(Head::Global(id, ..), spine) => {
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
                    return Ok(match force_at(cx, *value, depth)? {
                        Value::Rigid(Head::Global(id, ..), spine) if Some(id) == pack => {
                            match spine.as_slice() {
                                [Elim::App(args)] => match args.as_ref() {
                                    [_, item] => Some(reps.call(cx, inner, item)),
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
        Laid::Scalar(..) | Laid::Bounded(..) => scalar_bytes(cx, &forced, value),
        Laid::Array(..) | Laid::Unaligned(..) => Ok(None),
        Laid::Record(fields, _, _) => {
            let Some((types, values)) = record_fields(cx, &forced, value, depth)? else {
                return Ok(None);
            };
            Ok(Some(reps.record(cx, &writer, fields, &types, &values)?))
        }
        Laid::Tagged(records, ..) | Laid::Untagged(records, ..) | Laid::Niche(records, ..) => {
            let Some((at, (types, values))) = ctor_fields_of(cx, &forced, value, depth)? else {
                return Ok(None);
            };
            let Some(Laid::Record(fields, _, _)) = records.get(at) else {
                return Ok(None);
            };
            let mut chosen = reps.record(cx, &writer, fields, &types, &values)?;
            let side = |from: usize| -> Result<Option<(Value<'r>, Value<'r>)>, CoreError> {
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
                chosen = reps.ctor(cx, reps.results[0], vec![one, rest, chosen]);
            }
            for before in (0..at).rev() {
                let Some((one, rest)) = side(before)? else {
                    return Ok(None);
                };
                chosen = reps.ctor(cx, reps.results[1], vec![one, rest, chosen]);
            }
            Ok(Some(chosen))
        }
    }
}

/// A scalar seen through its layout (`lang.md` 2.10): `fixed_integer_bytes` of an
/// integer, `digits` of the bits of a float, `digits` of `vector_bits` of
/// a vector, the one byte of a `Byte`, and `address_rep` of an address
/// `Pointer(T)`. Any other scalar is stuck.
fn scalar_bytes<'r>(
    cx: &Cx<'r>,
    forced: &Value<'r>,
    value: &Value<'r>,
) -> Result<Option<Value<'r>>, CoreError> {
    let builtins = cx.signature().builtins();
    let Value::Rigid(Head::Global(id, ..), spine) = forced else {
        return Ok(None);
    };
    let args: &[Value] = match spine.as_slice() {
        [Elim::App(args)] => args,
        _ => &[],
    };
    let (Some(byte), Some(nil), Some(cons)) = (
        builtins.global(Known::PreludeByte),
        builtins.ctor(Known::PreludeListNil),
        builtins.ctor(Known::PreludeListPrepend),
    ) else {
        return Ok(None);
    };
    let byte = crate::make::global_value(cx, byte)?;
    let list = |bytes: Vec<Value<'r>>| {
        let nil = crate::make::ctor_value(cx, nil, cx.region().run([byte]));
        bytes.into_iter().rev().fold(nil, |tail, head| {
            crate::make::ctor_value(cx, cons, cx.region().run([byte, head, tail]))
        })
    };
    Ok(match (declared(cx, *id), args) {
        (Some(Declared::Integer), [sign, width]) => {
            match builtins.global(Known::BytesFixedIntegerBytes) {
                Some(bytes) => {
                    let args = vec![*sign, *width, *value];
                    Some(Reps::defined(cx, bytes, args)?)
                }
                None => None,
            }
        }
        // A float is seen as the bytes of its bits, those of the unsigned
        // integer of its width.
        (Some(Declared::Float), [precision]) => match (
            crate::float::precision_at(cx, precision, 0)?,
            builtins.global(Known::BytesDigits),
            builtins.global(Known::FloatsBitsOf),
        ) {
            (Some(closed), Some(digits), Some(bits_of)) => {
                let bits = Reps::defined(cx, bits_of, vec![*precision, *value])?;
                let count = Value::Nat(cx.region().nat(BigUint::from(closed.width().bytes())));
                Some(Reps::defined(cx, digits, vec![bits, count])?)
            }
            _ => None,
        },
        // A vector is seen as the bytes of the number of its lanes, lane 0
        // lowest: `vector_bits` of all of them unfolds to the lanes.
        (Some(Declared::Vector), [sign, width, lanes]) => match (
            vector_at(cx, forced, 0)?,
            builtins.global(Known::BytesDigits),
            builtins.global(Known::SimdVectorBits),
        ) {
            (Vector::Closed(shape), Some(digits), Some(vector_bits)) => {
                let count = Value::Nat(cx.region().nat(BigUint::from(shape.lanes.count())));
                let args = vec![*sign, *width, *lanes, *value, count];
                let bits = Reps::defined(cx, vector_bits, args)?;
                let size = Value::Nat(cx.region().nat(BigUint::from(shape.bytes())));
                Some(Reps::defined(cx, digits, vec![bits, size])?)
            }
            _ => None,
        },
        (Some(Declared::Byte), []) => Some(list(vec![*value])),
        (Some(Declared::Ref), [of]) => match builtins.global(Known::BytesAddressRep) {
            Some(view) => Some(Reps::defined(cx, view, vec![*of, *value])?),
            None => None,
        },
        _ => None,
    })
}

/// The types of some fields, each read under the fields before it, and the
/// fields.
type Fields<'r> = (Vec<Value<'r>>, Vec<Value<'r>>);

/// The types of the fields of a record type, a tuple type or a type of one
/// constructor, each read under the projections of `value` before it, and
/// those projections.
fn record_fields<'r>(
    cx: &Cx<'r>,
    forced: &Value<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<Fields<'r>>, CoreError> {
    let (binders, env) = match forced {
        Value::TupleTy(closure, _) => {
            let binders = cx.store().telescope(closure.telescope);
            (binders.ok_or(CoreError::BadId)?.to_vec(), closure.env)
        }
        Value::TypeCon(id, args, ..) => {
            let decl = cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
            let params = cx.store().telescope_len(decl.own_params) as usize;
            let [ctor] = decl.ctors.as_slice() else {
                return Ok(None);
            };
            let Some(given) = args.get(..params) else {
                return Ok(None);
            };
            (
                ctor_fields(cx, *ctor)?,
                Env::empty().extend(cx.region(), given.iter().cloned()),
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
        let field = crate::eval::project(cx, *value, at, binder.name)?;
        env = env.push(cx.region(), field);
        values.push(field);
    }
    Ok(Some((types, values)))
}

/// Which constructor of the `type` `forced` the value is, by its place, the
/// types of its fields and the fields. `None` where it is no constructor.
fn ctor_fields_of<'r>(
    cx: &Cx<'r>,
    forced: &Value<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<(usize, Fields<'r>)>, CoreError> {
    let Value::TypeCon(id, args, ..) = forced else {
        return Ok(None);
    };
    let Value::Ctor(ctor, written, ..) = force_at(cx, *value, depth)? else {
        return Ok(None);
    };
    let decl = cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
    let params = cx.store().telescope_len(decl.own_params) as usize;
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
    let mut env = Env::empty().extend(cx.region(), given.iter().cloned());
    let mut types = Vec::with_capacity(binders.len());
    for (binder, field) in binders.iter().zip(fields) {
        types.push(eval_at(cx, &env, binder.ty, depth)?);
        env = env.push(cx.region(), *field);
    }
    Ok(Some((at, (types, fields.to_vec()))))
}

/// What writes a value seen through a layout: the names of the prelude it
/// is written with.
struct Reps<'r> {
    rep: GlobalId,
    rep_type: GlobalId,
    rep_cells: GlobalId,
    unit: CtorId,
    results: [CtorId; 2],
    /// The levels of the mentions of `rep`, `Rep` and `RepCells` one
    /// writing makes: one mention of each (`lang.md` 1.4).
    at: [crate::value::Levels<'r>; 3],
}

impl<'r> Reps<'r> {
    fn new(cx: &Cx<'r>) -> Option<Reps<'r>> {
        let builtins = cx.signature().builtins();
        let [ok, error] = builtins.ctors(Known::RESULTS);
        let (rep, rep_type, rep_cells) = (
            builtins.global(Known::PreludeRepOf)?,
            builtins.global(Known::PreludeRep)?,
            builtins.global(Known::PreludeRepCells)?,
        );
        let at = [rep, rep_type, rep_cells]
            .map(|id| crate::make::levels(cx, crate::make::Owner::Global(id)));
        Some(Reps {
            rep,
            rep_type,
            rep_cells,
            unit: builtins.ctor(Known::PreludeUnitUnit)?,
            results: [ok?, error?],
            at,
        })
    }

    /// The mention `id` at `levels` applied to `args`.
    fn global(
        cx: &Cx<'r>,
        (id, levels): (GlobalId, crate::value::Levels<'r>),
        args: Vec<Value<'r>>,
    ) -> Value<'r> {
        Value::Rigid(
            Head::Global(id, levels),
            Spine::one(Elim::App(cx.region().run(args))),
        )
    }

    /// A call of a definition, which unfolds where it is forced.
    fn defined(cx: &Cx<'r>, id: GlobalId, args: Vec<Value<'r>>) -> Result<Value<'r>, CoreError> {
        let head = crate::make::global_value(cx, id)?;
        crate::eval::apply(cx, head, cx.region().run(args))
    }

    fn ctor(&self, cx: &Cx<'r>, ctor: CtorId, args: Vec<Value<'r>>) -> Value<'r> {
        crate::make::ctor_value(cx, ctor, cx.region().run(args))
    }

    /// The call `rep(of, value)`, which computes where it is forced.
    fn call(&self, cx: &Cx<'r>, of: &Value<'r>, value: &Value<'r>) -> Value<'r> {
        Reps::global(cx, (self.rep, self.at[0]), vec![*of, *value])
    }

    /// `Rep(layout)`, the type of a value seen through `layout`.
    fn of(&self, cx: &Cx<'r>, layout: &Value<'r>) -> Result<Value<'r>, CoreError> {
        let head = crate::eval::global_value(cx, self.rep_type, self.at[1])?;
        crate::eval::apply(cx, head, cx.region().run(vec![*layout]))
    }

    fn cells(
        &self,
        cx: &Cx<'r>,
        elem: &Value<'r>,
        cells: &Value<'r>,
    ) -> Result<Value<'r>, CoreError> {
        let head = crate::eval::global_value(cx, self.rep_cells, self.at[2])?;
        crate::eval::apply(cx, head, cx.region().run(vec![*elem, *cells]))
    }

    /// The chain of the fields in the program of a record, each `rep` of its
    /// value at its type, to `()`. Each link keeps its type, `Rep` of the
    /// chain from its field on.
    fn record(
        &self,
        cx: &Cx<'r>,
        writer: &Writer<'r>,
        fields: &[Option<(BigUint, Laid)>],
        types: &[Value<'r>],
        values: &[Value<'r>],
    ) -> Result<Value<'r>, CoreError> {
        let mut chain = self.ctor(cx, self.unit, Vec::new());
        for (at, ((field, ty), value)) in fields.iter().zip(types).zip(values).enumerate().rev() {
            if field.is_some() {
                let of = self.of(cx, &writer.fields(fields.get(at..).unwrap_or(&[])))?;
                chain = Value::Tuple(
                    crate::value::Lazy::ready(cx.region(), of),
                    cx.region().run(vec![self.call(cx, ty, value), chain]),
                );
            }
        }
        Ok(chain)
    }
}

/// The first level the fields of the constructors take while [`decided`]
/// reads them, at the least. No local is that deep.
const FIELDS: u32 = 1 << 30;

/// Whether a `type` of several constructors at `arguments` has the same answer
/// to two questions whatever the variables its parameters name (`lang.md`
/// 2.10): whether it needs a tag, and which constructor it is laid out as
/// alone, if one. The third question, the layout of every field, is the one
/// a record asks, and the walk asks it itself.
///
/// The fields of every constructor stand as variables from a level at or
/// above `level`, the next one the caller opens, and above every variable
/// `arguments` holds. So a variable below the first field is one the parameters
/// name. A pair is decided where the unification of its result indices,
/// with only the fields solved, clashes, ends with no equation open, or
/// stops at an equation that, with what it solved put in, names no variable
/// below the first field. The tag is decided where one pair is decided to
/// meet, whatever the others: a tag is needed at every value. Otherwise every
/// pair has to be decided.
///
/// A constructor is not built, whatever its other fields, where the type of
/// one of its fields is a `type` of no constructor. It is built where the
/// type of each field, held at `ghost` or not, has a former at its head, or
/// names no variable below the first field: whether a type has no
/// constructor is read off its head (`lang.md` section 5), and only a
/// variable can make a head that is none a type of no constructor. Which
/// constructor is alone is decided where two are built, since then none is,
/// or where each constructor is decided.
///
/// # Cost
///
/// One pass over `arguments` to find the variables they hold, without forcing.
/// Then, for each constructor, one [`eval_at`] and one [`force_at`] of each
/// field type, and a walk of each field type with no former at its head. Then
/// one [`eval_at`] of each result index, and one
/// [`crate::class::unify_fields`] for each pair of constructors, which is
/// quadratic in them, with a walk of the equation where one stops.
///
/// # Mirrors
///
/// `lus_kernel::size::decided` checks this again: the tag and the
/// constructors built of a type of several constructors, decided whatever
/// the variables (`lang.md` 2.10).
///
/// # Called by
///
/// [`Walk::former`].
pub(crate) fn decided<'r>(
    cx: &Cx<'r>,
    id: TypeConId,
    args: &[Value<'r>],
    level: Lvl,
    rec: u32,
) -> Result<bool, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    let params = cx.store().telescope_len(decl.own_params) as usize;
    let ctors = decl.ctors.clone();
    let Some(given) = args.get(..params) else {
        return Ok(false);
    };
    let mut first = level.0.max(FIELDS);
    for arg in args {
        first = first.max(highest(arg, rec)?);
    }
    let none = BTreeMap::new();
    let (mut built, mut waiting) = (0usize, false);
    for &ctor in &ctors {
        let binders = ctor_fields(cx, ctor)?;
        let mut env = Env::empty().extend(cx.region(), given.iter().cloned());
        let (mut empty, mut stuck) = (false, false);
        for (at, binder) in binders.iter().enumerate() {
            let ty = eval_at(cx, &env, binder.ty, rec)?;
            let ty = force_at(cx, ty, rec)?;
            if let Value::TypeCon(of, _, ..) = ty
                && cx
                    .signature()
                    .type_con(of)
                    .is_some_and(|decl| decl.ctors.is_empty())
            {
                empty = true;
                break;
            }
            if !former_at_head(cx, &ty)? && names_below(cx, &ty, first, &none, rec)? {
                stuck = true;
            }
            env = env.push(
                cx.region(),
                Value::var(Lvl(first.saturating_add(count(at)))),
            );
        }
        match (empty, stuck) {
            (true, _) => {}
            (false, true) => waiting = true,
            (false, false) => built += 1,
        }
    }
    if waiting && built < 2 {
        return Ok(false);
    }
    let mut next = first;
    let mut results: Vec<Vec<Value>> = Vec::with_capacity(ctors.len());
    for &ctor in &ctors {
        let decl = *cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
        let mut env = Env::empty().extend(cx.region(), given.iter().cloned());
        for _ in 0..cx.store().telescope_len(decl.own_fields) {
            env = env.push(cx.region(), Value::var(Lvl(next)));
            next = next.saturating_add(1);
        }
        let mut found = Vec::new();
        for index in cx.store().terms(decl.own_result_indices).to_vec() {
            found.push(eval_at(cx, &env, index, rec)?);
        }
        results.push(found);
    }
    let mut open = false;
    for (at, one) in results.iter().enumerate() {
        for other in results.get(..at).unwrap_or(&[]) {
            match unify_fields(cx, other, one, Lvl(first), Lvl(next))? {
                Unified::Clash => {}
                Unified::Done => return Ok(true),
                Unified::Stopped(left, right, made) => {
                    if names_below(cx, &left, first, &made, rec)?
                        || names_below(cx, &right, first, &made, rec)?
                    {
                        open = true;
                    } else {
                        return Ok(true);
                    }
                }
            }
        }
    }
    Ok(!open)
}

/// Whether a forced type has a former at its head whose constructors no
/// variable changes (`lang.md` 2.10): a `type`, a declared type, an array, a
/// function type, a tuple type or a sort. A variable, applied or not, a
/// definition that does not reduce, and any other neutral have none.
fn former_at_head<'r>(cx: &Cx<'r>, forced: &Value<'r>) -> Result<bool, CoreError> {
    Ok(match forced {
        Value::TypeCon(..)
        | Value::Array(_)
        | Value::Pi(..)
        | Value::TupleTy(..)
        | Value::Sort(..) => true,
        Value::Rigid(Head::Global(id, ..), spine) => {
            let decl = cx.signature().global(*id).ok_or(CoreError::BadId)?;
            decl.kind == GlobalKind::Extern && spine.iter().all(|elim| matches!(elim, Elim::App(_)))
        }
        _ => false,
    })
}

/// Whether a value names a variable below `below`: in an argument, a field
/// of a constructor or a tuple, a parameter or an index of a `type`, an
/// element or a length, or in what a function, a function type or a tuple
/// type was made under, which is read whole and not opened. A variable
/// `made` defines is read as its definition. What the walk cannot read
/// counts as naming one: a loop, a binding, a decided hole, and an unknown.
/// A `match` that waits names what it waits on and what its branches were
/// made under.
///
/// # Cost
///
/// One [`force_at`] of each part, reached once for each way to reach it: no
/// table of what was seen is kept. A closure costs a walk of its whole
/// environment. The walk is bounded by `MAX_DEPTH`, past which it counts as
/// naming one.
fn names_below<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    below: u32,
    made: &BTreeMap<Lvl, Value<'r>>,
    rec: u32,
) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Ok(true);
    }
    let next = rec.saturating_add(1);
    let any = |list: &[Value<'r>]| -> Result<bool, CoreError> {
        for one in list {
            if names_below(cx, one, below, made, next)? {
                return Ok(true);
            }
        }
        Ok(false)
    };
    let in_env = |env: &Env<'r>| -> Result<bool, CoreError> {
        for at in 0..env.len() {
            if let Some(one) = env.lookup(Ix(at))
                && names_below(cx, one, below, made, next)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    };
    let in_spine = |spine: &Spine<'r>| -> Result<bool, CoreError> {
        for elim in spine {
            let named = match elim {
                // The values a meta's scope is read at are read as its
                // arguments are.
                Elim::App(args) | Elim::Scope(args) => any(args)?,
                Elim::Proj(..) => false,
                // A `match` that waits is read by what its branches were
                // made under, as a function is: what it waits on is the
                // rest of the value.
                Elim::Match(_, held) => in_env(held)?,
            };
            if named {
                return Ok(true);
            }
        }
        Ok(false)
    };
    Ok(match force_at(cx, *value, next)? {
        Value::Nat(_) | Value::Integer(..) | Value::Str(_) | Value::Sort(..) => false,
        Value::Rigid(Head::Var(level), spine) => {
            let head = match made.get(&level) {
                _ if level.0 < below => true,
                Some(defined) => names_below(cx, defined, below, made, next)?,
                None => false,
            };
            head || in_spine(&spine)?
        }
        Value::Rigid(Head::Global(..), spine) => in_spine(&spine)?,
        Value::Rigid(Head::Form(form), spine) => any(&form.values())? || in_spine(&spine)?,
        Value::Rigid(..) | Value::Flex(..) => true,
        Value::Unfold(UnfoldHead::Global(..), spine, _) => in_spine(&spine)?,
        Value::Unfold(..) => true,
        // An index counts here: a value of it may make an equation that
        // stopped equal, and the unification go on (`lang.md` 2.10).
        Value::Ctor(_, list, ..) | Value::Tuple(_, list) | Value::TypeCon(_, list, ..) => {
            any(&list)?
        }
        Value::Array(parts) => any(&[parts.0, parts.1])?,
        // A function, a function type and a tuple type are read by what
        // they were made under, not opened.
        Value::Pi(closure, _) | Value::Lam(closure) | Value::TupleTy(closure, _) => {
            in_env(&closure.env)?
        }
    })
}

/// One above the highest level of a variable a value holds, read as it is
/// written and never forced: through what waits on a value, the parts of a
/// form, and the environment of a closure, a loop or a `match`. Zero where
/// it holds none.
///
/// # Cost
///
/// One step for each part, reached once for each way to reach it, with each
/// environment read whole. The walk is bounded by `MAX_DEPTH`.
fn highest<'r>(value: &Value<'r>, rec: u32) -> Result<u32, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let all = |list: &[Value<'r>]| -> Result<u32, CoreError> {
        let mut found = 0;
        for one in list {
            found = found.max(highest(one, next)?);
        }
        Ok(found)
    };
    let env = |env: &Env<'r>| -> Result<u32, CoreError> {
        let mut found = 0;
        for at in 0..env.len() {
            if let Some(one) = env.lookup(Ix(at)) {
                found = found.max(highest(one, next)?);
            }
        }
        Ok(found)
    };
    let spine = |spine: &Spine<'r>| -> Result<u32, CoreError> {
        let mut found = 0;
        for elim in spine {
            found = found.max(match elim {
                Elim::App(args) | Elim::Scope(args) => all(args)?,
                Elim::Proj(..) => 0,
                Elim::Match(_, held) => env(held)?,
            });
        }
        Ok(found)
    };
    Ok(match value {
        Value::Rigid(head, waits) => {
            let head = match head {
                Head::Var(level) => level.0.saturating_add(1),
                Head::Fix(_, held) | Head::Bound(_, held) => env(held)?,
                Head::Form(form) => all(&form.values())?,
                Head::Cast(cast) => all(&[cast.from, cast.to, cast.eq, cast.value])?,
                Head::Ap(ap) => all(&[ap.family, ap.left, ap.right, ap.eq])?,
                Head::Global(..) | Head::Decided(_) => 0,
            };
            head.max(spine(waits)?)
        }
        Value::Flex(_, waits) => spine(waits)?,
        Value::Unfold(head, waits, _) => {
            let head = match head {
                UnfoldHead::Local(level) => level.0.saturating_add(1),
                UnfoldHead::Fix(_, held) => env(held)?,
                UnfoldHead::Global(..) => 0,
            };
            head.max(spine(waits)?)
        }
        Value::Sort(..) | Value::Nat(_) | Value::Integer(..) | Value::Str(_) => 0,
        Value::Pi(closure, _) | Value::Lam(closure) | Value::TupleTy(closure, _) => {
            env(&closure.env)?
        }
        Value::Tuple(_, list) | Value::TypeCon(_, list, ..) | Value::Ctor(_, list, ..) => {
            all(list)?
        }
        Value::Array(parts) => highest(&parts.0, next)?.max(highest(&parts.1, next)?),
    })
}

/// The layout of a type that stands under `locals`, with every number of it
/// known, or `None`. The classes of the locals are known here, and nothing
/// else differs from [`closed_laid`]: a type of several constructors is laid
/// out only where [`decided`] says so.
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
pub fn laid<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
) -> Result<Option<Laid>, CoreError> {
    let mut walk = Walk {
        outer: locals,
        inner: Vec::new(),
        formers: Vec::new(),
        again: AGAIN,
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
pub fn no_byte<'r>(cx: &Cx<'r>, locals: Locals<'_, 'r>, ty: &Value<'r>) -> Result<bool, CoreError> {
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
pub fn size_align<'r>(
    cx: &Cx<'r>,
    locals: Locals<'_, 'r>,
    ty: &Value<'r>,
) -> Result<Option<(BigUint, BigUint)>, CoreError> {
    Ok(laid(cx, locals, ty)?.map(|laid| (laid.size(), laid.align())))
}

/// One reading of a layout: the fields it opened, each with its type, the
/// formers whose fields it is reading, each with its parameters, and how
/// many more times a former may be read inside itself.
struct Walk<'a, 'r> {
    outer: Locals<'a, 'r>,
    inner: Vec<Value<'r>>,
    formers: Vec<(TypeConId, Vec<Value<'r>>)>,
    again: u32,
}

/// How many times one reading of a layout reads a former inside itself at
/// other parameters, and how deep one former is read inside itself. A type
/// whose parameters change at each level and never grow, as one that holds
/// itself twice at a field it opened, is read again at every level, and
/// twice as often at each; past either the layout is not known, as past the
/// depth of the walk. The kernel reads no layout deeper than 64 types.
const AGAIN: u32 = 4096;
const NESTED: usize = 64;

/// Whether the former `id` at the parameters `given` holds itself inside the
/// formers being read (`lang.md` 5): one of them is `id` at the same
/// parameters, or at parameters each the same or strictly inside the new
/// one, and one strictly, as `Nest(T)` holding `Nest(Pair(T))`. The indices
/// are not compared: no layout reads one (`lang.md` 2.10). The same former at
/// parameters that are neither is another type and has a layout of its own.
///
/// # Cost
///
/// For each former of `id` on the stack, one [`alike`] of each parameter and
/// one [`inside`] of each that differs: each a walk of the new parameter.
///
/// # Mirrors
///
/// `lus_backend::lower::leaves` stops on the same type, or on its former at
/// larger `Type` arguments. `lus_kernel::size::lay` has no stack, and its
/// budget of types read stops the same walks.
///
/// # Called by
///
/// [`Walk::former`].
fn holds_itself<'r>(
    cx: &Cx<'r>,
    formers: &[(TypeConId, Vec<Value<'r>>)],
    id: TypeConId,
    given: &[Value<'r>],
    rec: u32,
) -> Result<bool, CoreError> {
    for (former, before) in formers {
        if *former != id || before.len() != given.len() {
            continue;
        }
        let mut larger = true;
        for (new, old) in given.iter().zip(before) {
            if alike(cx, new, old, rec)? {
                continue;
            }
            if !inside(cx, new, old, rec)? {
                larger = false;
                break;
            }
        }
        if larger {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether two forced values are one by their structure: the same variable,
/// number, string, sort, global, type former or constructor over parts that
/// are alike, or the same function, function type or tuple type made under
/// values that are alike. Anything else is not known to be alike, and the
/// walk goes on, bounded by [`AGAIN`], [`NESTED`] and its depth.
fn alike<'r>(cx: &Cx<'r>, one: &Value<'r>, other: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Ok(false);
    }
    let next = rec.saturating_add(1);
    let all = |one: &[Value<'r>], other: &[Value<'r>]| -> Result<bool, CoreError> {
        if one.len() != other.len() {
            return Ok(false);
        }
        for (one, other) in one.iter().zip(other) {
            if !alike(cx, one, other, next)? {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let one = force_at(cx, *one, next)?;
    let other = force_at(cx, *other, next)?;
    Ok(match (&one, &other) {
        (Value::Nat(one), Value::Nat(other)) => one == other,
        (Value::Integer(ty, one), Value::Integer(same, other)) => ty == same && one == other,
        (Value::Str(one), Value::Str(other)) => one == other,
        (Value::TypeCon(id, one, ..), Value::TypeCon(same, other, ..)) => {
            id == same && all(one, other)?
        }
        (Value::Ctor(id, one, ..), Value::Ctor(same, other, ..)) => id == same && all(one, other)?,
        (Value::Array(one), Value::Array(other)) => all(&[one.0, one.1], &[other.0, other.1])?,
        (Value::Sort(level, class), Value::Sort(same, other)) => level == same && class == other,
        (Value::Pi(one, class), Value::Pi(other, same)) => {
            class == same && closures(cx, one, other, next)?
        }
        (Value::Lam(one), Value::Lam(other)) => closures(cx, one, other, next)?,
        (Value::TupleTy(one, class), Value::TupleTy(other, same)) => {
            class == same && closures(cx, one, other, next)?
        }
        (Value::Rigid(head, spine), Value::Rigid(same, other_spine)) => {
            let heads = match (head, same) {
                (Head::Var(one), Head::Var(other)) => one == other,
                (Head::Global(one, ..), Head::Global(other, ..)) => one == other,
                _ => false,
            };
            heads && spine.len() == other_spine.len() && {
                let mut agree = true;
                for (one, other) in spine.iter().zip(other_spine.iter()) {
                    agree = match (one, other) {
                        (Elim::App(one), Elim::App(other)) => all(one, other)?,
                        _ => false,
                    };
                    if !agree {
                        break;
                    }
                }
                agree
            }
        }
        _ => false,
    })
}

/// Whether two closures are one term under environments that are alike.
fn closures<'r>(
    cx: &Cx<'r>,
    one: &Closure<'r>,
    other: &Closure<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    if one.telescope != other.telescope
        || one.body != other.body
        || one.env.len() != other.env.len()
    {
        return Ok(false);
    }
    for at in 0..one.env.len() {
        match (one.env.lookup(Ix(at)), other.env.lookup(Ix(at))) {
            (Some(one), Some(other)) if alike(cx, one, other, rec)? => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// Whether `small` is alike to a part strictly inside `big`: an argument of
/// a type former, a constructor or an applied variable or global, or the
/// element or the length of an array.
fn inside<'r>(
    cx: &Cx<'r>,
    big: &Value<'r>,
    small: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Ok(false);
    }
    let next = rec.saturating_add(1);
    let parts: Vec<Value> = match force_at(cx, *big, next)? {
        Value::TypeCon(_, parts, ..) | Value::Ctor(_, parts, ..) => parts.to_vec(),
        Value::Array(parts) => vec![parts.0, parts.1],
        Value::Rigid(Head::Var(_) | Head::Global(..), spine) => spine
            .iter()
            .filter_map(|elim| match elim {
                Elim::App(args) => Some(args.to_vec()),
                _ => None,
            })
            .flatten()
            .collect(),
        _ => Vec::new(),
    };
    for part in &parts {
        if alike(cx, part, small, next)? || inside(cx, part, small, next)? {
            return Ok(true);
        }
    }
    Ok(false)
}

impl<'r> Walk<'_, 'r> {
    fn level(&self) -> Lvl {
        let opened = count(self.inner.len());
        Lvl(self.outer.depth().saturating_add(opened))
    }

    fn class(&self, cx: &Cx<'r>, ty: &Value<'r>) -> Result<Class4, CoreError> {
        let depth = self.outer.depth();
        let lookup = |level: Lvl| match level.0.checked_sub(depth) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).cloned(),
        };
        class_of(cx, Locals::Lookup(self.level(), &lookup), ty)
    }

    /// Whether a type is in the program, or `None` where its class is not
    /// known (`lang.md` 3.3, section 5).
    fn in_program(&self, cx: &Cx<'r>, ty: &Value<'r>) -> Result<Option<bool>, CoreError> {
        Ok(match self.class(cx, ty)? {
            Class4::One | Class4::Many => Some(true),
            Class4::Zero | Class4::Tracked => Some(false),
            Class4::Unknown => None,
        })
    }

    fn lay(&mut self, cx: &Cx<'r>, ty: &Value<'r>, rec: u32) -> Result<Option<Laid>, CoreError> {
        if rec >= MAX_DEPTH {
            return Ok(None);
        }
        let next = rec.saturating_add(1);
        let forced = force_at(cx, *ty, next)?;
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
        // A vector is one number of all its lanes, unsigned, the lowest
        // lane in the lowest bytes, at the alignment of its size up to 16
        // (`lang.md` section 5).
        match vector_at(cx, &forced, next)? {
            Vector::Closed(shape) => {
                return Ok(Some(Laid::Scalar(Scalar::Number(false), shape.bytes())));
            }
            Vector::Open => return Ok(None),
            Vector::Other => {}
        }
        match &forced {
            Value::Array(parts) => self.array(cx, &parts.0, &parts.1, next),
            Value::Rigid(Head::Global(id, ..), spine) => {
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
                    // A declared type outside the table of class `ghost` or
                    // `tracked` has no byte; one of class `free` or `linear` has no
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
            Value::Rigid(Head::Form(form), _) if matches!(**form, FormValue::Frame(_)) => {
                Ok(Some(Laid::erased()))
            }
            Value::Sort(..) => Ok(Some(Laid::erased())),
            // A type variable of a sort of class `ghost` or `tracked` holds types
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
                // A tuple type takes no niche from its proofs: two terms
                // conversion makes one, a numeral and a parameter that
                // computes to it, would lay it out two ways (`lang.md` 5).
                self.record(cx, &binders, closure.env, next, false)
            }
            Value::TypeCon(id, args, ..) => self.former(cx, *id, args, &forced, next),
            _ => Ok(None),
        }
    }

    /// `Array(T, n)`: `n` times the layout of `T`, at its alignment.
    fn array(
        &mut self,
        cx: &Cx<'r>,
        elem: &Value<'r>,
        length: &Value<'r>,
        rec: u32,
    ) -> Result<Option<Laid>, CoreError> {
        let Some(count) = number_of(cx, *length, rec)? else {
            return Ok(None);
        };
        Ok(self
            .lay(cx, elem, rec)?
            .map(|element| Laid::Array(Box::new(element), count)))
    }

    /// A `type` at its arguments: a record with one constructor, and with
    /// several one record each, under a tag, in one word, or with no tag,
    /// where [`decided`] says that shape is the same at every value of the
    /// variables.
    fn former(
        &mut self,
        cx: &Cx<'r>,
        id: TypeConId,
        args: &[Value<'r>],
        whole: &Value<'r>,
        rec: u32,
    ) -> Result<Option<Laid>, CoreError> {
        let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let params = cx.store().telescope_len(decl.own_params) as usize;
        let indices = cx.store().telescope_len(decl.own_indices) as usize;
        let ctors = decl.ctors.clone();
        if args.len() != params.saturating_add(indices) {
            return Ok(None);
        }
        let given = args.get(..params).ok_or(CoreError::Malformed)?;
        // A record holds the address of its own type and never the type,
        // and a type held at larger parameters would never end (`lang.md`
        // 5). The same former at other parameters is another type:
        // `Frame(S, C)` holds a child's `Frame` in a slot of `C`.
        let met = self
            .formers
            .iter()
            .filter(|(former, _)| *former == id)
            .count();
        if met > 0 {
            if self.again == 0 || met >= NESTED || holds_itself(cx, &self.formers, id, given, rec)?
            {
                return Ok(None);
            }
            self.again -= 1;
        }
        // A type of no constructor has no value, and no byte.
        if ctors.is_empty() {
            return Ok(Some(Laid::nothing()));
        }
        match self.in_program(cx, whole)? {
            Some(true) => {}
            Some(false) => return Ok(Some(Laid::erased())),
            None => return Ok(None),
        }
        // A type of several constructors is laid out where its tag and the
        // constructors it builds are the same whatever the variables its
        // parameters name (`lang.md` 2.10): a value of one may change
        // either, and conversion would see the layout change under a
        // substitution.
        if ctors.len() > 1 && !decided(cx, id, args, self.level(), rec)? {
            return Ok(None);
        }
        let env = Env::empty().extend(cx.region(), given.iter().cloned());
        self.formers.push((id, given.to_vec()));
        let mut records = Vec::with_capacity(ctors.len());
        for ctor in &ctors {
            let fields = ctor_fields(cx, *ctor)?;
            match self.record(cx, &fields, env, rec, true)? {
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
        let width = cx.signature().type_con(id).and_then(|decl| decl.tagged);
        Ok(Some(several(records, tagged, width)))
    }

    /// The fields of a record, laid out as a C struct: each field in the
    /// program at the next offset its alignment divides, and the size
    /// rounded up to the largest alignment. A field held at `ghost` or
    /// `tracked` has no bytes.
    /// `proofs` says whether proofs among the fields narrow them: in the
    /// constructor of a named `type`, and never in a tuple type (`lang.md`
    /// 5).
    fn record(
        &mut self,
        cx: &Cx<'r>,
        binders: &[Binder],
        env: Env<'r>,
        rec: u32,
        proofs: bool,
    ) -> Result<Option<Laid>, CoreError> {
        let before = self.inner.len();
        let found = self.record_in(cx, binders, env, rec, proofs);
        self.inner.truncate(before);
        found
    }

    fn record_in(
        &mut self,
        cx: &Cx<'r>,
        binders: &[Binder],
        mut env: Env<'r>,
        rec: u32,
        proofs: bool,
    ) -> Result<Option<Laid>, CoreError> {
        let mut fields = Vec::with_capacity(binders.len());
        let mut zero = Vec::with_capacity(binders.len());
        let mut end = BigUint::ZERO;
        let mut largest = BigUint::from(1u32);
        for binder in binders {
            let ty = eval_at(cx, &env, binder.ty, rec)?;
            let class = match binder.written {
                Written::Ghost => Class4::Zero,
                Written::Tracked => Class4::Tracked,
                Written::Once | Written::None => self.class(cx, &ty)?,
            };
            zero.push(class == Class4::Zero);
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
            env = env.push(cx.region(), Value::var(self.level()));
            self.inner.push(ty);
        }
        let size = round_up(&end, &largest);
        // An unsigned integer that proofs beside it narrow holds only the
        // values they leave (`lang.md` 5).
        let proven = match proofs {
            true => proven(cx, binders, &zero),
            false => Vec::new(),
        };
        for (field, (low, high)) in fields.iter_mut().zip(proven) {
            if let Some((_, laid @ Laid::Scalar(Scalar::Number(false), _))) = field
                && (low.is_some() || high.is_some())
                && let Laid::Scalar(_, bytes) = *laid
            {
                let top = (BigUint::from(1u32) << (8 * bytes as usize)) - BigUint::from(1u32);
                let lo = low.unwrap_or(BigUint::ZERO);
                let hi = high.map_or(top.clone(), |high| high.min(top.clone()));
                if lo <= hi && (lo > BigUint::ZERO || hi < top) {
                    *laid = Laid::Bounded(bytes, lo, hi);
                }
            }
        }
        Ok(Some(Laid::Record(fields, size, largest)))
    }
}

/// The one constructor a type of several is laid out as, where every other
/// has a field of a type of no constructor: no value holds such a field, so
/// such a constructor is never built, and the type is that one alone, a
/// record with no tag (`lang.md` section 5). `None` where it has one
/// constructor, or two or more that may be built. `arguments` are its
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
pub fn built_alone<'r>(
    cx: &Cx<'r>,
    id: TypeConId,
    args: &[Value<'r>],
    depth: u32,
) -> Result<Option<CtorId>, CoreError> {
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    if decl.ctors.len() < 2 {
        return Ok(None);
    }
    let params = cx.store().telescope_len(decl.own_params) as usize;
    let given = args.get(..params).ok_or(CoreError::Malformed)?;
    let mut alone = None;
    for &ctor in &decl.ctors {
        let mut env = Env::empty().extend(cx.region(), given.iter().cloned());
        let mut built = true;
        for (at, binder) in ctor_fields(cx, ctor)?.iter().enumerate() {
            let ty = eval_at(cx, &env, binder.ty, depth)?;
            if let Value::TypeCon(of, _, ..) = force_at(cx, ty, depth)?
                && cx
                    .signature()
                    .type_con(of)
                    .is_some_and(|decl| decl.ctors.is_empty())
            {
                built = false;
                break;
            }
            let at = u32::try_from(at).map_err(|_| CoreError::Malformed)?;
            env = env.push(cx.region(), Value::var(Lvl(depth.saturating_add(at))));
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
/// One that needs a tag takes the niche shape where it applies, which is
/// always the smaller, and the tag shape everywhere else and wherever its
/// definition says `#[tagged(W)]`, whose bytes are `width`.
///
/// # Mirrors
///
/// `lus_kernel::size::several` checks this again: the two shapes of a type
/// that needs a tag and the choice between them (`lang.md` 5).
fn several(records: Vec<Laid>, tagged: bool, width: Option<u32>) -> Laid {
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
    if let Some(width) = width {
        return tag_shape(records, width, &among, &largest);
    }
    // The niche shape is the smaller wherever it applies.
    match niche_shape(&records, &among) {
        Some(niche) => niche,
        None => {
            let smallest = smallest_tag(records.len());
            tag_shape(records, smallest, &among, &largest)
        }
    }
}

/// The smallest of 1, 2, 4 and 8 bytes that holds the number of the last of
/// `count` constructors (`lang.md` 5).
///
/// # Cost
///
/// Constant: at most three comparisons of the number with a power of two.
///
/// # Called by
///
/// [`several`]; `lus_elab::items::tag_width` and `lus_elab::inductive::tagged`,
/// for the width a tagged attribute has to hold; and
/// `lus_elab::memory::through_shell`, for the width it names in a hint.
pub fn smallest_tag(count: usize) -> u32 {
    let last = BigUint::from(count.saturating_sub(1));
    [1u32, 2, 4]
        .into_iter()
        .find(|bytes| last < BigUint::from(1u32) << (8 * *bytes as usize))
        .unwrap_or(WORD)
}

/// The tag shape: a tag of `width` bytes, and every record at the first
/// offset after it that the largest alignment `among` divides. A type whose
/// constructors have no field in the program is the tag alone.
fn tag_shape(records: Vec<Laid>, width: u32, among: &BigUint, largest: &BigUint) -> Laid {
    let fieldless = records.iter().all(
        |record| matches!(record, Laid::Record(fields, _, _) if fields.iter().all(Option::is_none)),
    );
    if fieldless {
        let bytes = BigUint::from(width);
        return Laid::Tagged(records, width, bytes.clone(), bytes.clone(), bytes);
    }
    let start = round_up(&BigUint::from(width), among);
    let align = among.clone().max(BigUint::from(width));
    let size = round_up(&(&start + largest), &align);
    Laid::Tagged(records, width, start, size, align)
}

/// The niche shape, where every record but one takes no byte and that one
/// has a niche that leaves out a value for each other: the one with bytes
/// is held, and each other is a value its niche leaves out. The alignment
/// is the largest among the records, and the size that of the held record
/// rounded up to it. `None` where it does not apply.
fn niche_shape(records: &[Laid], among: &BigUint) -> Option<Laid> {
    let mut sized = records
        .iter()
        .enumerate()
        .filter(|(_, record)| record.size() > BigUint::ZERO);
    let (held, record) = sized.next()?;
    if sized.next().is_some() {
        return None;
    }
    let free = record.free()?.take(records.len().saturating_sub(1))?;
    let size = round_up(&record.size(), among);
    Some(Laid::Niche(
        records.to_vec(),
        held,
        free,
        size,
        among.clone(),
    ))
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
pub(crate) fn ctor_fields<'r>(cx: &Cx<'r>, ctor: CtorId) -> Result<Vec<Binder>, CoreError> {
    let fields = cx
        .signature()
        .ctor(ctor)
        .and_then(|decl| cx.store().telescope(decl.own_fields))
        .ok_or(CoreError::BadId)?;
    Ok(fields.to_vec())
}

/// The values each field of a record holds by the fields held at `ghost` beside
/// it (`lang.md` 5): for each field, the lowest and the highest value its
/// proofs leave, `None` where none says. A proof is read as it is written in
/// the declaration: a field of `zero` whose type is `NaturalLess(natural(f), c)`,
/// `NaturalLessOrEqual(natural(f), c)`, `NaturalLess(c, natural(f))` or `NaturalLessOrEqual(c, natural(f))`, with `f` a field
/// before it and `c` a numeral. Anything else, a bound a parameter gives
/// among it, says nothing.
///
/// # Cost
///
/// One look at the head of the type of each field held at `ghost`: linear in
/// the fields.
///
/// # Mirrors
///
/// `lus_kernel::size::proven` checks this again: the values a proof leaves a
/// field (`lang.md` 5).
///
/// # Called by
///
/// [`Walk::record_in`], `lus_backend::lower::leaves::Leaves::narrowed`.
pub fn proven<'r>(
    cx: &Cx<'r>,
    binders: &[Binder],
    zero: &[bool],
) -> Vec<(Option<BigUint>, Option<BigUint>)> {
    let mut found: Vec<(Option<BigUint>, Option<BigUint>)> = vec![(None, None); binders.len()];
    for (place, binder) in binders.iter().enumerate() {
        if !zero.get(place).copied().unwrap_or(false) {
            continue;
        }
        let Some((field, low, high)) = bound(cx, binder.ty, place) else {
            continue;
        };
        let Some((at_least, at_most)) = found.get_mut(field) else {
            continue;
        };
        if let Some(low) = low {
            *at_least = Some(at_least.take().map_or(low.clone(), |old| old.max(low)));
        }
        if let Some(high) = high {
            *at_most = Some(at_most.take().map_or(high.clone(), |old| old.min(high)));
        }
    }
    found
}

/// The field a proof of the type `term`, held at `ghost` at `place` among the
/// fields, bounds, and the lowest and the highest value it leaves it. The
/// field is named by its index under the fields before `place`.
fn bound<'r>(
    cx: &Cx<'r>,
    term: lus_term::ids::TermId,
    place: usize,
) -> Option<(usize, Option<BigUint>, Option<BigUint>)> {
    let store = cx.store();
    let builtins = cx.signature().builtins();
    let lus_term::term::Term::App(head, args) = store.term(term)? else {
        return None;
    };
    let strict = match store.term(head)? {
        lus_term::term::Term::Global(id, ..)
            if Some(id) == builtins.global(Known::PreludeNaturalLess) =>
        {
            true
        }
        lus_term::term::Term::Global(id, ..)
            if Some(id) == builtins.global(Known::PreludeNaturalLessOrEqual) =>
        {
            false
        }
        _ => return None,
    };
    let [left, right] = store.terms(args) else {
        return None;
    };
    let field_of = |term: lus_term::ids::TermId| -> Option<usize> {
        let lus_term::term::Term::App(head, args) = store.term(term)? else {
            return None;
        };
        let lus_term::term::Term::Global(id, ..) = store.term(head)? else {
            return None;
        };
        if Some(id) != builtins.global(Known::FixedIntegersNatural) {
            return None;
        }
        let [_, of] = store.terms(args) else {
            return None;
        };
        let lus_term::term::Term::Var(Ix(ix)) = store.term(*of)? else {
            return None;
        };
        place.checked_sub(1)?.checked_sub(ix as usize)
    };
    let numeral = |term: lus_term::ids::TermId| -> Option<BigUint> {
        match store.term(term)? {
            lus_term::term::Term::Nat(id) => store.nat(id).cloned(),
            _ => None,
        }
    };
    let one = BigUint::from(1u32);
    if let (Some(field), Some(c)) = (field_of(*left), numeral(*right)) {
        // `natural(f) < c` or `natural(f) <= c`.
        let high = match strict {
            true => (c > BigUint::ZERO).then(|| c - &one)?,
            false => c,
        };
        return Some((field, None, Some(high)));
    }
    if let (Some(c), Some(field)) = (numeral(*left), field_of(*right)) {
        // `c < natural(f)` or `c <= natural(f)`.
        let low = match strict {
            true => c + &one,
            false => c,
        };
        return Some((field, Some(low), None));
    }
    None
}

/// What writes a layout as a value of `Layout` of the prelude.
struct Writer<'r> {
    region: &'r Region,
    layout: GlobalId,
    /// The levels of the one mention of `layout` the writing makes.
    at: crate::value::Levels<'r>,
    layouts: [CtorId; 12],
    scalars: [CtorId; 4],
    yes: CtorId,
    no: CtorId,
}

impl<'r> Writer<'r> {
    /// `None` when the prelude declares no `Layout`, and `layout` never
    /// computes.
    fn new(cx: &Cx<'r>) -> Option<Writer<'r>> {
        let builtins = cx.signature().builtins();
        let all = |list: &[Option<CtorId>]| list.iter().copied().collect::<Option<Vec<_>>>();
        let layout = builtins.global(Known::PreludeLayoutOf)?;
        Some(Writer {
            region: cx.region(),
            layout,
            // One mention of `layout` for the writing (`lang.md` 1.4).
            at: crate::make::levels(cx, crate::make::Owner::Global(layout)),
            layouts: all(&builtins.ctors(Known::LAYOUTS))?.try_into().ok()?,
            scalars: all(&builtins.ctors(Known::SCALARS))?.try_into().ok()?,
            yes: builtins.ctor(Known::PreludeBoolYes)?,
            no: builtins.ctor(Known::PreludeBoolNo)?,
        })
    }

    /// A constructor of `Layout`, `Scalar` or `Bool`, which take no type and
    /// so have no level: its instance is empty (`lang.md` 1.4).
    fn ctor(&self, region: &'r Region, ctor: CtorId, args: Vec<Value<'r>>) -> Value<'r> {
        Value::own_ctor(ctor, region.run(args))
    }

    fn number(&self, region: &'r Region, n: &BigUint) -> Value<'r> {
        Value::Nat(region.nat(n.clone()))
    }

    /// The call `layout(of)`, which computes where it is forced, at a new
    /// mention of `layout` (`lang.md` 1.4).
    fn call(&self, cx: &Cx<'r>, of: &Value<'r>) -> Value<'r> {
        Value::Rigid(
            Head::Global(self.layout, self.at),
            Spine::one(Elim::App(cx.region().run([*of]))),
        )
    }

    fn array(&self, element: Value<'r>, count: Value<'r>) -> Value<'r> {
        self.ctor(self.region, self.layouts[1], vec![element, count])
    }

    fn unaligned(&self, inner: Value<'r>) -> Value<'r> {
        self.ctor(self.region, self.layouts[2], vec![inner])
    }

    /// The records of several constructors, `.Choice` to `.Last`.
    fn choices(&self, ctors: &[Laid]) -> Value<'r> {
        let mut written: Vec<Value> = ctors.iter().map(|laid| self.write(laid)).collect();
        let Some(last) = written.pop() else {
            return self.ctor(self.region, self.layouts[6], Vec::new());
        };
        let mut chain = self.ctor(self.region, self.layouts[10], vec![last]);
        while let Some(record) = written.pop() {
            chain = self.ctor(self.region, self.layouts[9], vec![record, chain]);
        }
        chain
    }

    /// The chain of the fields of a record, `.Field` and `.Erased` to `.End`.
    fn fields(&self, fields: &[Option<(BigUint, Laid)>]) -> Value<'r> {
        let mut chain = self.ctor(self.region, self.layouts[6], Vec::new());
        for field in fields.iter().rev() {
            chain = match field {
                Some((offset, laid)) => self.ctor(
                    self.region,
                    self.layouts[4],
                    vec![self.number(self.region, offset), self.write(laid), chain],
                ),
                None => self.ctor(self.region, self.layouts[5], vec![chain]),
            };
        }
        chain
    }

    fn write(&self, laid: &Laid) -> Value<'r> {
        match laid {
            Laid::Bounded(bytes, _, _) => self.write(&Laid::Scalar(Scalar::Number(false), *bytes)),
            Laid::Scalar(kind, bytes) => {
                let kind = match kind {
                    Scalar::Number(signed) => {
                        let sign = self.ctor(
                            self.region,
                            if *signed { self.yes } else { self.no },
                            Vec::new(),
                        );
                        self.ctor(self.region, self.scalars[0], vec![sign])
                    }
                    Scalar::Byte => self.ctor(self.region, self.scalars[1], Vec::new()),
                    Scalar::Address | Scalar::Handle => {
                        self.ctor(self.region, self.scalars[2], Vec::new())
                    }
                    Scalar::Code => self.ctor(self.region, self.scalars[3], Vec::new()),
                };
                let align = self.number(self.region, &BigUint::from(scalar_align(*bytes)));
                let bytes = self.number(self.region, &BigUint::from(*bytes));
                self.ctor(self.region, self.layouts[0], vec![kind, bytes, align])
            }
            Laid::Array(element, count) => {
                self.array(self.write(element), self.number(self.region, count))
            }
            Laid::Unaligned(inner) => self.unaligned(self.write(inner)),
            Laid::Record(fields, size, align) => self.ctor(
                self.region,
                self.layouts[3],
                vec![
                    self.fields(fields),
                    self.number(self.region, size),
                    self.number(self.region, align),
                ],
            ),
            Laid::Tagged(ctors, tag, start, size, align) => self.ctor(
                self.region,
                self.layouts[7],
                vec![
                    self.choices(ctors),
                    self.number(self.region, &BigUint::from(*tag)),
                    self.number(self.region, start),
                    self.number(self.region, size),
                    self.number(self.region, align),
                ],
            ),
            Laid::Untagged(ctors, size, align) => self.ctor(
                self.region,
                self.layouts[8],
                vec![
                    self.choices(ctors),
                    self.number(self.region, size),
                    self.number(self.region, align),
                ],
            ),
            Laid::Niche(ctors, held, free, size, align) => self.ctor(
                self.region,
                self.layouts[11],
                vec![
                    self.choices(ctors),
                    self.number(self.region, &BigUint::from(*held)),
                    self.number(self.region, &free.at),
                    self.number(self.region, &BigUint::from(free.width)),
                    self.number(self.region, &free.lo),
                    self.number(self.region, size),
                    self.number(self.region, align),
                ],
            ),
        }
    }
}
