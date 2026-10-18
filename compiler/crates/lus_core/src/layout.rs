//! The layout of a type, as data (`lang.md` 2.10, section 5).
//!
//! `layout(T)` of the prelude is declared with no body. This is its rule:
//! the value of `Layout` that section 5 gives `T`, read one former at a
//! time. An array and an `Unaligned` give the layout of what they hold as a
//! call of `layout`, whatever it is; a `Ref`, a `Thread`, a byte, an integer
//! of a closed sign and width, and a function, are a scalar whatever their
//! arguments; a type not in the program has no byte. A tuple type and a
//! `type` are laid out when they name no local, and stay stuck otherwise.
//! `size(T)` and `align(T)` are definitions over it, so this is the one
//! computation of a layout the checker has: conversion, 3.1 and `Valid`
//! read it.

use std::rc::Rc;

use crate::class::{Class4, Locals, class_of, needs_tag};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at, force_at, number_of};
use crate::ids::{CtorId, GlobalId, Lvl, TypeConId};
use crate::integer::{Integer, Sign, integer_at};
use crate::nat::BigUint;
use crate::signature::GlobalKind;
use crate::term::{Binder, Written};
use crate::value::{Elim, Env, FormValue, Head, Value};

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
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Laid {
    /// A scalar of this size, at an alignment that is its size.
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
    /// second place holds, and zero for the one at the first.
    OneWord(usize, usize, Box<Laid>),
}

/// One word, in bytes.
const WORD: u32 = 8;

impl Laid {
    /// Its size in bytes, padding included.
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
    Byte,
    Ref,
    Array,
    Unaligned,
    Thread,
    /// The bytes of a string: no size of their own, held behind a `Ref`.
    Str,
}

/// Which declared type of section 5 the global `id` is.
pub fn declared(cx: &Cx, id: GlobalId) -> Option<Declared> {
    let builtins = cx.signature().builtins();
    [
        (builtins.integer, Declared::Integer),
        (builtins.byte, Declared::Byte),
        (builtins.ref_type, Declared::Ref),
        (builtins.array, Declared::Array),
        (builtins.unaligned, Declared::Unaligned),
        (builtins.thread, Declared::Thread),
        (builtins.str_type, Declared::Str),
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
pub fn value(cx: &Cx, of: &Value, depth: u32) -> Result<Option<Value>, CoreError> {
    let Some(writer) = Writer::new(cx) else {
        return Ok(None);
    };
    let forced = force_at(cx, of.clone(), depth)?;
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
    if !by_head(cx, &forced) && !closed(cx, &forced, depth)? {
        return Ok(None);
    }
    let former = match &forced {
        Value::TypeCon(id, _) => Some(*id),
        _ => None,
    };
    if let Some(id) = former {
        if cx.sizing.borrow().contains(&id) {
            return Ok(None);
        }
        cx.sizing.borrow_mut().push(id);
    }
    let found = laid(cx, Locals::closed_in(cx), &forced);
    if former.is_some() {
        cx.sizing.borrow_mut().pop();
    }
    Ok(found?.map(|laid| writer.write(&laid)))
}

/// True when the layout of a type is read off its head alone, whatever it
/// is applied to: a declared type but an integer, a function, a sort, the
/// mark of a frame.
fn by_head(cx: &Cx, forced: &Value) -> bool {
    match forced {
        Value::Rigid(Head::Global(id), _) => !matches!(declared(cx, *id), Some(Declared::Integer)),
        Value::Rigid(Head::Form(form), _) => matches!(form.as_ref(), FormValue::Frame(_)),
        Value::Pi(..) | Value::Sort(..) => true,
        _ => false,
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
pub fn laid(cx: &Cx, locals: Locals<'_>, ty: &Value) -> Result<Option<Laid>, CoreError> {
    let mut walk = Walk {
        outer: locals,
        inner: Vec::new(),
        formers: Vec::new(),
    };
    walk.lay(cx, ty, 0)
}

/// The size and the alignment of a type that stands under `locals`, where
/// its layout is known.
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
}

impl Walk<'_> {
    fn level(&self) -> Lvl {
        let opened = u32::try_from(self.inner.len()).unwrap_or(u32::MAX);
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
                            Some(false) => Some(Laid::nothing()),
                            _ => None,
                        })
                    }
                    _ => Ok(None),
                }
            }
            Value::Rigid(Head::Form(form), _) if matches!(form.as_ref(), FormValue::Frame(_)) => {
                Ok(Some(Laid::nothing()))
            }
            Value::Sort(..) => Ok(Some(Laid::nothing())),
            Value::Pi(..) => Ok(match self.in_program(cx, &forced)? {
                Some(true) => Some(Laid::Scalar(Scalar::Code, WORD)),
                Some(false) => Some(Laid::nothing()),
                None => None,
            }),
            Value::TupleTy(closure, _) => {
                match self.in_program(cx, &forced)? {
                    Some(true) => {}
                    Some(false) => return Ok(Some(Laid::nothing())),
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
        match self.in_program(cx, whole)? {
            Some(true) => {}
            Some(false) => return Ok(Some(Laid::nothing())),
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
        && let Some(held) = records.get(full)
    {
        return Laid::OneWord(empty, full, Box::new(held.clone()));
    }
    let start = round_up(&word, &among);
    let align = among.max(word);
    let size = round_up(&(&start + largest), &align);
    Laid::Tagged(records, start, size, align)
}

/// The fields of a constructor.
fn ctor_fields(cx: &Cx, ctor: CtorId) -> Result<Vec<Binder>, CoreError> {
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
    layout_type: Value,
    field_type: Value,
    layouts: [CtorId; 7],
    scalars: [CtorId; 4],
    at: CtorId,
    erased: CtorId,
    yes: CtorId,
    no: CtorId,
    nil: CtorId,
    cons: CtorId,
}

impl Writer {
    /// `None` when the prelude declares no `Layout`, and `layout` never
    /// computes.
    fn new(cx: &Cx) -> Option<Writer> {
        let builtins = cx.signature().builtins();
        let layout_type = Value::TypeCon(builtins.layout_type?, Rc::from([]));
        let at = builtins.field_at?;
        let field = cx.signature().ctor(at)?.type_con;
        let all = |list: &[Option<CtorId>]| list.iter().copied().collect::<Option<Vec<_>>>();
        Some(Writer {
            layout: builtins.layout?,
            field_type: Value::TypeCon(field, Rc::from([layout_type.clone()])),
            layout_type,
            layouts: all(&builtins.layouts)?.try_into().ok()?,
            scalars: all(&builtins.scalars)?.try_into().ok()?,
            at,
            erased: builtins.field_erased?,
            yes: builtins.yes?,
            no: builtins.no?,
            nil: builtins.nil?,
            cons: builtins.cons?,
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
            vec![Elim::App(Rc::from([of.clone()]))],
        )
    }

    fn array(&self, element: Value, count: Value) -> Value {
        self.ctor(self.layouts[1], vec![element, count])
    }

    fn unaligned(&self, inner: Value) -> Value {
        self.ctor(self.layouts[2], vec![inner])
    }

    fn list(&self, of: &Value, items: Vec<Value>) -> Value {
        let mut list = self.ctor(self.nil, vec![of.clone()]);
        for item in items.into_iter().rev() {
            list = self.ctor(self.cons, vec![of.clone(), item, list]);
        }
        list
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
            Laid::Record(fields, size, align) => {
                let items = fields
                    .iter()
                    .map(|field| match field {
                        Some((offset, laid)) => self.ctor(
                            self.at,
                            vec![
                                self.layout_type.clone(),
                                self.number(offset),
                                self.write(laid),
                            ],
                        ),
                        None => self.ctor(self.erased, vec![self.layout_type.clone()]),
                    })
                    .collect();
                let fields = self.list(&self.field_type, items);
                self.ctor(
                    self.layouts[3],
                    vec![fields, self.number(size), self.number(align)],
                )
            }
            Laid::Tagged(ctors, start, size, align) => {
                let ctors = ctors.iter().map(|laid| self.write(laid)).collect();
                let ctors = self.list(&self.layout_type, ctors);
                self.ctor(
                    self.layouts[4],
                    vec![
                        ctors,
                        self.number(start),
                        self.number(size),
                        self.number(align),
                    ],
                )
            }
            Laid::Untagged(ctors, size, align) => {
                let ctors = ctors.iter().map(|laid| self.write(laid)).collect();
                let ctors = self.list(&self.layout_type, ctors);
                self.ctor(
                    self.layouts[5],
                    vec![ctors, self.number(size), self.number(align)],
                )
            }
            Laid::OneWord(empty, full, held) => {
                let place = |n: usize| self.number(&BigUint::from(n));
                self.ctor(
                    self.layouts[6],
                    vec![place(*empty), place(*full), self.write(held)],
                )
            }
        }
    }
}
