//! Whether bytes are a value of a type (`lang.md` 3.5): `Valid(T, bytes)` is
//! decided by looking at `T`, then at the bytes.
//!
//! The type is read first, into what it asks of each of its bytes: a byte
//! of an integer or a `Byte` is full, the eight bytes of a `Ref` are the
//! pieces of one address in order, and a byte of padding is free. Then the
//! bytes are read as far as they are written: a written list, `contents`,
//! `append`, `replicate` and `to_bytes`. Their length is the size of the
//! type, by the arithmetic of 3.1, and each byte gives what the type asks at
//! its place.
//!
//! A stretch whose count is no number has no place for what follows it, so
//! from the first such stretch on, every byte has to be full and the type
//! may ask nothing more there than a full byte.
//!
//! A `type` with a tag is not read here yet: it is refused with
//! `Why::NotBuilt`.

use num_bigint::BigUint;

use lus_core::ids::{GlobalId, Origin};
use lus_core::term::Binder;

use crate::conv::conv;
use crate::eval::{self, binders, closed_number, enter, eval, fresh, leave, whnf, whnf_to};
use crate::size::{self, ctor_fields, rounded_up};
use crate::typing::{Context, Local};
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why, arith};

/// How many bytes a type read here may have, and how many leaves. A larger
/// one is a limit of the compiler.
const MAX_BYTES: usize = 1 << 20;

/// How deep a type is read through its fields and elements.
const DEPTH: u32 = 64;

/// `(T, bytes)` when `fact` is `Valid(T, bytes)`.
pub(crate) fn valid_of(
    kernel: &mut Kernel,
    fact: &Value,
) -> Result<Option<(Value, Value)>, Refusal> {
    let Some(valid) = kernel.signature.builtins().valid else {
        return Ok(None);
    };
    let normal = whnf(kernel, fact)?;
    let ValueKind::Global(id, spine) = normal.kind() else {
        return Ok(None);
    };
    match spine.as_slice() {
        [Elim::App(args)] if *id == valid => match args.as_slice() {
            [ty, bytes] => Ok(Some((ty.clone(), bytes.clone()))),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// True when `bytes` are a value of the type `ty`, under the locals of `cx`,
/// by the rules of `lang.md` 3.5. False when a rule fails and when nothing is
/// decided: a type whose layout is not known, a byte that no rule reads, a
/// length that 3.1 does not decide. `facts` are the types of the hypotheses
/// in scope, which the goal of the length is proved under with the locals.
pub fn valid(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    bytes: &Value,
    facts: &[Value],
) -> Result<bool, Refusal> {
    let mut asked = Asked::default();
    let read = leaves(kernel, cx, ty, 0, DEPTH, &mut asked);
    // `to_bytes(value)` with `value: T` is `Valid` at `T`, whatever the
    // layout of `T` is, unless no bytes make a field of it.
    let to_bytes = kernel.signature.builtins().to_bytes;
    let written = whnf_to(kernel, bytes, &[to_bytes])?;
    if let Some((_, [of, _])) = call_of(&written, &[to_bytes])
        && !asked.never
        && conv(kernel, cx.depth(), of, ty)?
    {
        return match read {
            Err(refusal) if refusal.why != Why::NotBuilt => Err(refusal),
            _ => Ok(true),
        };
    }
    if !read? {
        return Ok(false);
    }
    let Some(size) = size_of(kernel, cx, ty)? else {
        return Ok(false);
    };
    let mut read = Bytes {
        cells: Vec::new(),
        rest: None,
        unread: false,
        most: size,
    };
    read.list(kernel, cx, bytes)?;
    if read.unread || !read.long(kernel, cx, facts, size)? {
        return Ok(false);
    }
    for leaf in &asked.leaves {
        if !read.gives(kernel, cx, leaf)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The size of a closed type in bytes, when section 5 states its layout and
/// it is one the kernel reads byte by byte.
fn size_of(kernel: &mut Kernel, cx: &Context, ty: &Value) -> Result<Option<usize>, Refusal> {
    let Some(layout) = size::layout_as_written(kernel, cx, ty)? else {
        return Ok(None);
    };
    match usize::try_from(&layout.size) {
        Ok(size) if size <= MAX_BYTES => Ok(Some(size)),
        _ => Err(kernel.refuse(Origin::CHECKER, Why::Limit)),
    }
}

// ---- what a type asks of its bytes ----------------------------------------------

/// What a type asks of some of its bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ask {
    /// Each byte is full: the bytes of an integer type, and a `Byte`.
    Full,
    /// The eight bytes are the pieces of one address, in order: a `Ref`.
    Address,
}

/// The bytes `at..at + size` of a type, and what it asks of them. A byte
/// of no leaf is padding.
#[derive(Clone, Copy, Debug)]
struct Leaf {
    at: usize,
    size: usize,
    ask: Ask,
}

/// What a type asks of its bytes, leaf by leaf.
#[derive(Default)]
struct Asked {
    leaves: Vec<Leaf>,
    /// True once a part of the type was met that no bytes make: a field
    /// that is erased or tracked, a function type.
    never: bool,
}

/// Adds to `out` what the type `ty`, whose first byte is byte `base`, asks
/// of its bytes. False when no bytes are a value of it, or when its layout
/// is not known.
fn leaves(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    base: usize,
    depth: u32,
    out: &mut Asked,
) -> Result<bool, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = leaves_of(kernel, cx, ty, base, depth, out);
    leave(kernel);
    found
}

fn leaves_of(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    base: usize,
    depth: u32,
    out: &mut Asked,
) -> Result<bool, Refusal> {
    if depth == 0 || out.leaves.len() > MAX_BYTES {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    }
    let depth = depth - 1;
    let builtins = *kernel.signature.builtins();
    let ty = whnf(kernel, ty)?;
    match ty.kind() {
        ValueKind::Array(elem, len) => elements(kernel, cx, elem, len, base, depth, out),
        ValueKind::Global(id, spine) => {
            let id = Some(*id);
            let args: &[Value] = match spine.as_slice() {
                [] => &[],
                [Elim::App(args)] => args,
                _ => return Ok(false),
            };
            let full = (args.is_empty() && (id == builtins.u64_type || id == builtins.byte))
                || (args.len() == 2 && id == builtins.integer);
            match args {
                _ if full => {
                    let Some(size) = size_of(kernel, cx, &ty)? else {
                        return Ok(false);
                    };
                    out.leaves.push(Leaf {
                        at: base,
                        size,
                        ask: Ask::Full,
                    });
                    Ok(true)
                }
                // The type the address points to is not asked.
                [_] if id == builtins.ref_type => {
                    let Some(size) = size_of(kernel, cx, &ty)? else {
                        return Ok(false);
                    };
                    out.leaves.push(Leaf {
                        at: base,
                        size,
                        ask: Ask::Address,
                    });
                    Ok(true)
                }
                [elem, len] if id == builtins.array => {
                    elements(kernel, cx, elem, len, base, depth, out)
                }
                [of] if id == builtins.unaligned => leaves(kernel, cx, of, base, depth, out),
                _ => Ok(false),
            }
        }
        ValueKind::TupleTy(telescope, _) => {
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            let fields = fresh(cx.depth(), list.len());
            let mut types = Vec::with_capacity(list.len());
            for (at, binder) in list.iter().enumerate() {
                let before = fields.get(..at).unwrap_or(&[]);
                types.push(eval::binder_type(kernel, telescope, binder, before)?);
            }
            record(kernel, cx, &list, &types, base, depth, out)
        }
        ValueKind::TypeCon(id, args) => {
            let store = kernel.store;
            let Some(decl) = kernel.signature.type_con(*id) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            let ctor = match decl.ctors.as_slice() {
                [ctor] => *ctor,
                [] => return Ok(false),
                // The bytes of a tag are not read here yet.
                _ => return Err(kernel.refuse(Origin::CHECKER, Why::NotBuilt)),
            };
            let params = store.telescope_len(decl.params) as usize;
            let arity = params + store.telescope_len(decl.indices) as usize;
            if args.len() != arity {
                return Ok(false);
            }
            let env = Env::new().extend(args.get(..params).unwrap_or(&[]));
            let list = ctor_fields(kernel, ctor)?;
            let fields = fresh(cx.depth(), list.len());
            let mut types = Vec::with_capacity(list.len());
            for (at, binder) in list.iter().enumerate() {
                let before = fields.get(..at).unwrap_or(&[]);
                types.push(eval(kernel, &env.extend(before), binder.ty)?);
            }
            record(kernel, cx, &list, &types, base, depth, out)
        }
        // No bytes are a code address.
        ValueKind::Pi(..) => {
            out.never = true;
            Ok(false)
        }
        // Nothing is decided of a type whose layout is not known.
        _ => Ok(false),
    }
}

/// The elements of an `Array(elem, len)`, one after the other.
fn elements(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    len: &Value,
    base: usize,
    depth: u32,
    out: &mut Asked,
) -> Result<bool, Refusal> {
    let Some(count) = closed_number(kernel, len)? else {
        return Ok(false);
    };
    let Some(each) = size_of(kernel, cx, elem)? else {
        return Ok(false);
    };
    let count = match usize::try_from(&count) {
        Ok(count) if count.saturating_mul(each) <= MAX_BYTES => count,
        _ => return Err(kernel.refuse(Origin::CHECKER, Why::Limit)),
    };
    for number in 0..count {
        if !leaves(kernel, cx, elem, base + number * each, depth, out)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The fields of a record, each at the offset the layout of section 5 gives
/// it. A field that is erased or tracked is not made from bytes: no bytes
/// are a value of the record.
fn record(
    kernel: &mut Kernel,
    cx: &Context,
    list: &[Binder],
    types: &[Value],
    base: usize,
    depth: u32,
    out: &mut Asked,
) -> Result<bool, Refusal> {
    let mut inner = cx.clone();
    let mut end = BigUint::ZERO;
    for (binder, field) in list.iter().zip(types) {
        let erased = size::is_erased(kernel, &inner, binder, field)?;
        inner = inner.push(Local {
            ty: field.clone(),
            definition: None,
        });
        if erased {
            out.never = true;
            return Ok(false);
        }
        if size::no_size(kernel, &inner, field, &[])? {
            continue;
        }
        let Some(held) = size::layout_as_written(kernel, &inner, field)? else {
            return Ok(false);
        };
        let start = rounded_up(&end, &held.align);
        let Ok(offset) = usize::try_from(&start) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        };
        if !leaves(
            kernel,
            &inner,
            field,
            base.saturating_add(offset),
            depth,
            out,
        )? {
            return Ok(false);
        }
        end = start + held.size;
    }
    Ok(true)
}

// ---- the bytes --------------------------------------------------------------------

/// What is known of one byte.
#[derive(Clone, Debug)]
enum Cell {
    /// `.Init` of a byte that is no piece known here: a number, or any
    /// `Byte`.
    Full,
    /// `.Uninit`.
    Empty,
    /// A content nothing is known of.
    Unknown,
    /// `.Init(piece(of, k))`.
    Piece(Value, u32),
    /// Byte `k` of the address a value holds in the field at an offset:
    /// what `to_bytes` of the value gives there.
    Held(Value, usize, u32),
}

impl Cell {
    fn is_full(&self) -> bool {
        matches!(self, Cell::Full | Cell::Piece(..) | Cell::Held(..))
    }
}

/// The bytes after the first stretch whose count is no number. None of them
/// has a place.
struct Rest {
    /// The counts that are no numbers.
    counts: Vec<Value>,
    /// How many bytes were read one by one.
    closed: usize,
    /// True while every byte read is full.
    full: bool,
}

struct Bytes {
    /// The bytes whose place is known, from byte 0.
    cells: Vec<Cell>,
    rest: Option<Rest>,
    /// True once a part of the list was met that no rule reads.
    unread: bool,
    /// The size of the type. More bytes than that are not kept: the length
    /// is wrong already.
    most: usize,
}

impl Bytes {
    fn count(&self) -> usize {
        self.cells.len() + self.rest.as_ref().map_or(0, |rest| rest.closed)
    }

    fn push(&mut self, cell: Cell) {
        if self.count() > self.most {
            self.unread = true;
            return;
        }
        match &mut self.rest {
            None => self.cells.push(cell),
            Some(rest) => {
                rest.closed += 1;
                rest.full &= cell.is_full();
            }
        }
    }

    fn stretch(&mut self, count: Value, full: bool) {
        let rest = self.rest.get_or_insert(Rest {
            counts: Vec::new(),
            closed: 0,
            full: true,
        });
        rest.counts.push(count);
        rest.full &= full;
    }

    /// Reads a list of contents of `Byte`.
    fn list(&mut self, kernel: &mut Kernel, cx: &Context, list: &Value) -> Result<(), Refusal> {
        enter(kernel, Origin::CHECKER)?;
        let read = self.read_list(kernel, cx, list);
        leave(kernel);
        read
    }

    fn read_list(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        list: &Value,
    ) -> Result<(), Refusal> {
        let builtins = *kernel.signature.builtins();
        let heads = [
            builtins.append,
            builtins.replicate,
            builtins.contents,
            builtins.to_bytes,
        ];
        let mut list = list.clone();
        loop {
            if self.unread {
                return Ok(());
            }
            eval::step(kernel, Origin::CHECKER)?;
            let normal = match call_of(&list, &heads) {
                Some(_) => list.clone(),
                None => whnf_to(kernel, &list, &heads)?,
            };
            match normal.kind() {
                ValueKind::Ctor(id, args) if Some(*id) == builtins.nil && args.len() <= 1 => {
                    return Ok(());
                }
                ValueKind::Ctor(id, args) if Some(*id) == builtins.cons => {
                    let [.., head, tail] = args.as_slice() else {
                        self.unread = true;
                        return Ok(());
                    };
                    let cell = content(kernel, head)?;
                    self.push(cell);
                    list = tail.clone();
                }
                _ => break self.call(kernel, cx, &normal, &heads),
            }
        }
    }

    /// A call of `append`, `replicate`, `contents` or `to_bytes`. Anything
    /// else is bytes nothing says are full, and no rule reads them.
    fn call(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        value: &Value,
        heads: &[Option<GlobalId>],
    ) -> Result<(), Refusal> {
        let builtins = *kernel.signature.builtins();
        let Some((id, args)) = call_of(value, heads) else {
            self.unread = true;
            return Ok(());
        };
        let id = Some(id);
        match args {
            [_, left, right] if id == builtins.append => {
                self.list(kernel, cx, left)?;
                self.list(kernel, cx, right)
            }
            [_, count, item] if id == builtins.replicate => {
                let cell = content(kernel, item)?;
                match closed_number(kernel, count)? {
                    Some(count) => {
                        // Past the size of the type one more byte is enough
                        // to say the length is wrong.
                        let count = usize::try_from(&count).unwrap_or(usize::MAX);
                        for _ in 0..count.min(self.most.saturating_add(1)) {
                            self.push(cell.clone());
                        }
                    }
                    None => self.stretch(count.clone(), cell.is_full()),
                }
                Ok(())
            }
            [of, items] if id == builtins.contents => self.items(kernel, of, items),
            [of, item] if id == builtins.to_bytes => self.value(kernel, cx, of, item),
            _ => {
                self.unread = true;
                Ok(())
            }
        }
    }

    /// `contents(items)`: each byte is `.Init` of an item, so each is full.
    /// Items that are not written are a stretch of `length(items)` full
    /// bytes.
    fn items(&mut self, kernel: &mut Kernel, of: &Value, items: &Value) -> Result<(), Refusal> {
        let builtins = *kernel.signature.builtins();
        let mut items = items.clone();
        loop {
            if self.unread {
                return Ok(());
            }
            eval::step(kernel, Origin::CHECKER)?;
            let normal = whnf(kernel, &items)?;
            match normal.kind() {
                ValueKind::Ctor(id, args) if Some(*id) == builtins.nil && args.len() <= 1 => {
                    return Ok(());
                }
                ValueKind::Ctor(id, args) if Some(*id) == builtins.cons => {
                    let [.., head, tail] = args.as_slice() else {
                        self.unread = true;
                        return Ok(());
                    };
                    let cell = byte(kernel, head)?;
                    self.push(cell);
                    items = tail.clone();
                }
                _ => {
                    match builtins.length {
                        Some(length) => {
                            let args = vec![of.clone(), items.clone()];
                            let count =
                                Value::new(ValueKind::Global(length, vec![Elim::App(args)]));
                            self.stretch(count, true);
                        }
                        None => self.unread = true,
                    }
                    return Ok(());
                }
            }
        }
    }

    /// `to_bytes(item)` with `item: of`, byte by byte by the layout of `of`:
    /// the bytes of an integer and of a `Byte` are full, those of an address
    /// are its eight pieces, and the padding is `.Uninit`.
    fn value(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        of: &Value,
        item: &Value,
    ) -> Result<(), Refusal> {
        let mut held = Asked::default();
        let size = match size_of(kernel, cx, of)? {
            Some(size) if leaves(kernel, cx, of, 0, DEPTH, &mut held)? => size,
            _ => {
                self.unread = true;
                return Ok(());
            }
        };
        let mut cells = vec![Cell::Empty; size];
        for leaf in &held.leaves {
            for number in 0..leaf.size {
                let Some(cell) = cells.get_mut(leaf.at + number) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                *cell = match leaf.ask {
                    Ask::Full => Cell::Full,
                    Ask::Address => Cell::Held(
                        item.clone(),
                        leaf.at,
                        u32::try_from(number).unwrap_or(u32::MAX),
                    ),
                };
            }
        }
        for cell in cells {
            self.push(cell);
        }
        Ok(())
    }

    /// True when the bytes are as many as the type has: `Eq(length(bytes),
    /// size(T))`, by counting where every count is a number, and by the
    /// arithmetic of 3.1 where one is not.
    fn long(
        &self,
        kernel: &mut Kernel,
        cx: &Context,
        facts: &[Value],
        size: usize,
    ) -> Result<bool, Refusal> {
        let Some(rest) = &self.rest else {
            return Ok(self.cells.len() == size);
        };
        // From the first stretch with no place on, every byte is full.
        if !rest.full || self.count() > size {
            return Ok(false);
        }
        let builtins = *kernel.signature.builtins();
        let (Some(add), Some(le)) = (builtins.add, builtins.le) else {
            return Ok(false);
        };
        let mut sum = Value::new(ValueKind::Nat(BigUint::from(self.count())));
        for count in rest.counts.iter().rev() {
            let args = vec![count.clone(), sum];
            sum = Value::new(ValueKind::Global(add, vec![Elim::App(args)]));
        }
        let size = Value::new(ValueKind::Nat(BigUint::from(size)));
        // Two numbers are equal when each is at most the other.
        let at_most = Value::new(ValueKind::TypeCon(le, vec![sum.clone(), size.clone()]));
        let at_least = Value::new(ValueKind::TypeCon(le, vec![size, sum]));
        Ok(arith::decides_under(kernel, cx, facts, &at_most)?
            && arith::decides_under(kernel, cx, facts, &at_least)?)
    }

    /// True when the bytes of `leaf` are what it asks.
    fn gives(&self, kernel: &mut Kernel, cx: &Context, leaf: &Leaf) -> Result<bool, Refusal> {
        let end = leaf.at + leaf.size;
        match leaf.ask {
            // A byte past the ones with a place is full: `long` saw to it.
            Ask::Full => Ok(self
                .cells
                .iter()
                .skip(leaf.at)
                .take(leaf.size)
                .all(Cell::is_full)),
            Ask::Address => {
                let Some(cells) = self.cells.get(leaf.at..end) else {
                    return Ok(false);
                };
                let Some(first) = cells.first() else {
                    return Ok(false);
                };
                for (number, cell) in cells.iter().enumerate() {
                    let same = match (first, cell) {
                        (Cell::Piece(of, _), Cell::Piece(other, k)) => {
                            usize::try_from(*k) == Ok(number)
                                && conv(kernel, cx.depth(), of, other)?
                        }
                        (Cell::Held(item, at, _), Cell::Held(other, place, k)) => {
                            usize::try_from(*k) == Ok(number)
                                && at == place
                                && conv(kernel, cx.depth(), item, other)?
                        }
                        _ => false,
                    };
                    if !same {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }
}

/// The global and the arguments of `value` when it is a call of one of
/// `heads`.
fn call_of<'a>(value: &'a Value, heads: &[Option<GlobalId>]) -> Option<(GlobalId, &'a [Value])> {
    match value.kind() {
        ValueKind::Global(id, spine) if heads.contains(&Some(*id)) => match spine.as_slice() {
            [Elim::App(args)] => Some((*id, args.as_slice())),
            _ => None,
        },
        _ => None,
    }
}

/// What a content of `Byte` is: `.Uninit`, or `.Init` of a byte.
fn content(kernel: &mut Kernel, value: &Value) -> Result<Cell, Refusal> {
    let builtins = *kernel.signature.builtins();
    let normal = whnf(kernel, value)?;
    match normal.kind() {
        ValueKind::Ctor(id, _) if Some(*id) == builtins.uninit => Ok(Cell::Empty),
        ValueKind::Ctor(id, args) if Some(*id) == builtins.init => match args.as_slice() {
            [.., held] => byte(kernel, held),
            [] => Ok(Cell::Unknown),
        },
        _ => Ok(Cell::Unknown),
    }
}

/// What a `Byte` is: `piece(of, k)` at a closed `k`, or a byte that is full
/// and no piece known here.
fn byte(kernel: &mut Kernel, value: &Value) -> Result<Cell, Refusal> {
    let piece = kernel.signature.builtins().byte_piece;
    let normal = whnf(kernel, value)?;
    if let Some((_, [_, of, k])) = call_of(&normal, &[piece])
        && let Some(k) = closed_number(kernel, k)?
        && let Ok(k) = u32::try_from(&k)
    {
        return Ok(Cell::Piece(of.clone(), k));
    }
    Ok(Cell::Full)
}
