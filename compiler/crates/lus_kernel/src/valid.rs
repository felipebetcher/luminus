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
//! A `type` with a tag is read by its tag: the bytes of the tag are closed
//! numbers that make the number of one constructor, lowest byte first, and
//! the fields of that constructor are read at the offset where the fields
//! of every constructor start. Every other byte is free. A type of the
//! one-word shape is the eight pieces of one address, or eight zeros.
//!
//! A `Ref(T)` read from the pieces of an address `of: Ref(U)` keeps what a
//! `Ref` says of its number: a cell of `T` at that address ends below
//! `2^64`. It does where `T` is `U`, where both sizes are numbers and that
//! of `T` is at most that of `U`, and where 3.1 proves
//! `Lt(add(nat(address(of)), size(T)), pow2(64))`.

use num_bigint::BigUint;

use lus_core::ids::{GlobalId, Lvl, Origin};
use lus_core::term::Binder;

use crate::conv::conv;
use crate::eval::{self, binders, closed_number, enter, eval, fresh, leave, whnf, whnf_to};
use crate::size::{self, constructors, ctor_types, rounded_up};
use crate::typing::{Context, Local};
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why, arith, integers};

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
/// in scope, which the goal of the length and the bound of each address are
/// proved under with the locals.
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
        return read.map(|_| true);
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
        if !read.gives(kernel, cx, facts, leaf)? {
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
#[derive(Clone, Debug)]
enum Ask {
    /// Each byte is full: the bytes of an integer type, where `integer`
    /// holds, and a `Byte`.
    Full { integer: bool },
    /// The eight bytes are the pieces of one address, in order: a `Ref` to
    /// this type.
    Address(Target),
    /// The bytes are a tag: closed numbers that make the number of one
    /// constructor. Each constructor, by its number, has what its fields
    /// ask of the bytes after the tag, or `None` when no bytes make one of
    /// its fields.
    Tag(Vec<Option<Vec<Leaf>>>),
    /// The eight bytes are a type of the one-word shape: the pieces of one
    /// address where `address` holds, eight zeros where `zero` holds. Each
    /// is false when no bytes make a field of that constructor. `target`
    /// is what the address points to.
    Word {
        address: bool,
        zero: bool,
        target: Option<Target>,
    },
    /// The bytes of an array in a value that is not taken apart: nothing
    /// says which of its cells are full. Only the bytes of a value are laid
    /// with it.
    Cells,
}

/// The type a `Ref` points to.
#[derive(Clone, Debug)]
struct Target {
    ty: Value,
    /// Its size, where section 5 states a closed layout of it.
    size: Option<BigUint>,
    /// How many locals it stands under: the fields of a record before it
    /// are locals past those of the goal.
    depth: Lvl,
}

/// The bytes `at..at + size` of a type, and what it asks of them. A byte
/// of no leaf is free: padding, and what a constructor leaves of the bytes
/// of the largest one.
#[derive(Clone, Debug)]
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
    /// True where the bytes of a value are laid, and none are made: a field
    /// that is erased or tracked has no bytes, and is passed over.
    laid: bool,
    /// True where that value is one in hand: an array in it is `n` values,
    /// and not a list of contents nothing is known of (`lang.md` 2.10).
    hand: bool,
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
            let integer = args.len() == 2 && id == builtins.integer;
            let full = integer || (args.is_empty() && id == builtins.byte);
            match args {
                _ if full => {
                    let Some(size) = size_of(kernel, cx, &ty)? else {
                        return Ok(false);
                    };
                    out.leaves.push(Leaf {
                        at: base,
                        size,
                        ask: Ask::Full { integer },
                    });
                    Ok(true)
                }
                // The type the address points to says where its cell ends.
                [to] if id == builtins.ref_type => {
                    let Some(size) = size_of(kernel, cx, &ty)? else {
                        return Ok(false);
                    };
                    let target = Target {
                        ty: to.clone(),
                        size: size::layout_as_written(kernel, cx, to)?.map(|laid| laid.size),
                        depth: cx.depth(),
                    };
                    out.leaves.push(Leaf {
                        at: base,
                        size,
                        ask: Ask::Address(target),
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
            let Some((params, ctors)) = constructors(kernel, *id, args)? else {
                return Ok(false);
            };
            match ctors.as_slice() {
                [] => Ok(false),
                [ctor] => {
                    let (list, types) = ctor_types(kernel, cx, &params, *ctor)?;
                    record(kernel, cx, &list, &types, base, depth, out)
                }
                _ => several(kernel, cx, &params, &ctors, base, depth, out),
            }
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

/// A type of several constructors: a tag and one reading of the bytes after
/// it for each constructor, or the one-word shape (`lang.md` section 5).
fn several(
    kernel: &mut Kernel,
    cx: &Context,
    params: &[Value],
    ctors: &[lus_core::ids::CtorId],
    base: usize,
    depth: u32,
    out: &mut Asked,
) -> Result<bool, Refusal> {
    let mut left = u32::MAX;
    let Some(laid) = size::tagged(kernel, cx, params, ctors, DEPTH, &mut left)? else {
        return Ok(false);
    };
    let (Ok(size), Ok(fields_at)) = (
        usize::try_from(&laid.layout.size),
        usize::try_from(&laid.fields_at),
    ) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    };
    let mut alternatives = Vec::with_capacity(ctors.len());
    for &ctor in ctors {
        let (list, types) = ctor_types(kernel, cx, params, ctor)?;
        let mut asked = Asked {
            laid: out.laid,
            hand: out.hand,
            ..Asked::default()
        };
        let start = base.saturating_add(fields_at);
        if record(kernel, cx, &list, &types, start, depth, &mut asked)? {
            alternatives.push(Some(asked.leaves));
        } else if asked.never {
            alternatives.push(None);
        } else {
            return Ok(false);
        }
        out.never |= asked.never;
    }
    let ask = match laid.word {
        Some(with) => Ask::Word {
            target: alternatives
                .get(with)
                .and_then(Option::as_ref)
                .and_then(|leaves| {
                    leaves.iter().find_map(|leaf| match &leaf.ask {
                        Ask::Address(target) => Some(target.clone()),
                        _ => None,
                    })
                }),
            address: alternatives.get(with).is_some_and(Option::is_some),
            zero: alternatives
                .get(1 - with.min(1))
                .is_some_and(Option::is_some),
        },
        None => Ask::Tag(alternatives),
    };
    let size = if laid.word.is_some() { size } else { TAG };
    out.leaves.push(Leaf {
        at: base,
        size,
        ask,
    });
    Ok(true)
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
    // In a value an array is the list of the contents of its cells
    // (`lang.md` 2.10), and a cell may be empty.
    if out.laid && !out.hand {
        out.leaves.push(Leaf {
            at: base,
            size: count * each,
            ask: Ask::Cells,
        });
        return Ok(true);
    }
    for number in 0..count {
        if !leaves(kernel, cx, elem, base + number * each, depth, out)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The fields of a record, each at the offset the layout of section 5 gives
/// it. A field that is erased or tracked is not made from bytes: no bytes
/// are a value of the record. Where the bytes of a value are laid, such a
/// field has none.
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
        if erased && !out.laid {
            out.never = true;
            return Ok(false);
        }
        if erased || size::no_size(kernel, &inner, field, &[])? {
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
    /// `.Init` of a byte that is no piece and no number known here.
    Full,
    /// `.Init(number(n))` at a closed `n`.
    Number(u8),
    /// `.Init(number(n))` at an `n` that is not closed.
    Numeral,
    /// `.Uninit`.
    Empty,
    /// A content nothing is known of.
    Unknown,
    /// `.Init(piece(of, k))`, with the type `of` points to.
    Piece(Value, Value, u32),
    /// Byte `k` of the address a value holds in the field at an offset:
    /// what `to_bytes` of the value gives there, with what it points to.
    Held(Value, usize, u32, Target),
}

impl Cell {
    fn is_full(&self) -> bool {
        matches!(
            self,
            Cell::Full | Cell::Number(_) | Cell::Numeral | Cell::Piece(..) | Cell::Held(..)
        )
    }

    fn is_number(&self) -> bool {
        matches!(self, Cell::Number(_) | Cell::Numeral)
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
    /// True while every byte read is a number.
    numbers: bool,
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
                rest.numbers &= cell.is_number();
            }
        }
    }

    fn stretch(&mut self, count: Value, cell: &Cell) {
        let rest = self.rest.get_or_insert(Rest {
            counts: Vec::new(),
            closed: 0,
            full: true,
            numbers: true,
        });
        rest.counts.push(count);
        rest.full &= cell.is_full();
        rest.numbers &= cell.is_number();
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
                    None => self.stretch(count.clone(), &cell),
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
    /// bytes, and of numbers where they are `numbers(values)`.
    fn items(&mut self, kernel: &mut Kernel, of: &Value, items: &Value) -> Result<(), Refusal> {
        let builtins = *kernel.signature.builtins();
        let mut items = items.clone();
        let mut numbers = false;
        loop {
            if call_of(&items, &[builtins.numbers]).is_some() {
                numbers = true;
            }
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
                            let cell = match numbers {
                                true => Cell::Numeral,
                                false => Cell::Full,
                            };
                            self.stretch(count, &cell);
                        }
                        None => self.unread = true,
                    }
                    return Ok(());
                }
            }
        }
    }

    /// `to_bytes(item)` with `item: of`, byte by byte by the layout of `of`.
    fn value(
        &mut self,
        kernel: &mut Kernel,
        cx: &Context,
        of: &Value,
        item: &Value,
    ) -> Result<(), Refusal> {
        match bytes_of(kernel, cx, of, item, DEPTH)? {
            Some(cells) => {
                for cell in cells {
                    self.push(cell);
                }
            }
            None => self.unread = true,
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
    fn gives(
        &self,
        kernel: &mut Kernel,
        cx: &Context,
        facts: &[Value],
        leaf: &Leaf,
    ) -> Result<bool, Refusal> {
        let end = leaf.at + leaf.size;
        match &leaf.ask {
            // A byte past the ones with a place is full: `long` saw to it.
            Ask::Full { .. } => Ok(self
                .cells
                .iter()
                .skip(leaf.at)
                .take(leaf.size)
                .all(Cell::is_full)),
            Ask::Address(target) => {
                match self.cells.get(leaf.at..end) {
                    Some(cells) => Ok(one_address(kernel, cx, cells)?
                        && bounded(kernel, cx, facts, target, cells)?),
                    None => Ok(false),
                }
            }
            // The tag is read from closed numbers, lowest byte first. Full
            // bytes whose numbers are not known choose no constructor.
            Ask::Tag(alternatives) => {
                let Some(cells) = self.cells.get(leaf.at..end) else {
                    return Ok(false);
                };
                let mut tag = [0u8; TAG];
                if cells.len() != tag.len() {
                    return Ok(false);
                }
                for (byte, cell) in tag.iter_mut().zip(cells) {
                    let Cell::Number(known) = cell else {
                        return Ok(false);
                    };
                    *byte = *known;
                }
                let number = usize::try_from(u64::from_le_bytes(tag)).ok();
                let Some(Some(fields)) = number.and_then(|number| alternatives.get(number)) else {
                    return Ok(false);
                };
                for field in fields {
                    if !self.gives(kernel, cx, facts, field)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Ask::Word {
                address,
                zero,
                target,
            } => {
                let Some(cells) = self.cells.get(leaf.at..end) else {
                    return Ok(false);
                };
                if cells.iter().all(|cell| matches!(cell, Cell::Number(0))) {
                    return Ok(*zero);
                }
                let Some(target) = target else {
                    return Ok(false);
                };
                Ok(*address
                    && one_address(kernel, cx, cells)?
                    && bounded(kernel, cx, facts, target, cells)?)
            }
            Ask::Cells => Ok(false),
        }
    }
}

impl Bytes {
    /// True when the bytes of `leaf` are those of the value they make
    /// (`lang.md` 3.5, `Kept`): a byte of an integer is a number, the tag
    /// and the word of one word are read as `Valid` reads them, and the
    /// fields of the constructor a tag names are read again so. Each byte a
    /// leaf reads is marked in `covered`.
    fn keeps(
        &self,
        kernel: &mut Kernel,
        cx: &Context,
        leaf: &Leaf,
        covered: &mut [bool],
    ) -> Result<bool, Refusal> {
        let end = leaf.at + leaf.size;
        match &leaf.ask {
            Ask::Full { integer } => {
                let mut cells = self.cells.iter().skip(leaf.at).take(leaf.size);
                let read = match integer {
                    true => cells.all(Cell::is_number),
                    false => cells.all(Cell::is_full),
                };
                // Past the bytes with a place, a byte of an integer is a
                // number where every byte there is.
                let past = end > self.cells.len();
                let rest = self.rest.as_ref().is_none_or(|rest| rest.numbers);
                if !read || (*integer && past && !rest) {
                    return Ok(false);
                }
            }
            Ask::Address(_) => match self.cells.get(leaf.at..end) {
                Some(cells) if one_address(kernel, cx, cells)? => {}
                _ => return Ok(false),
            },
            Ask::Tag(alternatives) => {
                let Some(cells) = self.cells.get(leaf.at..end) else {
                    return Ok(false);
                };
                let mut tag = [0u8; TAG];
                if cells.len() != tag.len() {
                    return Ok(false);
                }
                for (byte, cell) in tag.iter_mut().zip(cells) {
                    let Cell::Number(known) = cell else {
                        return Ok(false);
                    };
                    *byte = *known;
                }
                let number = usize::try_from(u64::from_le_bytes(tag)).ok();
                let Some(Some(fields)) = number.and_then(|number| alternatives.get(number)) else {
                    return Ok(false);
                };
                for field in fields {
                    if !self.keeps(kernel, cx, field, covered)? {
                        return Ok(false);
                    }
                }
            }
            Ask::Word { address, zero, .. } => {
                let Some(cells) = self.cells.get(leaf.at..end) else {
                    return Ok(false);
                };
                let zeros = cells.iter().all(|cell| matches!(cell, Cell::Number(0)));
                let read = match zeros {
                    true => *zero,
                    false => *address && one_address(kernel, cx, cells)?,
                };
                if !read {
                    return Ok(false);
                }
            }
            Ask::Cells => return Ok(false),
        }
        for mark in covered.iter_mut().skip(leaf.at).take(leaf.size) {
            *mark = true;
        }
        Ok(true)
    }
}

/// The part 1, the whole.
fn whole() -> Value {
    let one = BigUint::from(1u32);
    Value::new(ValueKind::Part(one.clone(), one))
}

/// True when one of `facts` is `Filled(ty, value)`: the hole holds the proof
/// that the value has no empty cell (`lang.md` 3.1).
fn filled_known(
    kernel: &mut Kernel,
    cx: &Context,
    ty: &Value,
    value: &Value,
    facts: &[Value],
) -> Result<bool, Refusal> {
    let Some(filled) = kernel.signature.builtins().filled else {
        return Ok(false);
    };
    let goal = Value::new(ValueKind::Global(
        filled,
        vec![Elim::App(vec![ty.clone(), value.clone()])],
    ));
    for fact in facts {
        if conv(kernel, cx.depth(), fact, &goal)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// True when an access at `part` to `bytes` may become the access to a cell
/// of `ty`, by the rule `Kept` of `lang.md` 3.5. The move writes no byte,
/// so the bytes are those of the value they make: `to_bytes(value)` with
/// `value: ty` filled, or bytes read at the layout of `ty` where each byte
/// of an integer is a number, at any part, and the rest is read as `Valid`
/// reads it, but for the bound of an address, which `Valid` asks. Below
/// part 1 each byte of padding is `.Uninit` too: another holder keeps the
/// bytes. Past a stretch whose count is no number no byte has a place: a
/// byte of an integer there is a number, and below part 1 the type has no
/// padding there.
pub fn kept(
    kernel: &mut Kernel,
    cx: &Context,
    (ty, bytes, part): (&Value, &Value, &Value),
    facts: &[Value],
) -> Result<bool, Refusal> {
    let to_bytes = kernel.signature.builtins().to_bytes;
    let written = whnf_to(kernel, bytes, &[to_bytes])?;
    // A value with an empty cell in it may have the bytes of another.
    if let Some((_, [of, value])) = call_of(&written, &[to_bytes])
        && conv(kernel, cx.depth(), of, ty)?
        && filled_known(kernel, cx, ty, value, facts)?
    {
        return Ok(true);
    }
    // A part is below 1 unless it is 1 by conversion.
    let below = !conv(kernel, cx.depth(), part, &whole())?;
    let mut asked = Asked::default();
    if !leaves(kernel, cx, ty, 0, DEPTH, &mut asked)? {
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
    let mut covered = vec![false; size];
    for leaf in &asked.leaves {
        if !read.keeps(kernel, cx, leaf, &mut covered)? {
            return Ok(false);
        }
    }
    // A byte no leaf reads is padding. At part 1 it is forgotten; below it
    // it is `.Uninit`, and with a place.
    for (at, mark) in covered.iter().enumerate() {
        if below && !*mark && !matches!(read.cells.get(at), Some(Cell::Empty)) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `(T, bytes, part)` when `fact` is `Kept(T, bytes, part)`.
pub(crate) fn kept_of(
    kernel: &mut Kernel,
    fact: &Value,
) -> Result<Option<(Value, Value, Value)>, Refusal> {
    let Some(kept) = kernel.signature.builtins().kept else {
        return Ok(None);
    };
    let normal = whnf(kernel, fact)?;
    let ValueKind::Global(id, spine) = normal.kind() else {
        return Ok(None);
    };
    match spine.as_slice() {
        [Elim::App(args)] if *id == kept => match args.as_slice() {
            [ty, bytes, part] => Ok(Some((ty.clone(), bytes.clone(), part.clone()))),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// True when `cells` are the pieces of one address, in order.
fn one_address(kernel: &mut Kernel, cx: &Context, cells: &[Cell]) -> Result<bool, Refusal> {
    let Some(first) = cells.first() else {
        return Ok(false);
    };
    for (number, cell) in cells.iter().enumerate() {
        let same = match (first, cell) {
            (Cell::Piece(of, _, _), Cell::Piece(other, _, k)) => {
                usize::try_from(*k) == Ok(number) && conv(kernel, cx.depth(), of, other)?
            }
            (Cell::Held(item, at, _, _), Cell::Held(other, place, k, _)) => {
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

/// True when a `Ref` to `target` read from `cells`, the pieces of one
/// address, keeps the bound of a `Ref` (`lang.md` 2.10, 3.5): a cell of the
/// type at that address ends below `2^64`. With `of: Ref(U)` the address, it
/// does where the type is `U`, where the two sizes are numbers and the one
/// of the type is at most the one of `U`, and where 3.1 proves
/// `Lt(add(nat(address(of)), size(T)), pow2(64))` under `facts`. An address
/// that a value holds in a field and no term names has the first two only.
fn bounded(
    kernel: &mut Kernel,
    cx: &Context,
    facts: &[Value],
    target: &Target,
    cells: &[Cell],
) -> Result<bool, Refusal> {
    let (of, from, from_size) = match cells.first() {
        Some(Cell::Piece(of, points, _)) => {
            let size = size::layout_as_written(kernel, cx, points)?.map(|laid| laid.size);
            (Some(of), points.clone(), size)
        }
        Some(Cell::Held(_, _, _, points)) => (None, points.ty.clone(), points.size.clone()),
        _ => return Ok(false),
    };
    if let (Some(to), Some(from)) = (&target.size, &from_size)
        && to <= from
    {
        return Ok(true);
    }
    let Some(of) = of else {
        return Ok(false);
    };
    // A type under the fields of a record is no type of the goal's scope.
    let outer = target.depth == cx.depth();
    if outer && conv(kernel, cx.depth(), &target.ty, &from)? {
        return Ok(true);
    }
    let builtins = *kernel.signature.builtins();
    let (Some(address), Some(nat), Some(add), Some(le)) = (
        builtins.address,
        builtins.nat_of_u64,
        builtins.add,
        builtins.le,
    ) else {
        return Ok(false);
    };
    let global =
        |id: GlobalId, args: Vec<Value>| Value::new(ValueKind::Global(id, vec![Elim::App(args)]));
    let size = match (&target.size, builtins.size) {
        (Some(size), _) => Value::new(ValueKind::Nat(size.clone())),
        (None, Some(size)) if outer => global(size, vec![target.ty.clone()]),
        _ => return Ok(false),
    };
    let number = global(address, vec![from, of.clone()]);
    // `address` is a `u64`, and `nat` takes the width before it (`lang.md`
    // 2.11).
    let Some(width) = builtins.widths.last().copied().flatten() else {
        return Ok(false);
    };
    let width = Value::new(ValueKind::Ctor(width, Vec::new()));
    let number = global(nat, vec![width, number]);
    let end = global(add, vec![number, size]);
    // Below `2^64`: one more is at most it.
    let one = Value::new(ValueKind::Nat(BigUint::from(1u8)));
    let past = global(add, vec![end, one]);
    let limit = Value::new(ValueKind::Nat(BigUint::from(1u8) << 64u32));
    let goal = Value::new(ValueKind::TypeCon(le, vec![past, limit]));
    arith::decides_under(kernel, cx, facts, &goal)
}

/// How many bytes a tag is: one word (`lang.md` section 5).
const TAG: usize = 8;

/// The bytes of `item: of`, by the layout of `of` (`lang.md` 3.5): the
/// bytes of an integer and of a `Byte` are full, those of an address are
/// its eight pieces, and the padding is `.Uninit`. Where `item` computes to
/// a constructor of a type with a tag, the tag is the bytes of its number,
/// the fields are read by the layout of that constructor, and every other
/// byte is `.Uninit`. `None` when a byte of it is read by no rule.
fn bytes_of(
    kernel: &mut Kernel,
    cx: &Context,
    of: &Value,
    item: &Value,
    depth: u32,
) -> Result<Option<Vec<Cell>>, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = bytes_of_value(kernel, cx, of, item, depth);
    leave(kernel);
    found
}

fn bytes_of_value(
    kernel: &mut Kernel,
    cx: &Context,
    of: &Value,
    item: &Value,
    depth: u32,
) -> Result<Option<Vec<Cell>>, Refusal> {
    if depth == 0 {
        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
    }
    let depth = depth - 1;
    let Some(size) = size_of(kernel, cx, of)? else {
        return Ok(None);
    };
    let ty = whnf(kernel, of)?;
    let array = kernel.signature.builtins().array;
    let elem = match ty.kind() {
        ValueKind::Array(elem, _) => Some(elem.clone()),
        ValueKind::Global(id, spine) if Some(*id) == array => match spine.as_slice() {
            [Elim::App(args)] if args.len() == 2 => args.first().cloned(),
            _ => None,
        },
        _ => None,
    };
    // An array in hand is `n` values: its bytes are laid as those of values
    // of its type (`lang.md` 2.10, 3.5).
    let elem = match elem {
        Some(_) if crate::cells::in_hand(kernel, cx, item)? => None,
        elem => elem,
    };
    if let Some(elem) = elem {
        let Some(each) = size_of(kernel, cx, &elem)? else {
            return Ok(None);
        };
        let mut cells = Vec::with_capacity(size);
        if each > 0
            && !cells_of(
                kernel,
                cx,
                (&elem, each),
                item,
                (size, true),
                depth,
                &mut cells,
            )?
        {
            return Ok(None);
        }
        // The cells that are not written: nothing says they are full.
        cells.resize(size, Cell::Unknown);
        return Ok(Some(cells));
    }
    match ty.kind() {
        ValueKind::TupleTy(telescope, _) => {
            let written = whnf(kernel, item)?;
            let ValueKind::Tuple(values) = written.kind() else {
                return as_laid(kernel, cx, of, item, size);
            };
            let list = binders(kernel, telescope, Origin::CHECKER)?;
            if list.len() != values.len() {
                return as_laid(kernel, cx, of, item, size);
            }
            let mut types = Vec::with_capacity(list.len());
            for (at, binder) in list.iter().enumerate() {
                let before = values.get(..at).unwrap_or(&[]);
                types.push(eval::binder_type(kernel, telescope, binder, before)?);
            }
            let mut cells = vec![Cell::Empty; size];
            let read = fields(kernel, cx, &list, &types, values, 0, depth, &mut cells)?;
            Ok(read.then_some(cells))
        }
        ValueKind::TypeCon(id, args) => {
            let Some((params, ctors)) = constructors(kernel, *id, args)? else {
                return Ok(None);
            };
            let mut left = u32::MAX;
            let laid = match ctors.as_slice() {
                [] => return Ok(None),
                [_] => None,
                _ => match size::tagged(kernel, cx, &params, &ctors, DEPTH, &mut left)? {
                    Some(laid) => Some(laid),
                    None => return Ok(None),
                },
            };
            let written = whnf(kernel, item)?;
            let made = match written.kind() {
                ValueKind::Ctor(ctor, values) => ctors
                    .iter()
                    .position(|known| known == ctor)
                    .map(|number| (number, *ctor, values)),
                _ => None,
            };
            let list = match made {
                Some((_, ctor, _)) => size::ctor_fields(kernel, ctor)?,
                None => Vec::new(),
            };
            let Some((number, _, values)) =
                made.filter(|(_, _, values)| values.len() == params.len() + list.len())
            else {
                // A value that computes to no constructor: a record is read
                // as it is laid, the word of a one-word type is full, and
                // no rule reads the bytes of a type with a tag.
                return match laid {
                    None => as_laid(kernel, cx, of, item, size),
                    Some(laid) if laid.word.is_some() => Ok(Some(vec![Cell::Full; size])),
                    Some(_) => Ok(None),
                };
            };
            let values = values.get(params.len()..).unwrap_or(&[]);
            let env = Env::new().extend(&params);
            let mut types = Vec::with_capacity(list.len());
            for (at, binder) in list.iter().enumerate() {
                let before = values.get(..at).unwrap_or(&[]);
                types.push(eval(kernel, &env.extend(before), binder.ty)?);
            }
            let mut cells = vec![Cell::Empty; size];
            let start = match &laid {
                None => 0,
                // The constructor with no field is the number zero.
                Some(laid) if laid.word.is_some() => {
                    if laid.word != Some(number) {
                        return Ok(Some(vec![Cell::Number(0); size]));
                    }
                    0
                }
                Some(laid) => {
                    let Ok(start) = usize::try_from(&laid.fields_at) else {
                        return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
                    };
                    let tag = number.to_le_bytes();
                    for (cell, byte) in cells.iter_mut().zip(tag).take(TAG) {
                        *cell = Cell::Number(byte);
                    }
                    start
                }
            };
            let read = fields(kernel, cx, &list, &types, values, start, depth, &mut cells)?;
            Ok(read.then_some(cells))
        }
        _ => as_laid(kernel, cx, of, item, size),
    }
}

/// Adds to `cells` the bytes of the cells of an array, `list`, a list of
/// contents of the type `elem` of `each` bytes, up to `most` bytes
/// (`lang.md` 2.10, 3.5): a cell `.Init(x)` is the bytes of `x`, a cell
/// `.Uninit` is `each` empty bytes, and of a cell that is not written
/// nothing is known. It stops at the first part of the list that is not
/// written. `last` holds where nothing follows `list` in the array. False
/// when a byte of a cell is read by no rule.
fn cells_of(
    kernel: &mut Kernel,
    cx: &Context,
    (elem, each): (&Value, usize),
    list: &Value,
    (most, last): (usize, bool),
    depth: u32,
    cells: &mut Vec<Cell>,
) -> Result<bool, Refusal> {
    let builtins = *kernel.signature.builtins();
    let heads = [builtins.append, builtins.replicate, builtins.contents];
    let mut list = list.clone();
    while cells.len() < most {
        eval::step(kernel, Origin::CHECKER)?;
        let normal = match call_of(&list, &heads) {
            Some(_) => list.clone(),
            None => whnf_to(kernel, &list, &heads)?,
        };
        if let Some((id, args)) = call_of(&normal, &heads) {
            let id = Some(id);
            match args {
                [_, left, right] if id == builtins.append => {
                    let before = cells.len();
                    if !cells_of(kernel, cx, (elem, each), left, (most, false), depth, cells)? {
                        return Ok(false);
                    }
                    // A first part of no known length gives no place to
                    // the second.
                    let known = closed_length(kernel, left)?;
                    if known.is_none_or(|count| before + count * each != cells.len()) {
                        cells.resize(most, Cell::Unknown);
                        return Ok(true);
                    }
                    list = right.clone();
                    continue;
                }
                [_, count, item] if id == builtins.replicate => {
                    let Some(count) = closed_number(kernel, count)? else {
                        return Ok(true);
                    };
                    let count = usize::try_from(&count).unwrap_or(usize::MAX);
                    let Some(one) = cell_of(kernel, cx, elem, each, item, depth)? else {
                        return Ok(false);
                    };
                    for _ in 0..count {
                        if cells.len() >= most {
                            break;
                        }
                        cells.extend(one.iter().cloned());
                    }
                    return Ok(true);
                }
                // Every cell is full, of a value that is not named. Where
                // more of the list follows, nothing says how many they are,
                // so no cell from here on has a place (`lang.md` 3.5).
                [_, _] if id == builtins.contents => {
                    if !last {
                        return Ok(true);
                    }
                    let Some(one) = as_laid(kernel, cx, elem, &normal, each)? else {
                        return Ok(false);
                    };
                    let one: Vec<Cell> = one
                        .into_iter()
                        .map(|cell| match cell {
                            Cell::Piece(..) | Cell::Held(..) => Cell::Full,
                            other => other,
                        })
                        .collect();
                    while cells.len() < most {
                        cells.extend(one.iter().cloned());
                    }
                    return Ok(true);
                }
                _ => return Ok(true),
            }
        }
        match normal.kind() {
            ValueKind::Ctor(id, args) if Some(*id) == builtins.cons => {
                let [.., head, tail] = args.as_slice() else {
                    return Ok(true);
                };
                let Some(one) = cell_of(kernel, cx, elem, each, head, depth)? else {
                    return Ok(false);
                };
                cells.extend(one);
                list = tail.clone();
            }
            _ => return Ok(true),
        }
    }
    Ok(true)
}

/// How many entries a list has, where it is written to its end.
fn closed_length(kernel: &mut Kernel, list: &Value) -> Result<Option<usize>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let heads = [builtins.append, builtins.replicate];
    let mut list = list.clone();
    let mut count = 0usize;
    loop {
        eval::step(kernel, Origin::CHECKER)?;
        let normal = whnf_to(kernel, &list, &heads)?;
        if let Some((id, args)) = call_of(&normal, &heads) {
            return Ok(match args {
                [_, left, right] if Some(id) == builtins.append => {
                    match (closed_length(kernel, left)?, closed_length(kernel, right)?) {
                        (Some(left), Some(right)) => Some(count + left + right),
                        _ => None,
                    }
                }
                [_, times, _] if Some(id) == builtins.replicate => closed_number(kernel, times)?
                    .and_then(|times| usize::try_from(&times).ok())
                    .map(|times| count.saturating_add(times)),
                _ => None,
            });
        }
        match normal.kind() {
            ValueKind::Ctor(id, args) if Some(*id) == builtins.nil && args.len() <= 1 => {
                return Ok(Some(count));
            }
            ValueKind::Ctor(id, args) if Some(*id) == builtins.cons => {
                let [.., tail] = args.as_slice() else {
                    return Ok(None);
                };
                count += 1;
                list = tail.clone();
            }
            _ => return Ok(None),
        }
    }
}

/// The bytes of one cell of an array, a content of the type `elem`. `None`
/// when a byte of its value is read by no rule.
fn cell_of(
    kernel: &mut Kernel,
    cx: &Context,
    elem: &Value,
    each: usize,
    content: &Value,
    depth: u32,
) -> Result<Option<Vec<Cell>>, Refusal> {
    let builtins = *kernel.signature.builtins();
    let normal = whnf(kernel, content)?;
    match normal.kind() {
        ValueKind::Ctor(id, _) if Some(*id) == builtins.uninit => Ok(Some(vec![Cell::Empty; each])),
        ValueKind::Ctor(id, args) if Some(*id) == builtins.init => match args.as_slice() {
            [.., held] => bytes_of(kernel, cx, elem, held, depth),
            [] => Ok(Some(vec![Cell::Unknown; each])),
        },
        _ => Ok(Some(vec![Cell::Unknown; each])),
    }
}

/// The bytes of the fields `list`, of the types `types` and the values
/// `values`, written into `cells` from byte `base`: each field in the
/// program that has a size, at the offset the layout of section 5 gives it.
/// False when a byte of one is read by no rule.
#[allow(clippy::too_many_arguments)]
fn fields(
    kernel: &mut Kernel,
    cx: &Context,
    list: &[Binder],
    types: &[Value],
    values: &[Value],
    base: usize,
    depth: u32,
    cells: &mut [Cell],
) -> Result<bool, Refusal> {
    let mut inner = cx.clone();
    let mut end = BigUint::ZERO;
    for ((binder, field), value) in list.iter().zip(types).zip(values) {
        let erased = size::is_erased(kernel, &inner, binder, field)?;
        inner = inner.push(Local {
            ty: field.clone(),
            definition: None,
        });
        if erased || size::no_size(kernel, &inner, field, &[])? {
            continue;
        }
        let Some(held) = size::layout_as_written(kernel, cx, field)? else {
            return Ok(false);
        };
        let start = rounded_up(&end, &held.align);
        let Ok(offset) = usize::try_from(&start) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        };
        let Some(read) = bytes_of(kernel, cx, field, value, depth)? else {
            return Ok(false);
        };
        let from = base.saturating_add(offset);
        let Some(into) = cells.get_mut(from..from.saturating_add(read.len())) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        into.clone_from_slice(&read);
        end = start + held.size;
    }
    Ok(true)
}

/// The bytes of `item: of` where `item` is not taken apart: each leaf of
/// the type gives its bytes at its place. The bytes of an address are
/// named by the value and the offset of the field that holds it.
fn as_laid(
    kernel: &mut Kernel,
    cx: &Context,
    of: &Value,
    item: &Value,
    size: usize,
) -> Result<Option<Vec<Cell>>, Refusal> {
    // A value in hand holds no empty cell: an array in it is laid as the
    // values it is.
    let mut held = Asked {
        laid: true,
        hand: crate::cells::in_hand(kernel, cx, item)?,
        ..Asked::default()
    };
    if !leaves(kernel, cx, of, 0, DEPTH, &mut held)? {
        return Ok(None);
    }
    // A value that is an address is the address its pieces are of.
    let whole = matches!(
        held.leaves.as_slice(),
        [Leaf { at: 0, size: all, ask: Ask::Address(_) }] if *all == size
    ) && is_ref(kernel, of)?;
    let mut cells = vec![Cell::Empty; size];
    for leaf in &held.leaves {
        for number in 0..leaf.size {
            let Some(cell) = cells.get_mut(leaf.at + number) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            *cell = match &leaf.ask {
                // The bytes of an integer are numbers.
                Ask::Full { integer: true } => Cell::Numeral,
                Ask::Full { integer: false } | Ask::Word { .. } => Cell::Full,
                Ask::Cells => Cell::Unknown,
                Ask::Address(points) if whole => Cell::Piece(
                    item.clone(),
                    points.ty.clone(),
                    u32::try_from(number).unwrap_or(u32::MAX),
                ),
                Ask::Address(points) => Cell::Held(
                    item.clone(),
                    leaf.at,
                    u32::try_from(number).unwrap_or(u32::MAX),
                    points.clone(),
                ),
                Ask::Tag(_) => return Ok(None),
            };
        }
    }
    Ok(Some(cells))
}

/// True when `ty` computes to a `Ref`, and to no type that holds one.
fn is_ref(kernel: &mut Kernel, ty: &Value) -> Result<bool, Refusal> {
    let ref_type = kernel.signature.builtins().ref_type;
    let normal = whnf(kernel, ty)?;
    Ok(match normal.kind() {
        ValueKind::Global(id, spine) => {
            Some(*id) == ref_type
                && matches!(spine.as_slice(), [Elim::App(args)] if args.len() == 1)
        }
        _ => false,
    })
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

/// What a `Byte` is: `piece(of, k)` at a closed `k`, `number(n)`, or a byte
/// that is full and neither known here.
fn byte(kernel: &mut Kernel, value: &Value) -> Result<Cell, Refusal> {
    let piece = kernel.signature.builtins().byte_piece;
    let normal = whnf(kernel, value)?;
    if let Some((_, [points, of, k])) = call_of(&normal, &[piece])
        && let Some(k) = closed_number(kernel, k)?
        && let Ok(k) = u32::try_from(&k)
    {
        return Ok(Cell::Piece(of.clone(), points.clone(), k));
    }
    let number = kernel.signature.builtins().byte_number;
    if let Some((_, [n])) = call_of(&normal, &[number]) {
        // A number not known is a number still: `Kept` takes it at an
        // integer, and a tag does not (`lang.md` 3.5).
        return Ok(match integers::literal(kernel, n)? {
            Some((_, bits)) => u8::try_from(bits).map_or(Cell::Full, Cell::Number),
            None => Cell::Numeral,
        });
    }
    Ok(Cell::Full)
}
