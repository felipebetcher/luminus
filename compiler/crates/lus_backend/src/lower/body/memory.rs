//! Memory in the body of a function: the cells of locals, the addresses of
//! fields and the array literals (`lang.md` 2.10 and 5).
//!
//! **An address is a value** (`lang.md` 2.10 and 5). The cell of a local
//! with an address is a slot of the frame, and what the binding names is its
//! address: the access to it and its frame mark are tokens. The address of a
//! field is the address of its record plus a constant offset, and so is the
//! address of a field of a constructor in a cell. The end of a
//! cell, the cut of an access by field and its mend take tokens and give
//! tokens, so they are nothing. A read and a write through an address are
//! calls of the library, lowered with the other instructions of the table
//! (`externs.rs`), where a field is a `FieldAddr` and an index an `ElemAddr`.
//!
//! **A binder in a cell.** A binder that its function gives back in place
//! lives in the cell the caller handed over, and every mention of it reads
//! the cell (`lang.md` 5). Any other local is its leaves, in registers.
//!
//! **Arrays.** `[a, b]` is its elements' leaves in order, and `[e; n]` its
//! element's leaves `n` times.
//!
//! **Held arrays** (`lang.md` 5). An array of more leaves than a value
//! lists is held in memory, and its value is the address of a block of the
//! frame that holds it. Reading one out of a cell is a new slot and a
//! `memcpy` into it, and writing one into a cell a `memcpy` from its block.
//! `[e; n]` as a value is a new slot that the loop or `memset` of a write
//! fills. Nothing writes into such a block after the instruction that makes
//! it: a value is never changed, and a parameter is a value. So two values
//! may share a block, and a block is copied only into a cell. A type of
//! several constructors that holds one is held whole: its block holds the
//! tag and the fields as its variant in memory lays them out, and a field
//! is read from the block, a held array where it lies. So is one that needs
//! no tag, whose block holds the fields of its constructor at offset 0 and
//! nothing else: no byte tells the constructor, which only an index does.
//! A field of a value held whole that is `[e; n]` is filled where it lies
//! in the block, by the loop or `memset` of a write.
//!
//! **Erased memory.** A content and a fact have class `ghost`, so no runtime
//! position holds one, and they lower to nothing.

use lus_kernel::eval::whnf;
use lus_kernel::forms::is_some_type;

use super::super::judge::{Context, Elim, Judge, Judged, Value, ValueKind};
use lus_term::error::MAX_DEPTH;
use lus_term::ids::{CtorId, FormId, Lvl, Origin, TermId};
use lus_term::integer::Width;
use lus_term::library::Known;
use lus_term::term::{Form, Term};

use super::super::erase::opened_fields;
use super::super::leaves::Leaves;
use super::super::{LowerError, NoLayout};
use super::Reads;
use super::{Lowering, Tail, Walk, count, internal};
use crate::layout::{Layouts, Target};
use crate::lower::externs::Fill;
use crate::rir::{
    BlockId, CArg, Compare, End, IntOp, Lay, LayoutId, MOST_LEAVES, Op, Ty, ValueId, VariantId,
    Wrap,
};

/// How many elements `[e; n]` has above which a write of it into a cell is
/// a loop of stores, and not one store of each leaf. Below it the stores in
/// a row are what the loop would unroll to.
const LOOP_FROM: u64 = 16;

/// `[e; n]` kept as its element, so that a write of it into a cell is a loop
/// of `n` stores of `e`, or `memset` where the bytes of `e` are one
/// (`lang.md` 5). Its value may hold more leaves than a value holds.
#[derive(Clone, Debug)]
pub(super) struct Repeat {
    /// The leaves of `e`, computed once.
    item: Vec<ValueId>,
    /// The type of an element.
    elem: Value,
    /// `n`.
    times: u64,
    /// The byte every byte of `e` is, when `e` is such a literal.
    byte: Option<u8>,
}

impl Repeat {
    /// The leaves of the whole value, when it holds no more than a value
    /// lists: `e` `n` times. Past that the array is held in memory.
    pub(super) fn leaves(&self) -> Option<Vec<ValueId>> {
        if self.item.is_empty() {
            return Some(Vec::new());
        }
        let total = u64::try_from(self.item.len())
            .ok()?
            .checked_mul(self.times)
            .filter(|total| *total <= MOST_LEAVES)?;
        let mut out = Vec::with_capacity(usize::try_from(total).ok()?);
        for _ in 0..self.times {
            out.extend_from_slice(&self.item);
        }
        Some(out)
    }

    /// The leaves of the whole value however many they are, as static data
    /// holds them: `e` `n` times.
    pub(super) fn every_leaf(&self) -> Vec<ValueId> {
        let mut out = Vec::new();
        for _ in 0..self.times {
            out.extend_from_slice(&self.item);
        }
        out
    }

    /// True when the write of it is `memset`.
    pub(super) fn is_bytes(&self) -> bool {
        self.byte.is_some()
    }

    /// How many leaves its value has: those of `e`, `n` times.
    pub(super) fn len(&self) -> u64 {
        u64::try_from(self.item.len())
            .unwrap_or(u64::MAX)
            .saturating_mul(self.times)
    }
}

/// A field of a value held whole in memory, lowered (`lang.md` 5).
#[derive(Clone, Debug)]
pub(super) enum Part {
    /// Its leaves.
    Leaves(Vec<ValueId>),
    /// `[e; n]` of at least one leaf and no more than a value lists, filled
    /// where the field lies in the block by the loop or `memset` of a write.
    Repeat(Repeat),
}

impl Part {
    /// How many leaves the field has.
    pub(super) fn len(&self) -> usize {
        match self {
            Part::Leaves(leaves) => leaves.len(),
            Part::Repeat(repeat) => usize::try_from(repeat.len()).unwrap_or(usize::MAX),
        }
    }
}

/// The leaves of each field in order, as a value lists them.
pub(super) fn flat(parts: Vec<Part>, origin: Origin) -> Result<Vec<ValueId>, LowerError> {
    let mut out = Vec::new();
    for part in parts {
        match part {
            Part::Leaves(leaves) => out.extend(leaves),
            Part::Repeat(repeat) => out.extend(
                repeat
                    .leaves()
                    .ok_or_else(|| internal(origin, "a field of more leaves than a value lists"))?,
            ),
        }
    }
    Ok(out)
}

/// Where the leaves of a value held whole lie in its block (`lang.md` 5).
#[derive(Clone, Copy, Debug)]
pub(super) enum Block<'a> {
    /// A record laid out as this struct: the path of each leaf of its
    /// fields from the start of the block.
    Record(LayoutId, &'a LeafPaths),
    /// A constructor of a type of several: the place of each leaf in bytes
    /// from the start of the block, its scalar and the layout of what a held
    /// leaf is the address of; and whether a leaf may lie below its own
    /// alignment.
    Ctor(&'a [(u64, Ty, Option<Lay>)], bool),
}

impl Block<'_> {
    /// How many leaves the block holds.
    pub(super) fn len(&self) -> usize {
        match self {
            Block::Record(_, paths) => paths.len(),
            Block::Ctor(places, _) => places.len(),
        }
    }
}

/// What a `match` takes apart: the leaves of the fields, or the block of a
/// value held whole, where they lie (`lang.md` 5).
#[derive(Clone, Debug)]
pub(super) enum Fields<'a> {
    /// The leaves of every field, in order.
    Leaves(Vec<ValueId>),
    /// The block at this address, laid out so.
    InBlock(ValueId, Block<'a>),
}

impl Fields<'_> {
    /// How many leaves the fields have together.
    pub(super) fn len(&self) -> usize {
        match self {
            Fields::Leaves(leaves) => leaves.len(),
            Fields::InBlock(_, block) => block.len(),
        }
    }
}

/// Where the cell of a field of a constructor sits in the cell of its type
/// (`lang.md` 2.10).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ArmPlace {
    /// A field of the struct of a type laid out as one constructor.
    Field(LayoutId, u32),
    /// That many bytes from the start of the cell.
    Byte(u64),
}

/// One step from the address of what a cell holds to one of its leaves.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(in crate::lower) enum Access {
    /// A field of a struct.
    Field(LayoutId, u32),
    /// An element of an array, at a closed index.
    Elem(Lay, u64),
    /// What is below is at alignment 1: the address does not move, and a
    /// load or a store of a leaf below it says so (`lang.md` 2.10).
    Unaligned,
    /// The array of this layout here is held in memory: the leaf is the
    /// address of a block that holds it, and it is moved by `memcpy`
    /// (`lang.md` 5). It is the last step of a path.
    Held(Lay),
}

/// The layout of the array a leaf at the end of this path is the address
/// of, when it is the address of a held array.
pub(in crate::lower) fn held_at(path: &[Access]) -> Option<&Lay> {
    match path.last() {
        Some(Access::Held(lay)) => Some(lay),
        _ => None,
    }
}

/// True when a value of what one of these paths reaches holds the address
/// of a held array.
pub(in crate::lower) fn holds_held(paths: &LeafPaths) -> bool {
    paths.iter().any(|(path, _)| held_at(path).is_some())
}

/// True when a leaf at the end of this path is at alignment 1: its cell,
/// or one that holds it, is marked so.
pub(in crate::lower) fn is_unaligned(path: &[Access]) -> bool {
    path.contains(&Access::Unaligned)
}

/// The error of a field path through a record at alignment 1, which no
/// checked program writes: `Unaligned(T)` is a declared type, and a path
/// goes through a record.
pub(in crate::lower) fn unaligned_record(origin: Origin) -> LowerError {
    internal(origin, "a field path through a record at alignment 1")
}

/// Where each leaf of a value sits in a cell in memory, in the order of the
/// leaves.
pub(in crate::lower) type LeafPaths = Vec<(Vec<Access>, Ty)>;

/// The cell of a binder: what it holds, and where each of its leaves sits.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct SlotPlan {
    pub(super) lay: Lay,
    pub(super) paths: LeafPaths,
}

/// How many elements `[e; n]` has.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Count {
    /// A closed number.
    Closed(u64),
    /// A number the program computes.
    Runs,
}

impl<'r> Lowering<'_, 'r> {
    // ---- a binder in a cell ---------------------------------------------------

    /// The leaves of a binder that lives in a cell: a load of each.
    pub(super) fn read_slot(
        &mut self,
        w: &mut Walk<'_>,
        level: Lvl,
        origin: Origin,
    ) -> Result<Option<Vec<ValueId>>, LowerError> {
        let Some((address, paths)) = w.slots.get(&level.0).cloned() else {
            return Ok(None);
        };
        self.ready_copy(w, &paths, origin)?;
        load_all(w, address, &paths, origin).map(Some)
    }

    /// Writes each new value of a held array into the slot it follows in
    /// (`lang.md` 5): a state of a loop, or a binder of a function that a
    /// jump to it hands on. A value that is its slot already is left. One
    /// write is a `memmove`, since the value may be the slot by a way the
    /// walk does not see; several go through a new slot each first, since
    /// one may read a slot another writes, as two states that swap do.
    pub(super) fn write_in_place(
        &mut self,
        w: &mut Walk<'_>,
        mut writes: Vec<(ValueId, ValueId, Lay)>,
        origin: Origin,
    ) -> Result<(), LowerError> {
        writes.retain(|(slot, value, _)| slot != value);
        match writes.as_slice() {
            [] => Ok(()),
            [(slot, value, lay)] => {
                if w.moves.is_none() {
                    w.moves = Some(self.externs.memmove(w.leaves, origin, self.current)?);
                }
                let memmove = w
                    .moves
                    .ok_or_else(|| internal(origin, "a held array moved with no `memmove`"))?;
                let size = one_of(w.one(Op::SizeOf(lay.clone()), origin)?, origin)?;
                w.op(
                    Op::CallSymbol {
                        symbol: memmove,
                        args: vec![CArg::Leaf(*slot), CArg::Leaf(*value), CArg::Leaf(size)],
                    },
                    origin,
                )?;
                Ok(())
            }
            _ => {
                if w.copy.is_none() {
                    w.copy = Some(self.externs.memcpy(w.leaves, origin, self.current)?);
                }
                let mut kept = Vec::with_capacity(writes.len());
                for (slot, value, lay) in &writes {
                    let between = one_of(w.one(Op::Slot(lay.clone()), origin)?, origin)?;
                    copy_held(w, between, *value, lay, origin)?;
                    kept.push((*slot, between, lay));
                }
                for (slot, between, lay) in kept {
                    copy_held(w, slot, between, lay, origin)?;
                }
                Ok(())
            }
        }
    }

    /// Declares `memcpy` for the function when a value at these paths holds
    /// an array held in memory, which is moved by it (`lang.md` 5).
    pub(super) fn ready_copy(
        &mut self,
        w: &mut Walk<'_>,
        paths: &LeafPaths,
        origin: Origin,
    ) -> Result<(), LowerError> {
        if w.copy.is_none() && holds_held(paths) {
            w.copy = Some(self.externs.memcpy(w.leaves, origin, self.current)?);
        }
        Ok(())
    }

    // ---- the built-in forms of memory ----------------------------------------

    /// A built-in form of memory (`lang.md` 2.10 and 5): the cell of a local
    /// is a slot of the frame, the address of a field an offset, and every
    /// other form is a token or a fact, which is nothing.
    pub(super) fn form(
        &mut self,
        w: &mut Walk<'_>,
        id: FormId,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let form = self
            .cx
            .store()
            .form(id)
            .ok_or_else(|| internal(origin, "a form the store does not hold"))?;
        let leaves = match form {
            // What the cell gives is its address, its access and its frame
            // mark, and only the address is in the program: the slot.
            Form::Cell(ty) => match self
                .value_here(ty, origin)
                .and_then(|value| self.cell_lay(w.leaves, &value, origin))
            {
                Ok(lay) => w.one(Op::Slot(lay), origin)?,
                // An array whose length runs, `alloca` of `memory.lus`: a
                // variable-length array where the cell stands, which its
                // block frees where control leaves it, each turn of a loop
                // included (`lang.md` 4.2 and 5).
                Err(LowerError::NoLayout {
                    why: NoLayout::LengthRuns(_),
                    ..
                }) => self.cell_of_length(w, ty, origin, rec)?,
                Err(error) => return Err(error),
            },
            // A view is the address it views: the access beside it is erased
            // (`lang.md` 2.10). So is an address at the full type, with its
            // values.
            Form::View(at, _) | Form::At(at, _) => return self.lower(w, at, tail, rec),
            Form::Field(at, field, _) => {
                let found = self.field_in(w.leaves, at, field, origin)?;
                let base = self.lower(w, at, Tail::No, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                match found {
                    Some((of, field)) => w.one(
                        Op::FieldAddr {
                            base: one_of(base, origin)?,
                            of,
                            field,
                        },
                        origin,
                    )?,
                    // A record of one leaf has no struct: its one field is
                    // at the address of the record.
                    None => vec![one_of(base, origin)?],
                }
            }
            // The field of a constructor in a cell is at a constant offset
            // from the cell, as the field of a record is (`lang.md` 2.10
            // and 5).
            Form::Arm(at, ctor, field) => {
                let found = self.arm_in(w.leaves, at, ctor, field, origin)?;
                let base = self.lower(w, at, Tail::No, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                let base = one_of(base, origin)?;
                match found {
                    ArmPlace::Field(of, field) => {
                        w.one(Op::FieldAddr { base, of, field }, origin)?
                    }
                    ArmPlace::Byte(0) => vec![base],
                    ArmPlace::Byte(offset) => vec![at_byte(w, base, offset, origin)?],
                }
            }
            // The address of a constant is the address of a data symbol
            // that holds its value, read-only (`lang.md` 2.15 and 5).
            Form::ConstantRef(global) => {
                let data = self.constant_data(w.leaves, global, origin, rec)?;
                w.one(Op::ConstData(data), origin)?
            }
            // The fact that holds of that address has no bytes.
            Form::ConstantFrozen(_) => Vec::new(),
            Form::ValueRef(ty, value) => {
                let data = self.value_data(w.leaves, (ty, value), origin, rec)?;
                w.one(Op::ConstData(data), origin)?
            }
            Form::ValueFrozen(..) => Vec::new(),
            // Every part of these is a token, and so is what they give.
            Form::End(..) | Form::Cut(_) | Form::Mend(..) | Form::Empty(..) => Vec::new(),
            // The record whose field is at an address: that address less the
            // offset of the field, one subtraction (`lang.md` 2.10 and 5).
            Form::Outer(at, field, _) => {
                let offset = self.offset_of_field(w.leaves, field, origin)?;
                let base = self.lower(w, at, Tail::No, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                let base = one_of(base, origin)?;
                match offset {
                    0 => vec![base],
                    offset => vec![at_byte(w, base, offset.wrapping_neg(), origin)?],
                }
            }
            // The start of a constructor stores its tag and nothing else; it
            // gives tokens (`lang.md` 2.10).
            Form::Begin(at, _, ctor) => {
                self.begin(w, at, ctor, origin, rec)?;
                Vec::new()
            }
            // A part, the type of a frame mark, the bytes of a literal in an
            // erased position and the fact that holds of it have no bytes.
            Form::Frame(_) | Form::Bytes(_) | Form::Frozen(_) => Vec::new(),
            // A list with the proof of its length stands in an erased
            // position only (`lang.md` 2.10), and has no bytes.
            Form::Sized(..) => Vec::new(),
        };
        self.finish_value(w, tail, leaves, origin)
    }

    /// `at_cell(T, n, at, i)` with `at` an address inside static memory and
    /// `i` a number: the address of that element, an offset the optimizer
    /// folds onto the symbol.
    pub(super) fn static_element(
        &mut self,
        w: &mut Walk<'_>,
        args: lus_term::term::Range<TermId>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let &[ty, _, at, index] = self.cx.store().terms(args) else {
            return Err(internal(origin, "an element address with other arguments"));
        };
        let index = match self.cx.store().term(index) {
            Some(Term::Nat(id)) => self
                .cx
                .store()
                .nat(id)
                .and_then(|number| u64::try_from(number).ok()),
            _ => None,
        }
        .ok_or_else(|| internal(origin, "an element address at no machine number"))?;
        let ty = self.value_here(ty, origin)?;
        let lay = self.cell_lay(w.leaves, &ty, origin)?;
        let base = self.lower(w, at, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let base = one_of(base, origin)?;
        let index = one_of(w.one(Op::ConstI64(index), origin)?, origin)?;
        // Nothing proves the element inside the array: an address past it is
        // one no access is at.
        let leaves = w.one(
            Op::ElemAddr {
                base,
                of: lay,
                index,
                in_bounds: false,
            },
            origin,
        )?;
        self.finish_value(w, tail, leaves, origin)
    }

    /// The value `at_offset(T, n, at, from, count)` with `at` an address
    /// inside static memory and `from` a number, as [`Self::static_element`]
    /// lowers `at_cell` written: the address of element `from`, a constant
    /// offset the optimizer folds onto the symbol (`lang.md` 2.15).
    pub(super) fn static_offset(
        &mut self,
        w: &mut Walk<'_>,
        global: lus_term::ids::GlobalId,
        args: &[Value],
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let [ty, _, at, from, _] = args else {
            return Err(internal(origin, "an offset address with other arguments"));
        };
        let from = whnf(self.cx, from).at(origin)?;
        let index = match from.kind() {
            ValueKind::Nat(number) => u64::try_from(number).ok(),
            _ => None,
        }
        .ok_or_else(|| internal(origin, "an offset address at no machine number"))?;
        let (pi, _) = self.global_pi(global, origin)?;
        let pi = pi.ok_or_else(|| internal(origin, "an offset address of no function"))?;
        let list = lus_kernel::eval::binders(self.cx, &pi, origin).at(origin)?;
        let binder = list
            .get(2)
            .ok_or_else(|| internal(origin, "an offset address of no address"))?;
        let earlier = args.get(..2).unwrap_or(&[]);
        let at_ty = lus_kernel::eval::binder_type(self.cx, &pi, binder, earlier).at(origin)?;
        let lay = self.cell_lay(w.leaves, ty, origin)?;
        let base = self.lower_value(w, at, &at_ty, origin, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let base = one_of(base, origin)?;
        let index = one_of(w.one(Op::ConstI64(index), origin)?, origin)?;
        // Nothing proves the element inside the array: an address past it is
        // one no access is at.
        let leaves = w.one(
            Op::ElemAddr {
                base,
                of: lay,
                index,
                in_bounds: false,
            },
            origin,
        )?;
        self.finish_value(w, tail, leaves, origin)
    }

    /// The value `FieldAt(at, field)`: the address of a field inside static
    /// data, a constant offset on the address of its record (`lang.md`
    /// 2.15), as [`Self::form`] lowers the address of a field written.
    pub(super) fn static_field(
        &mut self,
        w: &mut Walk<'_>,
        at: &Value,
        field: u32,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let (record, _) = self.address_pointee(at, origin, rec)?;
        let pointer = self
            .cx
            .signature()
            .builtins()
            .global(Known::MemoryPointer)
            .ok_or_else(|| internal(origin, "no `Pointer` in the library"))?;
        let at_ty = Value::new(ValueKind::Global(
            pointer,
            vec![Elim::App(vec![record].into())].into(),
            None,
        ));
        let found = self.field_at_pointer(w.leaves, &at_ty, field, origin)?;
        let base = self.lower_value(w, at, &at_ty, origin, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let leaves = match found {
            Some((of, field)) => w.one(
                Op::FieldAddr {
                    base: one_of(base, origin)?,
                    of,
                    field,
                },
                origin,
            )?,
            None => base,
        };
        self.finish_value(w, tail, leaves, origin)
    }

    /// The type and the closed value of what an address inside static data
    /// points to: the value a `ValueAt` holds, the value of a constant, or
    /// a field of one of them.
    fn address_pointee(
        &mut self,
        at: &Value,
        origin: Origin,
        rec: u32,
    ) -> Result<(Value, Value), LowerError> {
        if rec >= MAX_DEPTH {
            return Err(LowerError::TooDeep { origin });
        }
        let at = whnf(self.cx, at).at(origin)?;
        match at.kind() {
            ValueKind::ValueAt(ty, held) => Ok((ty.clone(), held.clone())),
            ValueKind::ConstantAt(global) => {
                let decl = *self
                    .cx
                    .signature()
                    .global(*global)
                    .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
                let ty = self.eval_closed(decl.ty, origin)?;
                let held = Value::new(ValueKind::Global(*global, Vec::new().into(), None));
                Ok((ty, held))
            }
            ValueKind::FieldAt(record, field) => {
                let (ty, held) = self.address_pointee(record, origin, rec.saturating_add(1))?;
                self.held_field(&ty, &held, *field, origin)
            }
            _ => Err(internal(
                origin,
                "an address inside static data of no known place",
            )),
        }
    }

    /// The type and the value of field `field` of the closed value `held`
    /// of type `ty`: a field of a tuple or of the one constructor of a
    /// record, through the value of a some-type (`lang.md` 2.3, 2.10).
    fn held_field(
        &mut self,
        ty: &Value,
        held: &Value,
        field: u32,
        origin: Origin,
    ) -> Result<(Value, Value), LowerError> {
        let (mut ty, mut held) = (ty.clone(), held.clone());
        for _ in 0..MAX_DEPTH {
            let forced = whnf(self.cx, &ty).at(origin)?;
            let value = whnf(self.cx, &held).at(origin)?;
            let number = usize::try_from(field).unwrap_or(usize::MAX);
            match (forced.kind(), value.kind()) {
                (ValueKind::TupleTy(telescope, _), ValueKind::Tuple(values)) => {
                    let values = values.as_slice().to_vec();
                    let list = lus_kernel::eval::binders(self.cx, telescope, origin).at(origin)?;
                    let some = is_some_type(self.cx, telescope).at(origin)?;
                    // The value of a some-type holds the fields read.
                    let at = if some {
                        list.len().saturating_sub(1)
                    } else {
                        number
                    };
                    let (Some(binder), Some(found)) = (list.get(at), values.get(at)) else {
                        return Err(internal(origin, "a field past its tuple"));
                    };
                    let earlier = values.get(..at).unwrap_or(&[]);
                    let field_ty =
                        lus_kernel::eval::binder_type(self.cx, telescope, binder, earlier)
                            .at(origin)?;
                    if !some {
                        return Ok((field_ty, found.clone()));
                    }
                    (ty, held) = (field_ty, found.clone());
                }
                (ValueKind::TypeCon(_, type_args, ..), ValueKind::Ctor(ctor, args, ..)) => {
                    let arity = self.ctor_arity(*ctor, origin)?;
                    let telescope =
                        lus_kernel::typing::ctor_telescope(self.cx, *ctor).ok_or_else(|| {
                            internal(origin, "a constructor the signature does not hold")
                        })?;
                    let list = lus_kernel::eval::binders(self.cx, &telescope, origin).at(origin)?;
                    let count = list.len().saturating_sub(arity);
                    let args = args.as_slice();
                    let fields = args.get(args.len().saturating_sub(count)..).unwrap_or(&[]);
                    let mut earlier: Vec<Value> =
                        type_args.as_slice().iter().take(arity).cloned().collect();
                    earlier.extend(fields.iter().take(number).cloned());
                    let (Some(binder), Some(found)) =
                        (list.get(arity.saturating_add(number)), fields.get(number))
                    else {
                        return Err(internal(origin, "a field past its constructor"));
                    };
                    let field_ty =
                        lus_kernel::eval::binder_type(self.cx, &telescope, binder, &earlier)
                            .at(origin)?;
                    return Ok((field_ty, found.clone()));
                }
                _ => return Err(internal(origin, "a field of a value of no record")),
            }
        }
        Err(LowerError::TooDeep { origin })
    }

    /// What the slot of a local with an address holds: the layout of its
    /// type. A cell of a type of no size takes no byte, and has an address
    /// all the same.
    fn cell_lay(
        &mut self,
        leaves: &mut Leaves,
        ty: &Value,
        origin: Origin,
    ) -> Result<Lay, LowerError> {
        let cx = self.scope.cx().clone();
        let ty = self.close_erased(&cx, ty)?;
        match self.lay_here(leaves, &cx, &ty, origin) {
            Ok(lay) => Ok(lay),
            Err(LowerError::NoLayout {
                why: NoLayout::NoSize,
                ..
            }) => Ok(Lay::array(Lay::Leaf(Ty::I64), 0)),
            Err(error) => Err(error),
        }
    }

    /// The cell of a local `Array(T, natural(count))` whose `count` runs: an
    /// `alloca` of `count` cells of `T`. The count is the `u64` that the
    /// length is the number of, lowered where the cell stands.
    fn cell_of_length(
        &mut self,
        w: &mut Walk<'_>,
        ty: TermId,
        origin: Origin,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let runs = || internal(origin, "a cell whose length runs and is no `nat` of a word");
        let store = self.cx.store();
        let Some(Term::Array(elem, length)) = store.term(ty) else {
            return Err(runs());
        };
        let count = match store.term(length) {
            Some(Term::App(_, args)) => store.terms(args).last().copied().ok_or_else(runs)?,
            _ => return Err(runs()),
        };
        let elem = self.value_here(elem, origin)?;
        let of = self.cell_lay(w.leaves, &elem, origin)?;
        let count = self.lower(w, count, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let count = one_of(count, origin)?;
        w.one(Op::Alloca { of, count }, origin)
    }

    /// Where the cell of a field sits in the record the address `at` points
    /// to: the struct and the number of the field in it, or `None` when the
    /// record is one leaf, or the field has no byte, and the field is at the
    /// address itself.
    fn field_in(
        &mut self,
        leaves: &mut Leaves,
        at: TermId,
        field: u32,
        origin: Origin,
    ) -> Result<Option<(LayoutId, u32)>, LowerError> {
        let ty = self.type_here(at, origin)?;
        self.field_at_pointer(leaves, &ty, field, origin)
    }

    /// Where the cell of a field sits in the record an address of type `ty`
    /// points to, as [`Self::field_in`] reads it.
    fn field_at_pointer(
        &mut self,
        leaves: &mut Leaves,
        ty: &Value,
        field: u32,
        origin: Origin,
    ) -> Result<Option<(LayoutId, u32)>, LowerError> {
        let ty = whnf(self.cx, ty).at(origin)?;
        let mut record = ref_pointee(self.cx, &ty)
            .ok_or_else(|| internal(origin, "the address of a field of what is no address"))?;
        let mut cx = self.scope.cx().clone();
        // A cell of a value with parameters of its type left out is the cell
        // of that value: its fields are those of the type of the value
        // (`lang.md` 2.10). The parameters are erased, so a variable stands
        // for each. What tells such a type is the name of its value,
        // `self` (`lang.md` 2.3): a tuple type written with erased fields
        // before its last, `(k: ghost u64, v: Point)`, is a record, and its
        // fields are its own.
        for _ in 0..MAX_DEPTH {
            let forced = whnf(self.cx, &record).at(origin)?;
            let ValueKind::TupleTy(telescope, _) = forced.kind() else {
                break;
            };
            if !is_some_type(self.cx, telescope).at(origin)? {
                break;
            }
            let (fields, inner) = opened_fields(self.cx, &cx, telescope)?;
            let Some(last) = fields.last() else {
                break;
            };
            record = last.ty.clone();
            cx = inner;
        }
        let record = self.close_erased(&cx, &record)?;
        match self.lay_here(leaves, &cx, &record, origin)? {
            // A field of no byte, an empty record, has no place in the
            // struct: nothing is loaded or stored there, and its address is
            // that of the record (`lang.md` section 5).
            Lay::Struct(of) => Ok(leaves
                .field_index(self.cx, self.names, &cx, &record, field)
                .map_err(|error| self.leaf_error(error, origin, &cx, &record))?
                .map(|index| (of, index))),
            Lay::Leaf(_) | Lay::Bounded { .. } | Lay::Array { .. } => Ok(None),
            Lay::Unaligned(_) => Err(unaligned_record(origin)),
        }
    }

    /// Where the cell of field `field` of the constructor `ctor` sits in the
    /// cell of a type of several constructors the address `at` points to
    /// (`lang.md` 2.10). The offsets are those of the backend's own layout
    /// of that type, the one the checker's is compared with (`lang.md` 5):
    /// where the records of the constructors start, after the tag or at 0
    /// with none, plus where the field sits in the record of `ctor`. A type
    /// laid out as the one constructor it builds is that record, and its
    /// field is found as the field of a record is.
    fn arm_in(
        &mut self,
        leaves: &mut Leaves,
        at: TermId,
        ctor: CtorId,
        field: u32,
        origin: Origin,
    ) -> Result<ArmPlace, LowerError> {
        let ty = self.type_here(at, origin)?;
        let cell = ref_pointee(self.cx, &ty).ok_or_else(|| {
            internal(
                origin,
                "the address of a field of a constructor of what is no address",
            )
        })?;
        let cx = self.scope.cx().clone();
        let cell = self.close_erased(&cx, &cell)?;
        let found = leaves
            .ctor_field_index(self.cx, self.names, &cx, &cell, ctor, field)
            .map_err(|error| self.leaf_error(error, origin, &cx, &cell))?;
        let Some((number, index)) = found else {
            return Ok(match self.field_in(leaves, at, field, origin)? {
                Some((of, field)) => ArmPlace::Field(of, field),
                None => ArmPlace::Byte(0),
            });
        };
        let Lay::Leaf(Ty::Variant(variant)) = self.lay_here(leaves, &cx, &cell, origin)? else {
            return Err(internal(
                origin,
                "a cell of several constructors that holds no variant",
            ));
        };
        // A field of no byte has no place in the record of its constructor:
        // its address is where that record starts.
        crate::layout::arm_offset(
            leaves.builder().program(),
            self.target,
            variant,
            number,
            index,
        )
        .map_err(|_| internal(origin, "a variant with no layout on its target"))?
        .map(ArmPlace::Byte)
        .ok_or_else(|| internal(origin, "a field past the record of its constructor"))
    }

    /// The offset in bytes of the field whose address `field` writes, a
    /// `Field` or an `Arm` of a record, from the start of the record
    /// (`lang.md` 5).
    fn offset_of_field(
        &mut self,
        leaves: &mut Leaves,
        field: TermId,
        origin: Origin,
    ) -> Result<u64, LowerError> {
        let form = match self.cx.store.term(field) {
            Some(Term::Form(id)) => self.cx.store.form(id),
            _ => None,
        };
        let place = match form {
            Some(Form::Field(record, number, _)) => {
                match self.field_in(leaves, record, number, origin)? {
                    Some((of, field)) => ArmPlace::Field(of, field),
                    None => ArmPlace::Byte(0),
                }
            }
            Some(Form::Arm(record, ctor, number)) => {
                self.arm_in(leaves, record, ctor, number, origin)?
            }
            _ => {
                return Err(internal(
                    origin,
                    "the record of what is no address of a field",
                ));
            }
        };
        match place {
            ArmPlace::Byte(offset) => Ok(offset),
            ArmPlace::Field(of, field) => {
                crate::layout::field_offset(leaves.builder().program(), self.target, of, field)
                    .map_err(|_| internal(origin, "a struct with no layout on its target"))?
                    .ok_or_else(|| internal(origin, "a field past its struct"))
            }
        }
    }

    /// The start of the constructor `ctor` in the empty cell at `at`
    /// (`lang.md` 2.10 and 5): one store of its tag at the start of the
    /// cell, where the layout keeps a tag of its own. A record, a type that
    /// needs no tag and one of the niche shape keep none, and nothing is
    /// stored: a niche is a field, which the program writes.
    fn begin(
        &mut self,
        w: &mut Walk<'_>,
        at: TermId,
        ctor: CtorId,
        origin: Origin,
        rec: u32,
    ) -> Result<(), LowerError> {
        let ty = self.type_here(at, origin)?;
        let cell = ref_pointee(self.cx, &ty)
            .ok_or_else(|| internal(origin, "the start of a constructor at what is no address"))?;
        let cx = self.scope.cx().clone();
        let cell = self.close_erased(&cx, &cell)?;
        let address = self.lower(w, at, Tail::No, rec)?;
        if !w.live {
            return Ok(());
        }
        // Only the tag shape has bytes of a tag of its own (`lang.md` 5).
        let laid = lus_kernel::size::laid(self.cx, &cx, &cell).at(origin)?;
        if !matches!(laid, Some(lus_kernel::size::Laid::Tagged { .. })) {
            return Ok(());
        }
        let Lay::Leaf(Ty::Variant(variant)) = self.lay_here(w.leaves, &cx, &cell, origin)? else {
            return Ok(());
        };
        let Some(tag) = w
            .leaves
            .tag_variant(variant)
            .map_err(|error| self.leaf_error(error, origin, &cx, &cell))?
        else {
            return Ok(());
        };
        let forced = whnf(self.cx, &cell).at(origin)?;
        let ValueKind::TypeCon(type_con, ..) = forced.kind() else {
            return Err(internal(
                origin,
                "the start of a constructor of no inductive",
            ));
        };
        let number = self
            .cx
            .signature
            .type_con(*type_con)
            .and_then(|decl| decl.ctors.iter().position(|one| *one == ctor))
            .ok_or_else(|| internal(origin, "a constructor of another type"))?;
        let value = one_of(
            w.one(
                Op::Make {
                    variant: tag,
                    ctor: count(number),
                    fields: Vec::new(),
                },
                origin,
            )?,
            origin,
        )?;
        // The cell is at the alignment of its type, which puts the tag at
        // its start at the alignment of the tag.
        w.op(
            Op::Store {
                to: one_of(address, origin)?,
                value,
                volatile: false,
                unaligned: false,
            },
            origin,
        )?;
        Ok(())
    }

    // ---- array literals -------------------------------------------------------

    /// How many elements `[e; n]` has: `n` closed, or a number that runs.
    fn count_of(&mut self, term: TermId, origin: Origin) -> Result<Count, LowerError> {
        let value = self.value_here(term, origin)?;
        let forced = whnf(self.cx, &value).at(origin)?;
        if let ValueKind::Nat(number) = forced.kind()
            && let Ok(number) = u64::try_from(number)
        {
            return Ok(Count::Closed(number));
        }
        Ok(Count::Runs)
    }

    /// Whether a term is `.Uninitialized`, the content of an empty cell.
    fn is_uninit(&self, term: TermId) -> bool {
        let store = self.cx.store();
        let uninit = self
            .cx
            .signature()
            .builtins()
            .ctor(Known::PreludeContentUninitialized);
        let head = match store.term(term) {
            Some(Term::App(head, _)) => store.term(head),
            other => other,
        };
        matches!(head, Some(Term::Ctor(id, ..)) if Some(id) == uninit)
    }

    /// The term as a [`Repeat`], its element lowered, when it is one a
    /// write fills a cell with by a loop: `[e; n]` with `n` closed and above
    /// [`LOOP_FROM`], and `e` no empty cell. `None` otherwise, with nothing
    /// lowered; and `None` too when the element ends the block.
    pub(super) fn repeat_of(
        &mut self,
        w: &mut Walk<'_>,
        term: TermId,
        origin: Origin,
        rec: u32,
    ) -> Result<Option<Repeat>, LowerError> {
        let Some((elem, item, times)) = self.loop_repeat(term, origin)? else {
            return Ok(None);
        };
        let byte = self.one_byte(item);
        let elem = self.value_here(elem, origin)?;
        let item = self.lower(w, item, Tail::No, rec)?;
        if !w.live {
            return Ok(None);
        }
        Ok(Some(Repeat {
            item,
            elem,
            times,
            byte,
        }))
    }

    /// The type of an element, the element and the count of a term that is
    /// `[e; n]` written by a loop, with nothing lowered.
    pub(super) fn loop_repeat(
        &mut self,
        term: TermId,
        origin: Origin,
    ) -> Result<Option<(TermId, TermId, u64)>, LowerError> {
        let Some(Term::Repeat(elem, item, count)) = self.cx.store().term(term) else {
            return Ok(None);
        };
        if self.is_uninit(item) {
            return Ok(None);
        }
        Ok(match self.count_of(count, origin)? {
            Count::Closed(times) if times > LOOP_FROM => Some((elem, item, times)),
            _ => None,
        })
    }

    /// The byte that each byte of a literal of an integer type is, when they
    /// are all one.
    fn one_byte(&self, term: TermId) -> Option<u8> {
        let Some(Term::Integer(ty, bits)) = self.cx.store().term(term) else {
            return None;
        };
        let width = match ty.width {
            Width::W8 => 1,
            Width::W16 => 2,
            Width::W32 => 4,
            Width::W64 => 8,
        };
        let byte = u8::try_from(bits & 0xff).ok()?;
        let spread = (0..width).fold(0u64, |word, _| (word << 8) | u64::from(byte));
        let mask = if width == 8 {
            u64::MAX
        } else {
            (1u64 << (width * 8)) - 1
        };
        (bits & mask == spread).then_some(byte)
    }

    /// Writes `[e; n]` into the cell of an array at `base`: `memset` where
    /// the bytes of `e` are one, and a loop of `n` stores of `e` otherwise
    /// (`lang.md` 5). The loop runs at least once: `n` is above
    /// [`LOOP_FROM`], or the array is held in memory, which an array of no
    /// element never is.
    pub(super) fn fill(
        &mut self,
        w: &mut Walk<'_>,
        base: ValueId,
        repeat: &Repeat,
        fill: Fill,
        origin: Origin,
    ) -> Result<(), LowerError> {
        let lay = self.cell_lay(w.leaves, &repeat.elem, origin)?;
        if let (Some(byte), Some(memset)) = (repeat.byte, fill.memset) {
            let size = one_of(
                w.one(Op::SizeOf(Lay::array(lay, repeat.times)), origin)?,
                origin,
            )?;
            let byte = one_of(w.one(Op::ConstI64(u64::from(byte)), origin)?, origin)?;
            w.op(
                Op::CallSymbol {
                    symbol: memset,
                    args: vec![CArg::Leaf(base), CArg::Leaf(byte), CArg::Leaf(size)],
                },
                origin,
            )?;
            return Ok(());
        }
        let paths = leaf_paths(w.leaves, &lay, origin)?;
        self.ready_copy(w, &paths, origin)?;
        let first = one_of(w.one(Op::ConstI64(0), origin)?, origin)?;
        let (turn, index) = w.new_block(&[Ty::I64], origin)?;
        let index = one_of(index, origin)?;
        let (again, _) = w.new_block(&[], origin)?;
        let (done, _) = w.new_block(&[], origin)?;
        w.end(
            End::Jump {
                to: turn,
                args: vec![first],
            },
            origin,
        )?;
        w.resume(turn, origin)?;
        // Every element is inside the array: the index runs from 0 to `n`.
        let at = one_of(
            w.one(
                Op::ElemAddr {
                    base,
                    of: lay,
                    index,
                    in_bounds: true,
                },
                origin,
            )?,
            origin,
        )?;
        store_all(w, at, &paths, &repeat.item, origin)?;
        let step = one_of(w.one(Op::ConstI64(1), origin)?, origin)?;
        let next = one_of(
            w.one(
                Op::Int {
                    op: IntOp::Add(Wrap::NotUnsigned),
                    ty: Ty::I64,
                    a: index,
                    b: step,
                },
                origin,
            )?,
            origin,
        )?;
        let count = one_of(w.one(Op::ConstI64(repeat.times), origin)?, origin)?;
        let ended = one_of(
            w.one(
                Op::IntCompare {
                    op: Compare::Equal,
                    ty: Ty::I64,
                    a: next,
                    b: count,
                    dec: fill.test,
                },
                origin,
            )?,
            origin,
        )?;
        w.end(
            End::Switch {
                on: ended,
                arms: vec![(0, done), (1, again)],
            },
            origin,
        )?;
        jump_from(w, again, turn, vec![next], origin)?;
        w.resume(done, origin)
    }

    /// `[e; n]` of more leaves than a value lists, as a value: a new slot
    /// of the frame that the loop or `memset` of a write fills, whose
    /// address is the value (`lang.md` 5).
    pub(super) fn held_repeat(
        &mut self,
        w: &mut Walk<'_>,
        repeat: &Repeat,
        origin: Origin,
    ) -> Result<Vec<ValueId>, LowerError> {
        let elem = self.cell_lay(w.leaves, &repeat.elem, origin)?;
        let slot = w.one(Op::Slot(Lay::array(elem, repeat.times)), origin)?;
        let base = one_of(slot.clone(), origin)?;
        let fill = self
            .externs
            .fill(w.leaves, origin, self.current, repeat.is_bytes())?;
        self.fill(w, base, repeat, fill, origin)?;
        Ok(slot)
    }

    /// Writes the fields of a value held whole into its block at `base`:
    /// the leaves of each where the block lays them, a held array copied
    /// in, and `[e; n]` filled where its field lies by the loop or `memset`
    /// of a write (`lang.md` 5).
    pub(super) fn write_parts(
        &mut self,
        w: &mut Walk<'_>,
        base: ValueId,
        block: Block<'_>,
        parts: &[Part],
        origin: Origin,
    ) -> Result<(), LowerError> {
        let total = parts
            .iter()
            .map(Part::len)
            .fold(0usize, usize::saturating_add);
        if total != block.len() {
            return Err(internal(
                origin,
                "a value held whole given other leaves than its block holds",
            ));
        }
        let mut start = 0usize;
        for part in parts {
            match part {
                Part::Leaves(leaves) => self.store_leaves(w, base, block, start, leaves, origin)?,
                Part::Repeat(repeat) => match field_at(w, base, block, start, origin)? {
                    Some(at) => {
                        let fill =
                            self.externs
                                .fill(w.leaves, origin, self.current, repeat.is_bytes())?;
                        self.fill(w, at, repeat, fill, origin)?;
                    }
                    // Where a loop may not store, at a leaf that may lie
                    // below its alignment, each leaf is stored as such.
                    None => {
                        let leaves = repeat.leaves().ok_or_else(|| {
                            internal(origin, "a field of more leaves than a value lists")
                        })?;
                        self.store_leaves(w, base, block, start, &leaves, origin)?;
                    }
                },
            }
            start = start.saturating_add(part.len());
        }
        Ok(())
    }

    /// Stores leaves of a value held whole into its block at `base`, the
    /// first at the place of its leaf `start`.
    fn store_leaves(
        &mut self,
        w: &mut Walk<'_>,
        base: ValueId,
        block: Block<'_>,
        start: usize,
        leaves: &[ValueId],
        origin: Origin,
    ) -> Result<(), LowerError> {
        let past = || internal(origin, "a field past the leaves of its block");
        let end = start.saturating_add(leaves.len());
        match block {
            Block::Record(_, paths) => {
                store_all(
                    w,
                    base,
                    paths.get(start..end).ok_or_else(past)?,
                    leaves,
                    origin,
                )?;
            }
            Block::Ctor(places, loose) => {
                let places = places.get(start..end).ok_or_else(past)?;
                for ((offset, _, held), value) in places.iter().zip(leaves) {
                    let at = at_byte(w, base, *offset, origin)?;
                    match held {
                        Some(lay) => {
                            self.ready_memcpy(w, origin)?;
                            copy_held(w, at, *value, lay, origin)?;
                        }
                        None => {
                            w.op(
                                Op::Store {
                                    to: at,
                                    value: *value,
                                    volatile: false,
                                    unaligned: loose,
                                },
                                origin,
                            )?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// The leaves of a list of elements of type `elem`, each lowered: the
    /// leaves of each in order, or the address of a slot that holds them
    /// when they are more than a value lists (`lang.md` 5).
    pub(super) fn list_leaves(
        &mut self,
        w: &mut Walk<'_>,
        elem: &Value,
        each: Vec<Vec<ValueId>>,
        origin: Origin,
    ) -> Result<Vec<ValueId>, LowerError> {
        let total = each.iter().map(Vec::len).sum::<usize>();
        if u64::try_from(total).unwrap_or(u64::MAX) > MOST_LEAVES && !self.unbounded {
            self.held_list(w, elem, &each, origin)
        } else {
            Ok(each.into_iter().flatten().collect())
        }
    }

    /// `[a, b]` of more leaves than a value lists, as a value: a new slot of
    /// the frame with each element stored in its cell, whose address is the
    /// value (`lang.md` 5).
    fn held_list(
        &mut self,
        w: &mut Walk<'_>,
        elem: &Value,
        items: &[Vec<ValueId>],
        origin: Origin,
    ) -> Result<Vec<ValueId>, LowerError> {
        let lay = self.cell_lay(w.leaves, elem, origin)?;
        let paths = leaf_paths(w.leaves, &lay, origin)?;
        self.ready_copy(w, &paths, origin)?;
        let many = u64::try_from(items.len()).unwrap_or(u64::MAX);
        let slot = w.one(Op::Slot(Lay::array(lay.clone(), many)), origin)?;
        let base = one_of(slot.clone(), origin)?;
        for (index, item) in (0u64..).zip(items) {
            let index = one_of(w.one(Op::ConstI64(index), origin)?, origin)?;
            let at = one_of(
                w.one(
                    Op::ElemAddr {
                        base,
                        of: lay.clone(),
                        index,
                        in_bounds: true,
                    },
                    origin,
                )?,
                origin,
            )?;
            store_all(w, at, &paths, item, origin)?;
        }
        Ok(slot)
    }

    /// `Repeat` and `List` as values: the leaves of each element in order,
    /// or the address of a slot that holds them when they are more than a
    /// value lists.
    pub(super) fn array_value(
        &mut self,
        w: &mut Walk<'_>,
        term: TermId,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let node = self
            .cx
            .store()
            .term(term)
            .ok_or_else(|| internal(origin, "a term the store does not hold"))?;
        let out = match node {
            Term::List(elem, items) => {
                let items = self.cx.store().terms(items).to_vec();
                let mut each = Vec::with_capacity(items.len());
                for item in items {
                    each.push(self.lower(w, item, Tail::No, rec)?);
                    if !w.live {
                        return Ok(Vec::new());
                    }
                }
                let elem = self.value_here(elem, origin)?;
                self.list_leaves(w, &elem, each, origin)?
            }
            Term::Repeat(elem, item, count_term) => {
                let times = match self.count_of(count_term, origin)? {
                    Count::Closed(times) => times,
                    // Its type is `Array(T, n)` with an `n` that runs, which
                    // has no layout where a value stands: the program
                    // allocates the cell (`lang.md` 2.10 and 5, LUS6002).
                    Count::Runs => {
                        let of = self.value_here(elem, origin)?;
                        let length = self.value_here(count_term, origin)?;
                        let ty = Value::new(ValueKind::Array(of, length));
                        let cx = self.scope.cx().clone();
                        self.lay_here(w.leaves, &cx, &ty, origin)?;
                        return Err(internal(
                            origin,
                            "an array value whose length runs has a layout",
                        ));
                    }
                };
                // `.Uninitialized` is no value of `T` (`lang.md` 2.11): the
                // elaborator refuses it where an `Array(T, n)` runs, and
                // `[.Uninitialized; n]` of a `List(Content(T))` is erased.
                if self.is_uninit(item) {
                    return Err(internal(origin, "an array of empty cells as a value"));
                }
                let byte = self.one_byte(item);
                let elem = self.value_here(elem, origin)?;
                let leaves = self.lower(w, item, Tail::No, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                let repeat = Repeat {
                    item: leaves,
                    elem,
                    times,
                    byte,
                };
                match repeat.leaves() {
                    Some(leaves) => leaves,
                    None if self.unbounded => repeat.every_leaf(),
                    None => self.held_repeat(w, &repeat, origin)?,
                }
            }
            _ => return Err(internal(origin, "an array value that is no array literal")),
        };
        self.finish_value(w, tail, out, origin)
    }

    /// The layout of a type of the scope, or its error.
    pub(super) fn lay_here(
        &mut self,
        leaves: &mut Leaves,
        cx: &Context,
        ty: &Value,
        origin: Origin,
    ) -> Result<Lay, LowerError> {
        leaves
            .lay_of(self.cx, self.names, cx, ty)
            .map_err(|error| self.leaf_error(error, origin, cx, ty))
    }
}

/// The type a `Pointer` points to, when the forced type is one.
fn ref_pointee<'r>(cx: &Judge<'r>, forced: &Value) -> Option<Value> {
    let ValueKind::Global(id, spine, ..) = forced.kind() else {
        return None;
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return None;
    };
    if cx.signature().builtins().global(Known::MemoryPointer) != Some(*id) {
        return None;
    }
    args.first().cloned()
}

/// The scalar at offset `at` of a layout, when one starts there.
fn scalar_at(
    laid: &lus_kernel::size::Laid,
    at: &num_bigint::BigUint,
    rec: u32,
) -> Option<lus_kernel::size::Scalar> {
    use lus_kernel::size::Laid;
    if rec >= MAX_DEPTH {
        return None;
    }
    match laid {
        Laid::Scalar(scalar, _) => (*at == num_bigint::BigUint::default()).then_some(*scalar),
        Laid::Unaligned(inner) | Laid::Array(inner, _) => scalar_at(inner, at, rec + 1),
        Laid::Bounded { scalar, .. } => scalar_at(scalar, at, rec + 1),
        Laid::Record(fields, _) => fields.iter().flatten().find_map(|(offset, field)| {
            (offset <= at)
                .then(|| scalar_at(field, &(at - offset), rec + 1))
                .flatten()
        }),
        _ => None,
    }
}

/// The one value of a list, or a defect.
pub(super) fn one_of(values: Vec<ValueId>, origin: Origin) -> Result<ValueId, LowerError> {
    match values.as_slice() {
        [one] => Ok(*one),
        _ => Err(internal(
            origin,
            "an address or a count that is not one leaf",
        )),
    }
}

/// Where each leaf of what a cell of this layout holds sits.
pub(in crate::lower) fn leaf_paths(
    leaves: &Leaves,
    lay: &Lay,
    origin: Origin,
) -> Result<LeafPaths, LowerError> {
    let mut out = Vec::new();
    let mut prefix = Vec::new();
    paths_into(leaves, lay, &mut prefix, &mut out, 0, origin)?;
    Ok(out)
}

fn paths_into(
    leaves: &Leaves,
    lay: &Lay,
    prefix: &mut Vec<Access>,
    out: &mut LeafPaths,
    rec: u32,
    origin: Origin,
) -> Result<(), LowerError> {
    if rec >= MAX_DEPTH {
        return Err(LowerError::TooDeep { origin });
    }
    let next = rec.saturating_add(1);
    // No value lists more leaves than a value lists: a record whose fields
    // pass it and an array past it are each one leaf, the address of their
    // block (`lang.md` 5). So each bound below is a defect where it fails.
    match lay {
        // A type held whole in memory is the address of its block
        // (`lang.md` 5).
        Lay::Leaf(Ty::Variant(id)) if leaves.memory_variant(*id).is_some() => {
            if u64::try_from(out.len()).unwrap_or(u64::MAX) >= MOST_LEAVES {
                return Err(internal(
                    origin,
                    "a value of more leaves than a value lists that is not held in memory",
                ));
            }
            prefix.push(Access::Held(lay.clone()));
            out.push((prefix.clone(), Ty::Ptr));
            prefix.pop();
        }
        Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => {
            if u64::try_from(out.len()).unwrap_or(u64::MAX) >= MOST_LEAVES {
                return Err(internal(
                    origin,
                    "a value of more leaves than a value lists that is not held in memory",
                ));
            }
            out.push((prefix.clone(), *ty));
        }
        // A record of more leaves than a value lists is held whole.
        Lay::Struct(id) if held_struct(leaves, *id, rec, origin)? => {
            if u64::try_from(out.len()).unwrap_or(u64::MAX) >= MOST_LEAVES {
                return Err(internal(
                    origin,
                    "a value of more leaves than a value lists that is not held in memory",
                ));
            }
            prefix.push(Access::Held(lay.clone()));
            out.push((prefix.clone(), Ty::Ptr));
            prefix.pop();
        }
        Lay::Struct(id) => {
            let fields = leaves
                .builder()
                .program()
                .layout(*id)
                .map(|def| def.fields.clone())
                .ok_or_else(|| internal(origin, "a struct the program does not hold"))?;
            for (number, field) in fields.iter().enumerate() {
                prefix.push(Access::Field(*id, count(number)));
                paths_into(leaves, field, prefix, out, next, origin)?;
                prefix.pop();
            }
        }
        Lay::Array { of, count: many } if is_held(leaves, of, *many, rec, origin)? => {
            if u64::try_from(out.len()).unwrap_or(u64::MAX) >= MOST_LEAVES {
                return Err(internal(
                    origin,
                    "a value of more leaves than a value lists that is not held in memory",
                ));
            }
            prefix.push(Access::Held(lay.clone()));
            out.push((prefix.clone(), Ty::Ptr));
            prefix.pop();
        }
        Lay::Array { of, count: many } => {
            for index in 0..*many {
                prefix.push(Access::Elem((**of).clone(), index));
                paths_into(leaves, of, prefix, out, next, origin)?;
                prefix.pop();
            }
        }
        Lay::Unaligned(of) => {
            prefix.push(Access::Unaligned);
            paths_into(leaves, of, prefix, out, next, origin)?;
            prefix.pop();
        }
    }
    Ok(())
}

/// Where each leaf of a value of what this layout holds sits among the
/// leaves it holds in memory, arrays unrolled: from `first` on, the number
/// of its first leaf there, its scalar, and the layout of the array or the
/// type held whole in memory that it is the address of. Gives the number
/// after the last leaf in memory.
pub(in crate::lower) fn value_places(
    leaves: &Leaves,
    lay: &Lay,
    first: usize,
    out: &mut Vec<(usize, Ty, Option<Lay>)>,
    rec: u32,
    origin: Origin,
) -> Result<usize, LowerError> {
    if rec >= MAX_DEPTH {
        return Err(LowerError::TooDeep { origin });
    }
    let next = rec.saturating_add(1);
    Ok(match lay {
        Lay::Leaf(Ty::Variant(id)) if leaves.memory_variant(*id).is_some() => {
            out.push((first, Ty::Ptr, Some(lay.clone())));
            first.saturating_add(1)
        }
        Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => {
            out.push((first, *ty, None));
            first.saturating_add(1)
        }
        Lay::Unaligned(of) => value_places(leaves, of, first, out, next, origin)?,
        Lay::Struct(id) if held_struct(leaves, *id, next, origin)? => {
            out.push((first, Ty::Ptr, Some(lay.clone())));
            first.saturating_add(every_leaf(leaves, lay, origin)?.len())
        }
        Lay::Struct(id) => {
            let fields = leaves
                .builder()
                .program()
                .layout(*id)
                .map(|def| def.fields.clone())
                .ok_or_else(|| internal(origin, "a struct the program does not hold"))?;
            let mut at = first;
            for field in &fields {
                at = value_places(leaves, field, at, out, next, origin)?;
            }
            at
        }
        Lay::Array { of, count } if is_held(leaves, of, *count, next, origin)? => {
            out.push((first, Ty::Ptr, Some(lay.clone())));
            let one = every_leaf(leaves, of, origin)?.len() as u64;
            let all = usize::try_from(one.saturating_mul(*count)).unwrap_or(usize::MAX);
            first.saturating_add(all)
        }
        Lay::Array { of, count } => {
            let mut at = first;
            for _ in 0..*count {
                at = value_places(leaves, of, at, out, next, origin)?;
            }
            at
        }
    })
}

/// Whether an array of `many` elements of `of` is held in memory: its
/// leaves would be more than a value lists (`lang.md` 5). The count is the
/// one of the table of leaves, where an array held inside `of` is one leaf.
fn is_held(
    leaves: &Leaves,
    of: &Lay,
    many: u64,
    rec: u32,
    origin: Origin,
) -> Result<bool, LowerError> {
    Ok(width(leaves, of, rec, origin)?
        .checked_mul(many)
        .is_none_or(|total| total > MOST_LEAVES))
}

/// How many leaves the fields of a struct have together as a value, a held
/// array or record counted as one.
fn fields_width(
    leaves: &Leaves,
    id: LayoutId,
    rec: u32,
    origin: Origin,
) -> Result<u64, LowerError> {
    let fields = leaves
        .builder()
        .program()
        .layout(id)
        .map(|def| def.fields.clone())
        .ok_or_else(|| internal(origin, "a struct the program does not hold"))?;
    let mut total = 0u64;
    for field in &fields {
        total = total.saturating_add(width(leaves, field, rec, origin)?);
    }
    Ok(total)
}

/// Whether a record laid out as this struct is held whole in memory: its
/// fields have more leaves than a value lists (`lang.md` 5).
pub(in crate::lower) fn held_struct(
    leaves: &Leaves,
    id: LayoutId,
    rec: u32,
    origin: Origin,
) -> Result<bool, LowerError> {
    if rec >= MAX_DEPTH {
        return Err(LowerError::TooDeep { origin });
    }
    Ok(fields_width(leaves, id, rec.saturating_add(1), origin)? > MOST_LEAVES)
}

/// Where each leaf of the fields of a record held whole sits in its block:
/// the paths of its struct, the record itself not taken as one leaf.
pub(in crate::lower) fn inner_paths(
    leaves: &Leaves,
    id: LayoutId,
    origin: Origin,
) -> Result<LeafPaths, LowerError> {
    let fields = leaves
        .builder()
        .program()
        .layout(id)
        .map(|def| def.fields.clone())
        .ok_or_else(|| internal(origin, "a struct the program does not hold"))?;
    // Each field is a value of its own, of no more leaves than a value
    // lists; together they are past it.
    let mut out = Vec::new();
    for (number, field) in fields.iter().enumerate() {
        let mut prefix = vec![Access::Field(id, count(number))];
        let mut one = Vec::new();
        paths_into(leaves, field, &mut prefix, &mut one, 1, origin)?;
        out.extend(one);
    }
    Ok(out)
}

/// How many leaves a value of what this layout holds has, a held array
/// counted as one, or `u64::MAX` past that.
fn width(leaves: &Leaves, lay: &Lay, rec: u32, origin: Origin) -> Result<u64, LowerError> {
    if rec >= MAX_DEPTH {
        return Err(LowerError::TooDeep { origin });
    }
    let next = rec.saturating_add(1);
    Ok(match lay {
        Lay::Leaf(_) | Lay::Bounded { .. } => 1,
        Lay::Unaligned(of) => width(leaves, of, next, origin)?,
        Lay::Struct(id) => {
            let total = fields_width(leaves, *id, next, origin)?;
            if total > MOST_LEAVES { 1 } else { total }
        }
        Lay::Array { of, count: many } => {
            if is_held(leaves, of, *many, next, origin)? {
                1
            } else {
                width(leaves, of, next, origin)?.saturating_mul(*many)
            }
        }
    })
}

/// The address of one leaf, from the address of what holds it.
fn leaf_address(
    w: &mut Walk<'_>,
    base: ValueId,
    path: &[Access],
    origin: Origin,
) -> Result<ValueId, LowerError> {
    let mut at = base;
    for access in path {
        at = match access {
            Access::Field(of, field) => one_of(
                w.one(
                    Op::FieldAddr {
                        base: at,
                        of: *of,
                        field: *field,
                    },
                    origin,
                )?,
                origin,
            )?,
            Access::Elem(of, index) => {
                let index = one_of(w.one(Op::ConstI64(*index), origin)?, origin)?;
                one_of(
                    w.one(
                        Op::ElemAddr {
                            base: at,
                            of: of.clone(),
                            index,
                            in_bounds: true,
                        },
                        origin,
                    )?,
                    origin,
                )?
            }
            Access::Unaligned | Access::Held(_) => at,
        };
    }
    Ok(at)
}

/// A `memcpy` of a held array of this layout from one block to another.
pub(super) fn copy_held(
    w: &mut Walk<'_>,
    to: ValueId,
    from: ValueId,
    lay: &Lay,
    origin: Origin,
) -> Result<(), LowerError> {
    let memcpy = w
        .copy
        .ok_or_else(|| internal(origin, "a held array moved with no `memcpy` declared"))?;
    let size = one_of(w.one(Op::SizeOf(lay.clone()), origin)?, origin)?;
    w.op(
        Op::CallSymbol {
            symbol: memcpy,
            args: vec![CArg::Leaf(to), CArg::Leaf(from), CArg::Leaf(size)],
        },
        origin,
    )?;
    Ok(())
}

/// A load of each leaf, in order. A held array is copied into a new slot,
/// which is its value.
pub(super) fn load_all(
    w: &mut Walk<'_>,
    base: ValueId,
    paths: &LeafPaths,
    origin: Origin,
) -> Result<Vec<ValueId>, LowerError> {
    let mut out = Vec::with_capacity(paths.len());
    for (path, ty) in paths {
        let at = leaf_address(w, base, path, origin)?;
        if let Some(lay) = held_at(path) {
            let slot = one_of(w.one(Op::Slot(lay.clone()), origin)?, origin)?;
            copy_held(w, slot, at, lay, origin)?;
            out.push(slot);
            continue;
        }
        out.push(one_of(
            w.one(
                Op::Load {
                    from: at,
                    ty: *ty,
                    volatile: false,
                    unaligned: is_unaligned(path),
                },
                origin,
            )?,
            origin,
        )?);
    }
    Ok(out)
}

/// What the lowering needs of a type of several constructors held whole in
/// memory (`lang.md` 5).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(in crate::lower) struct HeldParts {
    /// What its block holds: its variant in memory.
    pub(in crate::lower) lay: Lay,
    /// That variant.
    pub(in crate::lower) memory: VariantId,
    /// The variant of its tag, which a load at the start of the block
    /// reads, or `None` for a type that needs no tag: its block holds none.
    pub(in crate::lower) tag: Option<VariantId>,
    /// Where each leaf of the value of each constructor sits in the block,
    /// in bytes from its start, its scalar, and the layout of the held array
    /// or type it is the address of.
    pub(in crate::lower) ctors: Vec<Vec<(u64, Ty, Option<Lay>)>>,
    /// A leaf of a constructor may sit below its own alignment, held by a
    /// field at alignment 1: every load and store of a leaf says so.
    pub(in crate::lower) loose: bool,
    /// Where the type is of the niche shape, its niche: then it has no tag,
    /// and its niche tells the constructor (`lang.md` 5).
    pub(in crate::lower) niche: Option<NicheAt>,
}

/// Where a type of the niche shape is told apart (`lang.md` 5): how many
/// constructors it has, the one held, the offset and the bytes of the scalar
/// of its niche, whether it is an address, and the lowest value taken. The
/// `j`-th other constructor is that value plus `j`, below `2^(8 width)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::lower) struct NicheAt {
    pub(in crate::lower) count: usize,
    pub(in crate::lower) held: usize,
    pub(in crate::lower) at: u64,
    pub(in crate::lower) width: u64,
    pub(in crate::lower) address: bool,
    pub(in crate::lower) low: u128,
}

impl NicheAt {
    /// The niche of the kernel's layout of a type of the niche shape: the
    /// record of each constructor, the one `held` is its record, and the
    /// `width` bytes at `at` where the `j`-th other is `low + j`.
    pub(in crate::lower) fn of_laid(laid: &lus_kernel::size::Laid) -> Option<NicheAt> {
        let lus_kernel::size::Laid::Niche {
            ctors,
            held,
            at,
            width,
            low,
            ..
        } = laid
        else {
            return None;
        };
        let address = matches!(
            scalar_at(ctors.get(*held)?, at, 0),
            Some(
                lus_kernel::size::Scalar::Address
                    | lus_kernel::size::Scalar::Handle
                    | lus_kernel::size::Scalar::Code
            )
        );
        Some(NicheAt {
            count: ctors.len(),
            held: *held,
            at: u64::try_from(at).ok()?,
            width: u64::from(*width),
            address,
            low: u128::try_from(low).ok()?,
        })
    }

    /// The niche of the backend's layout of a variant of the niche shape.
    pub(in crate::lower) fn of_held(count: usize, held: &crate::layout::Held) -> NicheAt {
        NicheAt {
            count,
            held: held.ctor as usize,
            at: held.niche.at,
            width: held.niche.width,
            address: held.niche.address,
            low: held.niche.lo,
        }
    }

    /// The value the constructor `number` is in the niche, or `None` for the
    /// one held.
    pub(in crate::lower) fn taken(&self, number: usize) -> Option<u64> {
        let place = match number.cmp(&self.held) {
            std::cmp::Ordering::Less => number,
            std::cmp::Ordering::Equal => return None,
            std::cmp::Ordering::Greater => number - 1,
        };
        let all = 1u128 << (8 * self.width.min(8));
        u64::try_from((self.low + place as u128) % all).ok()
    }

    /// The scalar the niche is read as: an address, or the integer of its
    /// width.
    pub(in crate::lower) fn ty(&self) -> Ty {
        match (self.address, self.width) {
            (true, _) => Ty::Ptr,
            (false, 1) => Ty::I8,
            (false, 2) => Ty::I16,
            (false, 4) => Ty::I32,
            (false, _) => Ty::I64,
        }
    }
}

/// Writes the value of the constructor `number` in the niche of a type of
/// the niche shape at `base`: nothing for the one held, whose fields hold
/// it (`lang.md` 5).
pub(super) fn niche_store(
    w: &mut Walk<'_>,
    base: ValueId,
    niche: &NicheAt,
    number: usize,
    origin: Origin,
) -> Result<(), LowerError> {
    let Some(value) = niche.taken(number) else {
        return Ok(());
    };
    let at = at_byte(w, base, niche.at, origin)?;
    let ty = niche.ty();
    let value = match ty {
        Ty::Ptr => one_of(w.one(Op::ConstNull, origin)?, origin)?,
        ty => one_of(w.one(Op::Const { ty, bits: value }, origin)?, origin)?,
    };
    w.op(
        Op::Store {
            to: at,
            value,
            volatile: false,
            unaligned: true,
        },
        origin,
    )?;
    Ok(())
}

/// What the lowering needs of the type whose place holds `lay`, or `None`
/// when it is no type held whole in memory: the variants of its place and
/// of its tag, and where each leaf of the value of each constructor sits in
/// its block on `target`. A held array has to be in one piece there, as its
/// leaves lie in the variant.
pub(in crate::lower) fn held_parts(
    leaves: &Leaves,
    lay: Lay,
    target: Target,
    origin: Origin,
) -> Result<Option<HeldParts>, LowerError> {
    let Lay::Leaf(Ty::Variant(memory)) = lay else {
        return Ok(None);
    };
    let Some(found) = leaves.memory_variant(memory).cloned() else {
        return Ok(None);
    };
    let program = leaves.builder().program();
    let layouts = Layouts::new(program, target)
        .map_err(|_| internal(origin, "a program with no layout on its target"))?;
    let laid = layouts
        .of_variant(memory)
        .ok_or_else(|| internal(origin, "a variant with no layout"))?;
    let mut ctors = Vec::with_capacity(found.ctors.len());
    let mut loose = false;
    for (number, lays) in found.ctors.iter().enumerate() {
        let offsets = &laid
            .ctor(count(number))
            .ok_or_else(|| internal(origin, "a constructor with no layout"))?
            .offsets;
        let mut places = Vec::new();
        let mut at = 0usize;
        for lay in lays {
            at = value_places(leaves, lay, at, &mut places, 0, origin)?;
        }
        let mut own = Vec::with_capacity(places.len());
        for (first, leaf, held) in places {
            let start = *offsets
                .get(first)
                .ok_or_else(|| internal(origin, "a leaf past its constructor"))?;
            if let Some(held @ (Lay::Array { .. } | Lay::Struct(_))) = &held {
                let inside = layouts
                    .leaf_offsets(program, held, usize::MAX)
                    .ok_or_else(|| internal(origin, "an array with no layout"))?;
                let in_one_piece = inside.iter().enumerate().all(|(place, (offset, _))| {
                    offsets
                        .get(first.saturating_add(place))
                        .is_some_and(|found| found.checked_sub(start) == Some(*offset))
                });
                // A constructor in memory is laid out as a struct of its
                // fields, each with its own layout (`lang.md` 5,
                // `layout.rs`), so a held array or record is in one piece
                // there, at the offsets it has alone.
                if !in_one_piece {
                    return Err(internal(
                        origin,
                        "a held field not in one piece in its constructor",
                    ));
                }
            }
            let at = laid.payload_offset.saturating_add(start);
            let align = layouts.of_ty(leaf).map_or(1, |one| one.align).max(1);
            if held.is_none() && (at % align != 0 || laid.align < align) {
                loose = true;
            }
            own.push((at, leaf, held));
        }
        ctors.push(own);
    }
    let count_of = found.ctors.len();
    Ok(Some(HeldParts {
        lay,
        memory,
        tag: found.tag,
        ctors,
        loose,
        niche: laid.held.map(|held| NicheAt::of_held(count_of, &held)),
    }))
}

/// The address `offset` bytes from `base`, inside the block it starts.
pub(super) fn at_byte(
    w: &mut Walk<'_>,
    base: ValueId,
    offset: u64,
    origin: Origin,
) -> Result<ValueId, LowerError> {
    let index = one_of(w.one(Op::ConstI64(offset), origin)?, origin)?;
    one_of(
        w.one(
            Op::ElemAddr {
                base,
                of: Lay::Leaf(Ty::Byte),
                index,
                in_bounds: true,
            },
            origin,
        )?,
        origin,
    )
}

/// Each leaf of what the place at `base` holds, read where it stands: a
/// load, or for a held array its address. Only a place nothing writes, as
/// read-only static data, is read so (`lang.md` 5).
pub(super) fn read_in_place(
    w: &mut Walk<'_>,
    base: ValueId,
    paths: &[(Vec<Access>, Ty)],
    origin: Origin,
) -> Result<Vec<ValueId>, LowerError> {
    let mut out = Vec::with_capacity(paths.len());
    for (path, ty) in paths {
        let at = leaf_address(w, base, path, origin)?;
        if held_at(path).is_some() {
            out.push(at);
            continue;
        }
        out.push(one_of(
            w.one(
                Op::Load {
                    from: at,
                    ty: *ty,
                    volatile: false,
                    unaligned: is_unaligned(path),
                },
                origin,
            )?,
            origin,
        )?);
    }
    Ok(out)
}

/// Reads `len` leaves of a value held whole from its block at `base`, the
/// first the leaf `start`: a load of each, and for a held array or type its
/// address in the block, since nothing writes the block after it is made
/// (`lang.md` 5).
pub(super) fn read_leaves(
    w: &mut Walk<'_>,
    base: ValueId,
    block: Block<'_>,
    start: usize,
    len: usize,
    origin: Origin,
) -> Result<Vec<ValueId>, LowerError> {
    let past = || internal(origin, "a field past the leaves of its block");
    let end = start.saturating_add(len);
    match block {
        Block::Record(_, paths) => {
            read_in_place(w, base, paths.get(start..end).ok_or_else(past)?, origin)
        }
        Block::Ctor(places, loose) => {
            let places = places.get(start..end).ok_or_else(past)?;
            let mut out = Vec::with_capacity(places.len());
            for (offset, ty, held) in places {
                let at = at_byte(w, base, *offset, origin)?;
                if held.is_some() {
                    out.push(at);
                    continue;
                }
                out.push(one_of(
                    w.one(
                        Op::Load {
                            from: at,
                            ty: *ty,
                            volatile: false,
                            unaligned: loose,
                        },
                        origin,
                    )?,
                    origin,
                )?);
            }
            Ok(out)
        }
    }
}

/// The scalar of every leaf of what a place of this layout holds, in order,
/// however many: as static data holds them.
pub(super) fn every_leaf(
    leaves: &Leaves,
    lay: &Lay,
    origin: Origin,
) -> Result<Vec<Ty>, LowerError> {
    let mut out = Vec::new();
    every_leaf_into(leaves, lay, &mut out, 0, origin)?;
    Ok(out)
}

fn every_leaf_into(
    leaves: &Leaves,
    lay: &Lay,
    out: &mut Vec<Ty>,
    rec: u32,
    origin: Origin,
) -> Result<(), LowerError> {
    if rec >= MAX_DEPTH {
        return Err(LowerError::TooDeep { origin });
    }
    let next = rec.saturating_add(1);
    match lay {
        Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => out.push(*ty),
        Lay::Unaligned(of) => every_leaf_into(leaves, of, out, next, origin)?,
        Lay::Struct(id) => {
            let fields = leaves
                .builder()
                .program()
                .layout(*id)
                .map(|def| def.fields.clone())
                .ok_or_else(|| internal(origin, "a struct the program does not hold"))?;
            for field in &fields {
                every_leaf_into(leaves, field, out, next, origin)?;
            }
        }
        Lay::Array { of, count } => {
            let mut one = Vec::new();
            every_leaf_into(leaves, of, &mut one, next, origin)?;
            for _ in 0..*count {
                out.extend_from_slice(&one);
            }
        }
    }
    Ok(())
}

/// A store of each leaf, in order. A held array is copied from its block.
pub(super) fn store_all(
    w: &mut Walk<'_>,
    base: ValueId,
    paths: &[(Vec<Access>, Ty)],
    leaves: &[ValueId],
    origin: Origin,
) -> Result<(), LowerError> {
    if leaves.len() != paths.len() {
        return Err(internal(
            origin,
            "a value stored with other leaves than its cell holds",
        ));
    }
    for ((path, _), value) in paths.iter().zip(leaves.iter()) {
        let at = leaf_address(w, base, path, origin)?;
        if let Some(lay) = held_at(path) {
            copy_held(w, at, *value, lay, origin)?;
            continue;
        }
        w.op(
            Op::Store {
                to: at,
                value: *value,
                volatile: false,
                unaligned: is_unaligned(path),
            },
            origin,
        )?;
    }
    Ok(())
}

/// The address of the field of an array whose first leaf is the leaf
/// `start` of the block at `base`, where a loop of `[e; n]` fills it; `None`
/// where a leaf may lie below its alignment, which such a loop does not
/// store at.
fn field_at(
    w: &mut Walk<'_>,
    base: ValueId,
    block: Block<'_>,
    start: usize,
    origin: Origin,
) -> Result<Option<ValueId>, LowerError> {
    match block {
        Block::Record(id, paths) => match paths.get(start).map(|(path, _)| path.as_slice()) {
            Some([Access::Field(of, field), Access::Elem(..), ..]) if *of == id => {
                let at = w.one(
                    Op::FieldAddr {
                        base,
                        of: id,
                        field: *field,
                    },
                    origin,
                )?;
                one_of(at, origin).map(Some)
            }
            _ => Ok(None),
        },
        Block::Ctor(_, true) => Ok(None),
        Block::Ctor(places, false) => {
            let (offset, _, _) = places
                .get(start)
                .ok_or_else(|| internal(origin, "a field past the leaves of its block"))?;
            at_byte(w, base, *offset, origin).map(Some)
        }
    }
}

/// Opens `from`, a block of no parameters, and goes on from it to `to`.
fn jump_from(
    w: &mut Walk<'_>,
    from: BlockId,
    to: BlockId,
    args: Vec<ValueId>,
    origin: Origin,
) -> Result<(), LowerError> {
    w.resume(from, origin)?;
    w.end(End::Jump { to, args }, origin)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_path_of_no_leaf_is_empty_and_a_leaf_is_at_the_address() {
        let leaves = Leaves::new();
        let found = leaf_paths(&leaves, &Lay::Leaf(Ty::I64), Origin::CHECKER);
        assert_eq!(found, Ok(vec![(Vec::new(), Ty::I64)]));
        let array = Lay::array(Lay::Leaf(Ty::Ptr), 2);
        let found = leaf_paths(&leaves, &array, Origin::CHECKER);
        assert_eq!(
            found,
            Ok(vec![
                (vec![Access::Elem(Lay::Leaf(Ty::Ptr), 0)], Ty::Ptr),
                (vec![Access::Elem(Lay::Leaf(Ty::Ptr), 1)], Ty::Ptr),
            ])
        );
    }
}
