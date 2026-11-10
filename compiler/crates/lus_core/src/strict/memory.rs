//! The checker's memory (`lang.md` 2.15): the cells a strict evaluation
//! makes, and the functions of `memory.lus` that have their equations here:
//! the reads and the writes, `index` and `slice`, the allocators and
//! `move_array`. The cell of an `alloca` is the cell of a local, as the
//! elaborator writes it.
//!
//! **An address is a symbol and a path.** The address of a cell the run made
//! is a variable that no scope binds, one for each cell. Nothing is known of
//! it but what its type says, which is what `lang.md` 2.10 says of the
//! address of a new cell, and it has no number: a term that asks for one is
//! stuck. An address inside a cell is the term that names it in types: the
//! address of a field is the built-in form, `index` gives `at_cell(at, i)`
//! and `slice` gives `at_offset(at, from, count)`. So the steps from the cell
//! to the place are read off the address. No term writes a symbol, so a
//! value that holds one is no value form and cannot leave the run.
//!
//! **A token is a symbol too.** The body that runs was counted where it was
//! checked, so the run does not count again: an access is passed and given
//! back as a name, and the cell is found by its address alone. What makes or
//! moves tokens only, a tracked function, runs nothing.
//!
//! **A cell holds a value until a view reads its bytes.** It is empty, or it
//! holds one value, or, once a place inside it was read or written, a
//! content for each field or for each element. `retype` is a step of an
//! address too: a view of a place at another type. A view at a byte array,
//! `bytes_of`, turns the place into its bytes, those `to_bytes` of
//! `bytes.lus` gives of its value, and keeps the value beside them while no
//! byte is written. A read at another type reads the bytes back: the value
//! they were made from at its own type, the number of an integer or a byte
//! from numbers, and anything else is stuck at `retype`. A write at the type
//! of the place puts a value there again, and forgets the bytes.
//!
//! **A cell ends.** The end of the cell of a local, `deallocate` and `deallocate_array`
//! take it out of the memory, and what it held no longer counts against the
//! bound.

use crate::region::Region;
use std::collections::BTreeMap;

use num_bigint::BigUint;

use super::{Limit, Next, Run, Slot, Stop, Stuck};
use crate::eval::{self, force};
use crate::value::{Elim, Env, FormValue, Head, Lazy, Value, Work};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, Lvl, TermId};
use lus_term::integer::IntegerType;
use lus_term::library::Known;
use lus_term::term::Written;

/// The constructors of `Layout` of the prelude.
const LAYOUTS: [Known; 12] = [
    Known::PreludeLayoutScalar,
    Known::PreludeLayoutArray,
    Known::PreludeLayoutUnaligned,
    Known::PreludeLayoutRecord,
    Known::PreludeLayoutField,
    Known::PreludeLayoutErased,
    Known::PreludeLayoutEnd,
    Known::PreludeLayoutTagged,
    Known::PreludeLayoutUntagged,
    Known::PreludeLayoutChoice,
    Known::PreludeLayoutLast,
    Known::PreludeLayoutNiche,
];

/// The level of the first symbol. No scope is that deep.
pub(super) const SYMBOL_BASE: u32 = 1 << 30;

/// How many cells and elements the checker's memory may hold. Past it the
/// run is cut short, as it is past its steps.
const CELL_LIMIT: u64 = 1 << 24;

/// What a cell, or a place inside one, holds.
#[derive(Clone)]
enum Content<'r> {
    /// Nothing: `.Uninitialized`.
    Empty,
    /// One value.
    Whole(Value<'r>),
    /// An array, element by element: the type of the elements, as the list
    /// that was written names it, and the content of each element.
    Cells(Value<'r>, Vec<Content<'r>>),
    /// A record, field by field: how it is built again, and the content of
    /// each field.
    Fields(Record<'r>, Vec<Content<'r>>),
    /// The bytes of the place, each a `Byte` or empty, and the value of the
    /// type of the place they were made from, while no byte was written.
    Bytes(Vec<Content<'r>>, Option<Value<'r>>),
}

/// How a record taken apart field by field is built again.
#[derive(Clone)]
enum Record<'r> {
    /// A constructor, with the parameters of its type.
    Ctor(CtorId, Vec<Value<'r>>),
    /// A tuple, with its type.
    Tuple(Lazy<'r>),
}

/// One cell: the type of what it holds, and what it holds.
struct Cell<'r> {
    ty: Value<'r>,
    content: Content<'r>,
}

/// The cells of one run.
///
/// # Invariants
///
/// `held` is the sum of [`leaves`] over the content of every cell in `cells`,
/// kept in step by `make_cell`, `put` and `end_cell`, and never past
/// `CELL_LIMIT`. `symbols` is how many symbols the run made, so every key of
/// `cells` and of `frames` is below it. A cell is in `frames` under the mark
/// that ends it, once.
#[derive(Default)]
pub(super) struct Memory<'r> {
    /// How many symbols the run made.
    symbols: u32,
    /// Each cell alive, by the number of its address.
    cells: BTreeMap<u32, Cell<'r>>,
    /// The cell each frame mark ends, by the number of the mark.
    frames: BTreeMap<u32, u32>,
    /// How many contents the cells hold, counted against the limit.
    held: u64,
}

/// A function of `memory.lus` that has an equation in the checker's memory.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Op {
    Read,
    MoveOut,
    Write,
    ReadAt,
    MoveOutAt,
    WriteAt,
    Index,
    Slice,
    Alloc,
    AllocArray,
    ResizeArray,
    Free,
    FreeArray,
    MoveArray,
    FreezeBytes,
}

impl Op {
    /// How many arguments it takes.
    fn arity(self) -> usize {
        match self {
            Op::Read => 6,
            Op::MoveOut => 5,
            Op::Write => 4,
            Op::ReadAt | Op::WriteAt | Op::MoveArray => 9,
            Op::ResizeArray => 11,
            Op::MoveOutAt => 8,
            Op::Index => 5,
            Op::Slice | Op::Free => 6,
            Op::FreeArray => 7,
            Op::Alloc => 4,
            Op::AllocArray => 5,
            Op::FreezeBytes => 6,
        }
    }

    /// Where the address, the index and the value written stand among the
    /// arguments of a read or a write.
    fn places(self) -> Option<(usize, Option<usize>, Option<usize>)> {
        match self {
            Op::Read | Op::MoveOut => Some((1, None, None)),
            Op::Write => Some((1, None, Some(3))),
            Op::ReadAt => Some((2, Some(5), None)),
            Op::MoveOutAt => Some((2, Some(4), None)),
            Op::WriteAt => Some((2, Some(4), Some(8))),
            _ => None,
        }
    }

    /// Whether a read leaves the place empty.
    fn moves(self) -> bool {
        matches!(self, Op::MoveOut | Op::MoveOutAt)
    }
}

/// One step from a place to a place inside it.
#[derive(Clone, Copy)]
enum Step<'r> {
    /// A field of the record the place holds, by its number.
    Field(u32),
    /// An element of the array the place holds.
    Element(usize),
    /// A range of the array the place holds: its first element and its
    /// length.
    Range(usize, usize),
    /// The place seen at another type, by `retype`: its bytes, or its bytes
    /// read at that type.
    View(Value<'r>),
}

/// A place inside a cell, opened: the number of each child from the root to
/// it, the range of the array there when the address is a range, and the
/// type of what the place holds.
struct Opened<'r> {
    path: Vec<usize>,
    range: Option<(usize, usize)>,
    ty: Value<'r>,
    /// The type the bytes at `path` are read or written at, and the offset
    /// in them where that value starts, where the place is a view of the
    /// place at `path` at a type that is no byte array, or inside one.
    view: Option<(Value<'r>, usize)>,
}

/// True for a value that is a symbol of the checker's memory.
pub(super) fn is_symbol(level: Lvl) -> bool {
    level.0 >= SYMBOL_BASE && level.0 != u32::MAX
}

/// The number of a symbol.
fn number_of_symbol<'r>(value: &Value<'r>) -> Option<u32> {
    match value {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() && is_symbol(*level) => {
            Some(level.0.saturating_sub(SYMBOL_BASE))
        }
        _ => None,
    }
}

/// The global a value calls and every argument it gives it, when it is a
/// call: glued, or stuck at a global with no body.
fn call_of<'r>(value: &Value<'r>) -> Option<(GlobalId, Vec<Value<'r>>)> {
    let (id, spine) = value.global_spine()?;
    let mut args = Vec::new();
    for elim in spine {
        match elim {
            Elim::App(more) => args.extend(more.iter().cloned()),
            _ => return None,
        }
    }
    Some((id, args))
}

/// The steps of a path from the cell outward, with a range followed by an
/// element or a range read as one step of the array.
fn normalized<'r>(steps: impl IntoIterator<Item = Step<'r>>) -> Vec<Step<'r>> {
    let mut out: Vec<Step<'r>> = Vec::new();
    for step in steps {
        match (out.last().copied(), step) {
            (Some(Step::Range(from, _)), Step::Element(at)) => {
                out.pop();
                out.push(Step::Element(from.saturating_add(at)));
            }
            (Some(Step::Range(from, _)), Step::Range(at, count)) => {
                out.pop();
                out.push(Step::Range(from.saturating_add(at), count));
            }
            _ => out.push(step),
        }
    }
    out
}

/// How many contents a content counts against the limit: an empty or a whole
/// one is one, and an array or a record taken apart is the sum of its parts.
fn leaves<'r>(content: &Content<'r>) -> u64 {
    let mut count = 0u64;
    let mut todo = vec![content];
    while let Some(next) = todo.pop() {
        match next {
            Content::Empty | Content::Whole(_) => count = count.saturating_add(1),
            Content::Cells(_, items) | Content::Fields(_, items) | Content::Bytes(items, _) => {
                todo.extend(items.iter());
            }
        }
    }
    count
}

/// The content at a path of child numbers.
fn node_at<'c, 'r>(
    content: &'c mut Content<'r>,
    path: &[usize],
) -> Result<&'c mut Content<'r>, Stop> {
    let mut node = content;
    for &child in path {
        node = match node {
            Content::Cells(_, items) | Content::Fields(_, items) => {
                items.get_mut(child).ok_or(CoreError::Malformed)?
            }
            // A byte written: the bytes are no longer those of the value.
            Content::Bytes(items, was) => {
                *was = None;
                items.get_mut(child).ok_or(CoreError::Malformed)?
            }
            _ => return Err(Stop::Core(CoreError::Malformed)),
        };
    }
    Ok(node)
}

/// The same, to read.
fn node_in<'c, 'r>(
    memory: &'c Memory<'r>,
    cell: u32,
    path: &[usize],
) -> Result<&'c Content<'r>, Stop> {
    let mut node = &memory
        .cells
        .get(&cell)
        .ok_or(Stop::Core(CoreError::Malformed))?
        .content;
    for &child in path {
        node = match node {
            Content::Cells(_, items) | Content::Fields(_, items) | Content::Bytes(items, _) => {
                items.get(child).ok_or(CoreError::Malformed)?
            }
            _ => return Err(Stop::Core(CoreError::Malformed)),
        };
    }
    Ok(node)
}

/// What a value of a content stands for in the type of a later field: its
/// value when it is whole, and nothing that is read otherwise.
fn standing<'r>(content: &Content<'r>) -> Value<'r> {
    match content {
        Content::Whole(value) | Content::Bytes(_, Some(value)) => *value,
        _ => super::unread(),
    }
}

impl<'r> Run<'_, '_, 'r> {
    /// A new symbol.
    fn symbol(&mut self) -> Result<(u32, Value<'r>), Stop> {
        let number = self.memory.symbols;
        let level = SYMBOL_BASE
            .checked_add(number)
            .ok_or(Stop::CutShort(Limit::Cells))?;
        if level == u32::MAX {
            return Err(Stop::CutShort(Limit::Cells));
        }
        self.memory.symbols = number.saturating_add(1);
        Ok((number, Value::var(Lvl(level))))
    }

    /// A new cell that holds `content`, of the type `ty`, and its address.
    fn make_cell(&mut self, ty: Value<'r>, content: Content<'r>) -> Result<(u32, Value<'r>), Stop> {
        let (number, at) = self.symbol()?;
        self.hold(leaves(&content))?;
        self.memory.cells.insert(number, Cell { ty, content });
        Ok((number, at))
    }

    /// Takes a cell out of the memory: what it held no longer counts.
    fn end_cell(&mut self, number: u32) -> Result<(), Stop> {
        let cell = self
            .memory
            .cells
            .remove(&number)
            .ok_or(Stop::Core(CoreError::Malformed))?;
        self.release(leaves(&cell.content));
        Ok(())
    }

    /// The cell of a local (`lang.md` 2.10): its address, the access to it,
    /// empty, and its frame mark. `cell` is the type of what it holds and
    /// `ty` the type of the three, a term read in `env`.
    ///
    /// # Cost
    ///
    /// One step, three new symbols and one insert into each of two maps of the
    /// memory: constant time, plus a logarithmic lookup in the maps. The cell
    /// holds nothing yet, so it adds one content to the count of the limit.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::memory::Memory::open` checks this again: a new cell for a
    /// local and the frame mark that ends it (`lang.md` 2.10).
    /// `lus_kernel::strict::cells::Machine::cell` checks this again: the cell
    /// of a local and its frame mark (`lang.md` 2.10).
    ///
    /// # Called by
    ///
    /// [`crate::strict::Run::cell_of_let`].
    pub(super) fn new_cell(
        &mut self,
        env: Env<'r>,
        cell: Value<'r>,
        ty: TermId,
    ) -> Result<Value<'r>, Stop> {
        self.step()?;
        let (number, at) = self.make_cell(cell, Content::Empty)?;
        let (_, access) = self.symbol()?;
        let (frame_number, frame) = self.symbol()?;
        self.memory.frames.insert(frame_number, number);
        let ty = Lazy::new(self.cx.region(), Work::Eval(env, ty));
        Ok(Value::Tuple(ty, self.cx.region().run([at, access, frame])))
    }

    /// The end of the cell of a local, by its frame mark (`lang.md` 2.10).
    /// A mark the run did not make ends nothing it holds.
    ///
    /// # Cost
    ///
    /// One lookup of the mark, and when it ends a cell, one [`leaves`] walk of
    /// the content of that cell to take it off the count: linear in what the
    /// cell held (an array taken apart costs one for each cell of it).
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::memory::Memory::close` checks this again: the end of a cell
    /// by its frame mark (`lang.md` 2.10).
    /// `lus_kernel::strict::cells::Machine::end` checks this again: the end of
    /// the cell of a local (`lang.md` 2.10).
    ///
    /// # Called by
    ///
    /// [`crate::strict::Run::end_of_let`].
    pub(super) fn end_frame(&mut self, frame: &Value<'r>) -> Result<(), Stop> {
        let Some(mark) = number_of_symbol(frame) else {
            return Ok(());
        };
        if let Some(number) = self.memory.frames.remove(&mark) {
            self.end_cell(number)?;
        }
        Ok(())
    }

    /// What a call of `checker_heap` or `close_checker_heap` gives (`lang.md`
    /// 2.15, 4.2): the `Heap` of the checker's memory, a token and so a
    /// symbol, and `Unit` for the second, which takes it back. `None` for any
    /// other global.
    ///
    /// # Cost
    ///
    /// Constant time: a comparison with two builtins, and for either of them
    /// one step and one new symbol or one lookup of `Unit`.
    ///
    /// # Called by
    ///
    /// [`crate::strict::Run::call_global`].
    pub(super) fn checker_heap(&mut self, id: GlobalId) -> Result<Option<Value<'r>>, Stop> {
        let builtins = *self.cx.signature().builtins();
        if builtins.global(Known::MemoryCheckerHeap) == Some(id) {
            self.step()?;
            let (_, heap) = self.symbol()?;
            return Ok(Some(heap));
        }
        if builtins.global(Known::MemoryCloseCheckerHeap) != Some(id) {
            return Ok(None);
        }
        let unit = builtins
            .type_con(Known::PreludeUnit)
            .ok_or(CoreError::Malformed)?;
        let decl = self.cx.signature().type_con(unit).ok_or(CoreError::BadId)?;
        let ctor = *decl.ctors.first().ok_or(CoreError::Malformed)?;
        self.step()?;
        Ok(Some(crate::make::ctor_value(
            self.cx,
            ctor,
            self.cx.region().run(Vec::new()),
        )))
    }

    /// The function with an equation in the checker's memory a global is, if
    /// it is one.
    ///
    /// # Cost
    ///
    /// Constant time: fourteen comparisons of the builtins with `id`, one after
    /// the other. [`crate::strict::Run::call_global`] asks it at every call of
    /// a global, so every such call pays them.
    ///
    /// # Called by
    ///
    /// [`crate::strict::Run::call_global`].
    pub(super) fn memory_op(&self, id: GlobalId) -> Option<Op> {
        let builtins = self.cx.signature().builtins();
        let found = [
            (builtins.global(Known::MemoryRead), Op::Read),
            (builtins.global(Known::MemoryMoveOut), Op::MoveOut),
            (builtins.global(Known::MemoryWrite), Op::Write),
            (builtins.global(Known::MemoryReadAt), Op::ReadAt),
            (builtins.global(Known::MemoryMoveOutAt), Op::MoveOutAt),
            (builtins.global(Known::MemoryWriteAt), Op::WriteAt),
            (builtins.global(Known::MemoryIndex), Op::Index),
            (builtins.global(Known::MemorySlice), Op::Slice),
            (builtins.global(Known::MemoryAllocate), Op::Alloc),
            (builtins.global(Known::MemoryAllocateArray), Op::AllocArray),
            (builtins.global(Known::MemoryResizeArray), Op::ResizeArray),
            (builtins.global(Known::MemoryDeallocate), Op::Free),
            (builtins.global(Known::MemoryDeallocateArray), Op::FreeArray),
            (builtins.global(Known::MemoryMoveArray), Op::MoveArray),
            (builtins.global(Known::BytesFreezeBytes), Op::FreezeBytes),
        ]
        .into_iter()
        .find(|(global, _)| *global == Some(id))?;
        Some(found.1)
    }

    /// True for a value that stands for a token, or for what only the
    /// checker reads of a call: a symbol, a built-in form of memory, or the
    /// call of a function that is not in the program. What runs passes it on
    /// and takes its fields by name, and never computes with it.
    ///
    /// # Cost
    ///
    /// Constant time for a symbol or a form. For a call stuck at a global it
    /// reads the declared type of the global and whether it is erased, which
    /// the run keeps for each global, so only the first call for a global does
    /// more.
    ///
    /// # Called by
    ///
    /// [`crate::strict::Run::project`], [`crate::strict::Run::branch`].
    pub(super) fn is_a_name(&mut self, value: &Value<'r>) -> Result<bool, Stop> {
        match value {
            Value::Rigid(Head::Var(level), _) => Ok(is_symbol(*level)),
            Value::Rigid(Head::Form(_), _) => Ok(true),
            Value::Rigid(Head::Global(id, ..), spine) if !spine.is_empty() => {
                let ty = self.global_type(*id)?;
                self.erased_global(*id, &ty)
            }
            _ => Ok(false),
        }
    }

    /// True for an address inside the checker's memory: a symbol, or a place
    /// inside the cell of one. It has no value form (`lang.md` 2.15).
    ///
    /// # Cost
    ///
    /// Follows the base of a path of fields one step at a time, at most
    /// [`MAX_DEPTH`] steps, and at each step clones the value it stands at (a
    /// shared pointer, not the value) and may read a call of a builtin. Linear
    /// in the length of the path of the address.
    ///
    /// # Called by
    ///
    /// [`crate::strict::Run::stuck_at`], [`crate::strict::Run::form`],
    /// [`crate::strict::Run::captured`], [`crate::strict::Run::no_symbol`].
    pub(super) fn inside_memory(&self, value: &Value<'r>) -> bool {
        let builtins = self.cx.signature().builtins();
        let mut current = *value;
        for _ in 0..MAX_DEPTH {
            if number_of_symbol(&current).is_some() {
                return true;
            }
            current = match &current {
                Value::Rigid(Head::Form(form), _) => match &**form {
                    FormValue::Field(base, ..) | FormValue::Arm(base, ..) => *base,
                    _ => return false,
                },
                other => match call_of(other) {
                    Some((id, args))
                        if (Some(id) == builtins.global(Known::MemoryAtCell)
                            && args.len() == 4)
                            || (Some(id) == builtins.global(Known::MemoryAtOffset)
                                && args.len() == 5)
                            || (Some(id) == builtins.global(Known::MemoryRetype)
                                && args.len() == 4) =>
                    {
                        args[2]
                    }
                    _ => return false,
                },
            };
        }
        false
    }

    /// A number the run gives an index, a count or a position.
    fn count_of(&mut self, id: GlobalId, value: Value<'r>) -> Result<usize, Stop> {
        match self.whnf(value)? {
            forced if let Some((IntegerType::U64, number)) = forced.as_integer() => {
                usize::try_from(number).map_err(|_| Stop::CutShort(Limit::Cells))
            }
            Value::Rigid(Head::Var(level), _) if !is_symbol(level) => {
                Err(Stop::Stuck(Stuck::Var(level)))
            }
            other => match eval::number_of(self.cx, other, 0)? {
                Some(number) => usize::try_from(number).map_err(|_| Stop::CutShort(Limit::Cells)),
                None => Err(Stop::Stuck(Stuck::Extern(id))),
            },
        }
    }

    /// The cell an address names, and the steps from it to the place, from
    /// the cell outward. An address the run did not make is stuck at the
    /// function that asked.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::strict::cells::Machine::place_of_value` reads the same
    /// calls again, `lang.md` 2.15.
    fn place_of(&mut self, id: GlobalId, at: &Value<'r>) -> Result<(u32, Vec<Step<'r>>), Stop> {
        let builtins = *self.cx.signature().builtins();
        let mut steps = Vec::new();
        let mut current = *at;
        for _ in 0..MAX_DEPTH {
            if let Some(number) = number_of_symbol(&current) {
                if !self.memory.cells.contains_key(&number) {
                    return Err(Stop::Core(CoreError::Malformed));
                }
                return Ok((number, normalized(steps.into_iter().rev())));
            }
            match &current {
                Value::Rigid(Head::Var(level), _) if !is_symbol(*level) => {
                    return Err(Stop::Stuck(Stuck::Var(*level)));
                }
                Value::Rigid(Head::Form(form), spine) if spine.is_empty() => match &**form {
                    // A field of a constructor in a cell is a field of the
                    // record of that constructor, which the access the
                    // checker found there states (`lang.md` 2.10).
                    FormValue::Field(base, field, _) | FormValue::Arm(base, _, field) => {
                        steps.push(Step::Field(*field));
                        current = *base;
                        continue;
                    }
                    _ => return Err(Stop::Stuck(Stuck::Extern(id))),
                },
                _ => {}
            }
            if let Some((head, args)) = call_of(&current) {
                if Some(head) == builtins.global(Known::MemoryAtCell) && args.len() == 4 {
                    let at = self.count_of(id, args[3])?;
                    steps.push(Step::Element(at));
                    current = args[2];
                    continue;
                }
                if Some(head) == builtins.global(Known::MemoryAtOffset) && args.len() == 5 {
                    let from = self.count_of(id, args[3])?;
                    let count = self.count_of(id, args[4])?;
                    steps.push(Step::Range(from, count));
                    current = args[2];
                    continue;
                }
                // The same place at another type (`lang.md` 2.15).
                if Some(head) == builtins.global(Known::MemoryRetype) && args.len() == 4 {
                    steps.push(Step::View(args[1]));
                    current = args[2];
                    continue;
                }
            }
            match current {
                Value::Unfold(..) | Value::Flex(..) => current = self.whnf(current)?,
                _ => return Err(Stop::Stuck(Stuck::Extern(id))),
            }
        }
        Err(Stop::CutShort(Limit::Depth))
    }

    /// The tuple type, and its binders, of a some-type: a tuple type whose
    /// last field is `self` (`lang.md` 2.3, 2.10).
    fn some_type(&self, ty: &Value<'r>) -> Result<Option<crate::value::Closure<'r>>, Stop> {
        let Value::TupleTy(closure, _) = force(self.cx, *ty)? else {
            return Ok(None);
        };
        let Some(self_name) = self.cx.signature().some_value() else {
            return Ok(None);
        };
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?;
        match binders.last() {
            Some(last) if last.name == self_name => Ok(Some(closure)),
            _ => Ok(None),
        }
    }

    /// How a record of the type `ty` is built, and how many fields it has:
    /// the one constructor of its type, or its tuple type.
    fn shape(&self, ty: &Value<'r>) -> Result<(Record<'r>, usize), Stop> {
        let forced = force(self.cx, *ty)?;
        match &forced {
            Value::TypeCon(id, args, ..) => {
                let decl = self.cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
                let [only] = decl.ctors.as_slice() else {
                    return Err(Stop::Core(CoreError::Malformed));
                };
                let ctor = self.cx.signature().ctor(*only).ok_or(CoreError::BadId)?;
                let fields = self.cx.store().telescope_len(ctor.own_fields) as usize;
                Ok((Record::Ctor(*only, args.to_vec()), fields))
            }
            Value::TupleTy(closure, _) => {
                let fields = self.cx.store().telescope_len(closure.telescope) as usize;
                Ok((Record::Tuple(Lazy::ready(self.cx.region(), forced)), fields))
            }
            _ => Err(Stop::Core(CoreError::Malformed)),
        }
    }

    /// An array that is `.Uninitialized` is `[.Uninitialized; n]` wherever a place inside
    /// it is asked (`lang.md` 2.10): its elements, each empty, of the element
    /// type and the length its type names. So a write at an index runs after
    /// the array moved out, and in the cell of an `alloca`. A length that is
    /// no number is a cell the checker did not prove.
    fn empty_elements(&self, ty: &Value<'r>) -> Result<(Value<'r>, usize), Stop> {
        let Value::Array(parts) = force(self.cx, *ty)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let (elem, length) = (parts.0, parts.1);
        let length = eval::number_of(self.cx, length, 0)?.ok_or(CoreError::Malformed)?;
        let length = usize::try_from(length).map_err(|_| Stop::CutShort(Limit::Cells))?;
        Ok((elem, length))
    }

    /// The type of field `field` of a record built as `record`, under the
    /// fields before it as they are held.
    fn field_type(
        &self,
        record: &Record<'r>,
        items: &[Content<'r>],
        field: usize,
    ) -> Result<Value<'r>, Stop> {
        let (mut env, telescope) = match record {
            Record::Ctor(id, params) => {
                let decl = self.cx.signature().ctor(*id).ok_or(CoreError::BadId)?;
                (
                    Env::empty().extend(self.cx.region(), params.iter().cloned()),
                    decl.own_fields,
                )
            }
            Record::Tuple(ty) => match force(self.cx, ty.get(self.cx, 0)?)? {
                Value::TupleTy(closure, _) => (closure.env, closure.telescope),
                _ => return Err(Stop::Core(CoreError::Malformed)),
            },
        };
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let binder = binders.get(field).ok_or(CoreError::Malformed)?;
        for item in items.iter().take(field) {
            env = env.push(self.cx.region(), standing(item));
        }
        Ok(eval::eval(self.cx, &env, binder.ty)?)
    }

    /// `retype(T, U, at, fits)` of an address of the checker's memory: the
    /// address of the same place at `U`, the call itself, which a read or a
    /// write takes apart (`lang.md` 2.15). `None` for any other call. The
    /// proof `fits` is not read.
    ///
    /// # Cost
    ///
    /// One step, and the walk of [`Run::inside_memory`] over the address.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::strict::cells::Machine::byte_call` checks this again:
    /// the views and the bytes of the checker's memory (`lang.md` 2.15).
    pub(super) fn view_of(
        &mut self,
        id: GlobalId,
        args: &[Slot<'r>],
    ) -> Result<Option<Value<'r>>, Stop> {
        if Some(id) != self.cx.signature().builtins().global(Known::MemoryRetype) || args.len() != 4
        {
            return Ok(None);
        }
        let at = self.argument(args, 2)?;
        let at = self.whnf(at)?;
        if !self.inside_memory(&at) {
            return Ok(None);
        }
        let (from, to) = (self.argument(args, 0)?, self.argument(args, 1)?);
        self.step()?;
        let head = crate::make::global_value(self.cx, id)?;
        let values = self.cx.region().run([from, to, at, super::unread()]);
        Ok(Some(eval::apply(self.cx, head, values)?))
    }

    /// `number(n)` of `bytes.lus` at an integer literal: the byte that is
    /// that number, a value form, as a float literal is (`lang.md` 2.15).
    /// `None` for any other call.
    ///
    /// # Cost
    ///
    /// One step, and the strict weak head normal form of the argument.
    pub(super) fn byte_of(
        &mut self,
        id: GlobalId,
        args: &[Slot<'r>],
    ) -> Result<Option<Value<'r>>, Stop> {
        if Some(id) != self.cx.signature().builtins().global(Known::BytesNumber) || args.len() != 1
        {
            return Ok(None);
        }
        let digit = self.argument(args, 0)?;
        let digit = self.whnf(digit)?;
        if digit.as_integer().is_none() {
            return Ok(None);
        }
        self.step()?;
        let head = crate::make::global_value(self.cx, id)?;
        Ok(Some(eval::apply(
            self.cx,
            head,
            self.cx.region().run([digit]),
        )?))
    }

    /// The id of `retype`, where a view of the checker's memory stops.
    fn retype_id(&self) -> Result<GlobalId, Stop> {
        Ok(self
            .cx
            .signature()
            .builtins()
            .global(Known::MemoryRetype)
            .ok_or(CoreError::BadId)?)
    }

    /// The element type of `ty` where it is an array of `Byte`.
    fn byte_element(&self, ty: &Value<'r>) -> Result<Option<Value<'r>>, Stop> {
        let Value::Array(parts) = force(self.cx, *ty)? else {
            return Ok(None);
        };
        let elem = parts.0;
        Ok(self.is_byte(&elem)?.then_some(elem))
    }

    /// Whether `ty` is `Byte`.
    fn is_byte(&self, ty: &Value<'r>) -> Result<bool, Stop> {
        let byte = self.cx.signature().builtins().global(Known::PreludeByte);
        Ok(match force(self.cx, *ty)? {
            Value::Rigid(Head::Global(id, ..), spine) => spine.is_empty() && Some(id) == byte,
            _ => false,
        })
    }

    /// Whether two closed types are one, read by their formers and their
    /// arguments. It says no where it cannot tell: the place is then read
    /// through its bytes, which a view at the same type gives back.
    fn same_type(&self, one: &Value<'r>, other: &Value<'r>, rec: u32) -> Result<bool, Stop> {
        if rec >= MAX_DEPTH {
            return Ok(false);
        }
        let next = rec.saturating_add(1);
        let (one, other) = (force(self.cx, *one)?, force(self.cx, *other)?);
        Ok(match (&one, &other) {
            (Value::TypeCon(a, left, ..), Value::TypeCon(b, right, ..)) => {
                a == b && self.same_types(left, right, next)?
            }
            (Value::Ctor(a, left, ..), Value::Ctor(b, right, ..)) => {
                a == b && self.same_types(left, right, next)?
            }
            (Value::Array(a), Value::Array(b)) => {
                self.same_type(&a.0, &b.0, next)? && self.same_type(&a.1, &b.1, next)?
            }
            (Value::Rigid(Head::Global(a, ..), left), Value::Rigid(Head::Global(b, ..), right)) => {
                let args = |spine: &crate::value::Spine<'r>| -> Option<Vec<Value<'r>>> {
                    let mut out = Vec::new();
                    for elim in spine.iter() {
                        match elim {
                            Elim::App(args) => out.extend(args.iter().copied()),
                            _ => return None,
                        }
                    }
                    Some(out)
                };
                match (args(left), args(right)) {
                    (Some(left), Some(right)) => a == b && self.same_types(&left, &right, next)?,
                    _ => false,
                }
            }
            (Value::Integer(..), Value::Integer(..)) => one.as_integer() == other.as_integer(),
            _ => match (
                eval::number_of(self.cx, one, 0)?,
                eval::number_of(self.cx, other, 0)?,
            ) {
                (Some(a), Some(b)) => a == b,
                _ => false,
            },
        })
    }

    /// [`Run::same_type`] of two lists, pair by pair.
    fn same_types(&self, one: &[Value<'r>], other: &[Value<'r>], rec: u32) -> Result<bool, Stop> {
        if one.len() != other.len() {
            return Ok(false);
        }
        for (a, b) in one.iter().zip(other) {
            if !self.same_type(a, b, rec)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The number `size(ty)` of `memory.lus` gives, run here.
    fn size_of(&mut self, ty: &Value<'r>) -> Result<usize, Stop> {
        let size = self
            .cx
            .signature()
            .builtins()
            .global(Known::MemorySize)
            .ok_or(CoreError::BadId)?;
        let call = self.global(size)?;
        let args = self.cx.region().run([*ty]);
        let got = self.eliminate(call, Elim::App(args))?;
        let got = self.whnf(got)?;
        let number = eval::number_of(self.cx, got, 0)?.ok_or(Stop::Stuck(Stuck::Extern(size)))?;
        usize::try_from(number).map_err(|_| Stop::CutShort(Limit::Cells))
    }

    /// The bytes of `value: ty`, those `to_bytes` of `bytes.lus` gives, each
    /// a `Byte` or empty.
    fn bytes_of_value(
        &mut self,
        ty: &Value<'r>,
        value: Value<'r>,
    ) -> Result<Vec<Content<'r>>, Stop> {
        let builtins = *self.cx.signature().builtins();
        let to_bytes = builtins
            .global(Known::BytesToBytes)
            .ok_or(CoreError::BadId)?;
        // Its body, which the checker does not unfold where it reads a
        // call of it (`lang.md` 3.5): here it is run.
        let body = self
            .cx
            .signature()
            .global(to_bytes)
            .and_then(|decl| decl.body())
            .ok_or(Stop::Stuck(Stuck::Extern(to_bytes)))?;
        let function = eval::eval(self.cx, &Env::empty(), body)?;
        // `to_bytes` reads the value as an erased position does, an array
        // as the contents of its cells (`lang.md` 2.10).
        let value = self.erased_form(ty, value, 0)?;
        let args = self.cx.region().run([*ty, value]);
        // The bytes are erased, so they are computed as the checker computes
        // a type, and every step of that is one of the run.
        let mut rest = eval::apply(self.cx, function, args)?;
        let mut bytes = Vec::new();
        loop {
            self.step()?;
            match force(self.cx, rest)? {
                Value::Ctor(id, args, ..)
                    if Some(id) == builtins.ctor(Known::PreludeListPrepend) && args.len() == 3 =>
                {
                    let content = args.get(1).copied().ok_or(CoreError::Malformed)?;
                    rest = args.get(2).copied().ok_or(CoreError::Malformed)?;
                    bytes.push(match force(self.cx, content)? {
                        Value::Ctor(id, args, ..)
                            if Some(id) == builtins.ctor(Known::PreludeContentInitialized) =>
                        {
                            Content::Whole(args.last().copied().ok_or(CoreError::Malformed)?)
                        }
                        Value::Ctor(id, ..)
                            if Some(id) == builtins.ctor(Known::PreludeContentUninitialized) =>
                        {
                            Content::Empty
                        }
                        other => return Err(Stop::Stuck(self.stuck_at(&other)?)),
                    });
                }
                Value::Ctor(id, ..) if Some(id) == builtins.ctor(Known::PreludeListNil) => break,
                other => return Err(Stop::Stuck(self.stuck_at(&other)?)),
            }
        }
        Ok(bytes)
    }

    /// `value: ty` as an erased position reads it: each array in it, at any
    /// depth, the list of the contents of its cells, `.Initialized` of each
    /// item (`lang.md` 2.10). A value with no array in its type is itself.
    ///
    /// # Cost
    ///
    /// One walk of the value along its type: linear in its size.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::strict::cells::Machine::erased_form` checks this again:
    /// the value `to_bytes` reads (`lang.md` 2.10).
    fn erased_form(
        &mut self,
        ty: &Value<'r>,
        value: Value<'r>,
        rec: u32,
    ) -> Result<Value<'r>, Stop> {
        if rec >= MAX_DEPTH {
            return Err(Stop::CutShort(Limit::Depth));
        }
        let next = rec.saturating_add(1);
        let builtins = *self.cx.signature().builtins();
        match force(self.cx, *ty)? {
            Value::Array(parts) => {
                let elem = parts.0;
                let (Some(content), Some(full)) = (
                    builtins.type_con(Known::PreludeContent),
                    builtins.ctor(Known::PreludeContentInitialized),
                ) else {
                    return Err(Stop::Core(CoreError::BadId));
                };
                let (_, items) = self.list_parts(value)?;
                let mut cells = Vec::with_capacity(items.len());
                for item in items {
                    let Content::Whole(item) = item else {
                        return Err(Stop::Core(CoreError::Malformed));
                    };
                    let item = self.erased_form(&elem, item, next)?;
                    cells.push(crate::make::ctor_value(
                        self.cx,
                        full,
                        self.cx.region().run([elem, item]),
                    ));
                }
                let cell =
                    crate::make::type_con_value(self.cx, content, self.cx.region().run([elem]));
                self.list_of(cell, cells)
            }
            Value::TypeCon(..) | Value::TupleTy(..) => {
                let (record, items) = match self.whnf(value)? {
                    Value::Ctor(id, args, ..) => {
                        let (params, fields) = self.ctor_arity(id)?;
                        if args.len() != params.saturating_add(fields) {
                            return Err(Stop::Core(CoreError::Malformed));
                        }
                        let params: Vec<Value<'r>> = args.iter().take(params).copied().collect();
                        let items: Vec<Value<'r>> =
                            args.iter().skip(params.len()).copied().collect();
                        (Record::Ctor(id, params), items)
                    }
                    Value::Tuple(tuple, fields) => (Record::Tuple(tuple), fields.to_vec()),
                    other => return Ok(other),
                };
                let mut held: Vec<Content<'r>> = Vec::with_capacity(items.len());
                let mut out = Vec::with_capacity(items.len());
                for (field, item) in items.iter().enumerate() {
                    let field_ty = self.field_type(&record, &held, field)?;
                    held.push(Content::Whole(*item));
                    out.push(self.erased_form(&field_ty, *item, next)?);
                }
                Ok(match record {
                    Record::Ctor(id, mut params) => {
                        params.extend(out);
                        crate::make::ctor_value(self.cx, id, self.cx.region().run(params))
                    }
                    Record::Tuple(tuple) => Value::Tuple(tuple, self.cx.region().run(out)),
                })
            }
            _ => Ok(value),
        }
    }

    /// Turns the place at `path`, of the type `ty`, into its bytes, where
    /// it is not already: the bytes of its value, kept beside them, or
    /// `size(ty)` empty bytes.
    fn as_bytes(
        &mut self,
        id: GlobalId,
        cell: u32,
        path: &[usize],
        ty: &Value<'r>,
    ) -> Result<(), Stop> {
        let content = self.node(cell, path)?.clone();
        let bytes = match content {
            Content::Bytes(..) => return Ok(()),
            Content::Empty => {
                let size = self.size_of(ty)?;
                Content::Bytes(vec![Content::Empty; size], None)
            }
            other => {
                let value = self.rebuild(id, (other, ty), 0)?;
                let items = self.bytes_of_value(ty, value)?;
                Content::Bytes(items, Some(value))
            }
        };
        self.put(cell, path, bytes)
    }

    /// The value the bytes `items` of a place of the type `place` are, read
    /// at the type `at`: the value they were made from where `at` is the
    /// type of the place, the list of the bytes at a byte array, a byte,
    /// an integer from its numbers, the lowest first, and any other type
    /// by its layout ([`Run::decode`]).
    fn read_bytes(
        &mut self,
        id: GlobalId,
        items: &[Content<'r>],
        was: Option<Value<'r>>,
        (place, at): (&Value<'r>, &Value<'r>),
    ) -> Result<Value<'r>, Stop> {
        if let Some(value) = was
            && self.same_type(place, at, 0)?
        {
            return Ok(value);
        }
        let byte = |content: &Content<'r>| match content {
            Content::Whole(value) => Ok(*value),
            _ => Err(Stop::Stuck(Stuck::Owes(id))),
        };
        if let Some(elem) = self.byte_element(at)? {
            let (_, count) = self.empty_elements(at)?;
            let mut values = Vec::with_capacity(count);
            for item in items.iter().take(count) {
                values.push(byte(item)?);
            }
            if values.len() != count {
                return Err(Stop::Core(CoreError::Malformed));
            }
            return self.list_of(elem, values);
        }
        if self.is_byte(at)? {
            return byte(items.first().ok_or(CoreError::Malformed)?);
        }
        if let crate::integer::Integer::Closed(integer) =
            crate::integer::integer_at(self.cx, at, 0)?
        {
            let count = integer.width.bytes() as usize;
            let number = self
                .cx
                .signature()
                .builtins()
                .global(Known::BytesNumber)
                .ok_or(CoreError::BadId)?;
            let mut bits = 0u64;
            for (place, item) in items.iter().take(count).enumerate() {
                let value = self.whnf(byte(item)?)?;
                let digit = match call_of(&value) {
                    Some((head, args)) if head == number => match args.as_slice() {
                        [digit] => match self.whnf(*digit)?.as_integer() {
                            Some((_, digit)) => digit,
                            None => return Err(Stop::Stuck(Stuck::Extern(number))),
                        },
                        _ => return Err(Stop::Core(CoreError::Malformed)),
                    },
                    // A piece of an address has no number here.
                    _ => return Err(Stop::Stuck(Stuck::Extern(self.retype_id()?))),
                };
                bits |= (digit & 0xff) << (8 * place);
            }
            return Ok(Value::integer(integer, bits));
        }
        // Any other type is read by its layout (`lang.md` 5).
        let layout = self.layout_of(at)?;
        self.decode(id, (at, layout), items, 0, 0)
    }

    /// The layout of a closed type, as the value of `Layout` of the prelude
    /// that `layout(T)` computes to (`lang.md` 2.10, 5).
    fn layout_of(&self, ty: &Value<'r>) -> Result<Value<'r>, Stop> {
        let layout = self
            .cx
            .signature()
            .builtins()
            .global(Known::PreludeLayoutOf)
            .ok_or(CoreError::BadId)?;
        crate::layout::value(self.cx, ty, 0)?.ok_or(Stop::Stuck(Stuck::Extern(layout)))
    }

    /// Which constructor of `Layout` a layout is, by its name in the
    /// library, and its arguments.
    fn layout_parts(&self, layout: &Value<'r>) -> Result<(Known, Vec<Value<'r>>), Stop> {
        let Value::Ctor(id, args, ..) = force(self.cx, *layout)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let builtins = self.cx.signature().builtins();
        let known = LAYOUTS
            .into_iter()
            .find(|known| builtins.ctor(*known) == Some(id))
            .ok_or(CoreError::Malformed)?;
        Ok((known, args.to_vec()))
    }

    /// A closed number of a layout, as a count of bytes.
    fn layout_number(&self, value: &Value<'r>) -> Result<usize, Stop> {
        let number = eval::number_of(self.cx, *value, 0)?.ok_or(CoreError::Malformed)?;
        usize::try_from(number).map_err(|_| Stop::CutShort(Limit::Cells))
    }

    /// The size of a layout, `size_of` of the prelude.
    fn layout_size(&self, layout: &Value<'r>, rec: u32) -> Result<usize, Stop> {
        if rec >= MAX_DEPTH {
            return Err(Stop::CutShort(Limit::Depth));
        }
        let (known, args) = self.layout_parts(layout)?;
        Ok(match (known, args.as_slice()) {
            (Known::PreludeLayoutScalar | Known::PreludeLayoutRecord, [_, size, _])
            | (Known::PreludeLayoutUntagged, [_, size, _]) => self.layout_number(size)?,
            (Known::PreludeLayoutArray, [element, count]) => self
                .layout_size(element, rec.saturating_add(1))?
                .saturating_mul(self.layout_number(count)?),
            (Known::PreludeLayoutUnaligned, [inner]) => {
                self.layout_size(inner, rec.saturating_add(1))?
            }
            (Known::PreludeLayoutTagged, [_, _, _, size, _]) => self.layout_number(size)?,
            (Known::PreludeLayoutNiche, [_, _, _, _, _, size, _]) => self.layout_number(size)?,
            _ => 0,
        })
    }

    /// The link of a chain, of fields or of constructors, at `place`.
    fn chain_at(&self, chain: &Value<'r>, place: usize) -> Result<Value<'r>, Stop> {
        let mut link = *chain;
        for _ in 0..place {
            let (known, args) = self.layout_parts(&link)?;
            link = match (known, args.as_slice()) {
                (Known::PreludeLayoutField, [_, _, rest])
                | (Known::PreludeLayoutChoice, [_, rest]) => *rest,
                (Known::PreludeLayoutErased, [rest]) => *rest,
                _ => return Err(Stop::Core(CoreError::Malformed)),
            };
        }
        Ok(link)
    }

    /// The type a place inside a view of the type `view` is of, and its
    /// offset in the bytes: a field of a record, an element or a range of
    /// an array, each where the layout puts it (`lang.md` 2.15). A field of
    /// a type of several constructors, and one with no bytes, is stuck at
    /// `retype`.
    fn inside_view(
        &mut self,
        view: Value<'r>,
        steps: &[Step<'r>],
    ) -> Result<(Value<'r>, usize), Stop> {
        let stuck = || -> Result<Stop, Stop> { Ok(Stop::Stuck(Stuck::Extern(self.retype_id()?))) };
        let mut ty = view;
        let mut offset = 0usize;
        for step in steps {
            match *step {
                Step::View(other) => {
                    if !self.same_type(&ty, &other, 0)? {
                        ty = other;
                    }
                }
                Step::Field(field) => {
                    let layout = self.layout_of(&ty)?;
                    let (known, args) = self.layout_parts(&layout)?;
                    let (Known::PreludeLayoutRecord, [fields, _, _]) = (known, args.as_slice())
                    else {
                        return Err(stuck()?);
                    };
                    let link = self.chain_at(fields, field as usize)?;
                    let (known, args) = self.layout_parts(&link)?;
                    let (Known::PreludeLayoutField, [at, _, _]) = (known, args.as_slice()) else {
                        return Err(stuck()?);
                    };
                    offset = offset.saturating_add(self.layout_number(at)?);
                    let (record, count) = self.shape(&ty)?;
                    let before = vec![Content::Empty; count];
                    ty = self.field_type(&record, &before, field as usize)?;
                }
                Step::Element(element) | Step::Range(element, _) => {
                    let (elem, length) = self.empty_elements(&ty)?;
                    let size = self.layout_size(&self.layout_of(&elem)?, 0)?;
                    offset = offset.saturating_add(element.saturating_mul(size));
                    ty = match *step {
                        Step::Range(_, count) if count <= length => {
                            Self::array_type(self.cx.region(), elem, count)
                        }
                        Step::Range(..) => return Err(Stop::Core(CoreError::Malformed)),
                        _ => elem,
                    };
                }
            }
        }
        Ok((ty, offset))
    }

    /// A byte of `items` at `place`, which has to hold one.
    fn byte_at(id: GlobalId, items: &[Content<'r>], place: usize) -> Result<Value<'r>, Stop> {
        match items.get(place) {
            Some(Content::Whole(value)) => Ok(*value),
            _ => Err(Stop::Stuck(Stuck::Owes(id))),
        }
    }

    /// The number the `count` bytes of `items` from `from` are, the lowest
    /// first, where each is a `number`: `None` where one is a piece of an
    /// address.
    fn number_at(
        &mut self,
        id: GlobalId,
        items: &[Content<'r>],
        (from, count): (usize, usize),
    ) -> Result<Option<BigUint>, Stop> {
        let number = self
            .cx
            .signature()
            .builtins()
            .global(Known::BytesNumber)
            .ok_or(CoreError::BadId)?;
        let mut total = BigUint::from(0u32);
        for place in (0..count).rev() {
            let byte = self.whnf(Self::byte_at(id, items, from.saturating_add(place))?)?;
            let digit = match call_of(&byte) {
                Some((head, args)) if head == number && args.len() == 1 => {
                    match self.whnf(args[0])?.as_integer() {
                        Some((_, digit)) => digit & 0xff,
                        None => return Err(Stop::Stuck(Stuck::Extern(number))),
                    }
                }
                _ => return Ok(None),
            };
            total = (total << 8u32) + BigUint::from(digit);
        }
        Ok(Some(total))
    }

    /// The address the eight bytes of `items` from `from` are the pieces
    /// of, in order: `None` where they are not.
    fn address_at(
        &mut self,
        id: GlobalId,
        items: &[Content<'r>],
        from: usize,
    ) -> Result<Option<Value<'r>>, Stop> {
        let piece = self
            .cx
            .signature()
            .builtins()
            .global(Known::BytesPiece)
            .ok_or(CoreError::BadId)?;
        let mut found: Option<Value<'r>> = None;
        for place in 0..8usize {
            let byte = self.whnf(Self::byte_at(id, items, from.saturating_add(place))?)?;
            let Some((head, args)) = call_of(&byte) else {
                return Ok(None);
            };
            let [_, of, k] = args.as_slice() else {
                return Ok(None);
            };
            if head != piece || eval::number_of(self.cx, *k, 0)? != Some(BigUint::from(place)) {
                return Ok(None);
            }
            let of = self.whnf(*of)?;
            match found {
                None => found = Some(of),
                Some(first) if self.same_address(&first, &of, 0)? => {}
                Some(_) => return Ok(None),
            }
        }
        Ok(found)
    }

    /// Whether two addresses of the checker's memory, or two closed values,
    /// are one: the same symbol and the same path to the place.
    fn same_address(&self, one: &Value<'r>, other: &Value<'r>, rec: u32) -> Result<bool, Stop> {
        if rec >= MAX_DEPTH {
            return Ok(false);
        }
        match (number_of_symbol(one), number_of_symbol(other)) {
            (Some(a), Some(b)) => return Ok(a == b),
            (Some(_), None) | (None, Some(_)) => return Ok(false),
            (None, None) => {}
        }
        Ok(match (one, other) {
            (Value::Rigid(Head::Form(a), _), Value::Rigid(Head::Form(b), _)) => {
                match (&**a, &**b) {
                    (FormValue::Field(base, x, _), FormValue::Field(other_base, y, _)) => {
                        x == y && self.same_address(base, other_base, rec.saturating_add(1))?
                    }
                    _ => false,
                }
            }
            _ => match (call_of(one), call_of(other)) {
                (Some((f, left)), Some((g, right))) if f == g && left.len() == right.len() => {
                    let mut all = true;
                    for (a, b) in left.iter().zip(&right) {
                        let same = self.same_address(a, b, rec.saturating_add(1))?
                            || self.same_type(a, b, rec.saturating_add(1))?;
                        if !same {
                            all = false;
                            break;
                        }
                    }
                    all
                }
                _ => self.same_type(one, other, rec)?,
            },
        })
    }

    /// The value of the type `ty`, of the layout `layout`, that the bytes of
    /// `items` from `base` are (`lang.md` 3.5, 5): an integer from its
    /// numbers, a byte, an address from its eight pieces, an array element
    /// by element, a record field by field at their offsets, and a type of
    /// several constructors by its tag or its niche. A byte that holds
    /// nothing where one is read, and a tag no constructor has, are what a
    /// read owes and does not meet; anything else it does not read is stuck
    /// at `retype`.
    ///
    /// # Cost
    ///
    /// One force of each link of the layout, and one read of each byte the
    /// value has: linear in its size.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::strict::cells::Machine::decode` checks this again: the
    /// value bytes are read as by a layout (`lang.md` 2.15).
    fn decode(
        &mut self,
        id: GlobalId,
        (ty, layout): (&Value<'r>, Value<'r>),
        items: &[Content<'r>],
        base: usize,
        rec: u32,
    ) -> Result<Value<'r>, Stop> {
        if rec >= MAX_DEPTH {
            return Err(Stop::CutShort(Limit::Depth));
        }
        let next = rec.saturating_add(1);
        let retype = self.retype_id()?;
        let stuck = Stop::Stuck(Stuck::Extern(retype));
        let builtins = *self.cx.signature().builtins();
        let (known, args) = self.layout_parts(&layout)?;
        match (known, args.as_slice()) {
            (Known::PreludeLayoutScalar, [kind, size, _]) => {
                let size = self.layout_number(size)?;
                let Value::Ctor(kind, ..) = force(self.cx, *kind)? else {
                    return Err(Stop::Core(CoreError::Malformed));
                };
                if Some(kind) == builtins.ctor(Known::PreludeScalarByte) {
                    return Self::byte_at(id, items, base);
                }
                if Some(kind) == builtins.ctor(Known::PreludeScalarAddress) {
                    return self.address_at(id, items, base)?.ok_or(stuck);
                }
                if Some(kind) != builtins.ctor(Known::PreludeScalarNumber) {
                    return Err(stuck);
                }
                let crate::integer::Integer::Closed(integer) =
                    crate::integer::integer_at(self.cx, ty, 0)?
                else {
                    return Err(stuck);
                };
                let bits = self.number_at(id, items, (base, size))?.ok_or(stuck)?;
                let bits = bits.iter_u64_digits().next().unwrap_or(0);
                Ok(Value::integer(integer, bits))
            }
            (Known::PreludeLayoutArray, [element, count]) => {
                let (elem, length) = self.empty_elements(ty)?;
                if self.layout_number(count)? != length {
                    return Err(Stop::Core(CoreError::Malformed));
                }
                let stride = self.layout_size(element, 0)?;
                let mut values = Vec::with_capacity(length);
                for place in 0..length {
                    let from = base.saturating_add(place.saturating_mul(stride));
                    values.push(self.decode(id, (&elem, *element), items, from, next)?);
                }
                self.list_of(elem, values)
            }
            (Known::PreludeLayoutRecord, [fields, _, _]) => {
                let (record, _) = self.shape(ty)?;
                self.decode_record(id, record, *fields, items, (base, next))
            }
            (Known::PreludeLayoutTagged, [constructors, tag, start, _, _]) => {
                let tag = self.layout_number(tag)?;
                let start = self.layout_number(start)?;
                let place = self.number_at(id, items, (base, tag))?.ok_or(stuck)?;
                let place = usize::try_from(place).map_err(|_| Stop::Stuck(Stuck::Owes(id)))?;
                self.decode_constructor(
                    id,
                    ty,
                    (*constructors, place),
                    items,
                    (base.saturating_add(start), next),
                )
            }
            (Known::PreludeLayoutUntagged, [constructors, _, _]) => {
                let (known, _) = self.layout_parts(constructors)?;
                if known != Known::PreludeLayoutLast {
                    return Err(stuck);
                }
                self.decode_constructor(id, ty, (*constructors, 0), items, (base, next))
            }
            (Known::PreludeLayoutNiche, [constructors, held, at, width, low, _, _]) => {
                let held = self.layout_number(held)?;
                let at = self.layout_number(at)?;
                let width = self.layout_number(width)?;
                let low = eval::number_of(self.cx, *low, 0)?.ok_or(CoreError::Malformed)?;
                let place = match self.number_at(id, items, (base.saturating_add(at), width))? {
                    Some(number) => {
                        let all = BigUint::from(1u32) << (8 * width);
                        let j = ((number + &all) - (&low % &all)) % &all;
                        let Value::TypeCon(former, ..) = force(self.cx, *ty)? else {
                            return Err(Stop::Core(CoreError::Malformed));
                        };
                        let count = self
                            .cx
                            .signature()
                            .type_con(former)
                            .map_or(0, |decl| decl.ctors.len());
                        let others = BigUint::from(count.saturating_sub(1));
                        if j < others {
                            let j =
                                usize::try_from(j).map_err(|_| Stop::Core(CoreError::Malformed))?;
                            if j < held { j } else { j.saturating_add(1) }
                        } else {
                            held
                        }
                    }
                    // The pieces of an address: the address is no niche number.
                    None => held,
                };
                self.decode_constructor(id, ty, (*constructors, place), items, (base, next))
            }
            _ => Err(stuck),
        }
    }

    /// The value of the constructor at `place` of the type `ty`, whose
    /// record is the link at `place` of the chain `constructors`, read from
    /// the bytes from `base`.
    fn decode_constructor(
        &mut self,
        id: GlobalId,
        ty: &Value<'r>,
        (constructors, place): (Value<'r>, usize),
        items: &[Content<'r>],
        (base, rec): (usize, u32),
    ) -> Result<Value<'r>, Stop> {
        let Value::TypeCon(former, args, ..) = force(self.cx, *ty)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let decl = self
            .cx
            .signature()
            .type_con(former)
            .ok_or(CoreError::BadId)?;
        let params = self.cx.store().telescope_len(decl.own_params) as usize;
        // A tag past the constructors is no value of the type.
        let ctor = *decl.ctors.get(place).ok_or(Stop::Stuck(Stuck::Owes(id)))?;
        let link = self.chain_at(&constructors, place)?;
        let (known, link_args) = self.layout_parts(&link)?;
        let record = match (known, link_args.as_slice()) {
            (Known::PreludeLayoutChoice, [record, _]) | (Known::PreludeLayoutLast, [record]) => {
                *record
            }
            _ => return Err(Stop::Core(CoreError::Malformed)),
        };
        let (known, record_args) = self.layout_parts(&record)?;
        let (Known::PreludeLayoutRecord, [fields, _, _]) = (known, record_args.as_slice()) else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let params: Vec<Value<'r>> = args.iter().take(params).copied().collect();
        self.decode_record(id, Record::Ctor(ctor, params), *fields, items, (base, rec))
    }

    /// The record built as `record` whose fields are the chain `fields`,
    /// read from the bytes from `base`: a field with no bytes is a name, as
    /// in a record taken apart (`Run::rebuild`).
    fn decode_record(
        &mut self,
        id: GlobalId,
        record: Record<'r>,
        fields: Value<'r>,
        items: &[Content<'r>],
        (base, rec): (usize, u32),
    ) -> Result<Value<'r>, Stop> {
        let mut values: Vec<Content<'r>> = Vec::new();
        let mut link = fields;
        loop {
            let (known, args) = self.layout_parts(&link)?;
            link = match (known, args.as_slice()) {
                (Known::PreludeLayoutField, [at, layout, rest]) => {
                    let at = self.layout_number(at)?;
                    let field_ty = self.field_type(&record, &values, values.len())?;
                    let value = self.decode(
                        id,
                        (&field_ty, *layout),
                        items,
                        base.saturating_add(at),
                        rec,
                    )?;
                    values.push(Content::Whole(value));
                    *rest
                }
                (Known::PreludeLayoutErased, [rest]) => {
                    values.push(Content::Whole(self.symbol()?.1));
                    *rest
                }
                (Known::PreludeLayoutEnd, []) => break,
                _ => return Err(Stop::Core(CoreError::Malformed)),
            };
        }
        let values: Vec<Value<'r>> = values.iter().map(standing).collect();
        Ok(match record {
            Record::Ctor(ctor, mut params) => {
                params.extend(values);
                crate::make::ctor_value(self.cx, ctor, self.cx.region().run(params))
            }
            Record::Tuple(ty) => Value::Tuple(ty, self.cx.region().run(values)),
        })
    }

    /// A read of the place `opened` names, a place turned into its bytes,
    /// at the type `view`.
    fn read_view(
        &mut self,
        id: GlobalId,
        cell: u32,
        opened: &Opened<'r>,
        (view, offset): (Value<'r>, usize),
        moves: bool,
    ) -> Result<Value<'r>, Stop> {
        let Content::Bytes(mut items, was) = self.node(cell, &opened.path)?.clone() else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        // The value the bytes were made from is the one at offset 0 only.
        let was = was.filter(|_| offset == 0);
        let tail = items.get(offset..).ok_or(Stop::Stuck(Stuck::Owes(id)))?;
        let value = self.read_bytes(id, tail, was, (&opened.ty, &view))?;
        if moves {
            let size = self.size_of(&view)?;
            for slot in items.iter_mut().skip(offset).take(size) {
                *slot = Content::Empty;
            }
            self.put(cell, &opened.path, Content::Bytes(items, None))?;
        }
        let cells = self.cells_of(&view, &value)?;
        self.spend(cells.saturating_add(1))?;
        Ok(value)
    }

    /// A write of `value` at the type `view` over the bytes of the place
    /// `opened` names: its bytes take the place of the first ones, and the
    /// value they were made from is forgotten.
    fn write_view(
        &mut self,
        cell: u32,
        opened: &Opened<'r>,
        (view, offset): (Value<'r>, usize),
        value: Value<'r>,
    ) -> Result<(), Stop> {
        let Content::Bytes(mut items, _) = self.node(cell, &opened.path)?.clone() else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let written = match self.byte_element(&view)? {
            Some(_) => self.list_parts(value)?.1,
            None => self.bytes_of_value(&view, value)?,
        };
        if offset.saturating_add(written.len()) > items.len() {
            return Err(Stop::Core(CoreError::Malformed));
        }
        self.spend(u64::try_from(written.len()).unwrap_or(u64::MAX))?;
        for (place, byte) in written.into_iter().enumerate() {
            if let Some(slot) = items.get_mut(offset.saturating_add(place)) {
                *slot = byte;
            }
        }
        self.put(cell, &opened.path, Content::Bytes(items, None))
    }

    /// True when field `field` of a record built as `record` runs: it is
    /// neither erased nor a token, so it has a cell of its own (`lang.md`
    /// 2.10).
    fn field_runs(
        &self,
        record: &Record<'r>,
        items: &[Content<'r>],
        field: usize,
    ) -> Result<bool, Stop> {
        let telescope = match record {
            Record::Ctor(id, _) => {
                self.cx
                    .signature()
                    .ctor(*id)
                    .ok_or(CoreError::BadId)?
                    .own_fields
            }
            Record::Tuple(ty) => match force(self.cx, ty.get(self.cx, 0)?)? {
                Value::TupleTy(closure, _) => closure.telescope,
                _ => return Err(Stop::Core(CoreError::Malformed)),
            },
        };
        let written = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .get(field)
            .ok_or(CoreError::Malformed)?
            .written;
        if matches!(written, Written::Ghost | Written::Tracked) {
            return Ok(false);
        }
        let ty = self.field_type(record, items, field)?;
        Ok(!self.erased_value(&ty)?)
    }

    /// A record value taken apart: how it is built again, and its fields.
    fn record_parts(&mut self, value: Value<'r>) -> Result<(Record<'r>, Vec<Content<'r>>), Stop> {
        match self.whnf(value)? {
            Value::Ctor(id, args, ..) => {
                let (params, fields) = self.ctor_arity(id)?;
                if args.len() != params.saturating_add(fields) {
                    return Err(Stop::Core(CoreError::Malformed));
                }
                let record = Record::Ctor(id, args.iter().take(params).cloned().collect());
                let items = args
                    .iter()
                    .skip(params)
                    .cloned()
                    .map(Content::Whole)
                    .collect();
                Ok((record, items))
            }
            Value::Tuple(ty, fields) => Ok((
                Record::Tuple(ty),
                fields.iter().cloned().map(Content::Whole).collect(),
            )),
            other => Err(Stop::Stuck(self.stuck_at(&other)?)),
        }
    }

    /// A list value taken apart: the type of its elements and each element.
    fn list_parts(&mut self, value: Value<'r>) -> Result<(Value<'r>, Vec<Content<'r>>), Stop> {
        let builtins = *self.cx.signature().builtins();
        let mut rest = value;
        let mut items = Vec::new();
        loop {
            match self.whnf(rest)? {
                Value::Ctor(id, args, ..)
                    if Some(id) == builtins.ctor(Known::PreludeListPrepend) && args.len() == 3 =>
                {
                    items.push(Content::Whole(
                        args.get(1).cloned().ok_or(CoreError::Malformed)?,
                    ));
                    rest = args.get(2).cloned().ok_or(CoreError::Malformed)?;
                }
                Value::Ctor(id, args, ..)
                    if Some(id) == builtins.ctor(Known::PreludeListNil) && args.len() == 1 =>
                {
                    let elem = args.first().cloned().ok_or(CoreError::Malformed)?;
                    return Ok((elem, items));
                }
                other => return Err(Stop::Stuck(self.stuck_at(&other)?)),
            }
        }
    }

    /// Replaces the content at `path` of a cell by `content`, counting the
    /// change against the limit.
    fn put(&mut self, cell: u32, path: &[usize], content: Content<'r>) -> Result<(), Stop> {
        let added = leaves(&content);
        let root = &mut self
            .memory
            .cells
            .get_mut(&cell)
            .ok_or(Stop::Core(CoreError::Malformed))?
            .content;
        let node = node_at(root, path)?;
        let removed = leaves(node);
        *node = content;
        self.release(removed);
        self.hold(added)
    }

    /// The content at `path` of a cell.
    fn node(&mut self, cell: u32, path: &[usize]) -> Result<&Content<'r>, Stop> {
        node_in(&self.memory, cell, path)
    }

    /// Opens the place `steps` names inside a cell: each whole value on the
    /// way is taken apart once, and an empty record is taken apart into
    /// empty fields (`lang.md` 2.10). The cut of a some-type goes through to
    /// the fields of its value. An element or a range past the end of its
    /// array is no place of the cell: the call `id` that asked does not meet
    /// the `inside` it owes, and the run stops there (`lang.md` 2.10).
    fn open(&mut self, id: GlobalId, cell: u32, steps: &[Step<'r>]) -> Result<Opened<'r>, Stop> {
        let mut ty = self
            .memory
            .cells
            .get(&cell)
            .ok_or(Stop::Core(CoreError::Malformed))?
            .ty;
        let mut path = Vec::new();
        let mut at = 0;
        let mut turns = 0u32;
        while let Some(&step) = steps.get(at) {
            turns = turns.saturating_add(1);
            if turns > MAX_DEPTH.saturating_mul(4) {
                return Err(Stop::CutShort(Limit::Depth));
            }
            // The place at another type: the same place at its own type, or
            // its bytes (`lang.md` 2.15).
            if let Step::View(view) = step {
                at = at.saturating_add(1);
                if self.same_type(&ty, &view, 0)? {
                    continue;
                }
                self.as_bytes(id, cell, &path, &ty)?;
                if at == steps.len() {
                    return Ok(Opened {
                        path,
                        range: None,
                        ty,
                        view: Some((view, 0)),
                    });
                }
                // The elements of a byte array are the bytes themselves.
                if self.byte_element(&view)?.is_some() {
                    ty = view;
                    continue;
                }
                // A place inside the view is a range of the bytes, where the
                // layout of the view puts it.
                let rest = steps.get(at..).unwrap_or_default();
                let inside = self.inside_view(view, rest)?;
                return Ok(Opened {
                    path,
                    range: None,
                    ty,
                    view: Some(inside),
                });
            }
            // Bytes a write changed, at a type that is no byte array, are
            // read back as a value of it before a step goes into them.
            if let Content::Bytes(items, None) = node_in(&self.memory, cell, &path)?
                && self.byte_element(&ty)?.is_none()
            {
                let items = items.clone();
                let layout = self.layout_of(&ty)?;
                let value = self.decode(id, (&ty, layout), &items, 0, 0)?;
                self.put(cell, &path, Content::Whole(value))?;
            }
            // What is taken apart is cloned; what is only walked through is
            // read in place, so a step into a large array costs no copy.
            let split = match (node_in(&self.memory, cell, &path)?, step) {
                (Content::Whole(value), _) => Some(Some(*value)),
                (Content::Empty, _) => Some(None),
                // Bytes at a byte array are its elements; at the type they
                // were made from they are that value again.
                (Content::Bytes(items, was), Step::Element(_) | Step::Range(..))
                    if self.byte_element(&ty)?.is_some() =>
                {
                    let elem = self.byte_element(&ty)?.ok_or(CoreError::Malformed)?;
                    match step {
                        Step::Element(element) => {
                            if element >= items.len() {
                                return Err(Stop::Stuck(Stuck::Owes(id)));
                            }
                            ty = elem;
                            path.push(element);
                            at = at.saturating_add(1);
                            None
                        }
                        Step::Range(from, count) if at.saturating_add(1) == steps.len() => {
                            if from.saturating_add(count) > items.len() {
                                return Err(Stop::Stuck(Stuck::Owes(id)));
                            }
                            return Ok(Opened {
                                path,
                                range: Some((from, count)),
                                ty: elem,
                                view: None,
                            });
                        }
                        _ => {
                            let _ = was;
                            return Err(Stop::Core(CoreError::Malformed));
                        }
                    }
                }
                (Content::Bytes(_, Some(value)), _) => Some(Some(*value)),
                (Content::Bytes(_, None), _) => return Err(Stop::Core(CoreError::Malformed)),
                (Content::Fields(record, items), Step::Field(field)) => {
                    let through = match record {
                        Record::Tuple(tuple) => self.some_type(&tuple.get(self.cx, 0)?)?.is_some(),
                        Record::Ctor(..) => false,
                    };
                    let child = if through {
                        items.len().checked_sub(1).ok_or(CoreError::Malformed)?
                    } else {
                        field as usize
                    };
                    if child >= items.len() {
                        return Err(Stop::Core(CoreError::Malformed));
                    }
                    ty = self.field_type(record, items, child)?;
                    path.push(child);
                    if !through {
                        at = at.saturating_add(1);
                    }
                    None
                }
                (Content::Cells(elem, items), Step::Element(element)) => {
                    if element >= items.len() {
                        return Err(Stop::Stuck(Stuck::Owes(id)));
                    }
                    ty = *elem;
                    path.push(element);
                    at = at.saturating_add(1);
                    None
                }
                (Content::Cells(elem, items), Step::Range(from, count))
                    if at.saturating_add(1) == steps.len() =>
                {
                    if from.saturating_add(count) > items.len() {
                        return Err(Stop::Stuck(Stuck::Owes(id)));
                    }
                    return Ok(Opened {
                        path,
                        range: Some((from, count)),
                        ty: *elem,
                        view: None,
                    });
                }
                // The checker proved the place full where its read or write
                // was checked, or an array taken apart by element.
                _ => return Err(Stop::Core(CoreError::Malformed)),
            };
            match (split, step) {
                (None, _) => {}
                (Some(Some(value)), Step::Field(_)) => {
                    let (record, items) = self.record_parts(value)?;
                    self.put(cell, &path, Content::Fields(record, items))?;
                }
                (Some(Some(value)), Step::Element(_) | Step::Range(..)) => {
                    let (elem, items) = self.list_parts(value)?;
                    self.put(cell, &path, Content::Cells(elem, items))?;
                }
                (Some(None), Step::Field(_)) => {
                    let (record, fields) = self.shape(&ty)?;
                    self.put(
                        cell,
                        &path,
                        Content::Fields(record, vec![Content::Empty; fields]),
                    )?;
                }
                // An empty array is as many empty cells as its type says:
                // the cell of an `alloca`, written cell by cell (`lang.md`
                // 2.10, 4.2).
                // A view was read at the top of the loop.
                (Some(_), Step::View(_)) => return Err(Stop::Core(CoreError::Malformed)),
                (Some(None), Step::Element(_) | Step::Range(..)) => {
                    let (elem, count) = self.empty_elements(&ty)?;
                    self.put(
                        cell,
                        &path,
                        Content::Cells(elem, vec![Content::Empty; count]),
                    )?;
                }
            }
        }
        Ok(Opened {
            path,
            range: None,
            ty,
            view: None,
        })
    }

    /// The value a content holds, built again from its parts. An erased
    /// field that the record was built without is a name: nothing that runs
    /// reads it. A place that is not full, a field that runs among them,
    /// does not meet the `full` the read `id` owes, and the run stops there
    /// (`lang.md` 2.10).
    fn rebuild(
        &mut self,
        id: GlobalId,
        (content, ty): (Content<'r>, &Value<'r>),
        rec: u32,
    ) -> Result<Value<'r>, Stop> {
        if rec >= MAX_DEPTH {
            return Err(Stop::CutShort(Limit::Depth));
        }
        match content {
            Content::Empty => Err(Stop::Stuck(Stuck::Owes(id))),
            Content::Whole(value) | Content::Bytes(_, Some(value)) => Ok(value),
            // Bytes a write changed are read by the layout of the type.
            Content::Bytes(items, None) => {
                let layout = self.layout_of(ty)?;
                self.decode(id, (ty, layout), &items, 0, 0)
            }
            Content::Cells(elem, items) => {
                let mut values = Vec::with_capacity(items.len());
                for item in items {
                    values.push(self.rebuild(id, (item, &elem), rec.saturating_add(1))?);
                }
                self.list_of(elem, values)
            }
            Content::Fields(record, items) => {
                let mut values = Vec::with_capacity(items.len());
                for (field, item) in items.iter().enumerate() {
                    values.push(match item {
                        Content::Empty if self.field_runs(&record, &items, field)? => {
                            return Err(Stop::Stuck(Stuck::Owes(id)));
                        }
                        Content::Empty => self.symbol()?.1,
                        other => {
                            let field_ty = self.field_type(&record, &items, field)?;
                            self.rebuild(id, (other.clone(), &field_ty), rec.saturating_add(1))?
                        }
                    });
                }
                Ok(match record {
                    Record::Ctor(id, mut params) => {
                        params.extend(values);
                        crate::make::ctor_value(self.cx, id, self.cx.region().run(params))
                    }
                    Record::Tuple(ty) => Value::Tuple(ty, self.cx.region().run(values)),
                })
            }
        }
    }

    /// Reads the place `steps` names in a cell, and leaves it empty when the
    /// read moves.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::memory::Memory::get_place` checks this again: what a place
    /// inside a cell holds (`lang.md` 2.15).
    fn read_place(
        &mut self,
        id: GlobalId,
        cell: u32,
        steps: &[Step<'r>],
        moves: bool,
    ) -> Result<Value<'r>, Stop> {
        let opened = self.open(id, cell, steps)?;
        if let Some(view) = opened.view {
            return self.read_view(id, cell, &opened, view, moves);
        }
        match opened.range {
            None => {
                let content = self.node(cell, &opened.path)?.clone();
                if moves {
                    self.put(cell, &opened.path, Content::Empty)?;
                }
                let value = match content {
                    Content::Bytes(items, was) => {
                        self.read_bytes(id, &items, was, (&opened.ty, &opened.ty))?
                    }
                    other => self.rebuild(id, (other, &opened.ty), 0)?,
                };
                let cells = self.cells_of(&opened.ty, &value)?;
                self.spend(cells)?;
                Ok(value)
            }
            Some((from, count)) => {
                let mut values = Vec::with_capacity(count);
                for offset in 0..count {
                    let mut path = opened.path.clone();
                    path.push(from.saturating_add(offset));
                    let content = self.node(cell, &path)?.clone();
                    if moves {
                        self.put(cell, &path, Content::Empty)?;
                    }
                    let value = self.rebuild(id, (content, &opened.ty), 0)?;
                    let cells = self.cells_of(&opened.ty, &value)?;
                    self.spend(cells.saturating_add(1))?;
                    values.push(value);
                }
                self.list_of(opened.ty, values)
            }
        }
    }

    /// The start of the constructor `ctor` in the empty cell at `at`
    /// (`lang.md` 2.10): the place comes to hold `ctor` with every field
    /// empty, so its fields are written one by one and it is read whole once
    /// they are full. `id` is the function a stuck address is blamed on.
    ///
    /// # Cost
    ///
    /// One read of the place of `at` and one opening of the cell, linear in the
    /// steps of the path; one `force` of the type; then one write of the new
    /// content, linear in the fields of `ctor`.
    ///
    /// # Called by
    ///
    /// [`crate::strict::Run::begin_of_let`].
    pub(super) fn start_place(
        &mut self,
        id: GlobalId,
        at: &Value<'r>,
        ctor: CtorId,
    ) -> Result<(), Stop> {
        let (cell, steps) = self.place_of(id, at)?;
        let opened = self.open(id, cell, &steps)?;
        if opened.range.is_some() {
            return Err(Stop::Core(CoreError::Malformed));
        }
        let Value::TypeCon(type_con, args, ..) = force(self.cx, opened.ty)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let decl = self
            .cx
            .signature()
            .type_con(type_con)
            .ok_or(CoreError::BadId)?;
        let count = self.cx.store().telescope_len(decl.own_params) as usize;
        let data = self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
        let fields = self.cx.store().telescope_len(data.own_fields) as usize;
        let params = args.get(..count).ok_or(CoreError::Malformed)?.to_vec();
        let started = Content::Fields(Record::Ctor(ctor, params), vec![Content::Empty; fields]);
        self.put(cell, &opened.path, started)
    }

    /// Writes `value` at the place `steps` names in a cell.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::memory::Memory::put_place` checks this again: the write of
    /// a value at a place inside a cell (`lang.md` 2.15).
    fn write_place(
        &mut self,
        id: GlobalId,
        cell: u32,
        steps: &[Step<'r>],
        value: Value<'r>,
    ) -> Result<(), Stop> {
        let opened = self.open(id, cell, steps)?;
        if let Some(view) = opened.view {
            return self.write_view(cell, &opened, view, value);
        }
        match opened.range {
            None => {
                let cells = self.cells_of(&opened.ty, &value)?;
                self.spend(cells)?;
                self.put(cell, &opened.path, Content::Whole(value))
            }
            Some((from, count)) => {
                let (_, items) = self.list_parts(value)?;
                if items.len() != count {
                    return Err(Stop::Core(CoreError::Malformed));
                }
                for (offset, item) in items.into_iter().enumerate() {
                    if let Content::Whole(written) = &item {
                        let cells = self.cells_of(&opened.ty, written)?;
                        self.spend(cells.saturating_add(1))?;
                    }
                    let mut path = opened.path.clone();
                    path.push(from.saturating_add(offset));
                    self.put(cell, &path, item)?;
                }
                Ok(())
            }
        }
    }

    /// How many cells of arrays a value of the type `ty` holds, at every
    /// depth: each is a step where the value is read or written whole
    /// (`lang.md` 2.15). A value of any other type holds none.
    fn cells_of(&mut self, ty: &Value<'r>, value: &Value<'r>) -> Result<u64, Stop> {
        let builtins = *self.cx.signature().builtins();
        let mut total = 0u64;
        let mut todo = vec![(*ty, *value)];
        while let Some((ty, value)) = todo.pop() {
            let Value::Array(parts) = force(self.cx, ty)? else {
                continue;
            };
            let elem = parts.0;
            let mut rest = value;
            loop {
                match force(self.cx, rest)? {
                    Value::Ctor(id, args, ..)
                        if Some(id) == builtins.ctor(Known::PreludeListPrepend)
                            && args.len() == 3 =>
                    {
                        total = total.saturating_add(1);
                        let item = args.get(1).cloned().ok_or(CoreError::Malformed)?;
                        todo.push((elem, item));
                        rest = args.get(2).cloned().ok_or(CoreError::Malformed)?;
                    }
                    _ => break,
                }
            }
        }
        Ok(total)
    }

    /// The value read at a field whose cell is a some-type that leaves other
    /// fields out (`lang.md` 2.10): the tuple of those fields, as the record
    /// holds them, and of the value of the field. `None` when the place is
    /// not such a field.
    fn wrapped(
        &mut self,
        id: GlobalId,
        cell: u32,
        steps: &[Step<'r>],
        asked: &Value<'r>,
        value: &Value<'r>,
    ) -> Result<Option<Value<'r>>, Stop> {
        if !matches!(steps.last(), Some(Step::Field(_))) {
            return Ok(None);
        }
        let Some(closure) = self.some_type(asked)? else {
            return Ok(None);
        };
        let opened = self.open(id, cell, steps)?;
        if self.some_type(&opened.ty)?.is_some() {
            return Ok(None);
        }
        let Some((_, parent)) = opened.path.split_last() else {
            return Ok(None);
        };
        let names = self.field_names(cell, parent)?;
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut fields = Vec::with_capacity(binders.len());
        for binder in binders.iter().take(binders.len().saturating_sub(1)) {
            let held = match names.iter().position(|name| *name == binder.name) {
                Some(at) => {
                    let mut path = parent.to_vec();
                    path.push(at);
                    match self.node(cell, &path)? {
                        Content::Whole(found) => Some(*found),
                        _ => None,
                    }
                }
                None => None,
            };
            fields.push(match held {
                Some(found) => found,
                None => self.symbol()?.1,
            });
        }
        fields.push(*value);
        let ty = Lazy::ready(self.cx.region(), *asked);
        Ok(Some(Value::Tuple(ty, self.cx.region().run(fields))))
    }

    /// The names of the fields of the record at `path` of a cell.
    fn field_names(&mut self, cell: u32, path: &[usize]) -> Result<Vec<lus_term::ids::Name>, Stop> {
        let telescope = match self.node(cell, path)? {
            Content::Fields(Record::Ctor(id, _), _) => {
                let id = *id;
                self.cx
                    .signature()
                    .ctor(id)
                    .ok_or(CoreError::BadId)?
                    .own_fields
            }
            Content::Fields(Record::Tuple(ty), _) => {
                let ty = *ty;
                match force(self.cx, ty.get(self.cx, 0)?)? {
                    Value::TupleTy(closure, _) => closure.telescope,
                    _ => return Err(Stop::Core(CoreError::Malformed)),
                }
            }
            _ => return Ok(Vec::new()),
        };
        Ok(self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .iter()
            .map(|binder| binder.name)
            .collect())
    }

    /// The value a write of a some-type puts in the cell of a field that
    /// leaves other fields out: the value of the tuple.
    fn unwrapped(
        &mut self,
        id: GlobalId,
        cell: u32,
        steps: &[Step<'r>],
        asked: &Value<'r>,
        value: Value<'r>,
    ) -> Result<Value<'r>, Stop> {
        if !matches!(steps.last(), Some(Step::Field(_))) || self.some_type(asked)?.is_none() {
            return Ok(value);
        }
        let opened = self.open(id, cell, steps)?;
        if self.some_type(&opened.ty)?.is_some() {
            return Ok(value);
        }
        match self.whnf(value)? {
            Value::Tuple(_, fields) => Ok(fields.last().cloned().ok_or(CoreError::Malformed)?),
            other => Ok(other),
        }
    }

    /// A call of a function with an equation in the checker's memory: what
    /// it does to the memory, a step, and the tuple it gives.
    ///
    /// # Cost
    ///
    /// One step for the call, and then what the operation does, by `operation`.
    ///
    /// A read or a write of a place opens the path from the cell: each whole
    /// value on the way is taken apart once, so the first access into a value
    /// written as a whole costs its size, and later ones cost the length of the
    /// path. The read clones only the content at the place and builds the value
    /// again (`rebuild`), then counts its cells of arrays with `cells_of`,
    /// which walks the value; the write counts the value the same way. Both
    /// then walk the old and the new content with [`leaves`] to keep the count
    /// of the limit. So reading or writing a whole array of `n` cells costs
    /// `n`, and one cell of it costs the path.
    ///
    /// `index`, `slice` and `allocate` make one symbol and at most a few
    /// contents. `allocate_array` and `resize_array` make or move `count` empty
    /// cells: linear in `count`, at most `CELL_LIMIT`. `deallocate` and `deallocate_array`
    /// end one cell with a [`leaves`] walk of what it held. `move_array` counts
    /// `count` steps and copies the cells it moves.
    ///
    /// Every call also builds the type of its result (`result_type`) as a lazy
    /// value from the types of the arguments, made when something reads it.
    ///
    /// # Invariants
    ///
    /// An argument that runs is [`Slot::Ready`], and one that is erased is made
    /// only when the operation reads it. A place the run did not make stops the
    /// run at the function that asked, with `Stuck`; nothing is written to the
    /// memory then.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::strict::cells::Machine::memory_call` checks this again: the
    /// reads and writes of memory.lus on the checker's memory (`lang.md` 2.15).
    /// `lus_kernel::strict::cells::Machine::place_call` checks this again:
    /// index, slice, alloca and move_array on the checker's memory (`lang.md`
    /// 2.15).
    /// `lus_kernel::strict::heap::Machine::heap_call` checks this again: the
    /// allocators of memory.lus on the checker's memory (`lang.md` 2.15).
    ///
    /// # Called by
    ///
    /// [`crate::strict::Run::call_global`].
    pub(super) fn run_memory(
        &mut self,
        op: Op,
        id: GlobalId,
        args: Vec<Slot<'r>>,
    ) -> Result<Next<'r>, Stop> {
        if args.len() != op.arity() {
            return Err(Stop::Core(CoreError::Arity));
        }
        if let Some(places) = op.places() {
            return self.read_or_write(op, id, &args, places);
        }
        let fields = match op {
            Op::Index => self.index(id, &args)?,
            Op::Slice => self.slice(id, &args)?,
            Op::Alloc => self.alloc(id, &args)?,
            Op::AllocArray => self.alloc_array(id, &args)?,
            Op::ResizeArray => self.resize_array(id, &args)?,
            Op::Free => self.free_cell(id, &args, 3)?,
            Op::FreeArray => self.free_cell(id, &args, 4)?,
            Op::MoveArray => self.move_array(id, &args)?,
            Op::FreezeBytes => self.freeze_bytes(id, &args)?,
            _ => return Err(Stop::Core(CoreError::Malformed)),
        };
        self.result(id, &args, fields)
    }

    /// The argument at `place`, which runs, so it is ready.
    fn ready(args: &[Slot<'r>], place: usize) -> Result<Value<'r>, Stop> {
        match args.get(place) {
            Some(Slot::Ready(value)) => Ok(*value),
            _ => Err(Stop::Core(CoreError::Malformed)),
        }
    }

    /// The argument at `place`, made when it is erased.
    fn argument(&mut self, args: &[Slot<'r>], place: usize) -> Result<Value<'r>, Stop> {
        match args.get(place) {
            Some(Slot::Ready(value)) => Ok(*value),
            Some(Slot::Delayed(delayed)) => self.made(delayed),
            None => Err(Stop::Core(CoreError::Arity)),
        }
    }

    /// The type of the result of a call of `id`, under its arguments. Its
    /// erased fields and its tokens are names.
    fn result_type(&mut self, id: GlobalId, args: &[Slot<'r>]) -> Result<Lazy<'r>, Stop> {
        let values = self.values(args)?;
        let Value::Pi(closure, _) = self.global_type(id)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let env = closure.env.extend(self.cx.region(), values.iter().cloned());
        let body = closure.body;
        Ok(Lazy::new(self.cx.region(), Work::Eval(env, body)))
    }

    /// The tuple a call gives, of these fields.
    fn result(
        &mut self,
        id: GlobalId,
        args: &[Slot<'r>],
        fields: Vec<Value<'r>>,
    ) -> Result<Next<'r>, Stop> {
        let ty = self.result_type(id, args)?;
        Ok(Next::Done(Value::Tuple(ty, self.cx.region().run(fields))))
    }

    /// The type of the field `field` of the result of a call of `id`, under
    /// the fields before it.
    fn result_field_type(
        &mut self,
        id: GlobalId,
        args: &[Slot<'r>],
        before: &[Value<'r>],
        field: usize,
    ) -> Result<Value<'r>, Stop> {
        let ty = self.result_type(id, args)?.get(self.cx, 0)?;
        let Value::TupleTy(closure, _) = force(self.cx, ty)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let binder = binders.get(field).ok_or(CoreError::Malformed)?;
        let env = closure.env.extend(self.cx.region(), before.iter().cloned());
        Ok(force(self.cx, eval::eval(self.cx, &env, binder.ty)?)?)
    }

    /// `ctor` of the type `ty`, an `Option` or a `Result`, given the tuple
    /// of the made cell, which is the type of its first parameter.
    fn made_of(
        &mut self,
        ty: Value<'r>,
        ctor: Option<CtorId>,
        cell: Vec<Value<'r>>,
    ) -> Result<Value<'r>, Stop> {
        let ctor = ctor.ok_or(CoreError::Malformed)?;
        let Value::TypeCon(_, params, ..) = ty else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let inner = params.first().cloned().ok_or(CoreError::Malformed)?;
        let tuple = Value::Tuple(
            Lazy::ready(self.cx.region(), inner),
            self.cx.region().run(cell),
        );
        let mut args = params.to_vec();
        args.push(tuple);
        Ok(crate::make::ctor_value(
            self.cx,
            ctor,
            self.cx.region().run(args),
        ))
    }

    /// `Array(elem, count)`.
    fn array_type(region: &'r Region, elem: Value<'r>, count: usize) -> Value<'r> {
        let count = Value::Nat(region.nat(BigUint::from(count)));
        Value::Array(region.alloc((elem, count)))
    }

    /// A read or a write, whole or at an index.
    fn read_or_write(
        &mut self,
        op: Op,
        id: GlobalId,
        args: &[Slot<'r>],
        places: (usize, Option<usize>, Option<usize>),
    ) -> Result<Next<'r>, Stop> {
        let (at, index, written) = places;
        let address = Self::ready(args, at)?;
        let (cell, mut steps) = self.place_of(id, &address)?;
        if let Some(place) = index {
            let element = self.count_of(id, Self::ready(args, place)?)?;
            steps = normalized(steps.into_iter().chain([Step::Element(element)]));
        }
        let asked = self.argument(args, 0)?;
        let written = match written {
            None => None,
            Some(place) => Some(Self::ready(args, place)?),
        };
        self.step()?;
        let mut fields = Vec::new();
        match written {
            None => {
                let got = self.read_place(id, cell, &steps, op.moves())?;
                let got = match self.wrapped(id, cell, &steps, &asked, &got)? {
                    Some(wrapped) => wrapped,
                    None => got,
                };
                fields.push(got);
                fields.push(self.symbol()?.1);
            }
            Some(value) => {
                let value = self.unwrapped(id, cell, &steps, &asked, value)?;
                self.write_place(id, cell, &steps, value)?;
            }
        }
        fields.push(self.symbol()?.1);
        self.result(id, args, fields)
    }

    /// `index(at, i)`: the address of the cell, `at_cell(at, i)` itself, and
    /// the equation, which is `.Reflexivity`: the address is that term.
    fn index(&mut self, id: GlobalId, args: &[Slot<'r>]) -> Result<Vec<Value<'r>>, Stop> {
        let at = Self::ready(args, 2)?;
        let element = self.count_of(id, Self::ready(args, 3)?)?;
        let at_cell = self
            .cx
            .signature()
            .builtins()
            .global(Known::MemoryAtCell)
            .ok_or(CoreError::Malformed)?;
        let (elem, count) = (self.argument(args, 0)?, self.argument(args, 1)?);
        // An `i` that is not below the length does not meet the `inside`
        // `index` owes: no address past the end is given (`lang.md` 2.10).
        if let Some(length) = eval::number_of(self.cx, count, 0)?
            && BigUint::from(element) >= length
        {
            return Err(Stop::Stuck(Stuck::Owes(id)));
        }
        let head = crate::make::global_value(self.cx, at_cell)?;
        let element = Value::Nat(self.cx.region().nat(BigUint::from(element)));
        let cell = eval::apply(
            self.cx,
            head,
            self.cx.region().run([elem, count, at, element]),
        )?;
        self.step()?;
        let same = self.refl(id, args, &cell)?;
        Ok(vec![cell, same])
    }

    /// `slice(at, from, count)`: the address of the range, `at_offset(at,
    /// from, count)` itself, and the equation, `.Reflexivity` as for `index`.
    fn slice(&mut self, id: GlobalId, args: &[Slot<'r>]) -> Result<Vec<Value<'r>>, Stop> {
        let at = Self::ready(args, 2)?;
        let from = self.count_of(id, Self::ready(args, 3)?)?;
        let count = self.count_of(id, Self::ready(args, 4)?)?;
        let at_offset = self
            .cx
            .signature()
            .builtins()
            .global(Known::MemoryAtOffset)
            .ok_or(CoreError::Malformed)?;
        let (elem, length) = (self.argument(args, 0)?, self.argument(args, 1)?);
        let head = crate::make::global_value(self.cx, at_offset)?;
        let parts = vec![
            elem,
            length,
            at,
            Value::Nat(self.cx.region().nat(BigUint::from(from))),
            Value::Nat(self.cx.region().nat(BigUint::from(count))),
        ];
        let piece = eval::apply(self.cx, head, self.cx.region().run(parts))?;
        self.step()?;
        let same = self.refl(id, args, &piece)?;
        Ok(vec![piece, same])
    }

    /// `.Reflexivity` of the equation that the second field of the result of a call
    /// of `id` states of the first, `address`. An address the run gives by
    /// a term is that term, so the proof is no name of the run: a `constant`
    /// that gives it leaves the run with it (`lang.md` 2.15).
    fn refl(
        &mut self,
        id: GlobalId,
        args: &[Slot<'r>],
        address: &Value<'r>,
    ) -> Result<Value<'r>, Stop> {
        let ty = self.result_field_type(id, args, std::slice::from_ref(address), 1)?;
        Ok(eval::refl_of(self.cx, &ty, 0)?.ok_or(CoreError::Malformed)?)
    }

    /// `allocate(T)`: a new empty cell, with its access and its `Allocation`. The
    /// checker's memory never gives `.None`: past its bound the run is cut
    /// short.
    fn alloc(&mut self, id: GlobalId, args: &[Slot<'r>]) -> Result<Vec<Value<'r>>, Stop> {
        let ty = self.argument(args, 0)?;
        self.step()?;
        let (_, at) = self.make_cell(ty, Content::Empty)?;
        let state = self.symbol()?.1;
        let made = self.result_field_type(id, args, std::slice::from_ref(&state), 1)?;
        let cell = vec![at, self.symbol()?.1, self.symbol()?.1];
        let some = self
            .cx
            .signature()
            .builtins()
            .ctor(Known::PreludeOptionSome);
        Ok(vec![state, self.made_of(made, some, cell)?])
    }

    /// A new array of `count` empty cells.
    fn new_array(&mut self, elem: Value<'r>, count: usize) -> Result<Value<'r>, Stop> {
        let ty = Self::array_type(self.cx.region(), elem, count);
        let (_, at) = self.make_cell(ty, Content::Cells(elem, vec![Content::Empty; count]))?;
        Ok(at)
    }

    /// `allocate_array(T, count)`.
    fn alloc_array(&mut self, id: GlobalId, args: &[Slot<'r>]) -> Result<Vec<Value<'r>>, Stop> {
        let elem = self.argument(args, 0)?;
        let count = self.count_of(id, Self::ready(args, 3)?)?;
        self.step()?;
        let at = self.new_array(elem, count)?;
        let state = self.symbol()?.1;
        let made = self.result_field_type(id, args, std::slice::from_ref(&state), 1)?;
        let cell = vec![at, self.symbol()?.1, self.symbol()?.1];
        let some = self
            .cx
            .signature()
            .builtins()
            .ctor(Known::PreludeOptionSome);
        Ok(vec![state, self.made_of(made, some, cell)?])
    }

    /// The cell a whole allocation is at: an address inside one is no
    /// allocation, and the checker proved it is one.
    fn allocation(&mut self, id: GlobalId, at: &Value<'r>) -> Result<u32, Stop> {
        let (cell, steps) = self.place_of(id, at)?;
        if !steps.is_empty() {
            return Err(Stop::Core(CoreError::Malformed));
        }
        Ok(cell)
    }

    /// `resize_array(at, count)`: a new array that holds the cells that were
    /// kept, then empty cells, and the old one ends. The checker's memory
    /// never fails to: past its bound the run is cut short.
    fn resize_array(&mut self, id: GlobalId, args: &[Slot<'r>]) -> Result<Vec<Value<'r>>, Stop> {
        let elem = self.argument(args, 0)?;
        let old = self.allocation(id, &Self::ready(args, 4)?)?;
        let count = self.count_of(id, Self::ready(args, 6)?)?;
        self.step()?;
        // The block was allocated element by element, or written whole.
        let mut items = match self.node(old, &[])?.clone() {
            Content::Cells(_, items) => items,
            Content::Whole(list) => self.list_parts(list)?.1,
            _ => return Err(Stop::Core(CoreError::Malformed)),
        };
        items.resize(count, Content::Empty);
        self.end_cell(old)?;
        let ty = Self::array_type(self.cx.region(), elem, count);
        let (_, to) = self.make_cell(ty, Content::Cells(elem, items))?;
        let state = self.symbol()?.1;
        let made = self.result_field_type(id, args, std::slice::from_ref(&state), 1)?;
        let cell = vec![to, self.symbol()?.1, self.symbol()?.1];
        let ok = self.cx.signature().builtins().ctor(Known::PreludeResultOk);
        Ok(vec![state, self.made_of(made, ok, cell)?])
    }

    /// `deallocate(at)` and `deallocate_array(at)`: the allocation at `at`, the argument
    /// at `place`, ends.
    fn free_cell(
        &mut self,
        id: GlobalId,
        args: &[Slot<'r>],
        place: usize,
    ) -> Result<Vec<Value<'r>>, Stop> {
        let cell = self.allocation(id, &Self::ready(args, place)?)?;
        self.step()?;
        self.end_cell(cell)?;
        Ok(vec![self.symbol()?.1])
    }

    /// `move_array(count, source, target)`: each of the `count` cells of the
    /// source moves to the cell of the target at the same index, and the
    /// source is left empty.
    fn move_array(&mut self, id: GlobalId, args: &[Slot<'r>]) -> Result<Vec<Value<'r>>, Stop> {
        let count = self.count_of(id, Self::ready(args, 2)?)?;
        let (from, from_steps) = self.place_of(id, &Self::ready(args, 5)?)?;
        let (to, to_steps) = self.place_of(id, &Self::ready(args, 6)?)?;
        self.step()?;
        // Each cell moved is one step, whatever it holds (`lang.md` 2.15):
        // its content moves as it is, so it is not read or written whole.
        self.spend(u64::try_from(count).map_err(|_| Stop::CutShort(Limit::Steps))?)?;
        let mut moved = Vec::with_capacity(count);
        for element in 0..count {
            let steps = normalized(from_steps.iter().copied().chain([Step::Element(element)]));
            let opened = self.open(id, from, &steps)?;
            moved.push(self.node(from, &opened.path)?.clone());
            self.put(from, &opened.path, Content::Empty)?;
        }
        for (element, content) in moved.into_iter().enumerate() {
            let steps = normalized(to_steps.iter().copied().chain([Step::Element(element)]));
            let opened = self.open(id, to, &steps)?;
            self.put(to, &opened.path, content)?;
        }
        Ok(vec![self.symbol()?.1, self.symbol()?.1])
    }

    /// `freeze_bytes(count, at)` of `bytes.lus`: the numbers of the bytes at
    /// `at`, which stay. A byte that nothing defined becomes some number,
    /// and a piece of an address the byte of its number: neither is known
    /// here, so the run is stuck at the call (`lang.md` 2.15).
    fn freeze_bytes(&mut self, id: GlobalId, args: &[Slot<'r>]) -> Result<Vec<Value<'r>>, Stop> {
        let (cell, steps) = self.place_of(id, &Self::ready(args, 4)?)?;
        self.step()?;
        let read = match self.read_place(id, cell, &steps, false) {
            Err(Stop::Stuck(Stuck::Owes(_))) => return Err(Stop::Stuck(Stuck::Extern(id))),
            read => read?,
        };
        let (_, items) = self.list_parts(read)?;
        let number = self
            .cx
            .signature()
            .builtins()
            .global(Known::BytesNumber)
            .ok_or(CoreError::BadId)?;
        let mut digits = Vec::with_capacity(items.len());
        for item in items {
            let Content::Whole(byte) = item else {
                return Err(Stop::Stuck(Stuck::Extern(id)));
            };
            let byte = self.whnf(byte)?;
            match call_of(&byte) {
                Some((head, found)) if head == number && found.len() == 1 => {
                    digits.push(self.whnf(found[0])?);
                }
                _ => return Err(Stop::Stuck(Stuck::Extern(id))),
            }
        }
        self.spend(u64::try_from(digits.len()).unwrap_or(u64::MAX))?;
        let list = self.result_field_type(id, args, &[], 0)?;
        let Value::TypeCon(_, list_args, ..) = force(self.cx, list)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let elem = list_args.first().copied().ok_or(CoreError::Malformed)?;
        let values = self.list_of(elem, digits)?;
        Ok(vec![
            values,
            self.symbol()?.1,
            self.symbol()?.1,
            self.symbol()?.1,
            self.symbol()?.1,
        ])
    }

    /// Counts `more` contents held against the limit of the memory.
    fn hold(&mut self, more: u64) -> Result<(), Stop> {
        self.memory.held = self.memory.held.saturating_add(more);
        if self.memory.held > CELL_LIMIT {
            return Err(Stop::CutShort(Limit::Cells));
        }
        Ok(())
    }

    /// Counts `less` contents no longer held.
    fn release(&mut self, less: u64) {
        self.memory.held = self.memory.held.saturating_sub(less);
    }

    /// The list of `items`, whose elements are of the type `elem`: what an
    /// array is as a value (`lang.md` 2.10).
    ///
    /// # Cost
    ///
    /// Linear in `items`: one constructor for each item, built from the last
    /// backwards, and one more for the end of the list. The elements are
    /// shared, not copied.
    ///
    /// # Called by
    ///
    /// [`crate::strict::Run::list_term`], [`Run::rebuild`],
    /// [`Run::read_place`], [`Run::repeated`].
    pub(super) fn list_of(
        &mut self,
        elem: Value<'r>,
        items: Vec<Value<'r>>,
    ) -> Result<Value<'r>, Stop> {
        let builtins = *self.cx.signature().builtins();
        let (Some(nil), Some(cons)) = (
            builtins.ctor(Known::PreludeListNil),
            builtins.ctor(Known::PreludeListPrepend),
        ) else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let mut list = crate::make::ctor_value(self.cx, nil, self.cx.region().run([elem]));
        for item in items.into_iter().rev() {
            list = crate::make::ctor_value(self.cx, cons, self.cx.region().run([elem, item, list]));
        }
        Ok(list)
    }

    /// The list of `count` times `item`. It is as long as the source says,
    /// so it has to fit in what the memory has left.
    ///
    /// # Cost
    ///
    /// Linear in `count`: it counts `count` steps, checks the room left in the
    /// memory, builds a vector of `count` clones of `item` (shared pointers)
    /// and then the list with [`Run::list_of`]. It is refused before it is
    /// built when it is past what the memory holds.
    ///
    /// # Called by
    ///
    /// [`crate::strict::Run::repeat_term`].
    pub(super) fn repeated(
        &mut self,
        elem: Value<'r>,
        item: Value<'r>,
        count: usize,
    ) -> Result<Value<'r>, Stop> {
        let count_held = u64::try_from(count).map_err(|_| Stop::CutShort(Limit::Cells))?;
        // Each cell built is a step (`lang.md` 2.15).
        self.spend(count_held)?;
        if self.memory.held.saturating_add(count_held) > CELL_LIMIT {
            return Err(Stop::CutShort(Limit::Cells));
        }
        self.list_of(elem, vec![item; count])
    }
}
