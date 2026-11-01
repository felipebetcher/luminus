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
//! **A cell holds a value, not bytes.** It is empty, or it holds one value,
//! or, once a place inside it was read or written, a content for each field
//! or for each element. `retype` and the views of a value as bytes have no
//! equation here, and a `const` that reaches one is stuck at it.
//!
//! **A cell ends.** The end of the cell of a local, `free` and `free_array`
//! take it out of the memory, and what it held no longer counts against the
//! bound.

use std::collections::BTreeMap;

use num_bigint::BigUint;

use super::{Limit, Next, Run, Slot, Stop, Stuck};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{self, force};
use crate::ids::{CtorId, GlobalId, Lvl, TermId};
use crate::integer::IntegerType;
use crate::library::Known;
use crate::term::Written;
use crate::value::{Args, Elim, Env, FormValue, Head, Lazy, Value, Work};

/// The level of the first symbol. No scope is that deep.
pub(super) const SYMBOL_BASE: u32 = 1 << 30;

/// How many cells and elements the checker's memory may hold. Past it the
/// run is cut short, as it is past its steps.
const CELL_LIMIT: u64 = 1 << 24;

/// What a cell, or a place inside one, holds.
#[derive(Clone)]
enum Content {
    /// Nothing: `.Uninit`.
    Empty,
    /// One value.
    Whole(Value),
    /// An array, element by element: the type of the elements, as the list
    /// that was written names it, and the content of each element.
    Cells(Value, Vec<Content>),
    /// A record, field by field: how it is built again, and the content of
    /// each field.
    Fields(Record, Vec<Content>),
}

/// How a record taken apart field by field is built again.
#[derive(Clone)]
enum Record {
    /// A constructor, with the parameters of its type.
    Ctor(CtorId, Vec<Value>),
    /// A tuple, with its type.
    Tuple(Lazy),
}

/// One cell: the type of what it holds, and what it holds.
struct Cell {
    ty: Value,
    content: Content,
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
pub(super) struct Memory {
    /// How many symbols the run made.
    symbols: u32,
    /// Each cell alive, by the number of its address.
    cells: BTreeMap<u32, Cell>,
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    /// A field of the record the place holds, by its number.
    Field(u32),
    /// An element of the array the place holds.
    Element(usize),
    /// A range of the array the place holds: its first element and its
    /// length.
    Range(usize, usize),
}

/// A place inside a cell, opened: the number of each child from the root to
/// it, the range of the array there when the address is a range, and the
/// type of what the place holds.
struct Opened {
    path: Vec<usize>,
    range: Option<(usize, usize)>,
    ty: Value,
}

/// True for a value that is a symbol of the checker's memory.
pub(super) fn is_symbol(level: Lvl) -> bool {
    level.0 >= SYMBOL_BASE && level.0 != u32::MAX
}

/// The number of a symbol.
fn number_of_symbol(value: &Value) -> Option<u32> {
    match value {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() && is_symbol(*level) => {
            Some(level.0.saturating_sub(SYMBOL_BASE))
        }
        _ => None,
    }
}

/// The global a value calls and every argument it gives it, when it is a
/// call: glued, or stuck at a global with no body.
fn call_of(value: &Value) -> Option<(GlobalId, Vec<Value>)> {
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
fn normalized(steps: impl IntoIterator<Item = Step>) -> Vec<Step> {
    let mut out: Vec<Step> = Vec::new();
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
fn leaves(content: &Content) -> u64 {
    let mut count = 0u64;
    let mut todo = vec![content];
    while let Some(next) = todo.pop() {
        match next {
            Content::Empty | Content::Whole(_) => count = count.saturating_add(1),
            Content::Cells(_, items) | Content::Fields(_, items) => todo.extend(items.iter()),
        }
    }
    count
}

/// The content at a path of child numbers.
fn node_at<'c>(content: &'c mut Content, path: &[usize]) -> Result<&'c mut Content, Stop> {
    let mut node = content;
    for &child in path {
        node = match node {
            Content::Cells(_, items) | Content::Fields(_, items) => {
                items.get_mut(child).ok_or(CoreError::Malformed)?
            }
            _ => return Err(Stop::Core(CoreError::Malformed)),
        };
    }
    Ok(node)
}

/// The same, to read.
fn node_in<'c>(memory: &'c Memory, cell: u32, path: &[usize]) -> Result<&'c Content, Stop> {
    let mut node = &memory
        .cells
        .get(&cell)
        .ok_or(Stop::Core(CoreError::Malformed))?
        .content;
    for &child in path {
        node = match node {
            Content::Cells(_, items) | Content::Fields(_, items) => {
                items.get(child).ok_or(CoreError::Malformed)?
            }
            _ => return Err(Stop::Core(CoreError::Malformed)),
        };
    }
    Ok(node)
}

/// What a value of a content stands for in the type of a later field: its
/// value when it is whole, and nothing that is read otherwise.
fn standing(content: &Content) -> Value {
    match content {
        Content::Whole(value) => value.clone(),
        _ => super::unread(),
    }
}

impl Run<'_, '_> {
    /// A new symbol.
    fn symbol(&mut self) -> Result<(u32, Value), Stop> {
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
    fn make_cell(&mut self, ty: Value, content: Content) -> Result<(u32, Value), Stop> {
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
    pub(super) fn new_cell(&mut self, env: Env, cell: Value, ty: TermId) -> Result<Value, Stop> {
        self.step()?;
        let (number, at) = self.make_cell(cell, Content::Empty)?;
        let (_, access) = self.symbol()?;
        let (frame_number, frame) = self.symbol()?;
        self.memory.frames.insert(frame_number, number);
        let ty = Lazy::new(Work::Eval(env, ty));
        Ok(Value::Tuple(ty, Args::from([at, access, frame])))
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
    pub(super) fn end_frame(&mut self, frame: &Value) -> Result<(), Stop> {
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
    pub(super) fn checker_heap(&mut self, id: GlobalId) -> Result<Option<Value>, Stop> {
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
        Ok(Some(Value::Ctor(ctor, Args::from(Vec::new()))))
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
            (builtins.global(Known::MemoryAllocFunction), Op::Alloc),
            (builtins.global(Known::MemoryAllocArray), Op::AllocArray),
            (builtins.global(Known::MemoryResizeArray), Op::ResizeArray),
            (builtins.global(Known::MemoryFree), Op::Free),
            (builtins.global(Known::MemoryFreeArray), Op::FreeArray),
            (builtins.global(Known::MemoryMoveArray), Op::MoveArray),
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
    pub(super) fn is_a_name(&mut self, value: &Value) -> Result<bool, Stop> {
        match value {
            Value::Rigid(Head::Var(level), _) => Ok(is_symbol(*level)),
            Value::Rigid(Head::Form(_), _) => Ok(true),
            Value::Rigid(Head::Global(id), spine) if !spine.is_empty() => {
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
    pub(super) fn inside_memory(&self, value: &Value) -> bool {
        let builtins = self.cx.signature().builtins();
        let mut current = value.clone();
        for _ in 0..MAX_DEPTH {
            if number_of_symbol(&current).is_some() {
                return true;
            }
            current = match &current {
                Value::Rigid(Head::Form(form), _) => match &**form {
                    FormValue::Field(base, ..) | FormValue::Arm(base, ..) => base.clone(),
                    _ => return false,
                },
                other => match call_of(other) {
                    Some((id, args))
                        if (Some(id) == builtins.global(Known::MemoryAtCell)
                            && args.len() == 4)
                            || (Some(id) == builtins.global(Known::MemoryAtOffset)
                                && args.len() == 5) =>
                    {
                        args[2].clone()
                    }
                    _ => return false,
                },
            };
        }
        false
    }

    /// A number the run gives an index, a count or a position.
    fn count_of(&mut self, id: GlobalId, value: Value) -> Result<usize, Stop> {
        match self.whnf(value)? {
            Value::Integer(IntegerType::U64, number) => {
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
    fn place_of(&mut self, id: GlobalId, at: &Value) -> Result<(u32, Vec<Step>), Stop> {
        let builtins = *self.cx.signature().builtins();
        let mut steps = Vec::new();
        let mut current = at.clone();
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
                    FormValue::Field(base, field, _) => {
                        steps.push(Step::Field(*field));
                        current = base.clone();
                        continue;
                    }
                    _ => return Err(Stop::Stuck(Stuck::Extern(id))),
                },
                _ => {}
            }
            if let Some((head, args)) = call_of(&current) {
                if Some(head) == builtins.global(Known::MemoryAtCell) && args.len() == 4 {
                    let at = self.count_of(id, args[3].clone())?;
                    steps.push(Step::Element(at));
                    current = args[2].clone();
                    continue;
                }
                if Some(head) == builtins.global(Known::MemoryAtOffset) && args.len() == 5 {
                    let from = self.count_of(id, args[3].clone())?;
                    let count = self.count_of(id, args[4].clone())?;
                    steps.push(Step::Range(from, count));
                    current = args[2].clone();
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
    fn some_type(&self, ty: &Value) -> Result<Option<crate::value::Closure>, Stop> {
        let Value::TupleTy(closure, _) = force(self.cx, ty.clone())? else {
            return Ok(None);
        };
        let Some(self_name) = self.cx.signature().builtins().some_value else {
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
    fn shape(&self, ty: &Value) -> Result<(Record, usize), Stop> {
        let forced = force(self.cx, ty.clone())?;
        match &forced {
            Value::TypeCon(id, args) => {
                let decl = self.cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
                let [only] = decl.ctors.as_slice() else {
                    return Err(Stop::Core(CoreError::Malformed));
                };
                let ctor = self.cx.signature().ctor(*only).ok_or(CoreError::BadId)?;
                let fields = self.cx.store().telescope_len(ctor.fields) as usize;
                Ok((Record::Ctor(*only, args.to_vec()), fields))
            }
            Value::TupleTy(closure, _) => {
                let fields = self.cx.store().telescope_len(closure.telescope) as usize;
                Ok((Record::Tuple(Lazy::ready(forced.clone())), fields))
            }
            _ => Err(Stop::Core(CoreError::Malformed)),
        }
    }

    /// An array that is `.Uninit` is `[.Uninit; n]` wherever a place inside
    /// it is asked (`lang.md` 2.10): its elements, each empty, of the element
    /// type and the length its type names. So a write at an index runs after
    /// the array moved out, and in the cell of an `alloca`. A length that is
    /// no number is a cell the checker did not prove.
    fn empty_elements(&self, ty: &Value) -> Result<(Value, usize), Stop> {
        let Value::Array(parts) = force(self.cx, ty.clone())? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let (elem, length) = (parts.0.clone(), parts.1.clone());
        let length = eval::number_of(self.cx, length, 0)?.ok_or(CoreError::Malformed)?;
        let length = usize::try_from(length).map_err(|_| Stop::CutShort(Limit::Cells))?;
        Ok((elem, length))
    }

    /// The type of field `field` of a record built as `record`, under the
    /// fields before it as they are held.
    fn field_type(&self, record: &Record, items: &[Content], field: usize) -> Result<Value, Stop> {
        let (mut env, telescope) = match record {
            Record::Ctor(id, params) => {
                let decl = self.cx.signature().ctor(*id).ok_or(CoreError::BadId)?;
                (Env::empty().extend(params.iter().cloned()), decl.fields)
            }
            Record::Tuple(ty) => match force(self.cx, ty.get(self.cx, 0)?)? {
                Value::TupleTy(closure, _) => (closure.env.clone(), closure.telescope),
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
            env = env.push(standing(item));
        }
        Ok(eval::eval(self.cx, &env, binder.ty)?)
    }

    /// True when field `field` of a record built as `record` runs: it is
    /// neither erased nor a token, so it has a cell of its own (`lang.md`
    /// 2.10).
    fn field_runs(&self, record: &Record, items: &[Content], field: usize) -> Result<bool, Stop> {
        let telescope = match record {
            Record::Ctor(id, _) => {
                self.cx
                    .signature()
                    .ctor(*id)
                    .ok_or(CoreError::BadId)?
                    .fields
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
    fn record_parts(&mut self, value: Value) -> Result<(Record, Vec<Content>), Stop> {
        match self.whnf(value)? {
            Value::Ctor(id, args) => {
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
    fn list_parts(&mut self, value: Value) -> Result<(Value, Vec<Content>), Stop> {
        let builtins = *self.cx.signature().builtins();
        let mut rest = value;
        let mut items = Vec::new();
        loop {
            match self.whnf(rest)? {
                Value::Ctor(id, args)
                    if Some(id) == builtins.ctor(Known::PreludeListCtorCons) && args.len() == 3 =>
                {
                    items.push(Content::Whole(
                        args.get(1).cloned().ok_or(CoreError::Malformed)?,
                    ));
                    rest = args.get(2).cloned().ok_or(CoreError::Malformed)?;
                }
                Value::Ctor(id, args)
                    if Some(id) == builtins.ctor(Known::PreludeListCtorNil) && args.len() == 1 =>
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
    fn put(&mut self, cell: u32, path: &[usize], content: Content) -> Result<(), Stop> {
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
    fn node(&mut self, cell: u32, path: &[usize]) -> Result<&mut Content, Stop> {
        let root = &mut self
            .memory
            .cells
            .get_mut(&cell)
            .ok_or(Stop::Core(CoreError::Malformed))?
            .content;
        node_at(root, path)
    }

    /// Opens the place `steps` names inside a cell: each whole value on the
    /// way is taken apart once, and an empty record is taken apart into
    /// empty fields (`lang.md` 2.10). The cut of a some-type goes through to
    /// the fields of its value. An element or a range past the end of its
    /// array is no place of the cell: the call `id` that asked does not meet
    /// the `inside` it owes, and the run stops there (`lang.md` 2.10).
    fn open(&mut self, id: GlobalId, cell: u32, steps: &[Step]) -> Result<Opened, Stop> {
        let mut ty = self
            .memory
            .cells
            .get(&cell)
            .ok_or(Stop::Core(CoreError::Malformed))?
            .ty
            .clone();
        let mut path = Vec::new();
        let mut at = 0;
        let mut turns = 0u32;
        while let Some(&step) = steps.get(at) {
            turns = turns.saturating_add(1);
            if turns > MAX_DEPTH.saturating_mul(4) {
                return Err(Stop::CutShort(Limit::Depth));
            }
            // What is taken apart is cloned; what is only walked through is
            // read in place, so a step into a large array costs no copy.
            let split = match (node_in(&self.memory, cell, &path)?, step) {
                (Content::Whole(value), _) => Some(Some(value.clone())),
                (Content::Empty, _) => Some(None),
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
                    ty = elem.clone();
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
                        ty: elem.clone(),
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
        })
    }

    /// The value a content holds, built again from its parts. An erased
    /// field that the record was built without is a name: nothing that runs
    /// reads it. A place that is not full, a field that runs among them,
    /// does not meet the `full` the read `id` owes, and the run stops there
    /// (`lang.md` 2.10).
    fn rebuild(&mut self, id: GlobalId, content: Content, rec: u32) -> Result<Value, Stop> {
        if rec >= MAX_DEPTH {
            return Err(Stop::CutShort(Limit::Depth));
        }
        match content {
            Content::Empty => Err(Stop::Stuck(Stuck::Owes(id))),
            Content::Whole(value) => Ok(value),
            Content::Cells(elem, items) => {
                let mut values = Vec::with_capacity(items.len());
                for item in items {
                    values.push(self.rebuild(id, item, rec.saturating_add(1))?);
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
                        other => self.rebuild(id, other.clone(), rec.saturating_add(1))?,
                    });
                }
                Ok(match record {
                    Record::Ctor(id, mut params) => {
                        params.extend(values);
                        Value::Ctor(id, Args::from(params))
                    }
                    Record::Tuple(ty) => Value::Tuple(ty, Args::from(values)),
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
        steps: &[Step],
        moves: bool,
    ) -> Result<Value, Stop> {
        let opened = self.open(id, cell, steps)?;
        match opened.range {
            None => {
                let content = self.node(cell, &opened.path)?.clone();
                if moves {
                    self.put(cell, &opened.path, Content::Empty)?;
                }
                let value = self.rebuild(id, content, 0)?;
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
                    let value = self.rebuild(id, content, 0)?;
                    let cells = self.cells_of(&opened.ty, &value)?;
                    self.spend(cells.saturating_add(1))?;
                    values.push(value);
                }
                self.list_of(opened.ty, values)
            }
        }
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
        steps: &[Step],
        value: Value,
    ) -> Result<(), Stop> {
        let opened = self.open(id, cell, steps)?;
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
    fn cells_of(&mut self, ty: &Value, value: &Value) -> Result<u64, Stop> {
        let builtins = *self.cx.signature().builtins();
        let mut total = 0u64;
        let mut todo = vec![(ty.clone(), value.clone())];
        while let Some((ty, value)) = todo.pop() {
            let Value::Array(parts) = force(self.cx, ty)? else {
                continue;
            };
            let elem = parts.0.clone();
            let mut rest = value;
            loop {
                match force(self.cx, rest)? {
                    Value::Ctor(id, args)
                        if Some(id) == builtins.ctor(Known::PreludeListCtorCons)
                            && args.len() == 3 =>
                    {
                        total = total.saturating_add(1);
                        let item = args.get(1).cloned().ok_or(CoreError::Malformed)?;
                        todo.push((elem.clone(), item));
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
        steps: &[Step],
        asked: &Value,
        value: &Value,
    ) -> Result<Option<Value>, Stop> {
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
                        Content::Whole(found) => Some(found.clone()),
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
        fields.push(value.clone());
        let ty = Lazy::ready(asked.clone());
        Ok(Some(Value::Tuple(ty, Args::from(fields))))
    }

    /// The names of the fields of the record at `path` of a cell.
    fn field_names(&mut self, cell: u32, path: &[usize]) -> Result<Vec<crate::ids::Name>, Stop> {
        let telescope = match self.node(cell, path)? {
            Content::Fields(Record::Ctor(id, _), _) => {
                let id = *id;
                self.cx.signature().ctor(id).ok_or(CoreError::BadId)?.fields
            }
            Content::Fields(Record::Tuple(ty), _) => {
                let ty = ty.clone();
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
        steps: &[Step],
        asked: &Value,
        value: Value,
    ) -> Result<Value, Stop> {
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
    /// One step for the call, and then what the operation does, by `op`.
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
    /// `index`, `slice` and `alloc` make one symbol and at most a few
    /// contents. `alloc_array` and `resize_array` make or move `count` empty
    /// cells: linear in `count`, at most `CELL_LIMIT`. `free` and `free_array`
    /// end one cell with a [`leaves`] walk of what it held. `move_array` counts
    /// `len` steps and copies the cells it moves.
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
        args: Vec<Slot>,
    ) -> Result<Next, Stop> {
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
            _ => return Err(Stop::Core(CoreError::Malformed)),
        };
        self.result(id, &args, fields)
    }

    /// The argument at `place`, which runs, so it is ready.
    fn ready(args: &[Slot], place: usize) -> Result<Value, Stop> {
        match args.get(place) {
            Some(Slot::Ready(value)) => Ok(value.clone()),
            _ => Err(Stop::Core(CoreError::Malformed)),
        }
    }

    /// The argument at `place`, made when it is erased.
    fn argument(&mut self, args: &[Slot], place: usize) -> Result<Value, Stop> {
        match args.get(place) {
            Some(Slot::Ready(value)) => Ok(value.clone()),
            Some(Slot::Delayed(delayed)) => self.made(delayed),
            None => Err(Stop::Core(CoreError::Arity)),
        }
    }

    /// The type of the result of a call of `id`, under its arguments. Its
    /// erased fields and its tokens are names.
    fn result_type(&mut self, id: GlobalId, args: &[Slot]) -> Result<Lazy, Stop> {
        let values = self.values(args)?;
        let Value::Pi(closure, _) = self.global_type(id)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let env = closure.env.extend(values.iter().cloned());
        let body = closure.body;
        Ok(Lazy::new(Work::Eval(env, body)))
    }

    /// The tuple a call gives, of these fields.
    fn result(&mut self, id: GlobalId, args: &[Slot], fields: Vec<Value>) -> Result<Next, Stop> {
        let ty = self.result_type(id, args)?;
        Ok(Next::Done(Value::Tuple(ty, Args::from(fields))))
    }

    /// The type of the field `field` of the result of a call of `id`, under
    /// the fields before it.
    fn result_field_type(
        &mut self,
        id: GlobalId,
        args: &[Slot],
        before: &[Value],
        field: usize,
    ) -> Result<Value, Stop> {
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
        let env = closure.env.extend(before.iter().cloned());
        Ok(force(self.cx, eval::eval(self.cx, &env, binder.ty)?)?)
    }

    /// `ctor` of the type `ty`, an `Option` or a `Result`, given the tuple
    /// of the made cell, which is the type of its first parameter.
    fn made_of(
        &mut self,
        ty: Value,
        ctor: Option<CtorId>,
        cell: Vec<Value>,
    ) -> Result<Value, Stop> {
        let ctor = ctor.ok_or(CoreError::Malformed)?;
        let Value::TypeCon(_, params) = ty else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let inner = params.first().cloned().ok_or(CoreError::Malformed)?;
        let tuple = Value::Tuple(Lazy::ready(inner), Args::from(cell));
        let mut args = params.to_vec();
        args.push(tuple);
        Ok(Value::Ctor(ctor, Args::from(args)))
    }

    /// `Array(elem, count)`.
    fn array_type(elem: Value, count: usize) -> Value {
        let count = Value::Nat(BigUint::from(count));
        Value::Array(std::rc::Rc::new((elem, count)))
    }

    /// A read or a write, whole or at an index.
    fn read_or_write(
        &mut self,
        op: Op,
        id: GlobalId,
        args: &[Slot],
        places: (usize, Option<usize>, Option<usize>),
    ) -> Result<Next, Stop> {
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
    /// the equation, which is `.Refl`: the address is that term.
    fn index(&mut self, id: GlobalId, args: &[Slot]) -> Result<Vec<Value>, Stop> {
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
        if let Some(length) = eval::number_of(self.cx, count.clone(), 0)?
            && BigUint::from(element) >= length
        {
            return Err(Stop::Stuck(Stuck::Owes(id)));
        }
        let head = eval::global_value(self.cx, at_cell)?;
        let element = Value::Nat(BigUint::from(element));
        let cell = eval::apply(self.cx, head, Args::from([elem, count, at, element]))?;
        self.step()?;
        let same = self.refl(id, args, &cell)?;
        Ok(vec![cell, same])
    }

    /// `slice(at, from, count)`: the address of the range, `at_offset(at,
    /// from, count)` itself, and the equation, `.Refl` as for `index`.
    fn slice(&mut self, id: GlobalId, args: &[Slot]) -> Result<Vec<Value>, Stop> {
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
        let head = eval::global_value(self.cx, at_offset)?;
        let parts = vec![
            elem,
            length,
            at,
            Value::Nat(BigUint::from(from)),
            Value::Nat(BigUint::from(count)),
        ];
        let piece = eval::apply(self.cx, head, Args::from(parts))?;
        self.step()?;
        let same = self.refl(id, args, &piece)?;
        Ok(vec![piece, same])
    }

    /// `.Refl` of the equation that the second field of the result of a call
    /// of `id` states of the first, `address`. An address the run gives by
    /// a term is that term, so the proof is no name of the run: a `const`
    /// that gives it leaves the run with it (`lang.md` 2.15).
    fn refl(&mut self, id: GlobalId, args: &[Slot], address: &Value) -> Result<Value, Stop> {
        let ty = self.result_field_type(id, args, std::slice::from_ref(address), 1)?;
        Ok(eval::refl_of(self.cx, &ty, 0)?.ok_or(CoreError::Malformed)?)
    }

    /// `alloc(T)`: a new empty cell, with its access and its `Alloc`. The
    /// checker's memory never gives `.None`: past its bound the run is cut
    /// short.
    fn alloc(&mut self, id: GlobalId, args: &[Slot]) -> Result<Vec<Value>, Stop> {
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
            .ctor(Known::PreludeOptionCtorSome);
        Ok(vec![state, self.made_of(made, some, cell)?])
    }

    /// A new array of `count` empty cells.
    fn new_array(&mut self, elem: Value, count: usize) -> Result<Value, Stop> {
        let ty = Self::array_type(elem.clone(), count);
        let (_, at) = self.make_cell(ty, Content::Cells(elem, vec![Content::Empty; count]))?;
        Ok(at)
    }

    /// `alloc_array(T, count)`.
    fn alloc_array(&mut self, id: GlobalId, args: &[Slot]) -> Result<Vec<Value>, Stop> {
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
            .ctor(Known::PreludeOptionCtorSome);
        Ok(vec![state, self.made_of(made, some, cell)?])
    }

    /// The cell a whole allocation is at: an address inside one is no
    /// allocation, and the checker proved it is one.
    fn allocation(&mut self, id: GlobalId, at: &Value) -> Result<u32, Stop> {
        let (cell, steps) = self.place_of(id, at)?;
        if !steps.is_empty() {
            return Err(Stop::Core(CoreError::Malformed));
        }
        Ok(cell)
    }

    /// `resize_array(at, count)`: a new array that holds the cells that were
    /// kept, then empty cells, and the old one ends. The checker's memory
    /// never fails to: past its bound the run is cut short.
    fn resize_array(&mut self, id: GlobalId, args: &[Slot]) -> Result<Vec<Value>, Stop> {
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
        let ty = Self::array_type(elem.clone(), count);
        let (_, to) = self.make_cell(ty, Content::Cells(elem, items))?;
        let state = self.symbol()?.1;
        let made = self.result_field_type(id, args, std::slice::from_ref(&state), 1)?;
        let cell = vec![to, self.symbol()?.1, self.symbol()?.1];
        let ok = self
            .cx
            .signature()
            .builtins()
            .ctor(Known::PreludeResultCtorOk);
        Ok(vec![state, self.made_of(made, ok, cell)?])
    }

    /// `free(at)` and `free_array(at)`: the allocation at `at`, the argument
    /// at `place`, ends.
    fn free_cell(&mut self, id: GlobalId, args: &[Slot], place: usize) -> Result<Vec<Value>, Stop> {
        let cell = self.allocation(id, &Self::ready(args, place)?)?;
        self.step()?;
        self.end_cell(cell)?;
        Ok(vec![self.symbol()?.1])
    }

    /// `move_array(count, source, target)`: each of the `count` cells of the
    /// source moves to the cell of the target at the same index, and the
    /// source is left empty.
    fn move_array(&mut self, id: GlobalId, args: &[Slot]) -> Result<Vec<Value>, Stop> {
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
    pub(super) fn list_of(&mut self, elem: Value, items: Vec<Value>) -> Result<Value, Stop> {
        let builtins = *self.cx.signature().builtins();
        let (Some(nil), Some(cons)) = (
            builtins.ctor(Known::PreludeListCtorNil),
            builtins.ctor(Known::PreludeListCtorCons),
        ) else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let mut list = Value::Ctor(nil, Args::from([elem.clone()]));
        for item in items.into_iter().rev() {
            list = Value::Ctor(cons, Args::from([elem.clone(), item, list]));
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
        elem: Value,
        item: Value,
        count: usize,
    ) -> Result<Value, Stop> {
        let count_held = u64::try_from(count).map_err(|_| Stop::CutShort(Limit::Cells))?;
        // Each cell built is a step (`lang.md` 2.15).
        self.spend(count_held)?;
        if self.memory.held.saturating_add(count_held) > CELL_LIMIT {
            return Err(Stop::CutShort(Limit::Cells));
        }
        self.list_of(elem, vec![item; count])
    }
}
