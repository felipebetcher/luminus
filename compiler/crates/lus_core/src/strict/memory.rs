//! The checker's memory (`lang.md` 2.15): the cells a strict evaluation
//! makes, and the functions of a read and a write of `memory.lus`, which
//! have their equations here.
//!
//! **An address is a symbol.** The address of a cell the run made is a
//! variable that no scope binds, one for each cell. Nothing is known of it
//! but what its type says, which is what `lang.md` 2.10 says of the address
//! of a new cell, and it has no number: a term that asks for one is stuck.
//! No term writes it, so a value that holds one is no value form and cannot
//! leave the run.
//!
//! **A token is a symbol too.** The body that runs was counted where it was
//! checked, so the run does not count again: an access is passed and given
//! back as a name, and the cell is found by its address alone. What makes or
//! moves tokens only, a tracked function, runs nothing.
//!
//! **A cell holds a value.** It is empty, or it holds one value, or, once an
//! element of it was read or written, one value for each element. A read or
//! a write at an address inside a cell, of a field or of one element taken
//! with `index`, is not read here yet.

use std::collections::BTreeMap;

use super::{Next, Run, Slot, Stop, Stuck, Vars};
use crate::error::CoreError;
use crate::eval;
use crate::ids::{GlobalId, Lvl, TermId};
use crate::integer::IntegerType;
use crate::term::{Form, Term};
use crate::value::{Args, Env, Head, Lazy, Value};

/// The level of the first symbol. No scope is that deep.
pub(super) const SYMBOL_BASE: u32 = 1 << 30;

/// How many cells and elements the checker's memory may hold. Past it the
/// run is cut short, as it is past its steps.
const CELL_LIMIT: u64 = 1 << 24;

/// What a cell holds.
enum Content {
    /// Nothing: `.Uninit`.
    Empty,
    /// One value.
    Whole(Value),
    /// An array, element by element: the type of the elements, as the list
    /// that was written names it, and each element, `None` when it is
    /// `.Uninit`.
    Cells(Value, Vec<Option<Value>>),
}

/// The cells of one run.
#[derive(Default)]
pub(super) struct Memory {
    /// How many symbols the run made.
    symbols: u32,
    /// What each cell holds, by the number of its address.
    cells: BTreeMap<u32, Content>,
    /// The cell of a local each frame mark ends, by the numbers of the two.
    frames: BTreeMap<u32, u32>,
    /// How many values the cells hold, counted against the limit.
    held: u64,
}

/// A function of `memory.lus` that has an equation in the checker's memory.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Op {
    Read,
    MoveOut,
    Write,
    Set,
    ReadAt,
    MoveOutAt,
    WriteAt,
    SetAt,
}

impl Op {
    /// Where the address, the index and the value written stand among the
    /// arguments, and how many arguments there are.
    fn places(self) -> (usize, Option<usize>, Option<usize>, usize) {
        match self {
            Op::Read => (1, None, None, 6),
            Op::MoveOut => (1, None, None, 5),
            Op::Write => (1, None, Some(3), 4),
            Op::Set => (1, None, Some(4), 5),
            Op::ReadAt => (2, Some(5), None, 9),
            Op::MoveOutAt => (2, Some(4), None, 8),
            Op::WriteAt => (2, Some(4), Some(8), 9),
            Op::SetAt => (2, Some(4), Some(7), 8),
        }
    }
}

/// True for a value that is a symbol of the checker's memory.
pub(super) fn is_symbol(level: Lvl) -> bool {
    level.0 >= SYMBOL_BASE && level.0 != u32::MAX
}

impl Run<'_, '_> {
    /// A new symbol.
    fn symbol(&mut self) -> Result<(u32, Value), Stop> {
        let number = self.memory.symbols;
        let level = SYMBOL_BASE.checked_add(number).ok_or(Stop::CutShort)?;
        if level == u32::MAX {
            return Err(Stop::CutShort);
        }
        self.memory.symbols = number.saturating_add(1);
        Ok((number, Value::var(Lvl(level))))
    }

    /// The cell of a local (`lang.md` 2.10): its address, the access to it,
    /// empty, and its frame mark. `ty` is the type of the three, a term read
    /// in `env`.
    pub(super) fn new_cell(&mut self, env: Env, ty: TermId) -> Result<Value, Stop> {
        self.step()?;
        let (number, at) = self.symbol()?;
        let (_, access) = self.symbol()?;
        let (mark, frame) = self.symbol()?;
        self.memory.cells.insert(number, Content::Empty);
        self.memory.frames.insert(mark, number);
        let ty = Lazy::new(move |cx, depth| eval::eval_at(cx, &env, ty, depth));
        Ok(Value::Tuple(ty, Args::from(vec![at, access, frame])))
    }

    /// The end of the cell of a local, `term`, by its frame mark: the cell is
    /// gone, a step, as its making is. It gives what the lazy evaluator
    /// gives of `term`, which only the checker reads.
    pub(super) fn end_cell(
        &mut self,
        vars: &Vars,
        term: TermId,
        frame: TermId,
    ) -> Result<Value, Stop> {
        self.step()?;
        let mark = self.lazy(vars, frame)?;
        match self.whnf(mark)? {
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() && is_symbol(level) => {
                let mark = level.0.saturating_sub(SYMBOL_BASE);
                let cell = self
                    .memory
                    .frames
                    .remove(&mark)
                    .ok_or(CoreError::Malformed)?;
                self.memory.cells.remove(&cell);
            }
            other => return Err(Stop::Stuck(self.stuck_at(&other)?)),
        }
        self.lazy(vars, term)
    }

    /// True when `term` is a call that is no term, or a form of memory that
    /// makes or takes a token: it runs where it is written, whatever its
    /// binder (rule 6 of `lang.md` 1.3, 2.15).
    pub(super) fn acts(&self, term: TermId) -> bool {
        let store = self.cx.store();
        match store.term(term) {
            Some(Term::Form(id)) => store.form(id).is_some_and(Form::acts),
            Some(Term::App(fun, _)) => match store.term(fun) {
                Some(Term::Global(id)) => self.cx.signature().is_action(id),
                _ => false,
            },
            _ => false,
        }
    }

    /// What a call of `checker_heap` or `close_checker_heap` gives (`lang.md`
    /// 2.15, 4.2): the `Heap` of the checker's memory, a token and so a
    /// symbol, and `Unit` for the second, which takes it back. `None` for any
    /// other global.
    pub(super) fn checker_heap(&mut self, id: GlobalId) -> Result<Option<Value>, Stop> {
        let builtins = *self.cx.signature().builtins();
        if builtins.checker_heap == Some(id) {
            self.step()?;
            let (_, heap) = self.symbol()?;
            return Ok(Some(heap));
        }
        if builtins.close_checker_heap != Some(id) {
            return Ok(None);
        }
        let unit = builtins.unit.ok_or(CoreError::Malformed)?;
        let decl = self.cx.signature().type_con(unit).ok_or(CoreError::BadId)?;
        let ctor = *decl.ctors.first().ok_or(CoreError::Malformed)?;
        self.step()?;
        Ok(Some(Value::Ctor(ctor, Args::from(Vec::new()))))
    }

    /// The function of a read or a write a global is, if it is one.
    pub(super) fn memory_op(&self, id: GlobalId) -> Option<Op> {
        let b = self.cx.signature().builtins();
        let found = [
            (b.read, Op::Read),
            (b.move_out, Op::MoveOut),
            (b.write, Op::Write),
            (b.set, Op::Set),
            (b.read_at, Op::ReadAt),
            (b.move_out_at, Op::MoveOutAt),
            (b.write_at, Op::WriteAt),
            (b.set_at, Op::SetAt),
        ]
        .into_iter()
        .find(|(global, _)| *global == Some(id))?;
        Some(found.1)
    }

    /// True for a value that stands for a token, or for what only the
    /// checker reads of a call: a symbol, a built-in form of memory, or the
    /// call of a function that is not in the program. What runs passes it on
    /// and takes its fields by name, and never computes with it.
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

    /// The number of the cell an address names. An address the run did not
    /// make, or one inside a cell, is stuck at the function that asked.
    fn cell_of(&mut self, id: GlobalId, at: &Value) -> Result<u32, Stop> {
        match at {
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() && is_symbol(*level) => {
                let number = level.0.saturating_sub(SYMBOL_BASE);
                if self.memory.cells.contains_key(&number) {
                    Ok(number)
                } else {
                    Err(Stop::Core(CoreError::Malformed))
                }
            }
            Value::Rigid(Head::Var(level), _) if !is_symbol(*level) => {
                Err(Stop::Stuck(Stuck::Var(*level)))
            }
            _ => Err(Stop::Stuck(Stuck::Extern(id))),
        }
    }

    /// A call of a function of a read or a write: what it does to the cell,
    /// a step, and the tuple it gives.
    pub(super) fn run_memory(
        &mut self,
        op: Op,
        id: GlobalId,
        args: Vec<Slot>,
    ) -> Result<Next, Stop> {
        let (at, index, written, count) = op.places();
        if args.len() != count {
            return Err(Stop::Core(CoreError::Arity));
        }
        let ready = |place: usize| match args.get(place) {
            Some(Slot::Ready(value)) => Ok(value.clone()),
            _ => Err(Stop::Core(CoreError::Malformed)),
        };
        let cell = self.cell_of(id, &ready(at)?)?;
        let index = match index {
            None => None,
            Some(place) => match self.whnf(ready(place)?)? {
                Value::Integer(IntegerType::U64, index) => {
                    Some(usize::try_from(index).map_err(|_| Stop::CutShort)?)
                }
                Value::Rigid(Head::Var(level), _) if !is_symbol(level) => {
                    return Err(Stop::Stuck(Stuck::Var(level)));
                }
                _ => return Err(Stop::Stuck(Stuck::Extern(id))),
            },
        };
        let written = match written {
            None => None,
            Some(place) => Some(ready(place)?),
        };
        self.step()?;
        if index.is_some() {
            self.empty_elements(id, cell, &args)?;
        }
        // The first argument is the type of what is read or written, the
        // whole or one element: each cell of an array in it is a step.
        let ty = self.values(args.get(..1).unwrap_or(&[]))?;
        let ty = ty.first().cloned().ok_or(CoreError::Arity)?;
        if let Some(value) = &written {
            self.array_cells(&ty, value)?;
        }
        let got = match (index, written) {
            (None, None) => Some(self.read_whole(cell, op == Op::MoveOut)?),
            (None, Some(value)) => {
                self.write_whole(cell, value)?;
                None
            }
            (Some(index), None) => Some(self.read_element(cell, index, op == Op::MoveOutAt)?),
            (Some(index), Some(value)) => {
                self.write_element(cell, index, value)?;
                None
            }
        };
        if let Some(value) = &got {
            self.array_cells(&ty, value)?;
        }
        // The type of the result is read under every argument, so the
        // erased ones are made for it. Its erased fields and its tokens are
        // names.
        let values = self.values(&args)?;
        let Value::Pi(closure, _) = self.global_type(id)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let env = closure.env.extend(values.iter().cloned());
        let body = closure.body;
        let ty = Lazy::new(move |cx, depth| eval::eval_at(cx, &env, body, depth));
        let mut fields = Vec::new();
        if let Some(got) = got {
            fields.push(got);
            fields.push(self.symbol()?.1);
        }
        fields.push(self.symbol()?.1);
        Ok(Next::Done(Value::Tuple(ty, Args::from(fields))))
    }

    fn content(&mut self, cell: u32) -> Result<&mut Content, Stop> {
        self.memory
            .cells
            .get_mut(&cell)
            .ok_or(Stop::Core(CoreError::Malformed))
    }

    /// Counts `more` values held against the limit of the memory.
    fn hold(&mut self, more: usize) -> Result<(), Stop> {
        let more = u64::try_from(more).map_err(|_| Stop::CutShort)?;
        self.memory.held = self.memory.held.saturating_add(more);
        if self.memory.held > CELL_LIMIT {
            return Err(Stop::CutShort);
        }
        Ok(())
    }

    /// The list of `items`, whose elements are of the type `elem`: what an
    /// array is as a value (`lang.md` 2.10).
    pub(super) fn list_of(&mut self, elem: Value, items: Vec<Value>) -> Result<Value, Stop> {
        let builtins = *self.cx.signature().builtins();
        let (Some(nil), Some(cons)) = (builtins.nil, builtins.cons) else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let mut list = Value::Ctor(nil, Args::from(vec![elem.clone()]));
        for item in items.into_iter().rev() {
            list = Value::Ctor(cons, Args::from(vec![elem.clone(), item, list]));
        }
        Ok(list)
    }

    /// Counts a step for each cell of an array in `value`, of type `ty`, at
    /// every depth: what a read or a write of it whole moves (`lang.md`
    /// 2.15). A value of a type that is no array has none.
    fn array_cells(&mut self, ty: &Value, value: &Value) -> Result<(), Stop> {
        let builtins = *self.cx.signature().builtins();
        let Value::Array(of) = eval::force(self.cx, ty.clone())? else {
            return Ok(());
        };
        let elem = of.0.clone();
        let mut rest = value.clone();
        loop {
            match self.whnf(rest)? {
                Value::Ctor(id, args) if Some(id) == builtins.cons && args.len() == 3 => {
                    self.step()?;
                    let (Some(item), Some(tail)) = (args.get(1), args.get(2)) else {
                        return Err(Stop::Core(CoreError::Malformed));
                    };
                    self.array_cells(&elem, item)?;
                    rest = tail.clone();
                }
                // What is no list is stuck where it is read.
                _ => return Ok(()),
            }
        }
    }

    /// The list of `count` times `item`. It is as long as the source says,
    /// so it is counted against the limit of the memory, and each of its
    /// cells is a step (`lang.md` 2.15).
    pub(super) fn repeated(
        &mut self,
        elem: Value,
        item: Value,
        count: usize,
    ) -> Result<Value, Stop> {
        self.steps_of(u64::try_from(count).map_err(|_| Stop::CutShort)?)?;
        self.hold(count)?;
        self.list_of(elem, vec![item; count])
    }

    fn write_whole(&mut self, cell: u32, value: Value) -> Result<(), Stop> {
        self.hold(1)?;
        *self.content(cell)? = Content::Whole(value);
        Ok(())
    }

    fn read_whole(&mut self, cell: u32, moves: bool) -> Result<Value, Stop> {
        let content = self.content(cell)?;
        let (value, items) = match content {
            // The checker proved the cell full where the read was checked.
            Content::Empty => return Err(Stop::Core(CoreError::Malformed)),
            Content::Whole(value) => (Some(value.clone()), None),
            Content::Cells(elem, items) => (None, Some((elem.clone(), items.clone()))),
        };
        if moves {
            *content = Content::Empty;
        }
        match (value, items) {
            (Some(value), _) => Ok(value),
            (None, Some((elem, items))) => {
                let items: Option<Vec<Value>> = items.into_iter().collect();
                self.list_of(elem, items.ok_or(CoreError::Malformed)?)
            }
            (None, None) => Err(Stop::Core(CoreError::Malformed)),
        }
    }

    /// An array cell that is `.Uninit` is `[.Uninit; n]` to a function at an
    /// index (`lang.md` 2.10): its elements, each empty, of the element type
    /// and the length the call names. A length that is no number is stuck at
    /// the function.
    fn empty_elements(&mut self, id: GlobalId, cell: u32, args: &[Slot]) -> Result<(), Stop> {
        if !matches!(self.content(cell)?, Content::Empty) {
            return Ok(());
        }
        let (Some(elem), Some(count)) = (args.first(), args.get(1)) else {
            return Err(Stop::Core(CoreError::Arity));
        };
        let values = self.values(&[elem.clone(), count.clone()])?;
        let (Some(elem), Some(count)) = (values.first().cloned(), values.get(1).cloned()) else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let Some(count) = eval::number_of(self.cx, count, 0)? else {
            return Err(Stop::Stuck(Stuck::Extern(id)));
        };
        let count = usize::try_from(count).map_err(|_| Stop::CutShort)?;
        self.hold(count)?;
        *self.content(cell)? = Content::Cells(elem, vec![None; count]);
        Ok(())
    }

    /// Makes the content of a cell one value for each element: the list a
    /// whole write left is taken apart once.
    fn elements(&mut self, cell: u32) -> Result<(), Stop> {
        let mut rest = match self.content(cell)? {
            Content::Whole(list) => list.clone(),
            Content::Cells(..) => return Ok(()),
            Content::Empty => return Err(Stop::Core(CoreError::Malformed)),
        };
        let builtins = *self.cx.signature().builtins();
        let mut items = Vec::new();
        let elem = loop {
            match self.whnf(rest)? {
                Value::Ctor(id, args) if Some(id) == builtins.cons && args.len() == 3 => {
                    items.push(args.get(1).cloned());
                    rest = args.get(2).cloned().ok_or(CoreError::Malformed)?;
                }
                Value::Ctor(id, args) if Some(id) == builtins.nil && args.len() == 1 => {
                    break args.first().cloned().ok_or(CoreError::Malformed)?;
                }
                other => return Err(Stop::Stuck(self.stuck_at(&other)?)),
            }
        };
        self.hold(items.len())?;
        *self.content(cell)? = Content::Cells(elem, items);
        Ok(())
    }

    fn read_element(&mut self, cell: u32, index: usize, moves: bool) -> Result<Value, Stop> {
        self.elements(cell)?;
        let Content::Cells(_, items) = self.content(cell)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        let slot = items.get_mut(index).ok_or(CoreError::Malformed)?;
        let value = if moves { slot.take() } else { slot.clone() };
        Ok(value.ok_or(CoreError::Malformed)?)
    }

    fn write_element(&mut self, cell: u32, index: usize, value: Value) -> Result<(), Stop> {
        self.elements(cell)?;
        let Content::Cells(_, items) = self.content(cell)? else {
            return Err(Stop::Core(CoreError::Malformed));
        };
        *items.get_mut(index).ok_or(CoreError::Malformed)? = Some(value);
        Ok(())
    }
}
