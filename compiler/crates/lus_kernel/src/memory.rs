//! The memory the strict evaluator runs in (`lang.md` 2.15): the cells of
//! the locals with an address that a `const` makes while it is computed, and
//! the cells of the checker's heap.
//!
//! An address is a symbol, never a number: the variable that the cell was
//! made with. Each cell keeps the type it was made at. A cell holds nothing,
//! a value, the cells of an array, or the cells of the fields of a record
//! (`lang.md` 2.10: each field of a record in a cell is a cell, and each
//! element of an array in a cell). A path of steps names a cell inside a
//! cell, and a write there changes that one in place. A value is spread
//! into the cells of its fields or its elements where a path first goes
//! into it, and that changes nothing of what the cell holds. The frame mark
//! of a cell is a symbol too, and the cell ends with it.
//!
//! The memory is bounded by `MAX_SLOTS`, counted over the cells alive: a
//! value is one slot, and an array or a record spread is one slot for each
//! of its cells. A run that asks for more is cut short, as it is past its
//! steps: a limit of the compiler, not of the language.

use std::collections::BTreeMap;

use lus_core::ids::{CtorId, Lvl};

use crate::value::Value;

/// How many slots the cells alive may hold together.
pub const MAX_SLOTS: u64 = 1 << 24;

/// What a cell holds.
#[derive(Clone, Debug, Default)]
pub(crate) enum Content {
    /// Nothing: the cell was not written, or its value moved out.
    #[default]
    Empty,
    /// A value, whole.
    Value(Value),
    /// The cells of an array of that element type, the first one first.
    Array(Value, Vec<Content>),
    /// The cells of the fields of a record, every field in order, the
    /// erased ones too, which hold a value that runs nowhere.
    Record(Whole, Vec<Content>),
}

/// What a record spread into the cells of its fields is again, once each
/// field is read back.
#[derive(Clone, Debug)]
pub(crate) enum Whole {
    /// A constructor, applied to the parameters of its type.
    Ctor(CtorId, Vec<Value>),
    /// A tuple.
    Tuple,
}

/// One step of a path inside a cell.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Step {
    /// The cell of the field of that number of a record spread.
    Field(usize),
    /// The cell at that index of an array spread.
    Element(u64),
}

impl Content {
    /// How many slots the content takes: one, or the slots of its cells.
    fn slots(&self) -> u64 {
        // The walk keeps its own list, so an array of arrays costs no stack.
        let mut total: u64 = 0;
        let mut todo: Vec<&Content> = vec![self];
        while let Some(content) = todo.pop() {
            match content {
                Content::Empty | Content::Value(_) => total = total.saturating_add(1),
                Content::Array(_, cells) | Content::Record(_, cells) => todo.extend(cells.iter()),
            }
        }
        total
    }

    /// Moves every value the content holds into `out`.
    pub(crate) fn values_into(self, out: &mut Vec<Value>) {
        let mut todo: Vec<Content> = vec![self];
        while let Some(content) = todo.pop() {
            match content {
                Content::Empty => {}
                Content::Value(value) => out.push(value),
                Content::Array(elem, cells) => {
                    out.push(elem);
                    todo.extend(cells);
                }
                Content::Record(whole, cells) => {
                    if let Whole::Ctor(_, params) = whole {
                        out.extend(params);
                    }
                    todo.extend(cells);
                }
            }
        }
    }
}

/// Why the memory did not do what it was asked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Fault {
    /// The bound on the memory is reached.
    Limit,
    /// No cell alive is at that address, or a step of the path is not in
    /// what the cell holds: an index outside the array, a field the record
    /// does not have, or a step into a value that was not spread.
    Wrong,
}

/// A cell alive: the type it was made at, and what it holds.
#[derive(Debug)]
struct Cell {
    ty: Value,
    content: Content,
}

/// The cells alive.
#[derive(Debug, Default)]
pub(crate) struct Memory {
    /// Each cell, by its address.
    cells: BTreeMap<Lvl, Cell>,
    /// The address of the cell each frame mark ends.
    frames: BTreeMap<Lvl, Lvl>,
    /// The slots of the cells alive.
    slots: u64,
    /// What every cell inside a cell that holds nothing holds.
    nothing: Content,
}

impl Memory {
    /// The slots of the cells alive.
    #[cfg(test)]
    pub(crate) fn slots(&self) -> u64 {
        self.slots
    }

    /// Takes `more` slots and gives `fewer` back.
    fn resize(&mut self, fewer: u64, more: u64) -> Result<(), Fault> {
        let slots = self.slots.saturating_sub(fewer).saturating_add(more);
        if slots > MAX_SLOTS {
            return Err(Fault::Limit);
        }
        self.slots = slots;
        Ok(())
    }

    /// A new cell of type `ty` at `at`, empty, which the frame mark `frame`
    /// ends.
    pub(crate) fn open(&mut self, at: Lvl, frame: Lvl, ty: Value) -> Result<(), Fault> {
        if self.cells.contains_key(&at) || self.frames.contains_key(&frame) {
            return Err(Fault::Wrong);
        }
        self.resize(0, 1)?;
        let content = Content::Empty;
        self.cells.insert(at, Cell { ty, content });
        self.frames.insert(frame, at);
        Ok(())
    }

    /// Ends the cell of the frame mark `frame`, and gives what it held.
    pub(crate) fn close(&mut self, frame: Lvl) -> Result<Content, Fault> {
        let at = self.frames.remove(&frame).ok_or(Fault::Wrong)?;
        let cell = self.cells.remove(&at).ok_or(Fault::Wrong)?;
        self.slots = self.slots.saturating_sub(cell.content.slots());
        crate::strict::discard([cell.ty]);
        Ok(cell.content)
    }

    /// The type the cell at `at` was made at.
    pub(crate) fn ty(&self, at: Lvl) -> Result<&Value, Fault> {
        self.cells.get(&at).map(|cell| &cell.ty).ok_or(Fault::Wrong)
    }

    /// What the cell at `at` holds at the end of `path`. Inside a cell that
    /// holds nothing every cell holds nothing.
    pub(crate) fn get(&self, at: Lvl, path: &[Step]) -> Result<&Content, Fault> {
        let mut content = &self.cells.get(&at).ok_or(Fault::Wrong)?.content;
        for step in path {
            content = match (content, step) {
                (Content::Empty, _) => return Ok(&self.nothing),
                (Content::Array(_, cells), Step::Element(index)) => usize::try_from(*index)
                    .ok()
                    .and_then(|index| cells.get(index))
                    .ok_or(Fault::Wrong)?,
                (Content::Record(_, cells), Step::Field(number)) => {
                    cells.get(*number).ok_or(Fault::Wrong)?
                }
                _ => return Err(Fault::Wrong),
            };
        }
        Ok(content)
    }

    /// Puts `content` in the cell at the end of `path` in the cell at `at`,
    /// and gives what it held. Every step goes into an array or a record
    /// spread.
    pub(crate) fn put(
        &mut self,
        at: Lvl,
        path: &[Step],
        content: Content,
    ) -> Result<Content, Fault> {
        let fewer = self.place(at, path)?.slots();
        self.resize(fewer, content.slots())?;
        let place = self.place(at, path)?;
        Ok(std::mem::replace(place, content))
    }

    /// The cell at the end of `path` in the cell at `at`.
    fn place(&mut self, at: Lvl, path: &[Step]) -> Result<&mut Content, Fault> {
        let mut content = &mut self.cells.get_mut(&at).ok_or(Fault::Wrong)?.content;
        for step in path {
            content = match (content, step) {
                (Content::Array(_, cells), Step::Element(index)) => usize::try_from(*index)
                    .ok()
                    .and_then(|index| cells.get_mut(index))
                    .ok_or(Fault::Wrong)?,
                (Content::Record(_, cells), Step::Field(number)) => {
                    cells.get_mut(*number).ok_or(Fault::Wrong)?
                }
                _ => return Err(Fault::Wrong),
            };
        }
        Ok(content)
    }

    /// Moves every value of every cell alive into `out`, and leaves no cell.
    pub(crate) fn values_into(&mut self, out: &mut Vec<Value>) {
        for (_, cell) in std::mem::take(&mut self.cells) {
            out.push(cell.ty);
            cell.content.values_into(out);
        }
        self.frames.clear();
        self.slots = 0;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::ValueKind;
    use lus_core::integer::IntegerType;

    fn word(n: u64) -> Value {
        Value::new(ValueKind::Integer(IntegerType::U64, n))
    }

    fn held(n: u64) -> Content {
        Content::Value(word(n))
    }

    fn read(content: Result<&Content, Fault>) -> Option<u64> {
        match content {
            Ok(Content::Value(value)) => match value.kind() {
                ValueKind::Integer(IntegerType::U64, n) => Some(*n),
                _ => None,
            },
            _ => None,
        }
    }

    #[test]
    fn a_cell_is_written_read_and_ended() {
        let mut memory = Memory::default();
        assert_eq!(memory.open(Lvl(1), Lvl(2), word(0)), Ok(()));
        assert!(matches!(memory.get(Lvl(1), &[]), Ok(Content::Empty)));
        assert!(memory.put(Lvl(1), &[], held(7)).is_ok());
        assert_eq!(read(memory.get(Lvl(1), &[])), Some(7));
        assert_eq!(memory.slots(), 1);
        assert!(memory.close(Lvl(2)).is_ok());
        assert_eq!(memory.slots(), 0);
        assert!(memory.get(Lvl(1), &[]).is_err());
        assert!(memory.close(Lvl(2)).is_err());
    }

    #[test]
    fn a_cell_inside_an_array_or_a_record_is_written_in_place() {
        let mut memory = Memory::default();
        assert_eq!(memory.open(Lvl(1), Lvl(2), word(0)), Ok(()));
        let row = Content::Array(word(0), vec![Content::Empty; 2]);
        let record = Content::Record(Whole::Tuple, vec![held(1), row]);
        assert!(memory.put(Lvl(1), &[], record).is_ok());
        assert_eq!(memory.slots(), 3);
        let path = [Step::Field(1), Step::Element(1)];
        assert!(memory.put(Lvl(1), &path, held(9)).is_ok());
        assert_eq!(read(memory.get(Lvl(1), &path)), Some(9));
        assert_eq!(read(memory.get(Lvl(1), &[Step::Field(0)])), Some(1));
        let first = [Step::Field(1), Step::Element(0)];
        assert!(matches!(memory.get(Lvl(1), &first), Ok(Content::Empty)));
        // An index outside the array, a field the record does not have, and
        // a step into a value are no cell.
        let past = [Step::Field(1), Step::Element(2)];
        assert_eq!(memory.get(Lvl(1), &past).err(), Some(Fault::Wrong));
        assert_eq!(memory.put(Lvl(1), &past, held(1)).err(), Some(Fault::Wrong));
        let missing = [Step::Field(2)];
        assert_eq!(memory.get(Lvl(1), &missing).err(), Some(Fault::Wrong));
        let into = [Step::Field(0), Step::Element(0)];
        assert_eq!(memory.put(Lvl(1), &into, held(1)).err(), Some(Fault::Wrong));
        assert_eq!(memory.slots(), 3);
    }

    #[test]
    fn inside_a_cell_that_holds_nothing_every_cell_holds_nothing() {
        let mut memory = Memory::default();
        assert_eq!(memory.open(Lvl(1), Lvl(2), word(0)), Ok(()));
        let path = [Step::Element(3), Step::Field(1)];
        assert!(matches!(memory.get(Lvl(1), &path), Ok(Content::Empty)));
        // A write there finds no cell: the cell is spread first.
        assert_eq!(memory.put(Lvl(1), &path, held(1)).err(), Some(Fault::Wrong));
    }

    #[test]
    fn a_cell_of_a_dead_address_is_not_there() {
        let mut memory = Memory::default();
        assert_eq!(memory.put(Lvl(5), &[], held(1)).err(), Some(Fault::Wrong));
        assert_eq!(memory.open(Lvl(1), Lvl(2), word(0)), Ok(()));
        assert_eq!(memory.open(Lvl(1), Lvl(3), word(0)), Err(Fault::Wrong));
    }
}
