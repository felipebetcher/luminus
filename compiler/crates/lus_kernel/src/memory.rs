//! The memory the strict evaluator runs in (`lang.md` 2.15): the cells of
//! the locals with an address that a `const` makes while it is computed.
//!
//! An address is a symbol, never a number: the variable that the cell was
//! made with. A cell holds nothing, a value, or the cells of an array, so a
//! write at an index changes one of them in place. The frame mark of a cell
//! is a symbol too, and the cell ends with it.
//!
//! The memory is bounded by `MAX_SLOTS`, counted over the cells alive: an
//! array is one slot for each of its cells. A run that asks for more is cut
//! short, as it is past its steps: a limit of the compiler, not of the
//! language.

use std::collections::BTreeMap;

use lus_core::ids::Lvl;

use crate::value::Value;

/// How many slots the cells alive may hold together.
pub const MAX_SLOTS: u64 = 1 << 24;

/// What a cell holds.
#[derive(Clone, Debug)]
pub(crate) enum Content {
    /// Nothing: the cell was not written, or its value moved out.
    Empty,
    /// A value that is no array.
    Value(Value),
    /// The cells of an array, the first one first.
    Array(Vec<Content>),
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
                Content::Array(cells) => todo.extend(cells.iter()),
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
                Content::Array(cells) => todo.extend(cells),
            }
        }
    }
}

/// Why the memory did not do what it was asked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Fault {
    /// The bound on the memory is reached.
    Limit,
    /// No cell alive is at that address, the cell is no array, or the index
    /// is outside it.
    Wrong,
}

/// The cells alive.
#[derive(Debug, Default)]
pub(crate) struct Memory {
    /// The content of each cell, by its address.
    cells: BTreeMap<Lvl, Content>,
    /// The address of the cell each frame mark ends.
    frames: BTreeMap<Lvl, Lvl>,
    /// The slots of the cells alive.
    slots: u64,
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

    /// A new cell at `at`, empty, which the frame mark `frame` ends.
    pub(crate) fn open(&mut self, at: Lvl, frame: Lvl) -> Result<(), Fault> {
        if self.cells.contains_key(&at) || self.frames.contains_key(&frame) {
            return Err(Fault::Wrong);
        }
        self.resize(0, 1)?;
        self.cells.insert(at, Content::Empty);
        self.frames.insert(frame, at);
        Ok(())
    }

    /// Ends the cell of the frame mark `frame`, and gives what it held.
    pub(crate) fn close(&mut self, frame: Lvl) -> Result<Content, Fault> {
        let at = self.frames.remove(&frame).ok_or(Fault::Wrong)?;
        let content = self.cells.remove(&at).ok_or(Fault::Wrong)?;
        self.slots = self.slots.saturating_sub(content.slots());
        Ok(content)
    }

    /// What the cell at `at` holds.
    pub(crate) fn get(&self, at: Lvl) -> Result<&Content, Fault> {
        self.cells.get(&at).ok_or(Fault::Wrong)
    }

    /// Puts `content` in the cell at `at`, and gives what it held.
    pub(crate) fn put(&mut self, at: Lvl, content: Content) -> Result<Content, Fault> {
        let fewer = self.get(at)?.slots();
        self.resize(fewer, content.slots())?;
        let cell = self.cells.get_mut(&at).ok_or(Fault::Wrong)?;
        Ok(std::mem::replace(cell, content))
    }

    /// What the cell at the index `index` of the array at `at` holds. An
    /// array not written yet holds nothing in each cell.
    pub(crate) fn get_at(&self, at: Lvl, index: u64) -> Result<Content, Fault> {
        match self.get(at)? {
            Content::Array(cells) => usize::try_from(index)
                .ok()
                .and_then(|index| cells.get(index))
                .cloned()
                .ok_or(Fault::Wrong),
            Content::Empty => Ok(Content::Empty),
            Content::Value(_) => Err(Fault::Wrong),
        }
    }

    /// Puts `content` in the cell at the index `index` of the array of
    /// `len` cells at `at`, and gives what that cell held.
    pub(crate) fn put_at(
        &mut self,
        at: Lvl,
        len: u64,
        index: u64,
        content: Content,
    ) -> Result<Content, Fault> {
        if index >= len {
            return Err(Fault::Wrong);
        }
        let index = usize::try_from(index).map_err(|_| Fault::Wrong)?;
        // An array not written yet is spread into its cells, each empty.
        if matches!(self.get(at)?, Content::Empty) {
            self.resize(1, len)?;
            let count = usize::try_from(len).map_err(|_| Fault::Limit)?;
            let cell = self.cells.get_mut(&at).ok_or(Fault::Wrong)?;
            *cell = Content::Array(vec![Content::Empty; count]);
        }
        let fewer = match self.get(at)? {
            Content::Array(cells) => cells.get(index).ok_or(Fault::Wrong)?.slots(),
            _ => return Err(Fault::Wrong),
        };
        self.resize(fewer, content.slots())?;
        let Some(Content::Array(cells)) = self.cells.get_mut(&at) else {
            return Err(Fault::Wrong);
        };
        let cell = cells.get_mut(index).ok_or(Fault::Wrong)?;
        Ok(std::mem::replace(cell, content))
    }

    /// Moves every value of every cell alive into `out`, and leaves no cell.
    pub(crate) fn values_into(&mut self, out: &mut Vec<Value>) {
        for (_, content) in std::mem::take(&mut self.cells) {
            content.values_into(out);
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

    fn word(n: u64) -> Content {
        Content::Value(Value::new(ValueKind::Integer(IntegerType::U64, n)))
    }

    fn read(content: Result<&Content, &Fault>) -> Option<u64> {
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
        assert_eq!(memory.open(Lvl(1), Lvl(2)), Ok(()));
        assert!(matches!(memory.get(Lvl(1)), Ok(Content::Empty)));
        assert!(memory.put(Lvl(1), word(7)).is_ok());
        assert_eq!(read(memory.get(Lvl(1)).as_ref().map(|c| *c)), Some(7));
        assert_eq!(memory.slots(), 1);
        assert!(memory.close(Lvl(2)).is_ok());
        assert_eq!(memory.slots(), 0);
        assert!(memory.get(Lvl(1)).is_err());
        assert!(memory.close(Lvl(2)).is_err());
    }

    #[test]
    fn an_array_is_spread_at_its_first_write_at_an_index() {
        let mut memory = Memory::default();
        assert_eq!(memory.open(Lvl(1), Lvl(2)), Ok(()));
        assert!(matches!(memory.get_at(Lvl(1), 3), Ok(Content::Empty)));
        assert!(memory.put_at(Lvl(1), 4, 3, word(9)).is_ok());
        assert_eq!(memory.slots(), 4);
        assert_eq!(read(memory.get_at(Lvl(1), 3).as_ref()), Some(9));
        assert!(matches!(memory.get_at(Lvl(1), 0), Ok(Content::Empty)));
        assert_eq!(
            memory.put_at(Lvl(1), 4, 4, word(1)).err(),
            Some(Fault::Wrong)
        );
        assert_eq!(memory.get_at(Lvl(1), 4).err(), Some(Fault::Wrong));
    }

    #[test]
    fn an_array_past_the_bound_is_a_limit() {
        let mut memory = Memory::default();
        assert_eq!(memory.open(Lvl(1), Lvl(2)), Ok(()));
        let fault = memory.put_at(Lvl(1), MAX_SLOTS + 1, 0, word(1)).err();
        assert_eq!(fault, Some(Fault::Limit));
        // Nothing was made.
        assert_eq!(memory.slots(), 1);
    }

    #[test]
    fn a_cell_of_a_dead_address_is_not_there() {
        let mut memory = Memory::default();
        assert_eq!(memory.put(Lvl(5), word(1)).err(), Some(Fault::Wrong));
        assert_eq!(memory.open(Lvl(1), Lvl(2)), Ok(()));
        assert_eq!(memory.open(Lvl(1), Lvl(3)), Err(Fault::Wrong));
    }
}
