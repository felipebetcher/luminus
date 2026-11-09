//! The memory the strict evaluator runs in (`lang.md` 2.15): the cells that
//! a `constant` makes while it is computed.
//!
//! An address is a symbol, never a number: the variable that the cell was
//! made with, and a place inside a cell is that symbol with the path to it:
//! the field of a record, the cell of an array at an index, a range of an
//! array. A cell holds nothing, a value, the cells of an array, or the
//! fields of a record, so a write through a place changes that part in
//! place: a value is taken apart into its parts where a place inside it is
//! written. A cell holds a value until a view of it at another type reads
//! its bytes: the place then holds its bytes, with the value they were made
//! from while no byte is written. The frame mark of a cell is a symbol too,
//! and the cell ends with it.
//!
//! The memory is bounded by `MAX_SLOTS`, counted over the cells alive: an
//! array is one slot for each of its cells. A run that asks for more is cut
//! short, as it is past its steps: a limit of the compiler, not of the
//! language.

use std::collections::BTreeMap;

use lus_term::ids::{CtorId, Lvl};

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
    /// The fields of a record, the first one first: a value of it taken
    /// apart, or a record written field by field.
    Record(Head, Vec<Content>),
    /// The bytes of the place, each a `Byte` or nothing, the value of the
    /// type of the place they were made from, while no byte was written,
    /// and that type.
    Bytes(Vec<Content>, Option<Value>, Value),
}

/// What a record taken apart is a value of.
#[derive(Clone, Debug)]
pub(crate) enum Head {
    /// A constructor, with the parameters of its type.
    Ctor(CtorId, Vec<Value>),
    /// A tuple.
    Tuple,
    /// Not known yet: a record written field by field into an empty cell.
    /// Its type says which, when it is read whole.
    Unknown,
}

/// One step of the path from a cell to a place inside it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Step {
    /// The field of that number of a record.
    Field(usize),
    /// The cell at `index` of an array of `count` cells.
    Index { index: u64, len: u64 },
    /// The `count` cells from `from` on of an array of `count` cells.
    Range { from: u64, count: u64, len: u64 },
    /// The place seen at another type, by `retype`: the number of the pair
    /// of types the machine keeps. It moves to no other place.
    View(u32),
}

/// The fields of a record value, and what it is a value of.
pub(crate) type Fields<'a> = dyn Fn(&Value) -> Option<(Head, Vec<Value>)> + 'a;

/// How a value is taken apart where a place inside it is reached.
pub(crate) struct Parts<'a> {
    /// The fields of a record value, and what it is a value of.
    pub(crate) fields: &'a Fields<'a>,
    /// The items of a list value: the cells of an array.
    pub(crate) items: &'a dyn Fn(&Value) -> Option<Vec<Value>>,
}

/// A path with each range folded into the steps after it: a cell of a
/// range is a cell of the array, and a range of a range a range of it. A
/// range is then the last step or none.
///
/// # Cost
///
/// One pass over the path, linear in its length, and one new vector.
///
/// # Called by
///
/// [`Memory::get_place`], [`Memory::put_place`].
pub(crate) fn folded(path: &[Step]) -> Result<Vec<Step>, Fault> {
    let mut out: Vec<Step> = Vec::with_capacity(path.len());
    for &step in path {
        let last = out.last().copied();
        match (last, step) {
            (Some(Step::Range { from, count, len }), Step::Index { index, .. }) => {
                if index >= count {
                    return Err(Fault::Wrong);
                }
                out.pop();
                out.push(Step::Index {
                    index: from.checked_add(index).ok_or(Fault::Wrong)?,
                    len,
                });
            }
            (
                Some(Step::Range { from, count, len }),
                Step::Range {
                    from: inner,
                    count: taken,
                    ..
                },
            ) => {
                if inner.checked_add(taken).is_none_or(|end| end > count) {
                    return Err(Fault::Wrong);
                }
                out.pop();
                out.push(Step::Range {
                    from: from + inner,
                    count: taken,
                    len,
                });
            }
            (Some(Step::Range { .. }), Step::Field(_)) => return Err(Fault::Wrong),
            _ => out.push(step),
        }
    }
    Ok(out)
}

/// The part `step` reaches of `content`, without taking anything apart.
fn part_of(content: &Content, step: Step, parts: &Parts) -> Result<Content, Fault> {
    match (content, step) {
        (_, Step::View(_)) => Ok(content.clone()),
        (Content::Bytes(cells, _, _), Step::Index { index, .. }) => {
            let at = usize::try_from(index).map_err(|_| Fault::Wrong)?;
            cells.get(at).cloned().ok_or(Fault::Wrong)
        }
        (Content::Bytes(cells, _, _), Step::Range { from, count, .. }) => {
            let range = span(from, count, cells.len())?;
            Ok(Content::Array(cells[range].to_vec()))
        }
        (Content::Empty, _) => Ok(Content::Empty),
        (Content::Record(_, fields), Step::Field(number)) => {
            Ok(fields.get(number).cloned().unwrap_or(Content::Empty))
        }
        (Content::Value(value), Step::Field(number)) => {
            let (_, fields) = (parts.fields)(value).ok_or(Fault::Wrong)?;
            let field = fields.get(number).ok_or(Fault::Wrong)?;
            Ok(Content::Value(field.clone()))
        }
        (Content::Array(cells), Step::Index { index, .. }) => {
            let at = usize::try_from(index).map_err(|_| Fault::Wrong)?;
            cells.get(at).cloned().ok_or(Fault::Wrong)
        }
        (Content::Value(value), Step::Index { index, .. }) => {
            let items = (parts.items)(value).ok_or(Fault::Wrong)?;
            let at = usize::try_from(index).map_err(|_| Fault::Wrong)?;
            items
                .get(at)
                .cloned()
                .map(Content::Value)
                .ok_or(Fault::Wrong)
        }
        (Content::Array(cells), Step::Range { from, count, .. }) => {
            let range = span(from, count, cells.len())?;
            Ok(Content::Array(cells[range].to_vec()))
        }
        (Content::Value(value), Step::Range { from, count, .. }) => {
            let items = (parts.items)(value).ok_or(Fault::Wrong)?;
            let range = span(from, count, items.len())?;
            Ok(Content::Array(
                items[range].iter().cloned().map(Content::Value).collect(),
            ))
        }
        _ => Err(Fault::Wrong),
    }
}

/// The indices `from..from + count` of a list of `count`.
fn span(from: u64, count: u64, len: usize) -> Result<std::ops::Range<usize>, Fault> {
    let start = usize::try_from(from).map_err(|_| Fault::Wrong)?;
    let count = usize::try_from(count).map_err(|_| Fault::Wrong)?;
    let end = start.checked_add(count).ok_or(Fault::Wrong)?;
    if end > len {
        return Err(Fault::Wrong);
    }
    Ok(start..end)
}

/// The part `step` reaches of `content`, taken apart to reach it, and the
/// slots the taking apart added.
fn part_in<'c>(
    content: &'c mut Content,
    step: Step,
    parts: &Parts,
    grown: &mut u64,
) -> Result<&'c mut Content, Fault> {
    // A view moves to no other place.
    if let Step::View(_) = step {
        return Ok(content);
    }
    // A value or nothing becomes the parts the step reaches into.
    let spread = match (&*content, step) {
        (Content::Value(value), Step::Field(_)) => {
            let (head, fields) = (parts.fields)(value).ok_or(Fault::Wrong)?;
            Some(Content::Record(
                head,
                fields.into_iter().map(Content::Value).collect(),
            ))
        }
        (Content::Empty, Step::Field(_)) => Some(Content::Record(Head::Unknown, Vec::new())),
        (Content::Value(value), Step::Index { .. } | Step::Range { .. }) => {
            let items = (parts.items)(value).ok_or(Fault::Wrong)?;
            Some(Content::Array(
                items.into_iter().map(Content::Value).collect(),
            ))
        }
        (Content::Empty, Step::Index { len, .. } | Step::Range { len, .. }) => {
            if len > MAX_SLOTS {
                return Err(Fault::Limit);
            }
            let count = usize::try_from(len).map_err(|_| Fault::Limit)?;
            Some(Content::Array(vec![Content::Empty; count]))
        }
        _ => None,
    };
    if let Some(spread) = spread {
        let before = content.slots();
        *grown = grown.saturating_add(spread.slots().saturating_sub(before));
        *content = spread;
    }
    match (content, step) {
        (Content::Record(_, fields), Step::Field(number)) => {
            if fields.len() <= number {
                let more = number + 1 - fields.len();
                *grown = grown.saturating_add(more as u64);
                fields.resize(number + 1, Content::Empty);
            }
            fields.get_mut(number).ok_or(Fault::Wrong)
        }
        (Content::Array(cells), Step::Index { index, .. }) => {
            let at = usize::try_from(index).map_err(|_| Fault::Wrong)?;
            cells.get_mut(at).ok_or(Fault::Wrong)
        }
        // A byte written: the bytes are no longer those of the value.
        (Content::Bytes(cells, was, _), Step::Index { index, .. }) => {
            *was = None;
            let at = usize::try_from(index).map_err(|_| Fault::Wrong)?;
            cells.get_mut(at).ok_or(Fault::Wrong)
        }
        _ => Err(Fault::Wrong),
    }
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
                Content::Array(cells) | Content::Record(_, cells) | Content::Bytes(cells, _, _) => {
                    todo.extend(cells.iter());
                }
            }
        }
        total
    }

    /// Moves every value the content holds into `out`.
    ///
    /// # Cost
    ///
    /// Visits every node of the content once, with a list of its own and no
    /// recursion, so linear in the number of nodes; each value is moved, not cloned.
    ///
    /// # Called by
    ///
    /// [`Memory::values_into`], `crate::strict::cells::Machine::end`,
    /// `crate::strict::cells::Machine::memory_call`,
    /// `crate::strict::cells::Machine::place_call`,
    /// `crate::strict::heap::Machine::resize`.
    pub(crate) fn values_into(self, out: &mut Vec<Value>) {
        let mut todo: Vec<Content> = vec![self];
        while let Some(content) = todo.pop() {
            match content {
                Content::Empty => {}
                Content::Value(value) => out.push(value),
                Content::Array(cells) => todo.extend(cells),
                Content::Bytes(cells, was, _) => {
                    out.extend(was);
                    todo.extend(cells);
                }
                Content::Record(head, cells) => {
                    if let Head::Ctor(_, params) = head {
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
    /// No cell alive is at that address, the cell is no array, or the index
    /// is outside it.
    Wrong,
}

/// The cells alive.
///
/// # Invariants
///
/// `slots` is the sum of the slots of the contents in `cells`, and never goes
/// past [`MAX_SLOTS`]: every change of a content goes through [`Memory::resize`]
/// or [`Memory::put_place`], which count the difference. Every address in `frames`
/// names a cell in `cells`.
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
    ///
    /// # Cost
    ///
    /// Two lookups and two inserts in the maps of cells and frames, logarithmic in
    /// the number of cells alive.
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::memory::Run::new_cell`, the cell of a local and the frame mark that
    /// ends it, `lang.md` 2.10.
    ///
    /// # Called by
    ///
    /// `crate::strict::cells::Machine::cell`, `crate::strict::heap::Machine::allocate`,
    /// `crate::strict::heap::Machine::resize`.
    pub(crate) fn open(&mut self, at: Lvl, frame: Lvl) -> Result<(), Fault> {
        if self.cells.contains_key(&at) || self.frames.contains_key(&frame) {
            return Err(Fault::Wrong);
        }
        self.resize(0, 1)?;
        self.cells.insert(at, Content::Empty);
        self.frames.insert(frame, at);
        Ok(())
    }

    /// A new cell at `at`, holding `content`, that no mark ends: it lives
    /// as long as the run.
    ///
    /// # Cost
    ///
    /// Counts the slots of `content` by walking it once, so linear in its nodes,
    /// and one insert, logarithmic in the number of cells alive.
    ///
    /// # Called by
    ///
    /// `crate::strict::cells::Machine::place_call`.
    pub(crate) fn open_unmarked(&mut self, at: Lvl, content: Content) -> Result<(), Fault> {
        if self.cells.contains_key(&at) {
            return Err(Fault::Wrong);
        }
        self.resize(0, content.slots())?;
        self.cells.insert(at, content);
        Ok(())
    }

    /// What the place at `path` inside the cell at `at` holds.
    ///
    /// # Cost
    ///
    /// Clones the whole content of the cell before it reads, a deep copy of every
    /// node of an array or a record (a value inside is shared), so linear in the size
    /// of the cell on every call, however small the place; then one step of
    /// [`part_of`] for each step of the path, each cloning the part it reaches. A
    /// read of one cell of an array of `n` costs `n`; `n` reads cost the square.
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::memory::Run::read_place`, what a place inside a cell holds,
    /// `lang.md` 2.15.
    ///
    /// # Called by
    ///
    /// `crate::strict::cells::Machine::get_place`.
    pub(crate) fn get_place(
        &self,
        at: Lvl,
        path: &[Step],
        parts: &Parts,
    ) -> Result<Content, Fault> {
        let path = folded(path)?;
        let mut content = self.get(at)?.clone();
        for step in path {
            content = part_of(&content, step, parts)?;
        }
        Ok(content)
    }

    /// Puts `content` at the place at `path` inside the cell at `at`, and
    /// gives what that place held. A range takes the cells of an array.
    ///
    /// # Cost
    ///
    /// One step of [`part_in`] down the path, which on the first write inside a value
    /// takes the value apart into its parts (a list into its items, a record into its
    /// fields, an empty array cell into `count` empty cells), linear in what it spreads
    /// and bounded by [`MAX_SLOTS`]. Then it walks the slots of the content replaced
    /// and of the content put, linear in their nodes, so a write of a whole array
    /// costs its length. A range splices its cells: linear in the range and the
    /// cells moved after it.
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::memory::Run::write_place`, the write of a value at a place inside a
    /// cell, `lang.md` 2.15.
    ///
    /// # Called by
    ///
    /// `crate::strict::cells::Machine::put_place`.
    pub(crate) fn put_place(
        &mut self,
        at: Lvl,
        path: &[Step],
        content: Content,
        parts: &Parts,
    ) -> Result<Content, Fault> {
        let mut path = folded(path)?;
        let range = match path.last() {
            Some(&Step::Range { from, count, len }) => {
                path.pop();
                Some(Step::Range { from, count, len })
            }
            _ => None,
        };
        let mut grown = 0u64;
        let cell = self.cells.get_mut(&at).ok_or(Fault::Wrong)?;
        let mut place: &mut Content = cell;
        for step in path {
            place = part_in(place, step, parts, &mut grown)?;
        }
        let old = match range {
            None => {
                let fewer = place.slots();
                let more = content.slots();
                let old = std::mem::replace(place, content);
                self.slots = self.slots.saturating_add(grown);
                self.resize(fewer, more)?;
                old
            }
            Some(step) => {
                let Step::Range { from, count, len } = step else {
                    return Err(Fault::Wrong);
                };
                // The cells of the range, spread from what the place held.
                let index = Step::Index { index: 0, len };
                let _ = part_in(place, index, parts, &mut grown)?;
                let cells = match place {
                    Content::Array(cells) => cells,
                    Content::Bytes(cells, was, _) => {
                        *was = None;
                        cells
                    }
                    _ => return Err(Fault::Wrong),
                };
                let range = span(from, count, cells.len())?;
                let given = match content {
                    Content::Array(given) if given.len() == range.len() => given,
                    Content::Empty => vec![Content::Empty; range.len()],
                    _ => return Err(Fault::Wrong),
                };
                let more: u64 = given.iter().map(Content::slots).sum();
                let taken: Vec<Content> = cells.splice(range, given).collect();
                let fewer: u64 = taken.iter().map(Content::slots).sum();
                self.slots = self.slots.saturating_add(grown);
                self.resize(fewer, more)?;
                Content::Array(taken)
            }
        };
        Ok(old)
    }

    /// Ends the cell of the frame mark `frame`, and gives what it held.
    ///
    /// # Cost
    ///
    /// Two removals, logarithmic in the number of cells, and one walk of the slots
    /// of the content, linear in its nodes.
    ///
    /// # Mirrors
    ///
    /// `lus_core::strict::memory::Run::end_frame`, the end of the cell of a local by its frame
    /// mark, `lang.md` 2.10.
    ///
    /// # Called by
    ///
    /// `crate::strict::cells::Machine::end`, `crate::strict::heap::Machine::heap_call`,
    /// `crate::strict::heap::Machine::resize`.
    pub(crate) fn close(&mut self, frame: Lvl) -> Result<Content, Fault> {
        let at = self.frames.remove(&frame).ok_or(Fault::Wrong)?;
        let content = self.cells.remove(&at).ok_or(Fault::Wrong)?;
        self.slots = self.slots.saturating_sub(content.slots());
        Ok(content)
    }

    /// What the cell at `at` holds.
    ///
    /// # Cost
    ///
    /// One lookup, logarithmic in the number of cells alive. Nothing is cloned.
    ///
    /// # Called by
    ///
    /// [`Memory::get_place`], [`Memory::put`].
    pub(crate) fn get(&self, at: Lvl) -> Result<&Content, Fault> {
        self.cells.get(&at).ok_or(Fault::Wrong)
    }

    /// Puts `content` in the cell at `at`, and gives what it held.
    ///
    /// # Cost
    ///
    /// Walks the slots of the old and of the new content, linear in their nodes.
    ///
    /// # Called by
    ///
    /// `crate::strict::heap::Machine::allocate`, `crate::strict::heap::Machine::resize`.
    pub(crate) fn put(&mut self, at: Lvl, content: Content) -> Result<Content, Fault> {
        let fewer = self.get(at)?.slots();
        self.resize(fewer, content.slots())?;
        let cell = self.cells.get_mut(&at).ok_or(Fault::Wrong)?;
        Ok(std::mem::replace(cell, content))
    }

    /// Moves every value of every cell alive into `out`, and leaves no cell.
    ///
    /// # Cost
    ///
    /// Linear in the number of nodes of every cell alive: one
    /// [`Content::values_into`] for each cell.
    ///
    /// # Called by
    ///
    /// `crate::strict::Machine::drop`.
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
    use lus_term::integer::IntegerType;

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

    /// No value is taken apart in these tests but a list of words.
    fn parts_of_lists(test: impl FnOnce(&Parts)) {
        let fields = |_: &Value| None;
        let items = |_: &Value| None;
        test(&Parts {
            fields: &fields,
            items: &items,
        });
    }

    fn at(index: u64, len: u64) -> Vec<Step> {
        vec![Step::Index { index, len }]
    }

    #[test]
    fn an_array_is_spread_at_its_first_write_at_an_index() {
        parts_of_lists(|parts| {
            let mut memory = Memory::default();
            assert_eq!(memory.open(Lvl(1), Lvl(2)), Ok(()));
            assert!(matches!(
                memory.get_place(Lvl(1), &at(3, 4), parts),
                Ok(Content::Empty)
            ));
            assert!(memory.put_place(Lvl(1), &at(3, 4), word(9), parts).is_ok());
            assert_eq!(memory.slots(), 4);
            assert_eq!(
                read(memory.get_place(Lvl(1), &at(3, 4), parts).as_ref()),
                Some(9)
            );
            assert!(matches!(
                memory.get_place(Lvl(1), &at(0, 4), parts),
                Ok(Content::Empty)
            ));
            assert_eq!(
                memory.put_place(Lvl(1), &at(4, 4), word(1), parts).err(),
                Some(Fault::Wrong)
            );
            assert_eq!(
                memory.get_place(Lvl(1), &at(4, 4), parts).err(),
                Some(Fault::Wrong)
            );
        });
    }

    #[test]
    fn a_cell_of_a_range_is_a_cell_of_the_array() {
        parts_of_lists(|parts| {
            let mut memory = Memory::default();
            assert_eq!(memory.open(Lvl(1), Lvl(2)), Ok(()));
            let range = Step::Range {
                from: 2,
                count: 2,
                len: 4,
            };
            let inside = vec![range, Step::Index { index: 1, len: 2 }];
            assert!(memory.put_place(Lvl(1), &inside, word(5), parts).is_ok());
            assert_eq!(
                read(memory.get_place(Lvl(1), &at(3, 4), parts).as_ref()),
                Some(5)
            );
            // A cell past the range is not in it.
            let past = vec![range, Step::Index { index: 2, len: 2 }];
            assert_eq!(
                memory.get_place(Lvl(1), &past, parts).err(),
                Some(Fault::Wrong)
            );
        });
    }

    #[test]
    fn an_array_past_the_bound_is_a_limit() {
        parts_of_lists(|parts| {
            let mut memory = Memory::default();
            assert_eq!(memory.open(Lvl(1), Lvl(2)), Ok(()));
            let fault = memory
                .put_place(Lvl(1), &at(0, MAX_SLOTS + 1), word(1), parts)
                .err();
            assert_eq!(fault, Some(Fault::Limit));
        });
    }

    #[test]
    fn a_cell_of_a_dead_address_is_not_there() {
        let mut memory = Memory::default();
        assert_eq!(memory.put(Lvl(5), word(1)).err(), Some(Fault::Wrong));
        assert_eq!(memory.open(Lvl(1), Lvl(2)), Ok(()));
        assert_eq!(memory.open(Lvl(1), Lvl(3)), Err(Fault::Wrong));
    }
}
