//! Memory in the body of a function: the cells of locals, and the reads,
//! writes and lends of places (`lang.md` 2.10, 4.6 and 5).
//!
//! **A local in registers or in a slot.** A local is its leaves, in
//! registers, until something needs its address: a lend of it, a write into
//! it, or an index into it that is not a closed number. Such a local lives in
//! a stack slot from its binding, and every mention of it reads the slot. A
//! binder of a function, of a branch or of a loop is a local like any other.
//! Which locals need a slot is read from the term the binder stands over,
//! before the binder is lowered, so a slot is there before the first write.
//!
//! **A place** is walked from the cell it starts at outwards. While it stays
//! in a local in registers a field is a slice of the leaves; once it goes
//! through the address a `Ptr` or a lend holds, or starts in a slot, a field
//! is a `FieldAddr` and an index an `ElemAddr` marked in bounds, since the
//! checker proved every index below its length (`lang.md` 2.10). A read is
//! a load of each leaf, a write a store of each, and a lend the address
//! itself. The cell a `Ptr(T, static)` points to may change under the
//! program, so every load and store through one is volatile.
//!
//! **Arrays.** `[a, b]` is its elements' leaves in order, and `[e; n]` its
//! element's leaves `n` times. Written into memory, `[e; n]` is a loop of
//! stores and `[.Uninit; n]` is nothing: the cells are empty and nothing is
//! written.
//!
//! **An address is a value** where the library declares `Ref` (`lang.md`
//! 2.10 and 5). The cell of a local with an address is a slot of the frame,
//! and what the binding names is its address: the access to it and its frame
//! mark are tokens. The address of a field is the address of its record plus
//! a constant offset. The end of a cell, the cut of an access by field and
//! its mend take tokens and give tokens, so they are nothing. A read and a
//! write through an address are calls of the library, lowered with the other
//! instructions of the table (`externs.rs`).
//!
//! **Erased memory.** A twin, a content, a fact and a `Place` have class `0`,
//! so no runtime position holds one, and they lower to nothing.

use lus_core::check::tokens::is_some_type;
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::eval::{Cx, eval, force};
use lus_core::ids::{FormId, Ix, Lvl, Origin, PlaceId, TermId};
use lus_core::term::{Binder, Form, LendKind, Place, Term};
use lus_core::value::{Elim, Env, Head, PlaceValue, Value};

use super::super::erase::{Presence, core_error};
use super::super::leaves::Leaves;
use super::super::{LowerError, NoLayout};
use super::{Fact, Lowering, Out, Tail, Walk, count, disagree, internal};
use crate::rir::{CtorDef, End, Lay, LayoutId, MOST_LEAVES, Op, Ty, ValueId, VariantId};

/// One step from the address of what a place holds to one of its leaves.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(in crate::lower) enum Access {
    /// A field of a struct.
    Field(LayoutId, u32),
    /// An element of an array, at a closed index.
    Elem(Lay, u64),
    /// What is below is at alignment 1: the address does not move, and a
    /// load or a store of a leaf below it says so (`lang.md` 2.10).
    Unaligned,
}

/// True when a leaf at the end of this path is at alignment 1: its place,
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

/// Where each leaf of a value sits in a place in memory, in the order of the
/// leaves.
pub(in crate::lower) type LeafPaths = Vec<(Vec<Access>, Ty)>;

/// The slot of a local: what it holds, and where each of its leaves sits.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct SlotPlan {
    pub(super) lay: Lay,
    pub(super) paths: LeafPaths,
}

/// One step of a place, as the walk takes it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) enum Step {
    /// In registers: the leaves of a field among the value's.
    Select { start: usize, len: usize },
    /// From registers to memory: the one address the value is.
    Enter,
    /// In memory: the address held at this place.
    Load { volatile: bool },
    /// In memory: the address of a field, or the same address for a record
    /// of one leaf.
    Field(Option<(LayoutId, u32)>),
    /// In memory: the address of an element at an index that runs.
    Elem { of: Lay, index: TermId },
    /// From registers to memory: the value put in a slot of its own first, so
    /// that an index that runs can address it.
    Spill(SlotPlan),
}

/// A place, planned: the binder it starts at, the steps, and where what it
/// holds sits when it ends in memory.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) struct PlacePlan {
    root: Lvl,
    steps: Vec<Step>,
    /// The place ends in memory, at an address.
    memory: bool,
    /// What it holds and where each leaf of it sits, when it ends in memory.
    held: Option<Lay>,
    paths: LeafPaths,
    /// Why what it holds has no layout, when it ends in memory and has none:
    /// the error of a read or a write of it whole.
    whole: Option<LowerError>,
    /// Its loads and stores are volatile: it is reached through a `Ptr(T,
    /// static)`.
    volatile: bool,
}

/// How an array value is written into memory.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) enum Fill {
    /// Any other value: its leaves, stored.
    Leaves,
    /// `[a, b]`: each element stored in its cell.
    List { of: Lay, paths: LeafPaths },
    /// `[e; n]`: a loop of stores.
    Repeat {
        of: Lay,
        paths: LeafPaths,
        count: Count,
        test: VariantId,
    },
    /// `[.Uninit; n]`: the cells are empty, and nothing is written.
    Empty,
}

/// How many elements `[e; n]` has.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) enum Count {
    /// A closed number.
    Closed(u64),
    /// The `u64` inside `nat(count)`, lowered where the loop starts.
    Runs(TermId),
}

/// Where a place is, as the walk reaches it in the emission pass.
enum Located {
    /// Its leaves, in registers.
    Registers(Vec<ValueId>),
    /// Its address.
    Memory(ValueId),
}

impl Lowering<'_> {
    // ---- the slot of a local -------------------------------------------------

    /// Plans whether a binder of this type and presence lives in a slot, from
    /// the term it stands over, where it is the variable `ix`: it does when
    /// the term lends it, writes into it or indexes it at an index that runs.
    /// The plan goes on the tape.
    pub(super) fn plan_slot(
        &mut self,
        w: &mut Walk<'_>,
        ty: &Value,
        presence: Presence,
        body: TermId,
        ix: u32,
        origin: Origin,
    ) -> Result<Option<SlotPlan>, LowerError> {
        if !w.planning() {
            return match w.take(origin)? {
                Fact::Slot(plan) => Ok(plan),
                _ => Err(disagree(origin)),
            };
        }
        let plan = if presence == Presence::Leaves
            && needs_cell(self.cx, body, ix).map_err(|error| core_error(origin, error))?
        {
            let depth = self.scope.depth();
            let Out::Plan(leaves) = &mut w.out else {
                return Err(disagree(origin));
            };
            if self.leaves_of(leaves, depth, ty, origin)?.is_empty() {
                None
            } else {
                let lay = self.lay_here(leaves, depth, ty, origin)?;
                let paths = leaf_paths(leaves, &lay, origin)?;
                Some(SlotPlan { lay, paths })
            }
        } else {
            None
        };
        w.tape.push(Fact::Slot(plan.clone()));
        Ok(plan)
    }

    /// Puts a binder bound at `level` in its slot when its plan says so: in
    /// the emission pass the slot, and its leaves stored there. A binder
    /// with no slot is in registers.
    pub(super) fn open_slot(
        &mut self,
        w: &mut Walk<'_>,
        level: Lvl,
        plan: Option<SlotPlan>,
        leaves: Option<Vec<ValueId>>,
        origin: Origin,
    ) -> Result<(), LowerError> {
        w.slots.remove(&level.0);
        let Some(plan) = plan else {
            return Ok(());
        };
        if w.planning() {
            w.slots.insert(level.0, None);
            return Ok(());
        }
        let address = self.slot(w, &plan, leaves.unwrap_or_default(), origin)?;
        w.bind(level, None);
        w.slots.insert(level.0, Some((address, plan.paths)));
        Ok(())
    }

    /// A slot with these leaves stored in it, in the emission pass.
    fn slot(
        &mut self,
        w: &mut Walk<'_>,
        plan: &SlotPlan,
        leaves: Vec<ValueId>,
        origin: Origin,
    ) -> Result<ValueId, LowerError> {
        let address = one_of(w.one(Op::Slot(plan.lay.clone()), origin)?, origin)?;
        if !leaves.is_empty() {
            store_all(w, address, &plan.paths, &leaves, false, origin)?;
        }
        Ok(address)
    }

    /// The leaves of a local that lives in a slot: a load of each.
    pub(super) fn read_slot(
        &mut self,
        w: &mut Walk<'_>,
        level: Lvl,
        origin: Origin,
    ) -> Result<Option<Vec<ValueId>>, LowerError> {
        let Some(Some((address, paths))) = w.slots.get(&level.0).cloned() else {
            return Ok(None);
        };
        load_all(w, address, &paths, false, origin).map(Some)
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
            Form::Cell(ty) => {
                let lay = if w.planning() {
                    let lay = self.plan_cell(w, ty, origin)?;
                    w.tape.push(Fact::Cell(lay.clone()));
                    lay
                } else {
                    match w.take(origin)? {
                        Fact::Cell(lay) => lay,
                        _ => return Err(disagree(origin)),
                    }
                };
                w.one(Op::Slot(lay), origin)?
            }
            Form::Field(at, field, _) => {
                let fact = if w.planning() {
                    let fact = self.plan_field(w, at, field, origin)?;
                    w.tape.push(fact.clone());
                    fact
                } else {
                    w.take(origin)?
                };
                let Fact::FieldAddr(found) = fact else {
                    return Err(disagree(origin));
                };
                let base = self.lower(w, at, Tail::No, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                match found {
                    _ if w.planning() => Vec::new(),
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
            // Every part of these is a token, and so is what they give.
            Form::End(..) | Form::Cut(_) | Form::Mend(..) => Vec::new(),
            // A part, the type of a frame mark, the bytes of a literal in an
            // erased position and the fact that holds of it have no bytes.
            Form::Part(..) | Form::Frame(_) | Form::Bytes(_) | Form::Frozen(_) => Vec::new(),
        };
        self.finish_value(w, tail, leaves, origin)
    }

    /// What the slot of a local with an address holds: the layout of its
    /// type. A cell of a type of no size takes no byte, and has an address
    /// all the same.
    fn plan_cell(
        &mut self,
        w: &mut Walk<'_>,
        ty: TermId,
        origin: Origin,
    ) -> Result<Lay, LowerError> {
        let ty = self.value_here(ty, origin)?;
        let depth = self.scope.depth();
        let ty = self.close_erased(depth, &ty, origin)?;
        let Out::Plan(leaves) = &mut w.out else {
            return Err(disagree(origin));
        };
        match self.lay_here(leaves, depth, &ty, origin) {
            Ok(lay) => Ok(lay),
            Err(LowerError::NoLayout {
                why: NoLayout::NoSize,
                ..
            }) => Ok(Lay::array(Lay::Leaf(Ty::I64), 0)),
            Err(error) => Err(error),
        }
    }

    /// Where the cell of a field sits in the record the address `at` points
    /// to: the struct and the number of the field in it, or `None` when the
    /// record is one leaf and the field is at the address itself.
    fn plan_field(
        &mut self,
        w: &mut Walk<'_>,
        at: TermId,
        field: u32,
        origin: Origin,
    ) -> Result<Fact, LowerError> {
        let fail = |error| core_error(origin, error);
        let ty = self.type_here(at, origin)?;
        let mut record = ref_pointee(self.cx, &ty)
            .ok_or_else(|| internal(origin, "the address of a field of what is no address"))?;
        let mut depth = self.scope.depth();
        // A cell of a value with parameters of its type left out is the cell
        // of that value: its fields are those of the type of the value
        // (`lang.md` 2.10). The parameters are erased, so a variable stands
        // for each. What tells such a type is the name of its value,
        // `self` (`lang.md` 2.3): a tuple type written with erased fields
        // before its last, `(k: 0 u64, v: Point)`, is a record, and its
        // fields are its own.
        for _ in 0..MAX_DEPTH {
            let forced = force(self.cx, record.clone()).map_err(fail)?;
            let Value::TupleTy(closure, _) = &forced else {
                break;
            };
            let binders: Vec<Binder> = self
                .cx
                .store()
                .telescope(closure.telescope)
                .ok_or_else(|| internal(origin, "a telescope the store does not hold"))?
                .to_vec();
            if !is_some_type(self.cx, &binders) {
                break;
            }
            let Some((last, left)) = binders.split_last() else {
                break;
            };
            let mut env: Env = closure.env.clone();
            for _ in left {
                env = env.push(Value::var(depth));
                depth = Lvl(depth.0.saturating_add(1));
            }
            record = eval(self.cx, &env, last.ty).map_err(fail)?;
        }
        let record = self.close_erased(depth, &record, origin)?;
        let Out::Plan(leaves) = &mut w.out else {
            return Err(disagree(origin));
        };
        match self.lay_here(leaves, depth, &record, origin)? {
            Lay::Struct(of) => {
                let index = leaves
                    .field_index(self.cx, self.levels, self.names, depth, &record, field)
                    .map_err(|error| self.leaf_error(error, origin, depth, &record))?
                    .ok_or_else(|| internal(origin, "the address of a field with no cell"))?;
                Ok(Fact::FieldAddr(Some((of, index))))
            }
            Lay::Leaf(_) | Lay::Array { .. } => Ok(Fact::FieldAddr(None)),
            Lay::Unaligned(_) => Err(unaligned_record(origin)),
        }
    }

    // ---- reads, writes and lends -------------------------------------------

    /// `Read(place)`: the leaves the place holds.
    pub(super) fn read(
        &mut self,
        w: &mut Walk<'_>,
        place: PlaceId,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let plan = self.place_fact(w, place, origin)?;
        let Some(plan) = plan else {
            return self.finish_value(w, tail, Vec::new(), origin);
        };
        if let Some(error) = &plan.whole {
            return Err(error.clone());
        }
        let located = self.locate(w, &plan, origin, rec)?;
        let leaves = match located {
            None => Vec::new(),
            Some(Located::Registers(leaves)) => leaves,
            Some(Located::Memory(address)) => {
                load_all(w, address, &plan.paths, plan.volatile, origin)?
            }
        };
        self.finish_value(w, tail, leaves, origin)
    }

    /// `Lend(kind, place)`: the address of the cell, or nothing when what
    /// it holds has no size (`lang.md` 4.6).
    pub(super) fn lend(
        &mut self,
        w: &mut Walk<'_>,
        place: PlaceId,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let plan = self.place_fact(w, place, origin)?;
        let Some(plan) = plan else {
            return self.finish_value(w, tail, Vec::new(), origin);
        };
        let leaves = match self.locate(w, &plan, origin, rec)? {
            None => Vec::new(),
            Some(Located::Memory(address)) => vec![address],
            Some(Located::Registers(_)) => {
                return Err(internal(origin, "a lend of a local that has no slot"));
            }
        };
        self.finish_value(w, tail, leaves, origin)
    }

    /// `Write(place, value)`: the value stored in the cell. Its type is
    /// `Unit`, which has no leaf.
    pub(super) fn write(
        &mut self,
        w: &mut Walk<'_>,
        place: PlaceId,
        value: TermId,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let plan = self.place_fact(w, place, origin)?;
        let Some(plan) = plan else {
            // What the cell holds has no size: the value runs for what it
            // does, and nothing is stored.
            self.lower(w, value, Tail::No, rec)?;
            return self.finish_value(w, tail, Vec::new(), origin);
        };
        if w.planning() && !plan.memory {
            return Err(internal(origin, "a write into a local that has no slot"));
        }
        let fill = self.fill_fact(w, value, plan.held.as_ref(), origin)?;
        match fill {
            Fill::Leaves => {
                if let Some(error) = &plan.whole {
                    return Err(error.clone());
                }
                let leaves = self.lower(w, value, Tail::No, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                let located = self.locate(w, &plan, origin, rec)?;
                if let Some(Located::Memory(address)) = located {
                    store_all(w, address, &plan.paths, &leaves, plan.volatile, origin)?;
                }
            }
            fill => {
                let located = self.locate(w, &plan, origin, rec)?;
                let address = match located {
                    Some(Located::Memory(address)) => Some(address),
                    Some(Located::Registers(_)) => {
                        return Err(internal(origin, "a write into a local that has no slot"));
                    }
                    None => None,
                };
                self.fill(w, address, value, &fill, plan.volatile, origin, rec)?;
            }
        }
        if !w.live {
            return Ok(Vec::new());
        }
        self.finish_value(w, tail, Vec::new(), origin)
    }

    /// A binding in a slot whose value is an array literal: the slot, then
    /// the literal written into it.
    pub(super) fn fill_slot(
        &mut self,
        w: &mut Walk<'_>,
        slot: &SlotPlan,
        value: TermId,
        origin: Origin,
        rec: u32,
    ) -> Result<Option<ValueId>, LowerError> {
        let fill = self.fill_fact(w, value, Some(&slot.lay), origin)?;
        let address = if w.planning() {
            None
        } else {
            Some(one_of(w.one(Op::Slot(slot.lay.clone()), origin)?, origin)?)
        };
        match fill {
            Fill::Leaves => {
                let leaves = self.lower(w, value, Tail::No, rec)?;
                if let Some(address) = address
                    && w.live
                {
                    store_all(w, address, &slot.paths, &leaves, false, origin)?;
                }
            }
            fill => self.fill(w, address, value, &fill, false, origin, rec)?,
        }
        Ok(address)
    }

    /// Whether a value written whole is an array literal, and how it is
    /// written: planned in the planning pass, read back in the other.
    fn fill_fact(
        &mut self,
        w: &mut Walk<'_>,
        value: TermId,
        lay: Option<&Lay>,
        origin: Origin,
    ) -> Result<Fill, LowerError> {
        if !w.planning() {
            return match w.take(origin)? {
                Fact::Fill(fill) => Ok(fill),
                _ => Err(disagree(origin)),
            };
        }
        let fill = self.plan_fill(w, value, lay, origin)?;
        w.tape.push(Fact::Fill(fill.clone()));
        Ok(fill)
    }

    fn plan_fill(
        &mut self,
        w: &mut Walk<'_>,
        value: TermId,
        lay: Option<&Lay>,
        origin: Origin,
    ) -> Result<Fill, LowerError> {
        let node = self
            .cx
            .store()
            .term(value)
            .ok_or_else(|| internal(origin, "a term the store does not hold"))?;
        let (elem, count_term, item) = match node {
            Term::List(elem, _) => (elem, None, None),
            Term::Repeat(elem, item, count) => (elem, Some(count), Some(item)),
            _ => return Ok(Fill::Leaves),
        };
        // Empty cells take no store (`lang.md` 2.10).
        if item.is_some_and(|item| self.is_uninit(item)) {
            return Ok(Fill::Empty);
        }
        let elem_ty = self.value_here(elem, origin)?;
        let depth = self.scope.depth();
        let test = match count_term {
            Some(_) => Some(self.count_test(w, origin)?),
            None => None,
        };
        let Out::Plan(leaves) = &mut w.out else {
            return Err(disagree(origin));
        };
        // An element with no leaf is a cell of no size: nothing is stored.
        let elem_ty = self.close_erased(depth, &elem_ty, origin)?;
        if self.leaves_raw(leaves, depth, &elem_ty, origin)?.is_empty() {
            return Ok(Fill::Leaves);
        }
        let of = self.lay_here(leaves, depth, &elem_ty, origin)?;
        let paths = leaf_paths(leaves, &of, origin)?;
        let Some(count_term) = count_term else {
            return Ok(Fill::List { of, paths });
        };
        // The length of the cell written, when its layout closes it; the
        // count as the program wrote it otherwise.
        let closed = match lay {
            Some(Lay::Array { count, .. }) => Some(*count),
            _ => None,
        };
        let count = match closed {
            Some(count) => Count::Closed(count),
            None => self.count_of(count_term, origin)?,
        };
        let test = test.ok_or_else(|| disagree(origin))?;
        Ok(Fill::Repeat {
            of,
            paths,
            count,
            test,
        })
    }

    /// How many elements `[e; n]` has: `n` closed, or the `u64` of
    /// `nat(count)`.
    fn count_of(&mut self, term: TermId, origin: Origin) -> Result<Count, LowerError> {
        let value = self.value_here(term, origin)?;
        let forced = force(self.cx, value).map_err(|error| core_error(origin, error))?;
        if let Value::Nat(number) = &forced
            && let Ok(number) = u64::try_from(number)
        {
            return Ok(Count::Closed(number));
        }
        let store = self.cx.store();
        let nat = self.cx.signature().builtins().nat_of_u64;
        if let Some(Term::App(head, args)) = store.term(term)
            && let (Some(Term::Global(id)), [count]) = (store.term(head), store.terms(args))
            && Some(id) == nat
        {
            return Ok(Count::Runs(*count));
        }
        Err(LowerError::NotBuilt {
            origin,
            what: "an array written whole whose length is neither closed nor `nat` of a `u64`",
        })
    }

    /// Whether a term is `.Uninit`, the content of an empty cell.
    fn is_uninit(&self, term: TermId) -> bool {
        let store = self.cx.store();
        let uninit = self.cx.signature().builtins().uninit;
        let head = match store.term(term) {
            Some(Term::App(head, _)) => store.term(head),
            other => other,
        };
        matches!(head, Some(Term::Ctor(id)) if Some(id) == uninit)
    }

    /// Writes an array literal into memory at `address`, in the emission
    /// pass; the planning pass lowers the same terms.
    #[allow(clippy::too_many_arguments)]
    fn fill(
        &mut self,
        w: &mut Walk<'_>,
        address: Option<ValueId>,
        value: TermId,
        fill: &Fill,
        volatile: bool,
        origin: Origin,
        rec: u32,
    ) -> Result<(), LowerError> {
        let node = self
            .cx
            .store()
            .term(value)
            .ok_or_else(|| internal(origin, "a term the store does not hold"))?;
        match (fill, node) {
            (Fill::Leaves, _) => Err(disagree(origin)),
            (Fill::Empty, _) => Ok(()),
            (Fill::List { of, paths }, Term::List(_, items)) => {
                let items = self.cx.store().terms(items).to_vec();
                for (index, item) in items.iter().enumerate() {
                    let leaves = self.lower(w, *item, Tail::No, rec)?;
                    if !w.live {
                        return Ok(());
                    }
                    if let Some(address) = address {
                        let at =
                            self.const_index(w, address, of, u64::from(count(index)), origin)?;
                        store_all(w, at, paths, &leaves, volatile, origin)?;
                    }
                }
                Ok(())
            }
            (
                Fill::Repeat {
                    of,
                    paths,
                    count: number,
                    test,
                },
                Term::Repeat(_, item, _),
            ) => {
                let leaves = self.lower(w, item, Tail::No, rec)?;
                if !w.live {
                    return Ok(());
                }
                let limit = match number {
                    Count::Closed(number) => w.one(Op::ConstI64(*number), origin)?,
                    Count::Runs(term) => self.lower(w, *term, Tail::No, rec)?,
                };
                let Some(address) = address else {
                    return Ok(());
                };
                let limit = one_of(limit, origin)?;
                self.store_loop(
                    w, address, of, paths, &leaves, limit, *test, volatile, origin,
                )
            }
            _ => Err(disagree(origin)),
        }
    }

    /// The loop that stores the same leaves in each of `limit` elements.
    #[allow(clippy::too_many_arguments)]
    fn store_loop(
        &mut self,
        w: &mut Walk<'_>,
        address: ValueId,
        of: &Lay,
        paths: &LeafPaths,
        leaves: &[ValueId],
        limit: ValueId,
        test: VariantId,
        volatile: bool,
        origin: Origin,
    ) -> Result<(), LowerError> {
        let zero = one_of(w.one(Op::ConstI64(0), origin)?, origin)?;
        let (header, counter) = w.new_block(&[Ty::I64], origin)?;
        let (body, _) = w.new_block(&[], origin)?;
        let (done, _) = w.new_block(&[], origin)?;
        let counter = one_of(counter, origin)?;
        w.end(
            End::Jump {
                to: header,
                args: vec![zero],
            },
            origin,
        )?;
        w.resume(Some(header), origin)?;
        let equal = one_of(
            w.one(
                Op::Equal {
                    a: counter,
                    b: limit,
                    dec: test,
                },
                origin,
            )?,
            origin,
        )?;
        w.end(
            End::Switch {
                on: equal,
                arms: vec![(0, done), (1, body)],
            },
            origin,
        )?;
        w.resume(Some(body), origin)?;
        let at = one_of(
            w.one(
                Op::ElemAddr {
                    base: address,
                    of: of.clone(),
                    index: counter,
                    in_bounds: true,
                },
                origin,
            )?,
            origin,
        )?;
        store_all(w, at, paths, leaves, volatile, origin)?;
        let one = one_of(w.one(Op::ConstI64(1), origin)?, origin)?;
        // The counter stays below the count, which is a length in memory, so
        // it never wraps.
        let next = one_of(
            w.one(
                Op::Add {
                    a: counter,
                    b: one,
                    no_wrap: true,
                },
                origin,
            )?,
            origin,
        )?;
        w.end(
            End::Jump {
                to: header,
                args: vec![next],
            },
            origin,
        )?;
        w.resume(Some(done), origin)
    }

    /// The address of the element at a closed index.
    fn const_index(
        &mut self,
        w: &mut Walk<'_>,
        base: ValueId,
        of: &Lay,
        index: u64,
        origin: Origin,
    ) -> Result<ValueId, LowerError> {
        let index = one_of(w.one(Op::ConstI64(index), origin)?, origin)?;
        one_of(
            w.one(
                Op::ElemAddr {
                    base,
                    of: of.clone(),
                    index,
                    in_bounds: true,
                },
                origin,
            )?,
            origin,
        )
    }

    /// The variant a count compares with, constructor 0 when they are equal,
    /// declared once for the program.
    fn count_test(&mut self, w: &mut Walk<'_>, origin: Origin) -> Result<VariantId, LowerError> {
        if let Some(found) = self.count_test {
            return Ok(found);
        }
        let Out::Plan(leaves) = &mut w.out else {
            return Err(disagree(origin));
        };
        let builder = leaves.builder_mut();
        let base = "count_test";
        let mut name = base.to_string();
        let mut number = 0u32;
        while builder
            .program()
            .variants
            .iter()
            .any(|one| one.name == name)
            || builder.program().layouts.iter().any(|one| one.name == name)
        {
            number = number.saturating_add(1);
            name = format!("{base}_{number}");
        }
        let ctors = vec![
            CtorDef {
                name: "equal".to_string(),
                fields: Vec::new(),
            },
            CtorDef {
                name: "differ".to_string(),
                fields: Vec::new(),
            },
        ];
        let made = builder
            .variant(&name, ctors)
            .map_err(|_| internal(origin, "the runtime IR refused the variant of a count"))?;
        self.count_test = Some(made);
        Ok(made)
    }

    /// `Repeat` and `List` as values: the leaves of each element in order.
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
        let mut out = Vec::new();
        match node {
            Term::List(_, items) => {
                let items = self.cx.store().terms(items).to_vec();
                for item in items {
                    out.extend(self.lower(w, item, Tail::No, rec)?);
                    if !w.live {
                        return Ok(Vec::new());
                    }
                }
            }
            Term::Repeat(_, item, count_term) => {
                let times = if w.planning() {
                    let times = match self.count_of(count_term, origin) {
                        Ok(Count::Closed(times)) => times,
                        Ok(Count::Runs(_)) => {
                            return Err(LowerError::NotBuilt {
                                origin,
                                what: "an array value whose length runs: allocate it",
                            });
                        }
                        Err(error) => return Err(error),
                    };
                    if times > MOST_LEAVES || self.is_uninit(item) {
                        return Err(LowerError::NotBuilt {
                            origin,
                            what: "an array of empty cells or of more leaves than a value holds, \
                                   outside a cell",
                        });
                    }
                    w.tape.push(Fact::Times(times));
                    times
                } else {
                    match w.take(origin)? {
                        Fact::Times(times) => times,
                        _ => return Err(disagree(origin)),
                    }
                };
                let leaves = self.lower(w, item, Tail::No, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                for _ in 0..times {
                    out.extend_from_slice(&leaves);
                }
            }
            _ => return Err(internal(origin, "an array value that is no array literal")),
        }
        self.finish_value(w, tail, out, origin)
    }

    // ---- places --------------------------------------------------------------

    /// The plan of a place, pushed on the tape in the planning pass and read
    /// back in the other. `None` when what it holds has no leaf.
    fn place_fact(
        &mut self,
        w: &mut Walk<'_>,
        place: PlaceId,
        origin: Origin,
    ) -> Result<Option<PlacePlan>, LowerError> {
        if !w.planning() {
            return match w.take(origin)? {
                Fact::Place(plan) => Ok(plan),
                _ => Err(disagree(origin)),
            };
        }
        let plan = self.plan_place(w, place, origin)?;
        w.tape.push(Fact::Place(plan.clone()));
        Ok(plan)
    }

    fn plan_place(
        &mut self,
        w: &mut Walk<'_>,
        place: PlaceId,
        origin: Origin,
    ) -> Result<Option<PlacePlan>, LowerError> {
        let (root_place, root, parts) = self.parts_of(place, origin)?;
        let depth = self.scope.depth();
        let level =
            Lvl::of_index(depth, root).ok_or_else(|| internal(origin, "a cell past its scope"))?;
        let whole = parts.last().map_or(place, |(prefix, _)| *prefix);
        let held = self.held_here(whole, origin)?;
        let Out::Plan(leaves) = &mut w.out else {
            return Err(disagree(origin));
        };
        let held = self.close_erased(depth, &held, origin)?;
        if !self.holds_leaves(leaves, depth, &held, origin)? {
            return Ok(None);
        }
        let mut memory = w.slots.contains_key(&level.0);
        let mut volatile = false;
        let mut steps = Vec::with_capacity(parts.len());
        let mut before = self.held_here(root_place, origin)?;
        for (prefix, part) in &parts {
            let ty = self.close_erased(depth, &before, origin)?;
            match part {
                Part::Val => {
                    steps.push(if memory {
                        Step::Load { volatile }
                    } else {
                        Step::Enter
                    });
                    memory = true;
                    volatile = volatile || self.is_static_ptr(&ty, origin)?;
                }
                Part::Proj(field) => {
                    let Out::Plan(leaves) = &mut w.out else {
                        return Err(disagree(origin));
                    };
                    steps.push(if memory {
                        let lay = self.lay_here(leaves, depth, &ty, origin)?;
                        match lay {
                            Lay::Struct(of) => {
                                let index = leaves
                                    .field_index(
                                        self.cx,
                                        self.levels,
                                        self.names,
                                        depth,
                                        &ty,
                                        *field,
                                    )
                                    .map_err(|error| self.leaf_error(error, origin, depth, &ty))?
                                    .ok_or_else(|| {
                                        internal(origin, "a path to a field with no cell")
                                    })?;
                                Step::Field(Some((of, index)))
                            }
                            Lay::Leaf(_) | Lay::Array { .. } => Step::Field(None),
                            Lay::Unaligned(_) => return Err(unaligned_record(origin)),
                        }
                    } else {
                        let (start, len) = self.select(leaves, &ty, *field, origin)?;
                        Step::Select { start, len }
                    });
                }
                Part::Index(index) => {
                    let Value::Array(parts) =
                        force(self.cx, ty.clone()).map_err(|error| core_error(origin, error))?
                    else {
                        return Err(internal(origin, "an index into a cell that is no array"));
                    };
                    let elem = parts.0.clone();
                    let Out::Plan(leaves) = &mut w.out else {
                        return Err(disagree(origin));
                    };
                    let closed = self.closed_index(*index);
                    if !memory && let Some(at) = closed {
                        let width = self.leaves_raw(leaves, depth, &elem, origin)?.len();
                        let start = usize::try_from(at)
                            .ok()
                            .and_then(|at| at.checked_mul(width))
                            .ok_or_else(|| internal(origin, "an index past its array"))?;
                        steps.push(Step::Select { start, len: width });
                    } else {
                        if !memory {
                            let lay = self.lay_here(leaves, depth, &ty, origin)?;
                            let paths = leaf_paths(leaves, &lay, origin)?;
                            steps.push(Step::Spill(SlotPlan { lay, paths }));
                            memory = true;
                        }
                        let of = self.lay_here(leaves, depth, &elem, origin)?;
                        steps.push(Step::Elem { of, index: *index });
                    }
                }
            }
            before = self.held_here(*prefix, origin)?;
        }
        // What the place holds is laid out for a read or a write of it whole.
        // An array whose length runs has no layout, and only its address, a
        // lend, or a write of `[e; n]` into it, is lowered.
        let (held, paths, whole) = if memory {
            let Out::Plan(leaves) = &mut w.out else {
                return Err(disagree(origin));
            };
            match self.lay_here(leaves, depth, &held, origin) {
                Ok(lay) => {
                    let paths = leaf_paths(leaves, &lay, origin)?;
                    (Some(lay), paths, None)
                }
                Err(error @ LowerError::NoLayout { .. }) => (None, Vec::new(), Some(error)),
                Err(error) => return Err(error),
            }
        } else {
            (None, Vec::new(), None)
        };
        Ok(Some(PlacePlan {
            root: level,
            steps,
            memory,
            held,
            paths,
            whole,
            volatile,
        }))
    }

    /// The binder a place starts at, and each part after it with the place
    /// it makes, from the inside out.
    fn parts_of(&self, place: PlaceId, origin: Origin) -> Result<Parts, LowerError> {
        let mut parts = Vec::new();
        let mut at = place;
        for _ in 0..MAX_DEPTH {
            let found = self
                .cx
                .store()
                .place(at)
                .ok_or_else(|| internal(origin, "a place the store does not hold"))?;
            match found {
                Place::Cell(ix) => {
                    parts.reverse();
                    return Ok((at, ix, parts));
                }
                Place::Val(inner) => {
                    parts.push((at, Part::Val));
                    at = inner;
                }
                Place::Proj(inner, field, _) => {
                    parts.push((at, Part::Proj(field)));
                    at = inner;
                }
                Place::Index(inner, index) => {
                    parts.push((at, Part::Index(index)));
                    at = inner;
                }
                // Where the library lends, the address of static data is a
                // string literal alone, which is no place: this place names
                // no value to put there.
                Place::Static => return Err(LowerError::NoConstantData { origin }),
                Place::Term(_) => {
                    return Err(LowerError::NotBuilt {
                        origin,
                        what: "a cell a `match` chooses at runtime",
                    });
                }
                Place::Abstract(_) => {
                    return Err(internal(
                        origin,
                        "a variable of type `Place` in a runtime place",
                    ));
                }
            }
        }
        Err(LowerError::TooDeep { origin })
    }

    /// Walks a planned place in both passes: the planning pass lowers its
    /// indices for their facts, the emission pass writes its steps and gives
    /// where it ends.
    fn locate(
        &mut self,
        w: &mut Walk<'_>,
        plan: &PlacePlan,
        origin: Origin,
        rec: u32,
    ) -> Result<Option<Located>, LowerError> {
        let mut at = if w.planning() {
            None
        } else {
            Some(match w.slots.get(&plan.root.0) {
                Some(Some((address, _))) => Located::Memory(*address),
                Some(None) => return Err(disagree(origin)),
                None => match w.env.get(plan.root.0 as usize) {
                    Some(Some(leaves)) => Located::Registers(leaves.clone()),
                    _ => return Err(internal(origin, "a cell whose leaves are not known")),
                },
            })
        };
        for step in &plan.steps {
            if let Step::Elem { index, .. } = step {
                let index = self.lower(w, *index, Tail::No, rec)?;
                if !w.live {
                    return Ok(None);
                }
                let Some(current) = at.take() else {
                    continue;
                };
                let Located::Memory(base) = current else {
                    return Err(disagree(origin));
                };
                let Step::Elem { of, .. } = step else {
                    return Err(disagree(origin));
                };
                let found = w.one(
                    Op::ElemAddr {
                        base,
                        of: of.clone(),
                        index: one_of(index, origin)?,
                        in_bounds: true,
                    },
                    origin,
                )?;
                at = Some(Located::Memory(one_of(found, origin)?));
                continue;
            }
            let Some(current) = at.take() else {
                continue;
            };
            at = Some(match (step, current) {
                (Step::Select { start, len }, Located::Registers(leaves)) => Located::Registers(
                    leaves
                        .get(*start..start.saturating_add(*len))
                        .map(<[ValueId]>::to_vec)
                        .ok_or_else(|| internal(origin, "a field past the leaves of its record"))?,
                ),
                (Step::Enter, Located::Registers(leaves)) => {
                    Located::Memory(one_of(leaves, origin)?)
                }
                (Step::Load { volatile }, Located::Memory(address)) => {
                    let found = w.one(
                        Op::Load {
                            from: address,
                            ty: Ty::Ptr,
                            volatile: *volatile,
                            unaligned: false,
                        },
                        origin,
                    )?;
                    Located::Memory(one_of(found, origin)?)
                }
                (Step::Field(field), Located::Memory(address)) => match field {
                    Some((of, field)) => {
                        let found = w.one(
                            Op::FieldAddr {
                                base: address,
                                of: *of,
                                field: *field,
                            },
                            origin,
                        )?;
                        Located::Memory(one_of(found, origin)?)
                    }
                    None => Located::Memory(address),
                },
                (Step::Spill(slot), Located::Registers(leaves)) => {
                    Located::Memory(self.slot(w, slot, leaves, origin)?)
                }
                _ => return Err(disagree(origin)),
            });
        }
        Ok(at)
    }

    /// The type the cell at a place holds, in the scope.
    fn held_here(&mut self, place: PlaceId, origin: Origin) -> Result<Value, LowerError> {
        let read = self.cx.store_mut().add(Term::Read(place), Origin::CHECKER);
        self.type_here(read, origin)
    }

    /// Where the leaves of a field of a record in registers start, and how
    /// many they are.
    fn select(
        &mut self,
        leaves: &mut Leaves,
        ty: &Value,
        field: u32,
        origin: Origin,
    ) -> Result<(usize, usize), LowerError> {
        let depth = self.scope.depth();
        let fields = self.record_fields(ty, origin)?;
        let above = fields
            .last()
            .map_or(depth, |last| Lvl(last.level.0.saturating_add(1)));
        let mut start = 0usize;
        for (place, one) in fields.iter().enumerate() {
            let size = if one.presence == Presence::Leaves {
                self.leaves_of(leaves, above, &one.ty, origin)?.len()
            } else {
                0
            };
            if place == field as usize {
                return Ok((start, size));
            }
            start = start.saturating_add(size);
        }
        Err(internal(origin, "a field past the end of its record"))
    }

    /// Whether a value of a type of the scope has a leaf. An array has one
    /// when its element has, whatever its length.
    fn holds_leaves(
        &mut self,
        leaves: &mut Leaves,
        depth: Lvl,
        ty: &Value,
        origin: Origin,
    ) -> Result<bool, LowerError> {
        let forced = force(self.cx, ty.clone()).map_err(|error| core_error(origin, error))?;
        let ty = match &forced {
            Value::Array(parts) => parts.0.clone(),
            _ => forced,
        };
        Ok(!self.leaves_raw(leaves, depth, &ty, origin)?.is_empty())
    }

    /// The layout of a type of the scope, or its error.
    pub(super) fn lay_here(
        &mut self,
        leaves: &mut Leaves,
        depth: Lvl,
        ty: &Value,
        origin: Origin,
    ) -> Result<Lay, LowerError> {
        leaves
            .lay_of(self.cx, self.levels, self.names, depth, ty)
            .map_err(|error| self.leaf_error(error, origin, depth, ty))
    }

    /// The number an index is, when it is a closed `u64`.
    fn closed_index(&self, index: TermId) -> Option<u64> {
        match self.cx.store().term(index) {
            Some(Term::U64(number)) => Some(number),
            _ => None,
        }
    }

    /// Whether a type is `Ptr(T, static)`: a cell whose content may change
    /// under the program (`lang.md` 2.10).
    fn is_static_ptr(&mut self, ty: &Value, origin: Origin) -> Result<bool, LowerError> {
        let builtins = *self.cx.signature().builtins();
        let Value::Rigid(Head::Global(id), spine) = ty else {
            return Ok(false);
        };
        if builtins.ptr != Some(*id) {
            return Ok(false);
        }
        let [Elim::App(args)] = spine.as_slice() else {
            return Ok(false);
        };
        let Some(region) = args.get(1).cloned() else {
            return Ok(false);
        };
        let region = force(self.cx, region).map_err(|error| core_error(origin, error))?;
        Ok(matches!(
            region,
            Value::Rigid(Head::Global(found), ref spine)
                if spine.is_empty() && Some(found) == builtins.static_region
        ))
    }

    /// Refuses a reader of static data, `ref const e`, of content other than
    /// a string literal: where the library lends, the core gives the address
    /// of no other value (LUS9004).
    pub(super) fn check_constant(
        &mut self,
        w: &Walk<'_>,
        term: TermId,
        value: TermId,
        origin: Origin,
    ) -> Result<(), LowerError> {
        if !w.planning() || matches!(self.cx.store().term(value), Some(Term::Str(_))) {
            return Ok(());
        }
        let ty = self.type_here(term, origin)?;
        match ty {
            Value::Lent(LendKind::Ref, parts) if matches!(parts.1, PlaceValue::Static) => {
                Err(LowerError::NoConstantData { origin })
            }
            _ => Ok(()),
        }
    }
}

/// The place a place starts at, its binder, and each part after it with
/// the place it makes, from the inside out.
type Parts = (PlaceId, Ix, Vec<(PlaceId, Part)>);

/// One part of a place after the binder it starts at.
#[derive(Clone, Copy, Debug)]
enum Part {
    Val,
    Proj(u32),
    Index(TermId),
}

/// The type a `Ref` points to, when the forced type is one.
fn ref_pointee(cx: &Cx, forced: &Value) -> Option<Value> {
    let Value::Rigid(Head::Global(id), spine) = forced else {
        return None;
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return None;
    };
    if cx.signature().builtins().ref_type != Some(*id) {
        return None;
    }
    args.first().cloned()
}

/// The one value of a list, or a defect.
fn one_of(values: Vec<ValueId>, origin: Origin) -> Result<ValueId, LowerError> {
    match values.as_slice() {
        [one] => Ok(*one),
        _ => Err(internal(
            origin,
            "an address or a count that is not one leaf",
        )),
    }
}

/// Where each leaf of what a place of this layout holds sits.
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
    match lay {
        Lay::Leaf(ty) => {
            if u64::try_from(out.len()).unwrap_or(u64::MAX) >= MOST_LEAVES {
                return Err(LowerError::TooDeep { origin });
            }
            out.push((prefix.clone(), *ty));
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
            Access::Unaligned => at,
        };
    }
    Ok(at)
}

/// A load of each leaf, in order.
pub(super) fn load_all(
    w: &mut Walk<'_>,
    base: ValueId,
    paths: &LeafPaths,
    volatile: bool,
    origin: Origin,
) -> Result<Vec<ValueId>, LowerError> {
    if w.planning() {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(paths.len());
    for (path, ty) in paths {
        let at = leaf_address(w, base, path, origin)?;
        out.push(one_of(
            w.one(
                Op::Load {
                    from: at,
                    ty: *ty,
                    volatile,
                    unaligned: is_unaligned(path),
                },
                origin,
            )?,
            origin,
        )?);
    }
    Ok(out)
}

/// A store of each leaf, in order.
pub(super) fn store_all(
    w: &mut Walk<'_>,
    base: ValueId,
    paths: &LeafPaths,
    leaves: &[ValueId],
    volatile: bool,
    origin: Origin,
) -> Result<(), LowerError> {
    if w.planning() {
        return Ok(());
    }
    if leaves.len() != paths.len() {
        return Err(internal(
            origin,
            "a value stored with other leaves than its cell holds",
        ));
    }
    for ((path, _), value) in paths.iter().zip(leaves.iter()) {
        let at = leaf_address(w, base, path, origin)?;
        w.op(
            Op::Store {
                to: at,
                value: *value,
                volatile,
                unaligned: is_unaligned(path),
            },
            origin,
        )?;
    }
    Ok(())
}

// ---- which locals need a cell ------------------------------------------------

/// Whether the term, where the binder of interest is the variable `ix`,
/// lends it, writes into it, or indexes it at an index that is not a closed
/// number, not through a pointer or a lend it holds: then it lives in a slot.
pub(super) fn needs_cell(cx: &Cx, term: TermId, ix: u32) -> Result<bool, CoreError> {
    let mut found = false;
    scan(cx, term, ix, &mut found, 0)?;
    Ok(found)
}

/// What a place asks of the cell it starts at.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    /// A lend or a write: the cell needs an address.
    Address,
    /// A read: the cell needs one only for an index that runs.
    Read,
}

fn scan(cx: &Cx, term: TermId, ix: u32, found: &mut bool, rec: u32) -> Result<(), CoreError> {
    if *found {
        return Ok(());
    }
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let store = cx.store();
    let node = store.term(term).ok_or(CoreError::BadId)?;
    let telescope = |id, from: u32, found: &mut bool| -> Result<u32, CoreError> {
        let binders = store.telescope(id).ok_or(CoreError::BadId)?;
        let mut inner = from;
        for binder in binders {
            scan(cx, binder.ty, inner, found, next)?;
            inner = inner.saturating_add(1);
        }
        Ok(inner)
    };
    let terms = |range, found: &mut bool| -> Result<(), CoreError> {
        for one in store.terms(range) {
            scan(cx, *one, ix, found, next)?;
        }
        Ok(())
    };
    match node {
        // A form names a local by its address, a value: it asks no slot of
        // the binder, and its parts are terms like any other.
        Term::Form(id) => {
            let form = store.form(id).ok_or(CoreError::BadId)?;
            for part in store.form_parts(form) {
                scan(cx, part, ix, found, next)?;
            }
            Ok(())
        }
        Term::Lend(_, place) => scan_place(cx, place, ix, Use::Address, found, next),
        Term::Write(place, value) => {
            scan_place(cx, place, ix, Use::Address, found, next)?;
            scan(cx, value, ix, found, next)
        }
        Term::Read(place) => scan_place(cx, place, ix, Use::Read, found, next),
        // Erased memory names cells and reads none (`lang.md` 2.10).
        Term::Val(_) | Term::Place(_) => Ok(()),
        Term::Ref(ty, _) | Term::Mut(ty, _) => scan(cx, ty, ix, found, next),
        Term::Array(elem, len) => {
            scan(cx, elem, ix, found, next)?;
            scan(cx, len, ix, found, next)
        }
        Term::List(elem, items) => {
            scan(cx, elem, ix, found, next)?;
            terms(items, found)
        }
        Term::Repeat(elem, item, len) => {
            for one in [elem, item, len] {
                scan(cx, one, ix, found, next)?;
            }
            Ok(())
        }
        Term::Const(_, value) => scan(cx, value, ix, found, next),
        Term::Var(_)
        | Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Integer(..)
        | Term::Str(_)
        | Term::Decided(_) => Ok(()),
        Term::Pi(id, body, _) | Term::Lam(id, body) => {
            let inner = telescope(id, ix, found)?;
            scan(cx, body, inner, found, next)
        }
        Term::TupleTy(id, _) => telescope(id, ix, found).map(|_| ()),
        Term::App(fun, args) => {
            scan(cx, fun, ix, found, next)?;
            terms(args, found)
        }
        Term::Tuple(ty, fields) => {
            scan(cx, ty, ix, found, next)?;
            terms(fields, found)
        }
        Term::Proj(base, _, _) => scan(cx, base, ix, found, next),
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            scan(cx, data.value, ix, found, next)?;
            scan(cx, data.body, ix.saturating_add(1), found, next)
        }
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            scan(cx, data.scrutinee, ix, found, next)?;
            for branch in store.branches(data.branches) {
                let fields = match branch.ctor {
                    Some(ctor) => {
                        let decl = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
                        store.telescope_len(decl.fields)
                    }
                    None => count(store.names(branch.names).len()),
                };
                let hypotheses = store.telescope_len(branch.hypotheses);
                let inner = ix.saturating_add(fields).saturating_add(hypotheses);
                scan(cx, branch.body, inner, found, next)?;
            }
            match data.default {
                Some(body) => scan(cx, body, ix, found, next),
                None => Ok(()),
            }
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            let inner = ix
                .saturating_add(store.telescope_len(data.telescope))
                .saturating_add(1);
            scan(cx, data.body, inner, found, next)
        }
    }
}

/// Whether a place asks the binder `ix` for a cell: it starts there, goes
/// through no pointer or lend it holds, and is a lend or a write, or a read
/// with an index that is not a closed number. The indices on its way are
/// terms and are scanned too.
fn scan_place(
    cx: &Cx,
    place: PlaceId,
    ix: u32,
    use_: Use,
    found: &mut bool,
    rec: u32,
) -> Result<(), CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let store = cx.store();
    let mut at = place;
    let mut direct = true;
    let mut indexed = false;
    for _ in 0..MAX_DEPTH {
        match store.place(at).ok_or(CoreError::BadId)? {
            Place::Cell(found_ix) => {
                let asks = match use_ {
                    Use::Address => true,
                    Use::Read => indexed,
                };
                if direct && asks && found_ix.0 == ix {
                    *found = true;
                }
                return Ok(());
            }
            Place::Val(inner) => {
                direct = false;
                at = inner;
            }
            Place::Proj(inner, _, _) => at = inner,
            Place::Index(inner, index) => {
                scan(cx, index, ix, found, next)?;
                if direct && !matches!(store.term(index), Some(Term::U64(_))) {
                    indexed = true;
                }
                at = inner;
            }
            Place::Term(term) => return scan(cx, term, ix, found, next),
            Place::Abstract(_) | Place::Static => return Ok(()),
        }
    }
    Err(CoreError::TooDeep)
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
