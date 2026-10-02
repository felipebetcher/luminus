//! Memory in the body of a function: the cells of locals, the addresses of
//! fields and the array literals (`lang.md` 2.10 and 5).
//!
//! **An address is a value** (`lang.md` 2.10 and 5). The cell of a local
//! with an address is a slot of the frame, and what the binding names is its
//! address: the access to it and its frame mark are tokens. The address of a
//! field is the address of its record plus a constant offset. The end of a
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
//! **Erased memory.** A content and a fact have class `0`, so no runtime
//! position holds one, and they lower to nothing.

use lus_core::check::tokens::is_some_type;
use lus_core::error::MAX_DEPTH;
use lus_core::eval::{Cx, eval, force};
use lus_core::ids::{FormId, Lvl, Origin, TermId};
use lus_core::term::{Binder, Form, Term};
use lus_core::value::{Elim, Env, Head, Value};

use super::super::erase::core_error;
use super::super::leaves::Leaves;
use super::super::{LowerError, NoLayout};
use super::{Fact, Lowering, Out, Tail, Walk, count, disagree, internal};
use crate::rir::{Lay, LayoutId, MOST_LEAVES, Op, Ty, ValueId};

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

impl Lowering<'_> {
    // ---- a binder in a cell ---------------------------------------------------

    /// The leaves of a binder that lives in a cell: a load of each.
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
            // The address of a constant is the address of a data symbol
            // that holds its value, read-only (`lang.md` 2.15 and 5).
            Form::ConstantRef(global) => {
                let data = match &mut w.out {
                    Out::Plan(leaves) => {
                        let data = self.constant_data(leaves, global, origin, rec)?;
                        w.tape.push(Fact::Static(data));
                        data
                    }
                    Out::Emit(_) => match w.take(origin)? {
                        Fact::Static(data) => data,
                        _ => return Err(disagree(origin)),
                    },
                };
                w.one(Op::ConstData(data), origin)?
            }
            // The fact that holds of that address has no bytes.
            Form::ConstantFrozen(_) => Vec::new(),
            // Every part of these is a token, and so is what they give.
            Form::End(..) | Form::Cut(_) | Form::Mend(..) => Vec::new(),
            // A part, the type of a frame mark, the bytes of a literal in an
            // erased position and the fact that holds of it have no bytes.
            Form::Part(..) | Form::Frame(_) | Form::Bytes(_) | Form::Frozen(_) => Vec::new(),
        };
        self.finish_value(w, tail, leaves, origin)
    }

    /// `at_cell(T, n, at, i)` with `at` an address inside static memory and
    /// `i` a number: the address of that element, an offset the optimizer
    /// folds onto the symbol.
    pub(super) fn static_element(
        &mut self,
        w: &mut Walk<'_>,
        args: lus_core::term::Range<TermId>,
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
        let base = self.lower(w, at, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let leaves = match w.planning() {
            true => Vec::new(),
            false => {
                let base = one_of(base, origin)?;
                let index = one_of(w.one(Op::ConstI64(index), origin)?, origin)?;
                // Nothing proves the element inside the array: an address
                // past it is one no access is at.
                w.one(
                    Op::ElemAddr {
                        base,
                        of: lay,
                        index,
                        in_bounds: false,
                    },
                    origin,
                )?
            }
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

    // ---- array literals -------------------------------------------------------

    /// How many elements `[e; n]` has: `n` closed, or a number that runs.
    fn count_of(&mut self, term: TermId, origin: Origin) -> Result<Count, LowerError> {
        let value = self.value_here(term, origin)?;
        let forced = force(self.cx, value).map_err(|error| core_error(origin, error))?;
        if let Value::Nat(number) = &forced
            && let Ok(number) = u64::try_from(number)
        {
            return Ok(Count::Closed(number));
        }
        Ok(Count::Runs)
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
                    let times = match self.count_of(count_term, origin)? {
                        Count::Closed(times) => times,
                        Count::Runs => {
                            return Err(LowerError::NotBuilt {
                                origin,
                                what: "an array value whose length runs: allocate it",
                            });
                        }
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
