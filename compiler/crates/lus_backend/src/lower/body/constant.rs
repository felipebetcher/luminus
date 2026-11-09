//! A constant in read-only static data: the value `.pointer` of a constant
//! points to (`lang.md` 2.15 and 5).
//!
//! A constant is a closed value form, and a value form lowers to operands
//! and to no instruction that runs: a word, the address of a string, of a
//! function or of another constant, and a constructor of a variant over
//! those. So the value is lowered as any term is, by the walk, into blocks
//! that belong to no function, and the constant is read
//! back from them: the value of each leaf is the operand the walk returned
//! for it. Every value form has its data this way, since every value form
//! has its operands: a record and a tuple are their fields, an array its
//! elements, and an `Option` its tag and its field, or its one address.
//!
//! The leaves of a value come in the order of the leaves of its layout: a
//! field of a record after the one before it, an element of an array after
//! the one before it, which is the order a store of the value whole writes
//! them in. An array held in memory is its leaves here, however many: the
//! walk lowers an array literal so while it writes a constant, and a mention
//! of such a constant is the place of its data, which nothing writes
//! (`lang.md` 5).

use std::collections::BTreeMap;

use lus_kernel::eval::whnf;

use super::super::judge::{Context, Judged, Value, ValueKind};
use lus_term::ids::{GlobalId, Origin, TermId};
use lus_term::signature::{GlobalKind, StaticCell};

use super::super::leaves::Leaves;
use super::super::{LowerError, NoLayout};
use super::Reads;
use super::{Lowering, Tail, Walk, alias_target, alias_target_once, internal, memory};
use crate::rir::build::Body;
use crate::rir::{Block, DataId, Datum, End, Lay, Op, Ty};
use lus_term::library::Known;

/// What a place of static data holds: a value form written in the body, or
/// one the kernel computed, with where it stands.
#[derive(Clone, Copy)]
pub(super) enum Form<'v> {
    Term(TermId),
    Value(&'v Value, Origin),
}

impl<'r> Lowering<'_, 'r> {
    /// Puts the value of a top-level definition that is a value in the
    /// program in static data, and gives the constant it is (`lang.md`
    /// 2.15). A definition that is a function, or that is not in the
    /// program, is no constant.
    pub(super) fn constant_of_global(
        &mut self,
        leaves: &mut Leaves,
        global: GlobalId,
    ) -> Result<DataId, LowerError> {
        let global = alias_target(self.cx, global);
        let origin = self.origin_of_global(global);
        let decl = *self
            .cx
            .signature()
            .global(global)
            .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
        let ty = self.eval_closed(decl.ty, origin)?;
        let runs = decl.kind == GlobalKind::Def && self.runs(global, origin)?;
        let value = match (decl.kind, ty.kind(), decl.body()) {
            (GlobalKind::Def, ValueKind::Pi(..), _) => None,
            (GlobalKind::Def, _, Some(body)) if runs => Some(body),
            _ => None,
        };
        let Some(value) = value else {
            return Err(internal(
                origin,
                "a constant that is no value in the program",
            ));
        };
        self.current = global;
        super::super::judge::reading(self.cx, global);
        self.current_args = Vec::new();
        self.constant_job(leaves, value, &ty, 0)
    }

    /// Puts a closed value form of the type `ty` in static data, in the
    /// scope where the value stands.
    pub(super) fn constant_job(
        &mut self,
        leaves: &mut Leaves,
        value: TermId,
        ty: &Value,
        rec: u32,
    ) -> Result<DataId, LowerError> {
        let origin = self.origin(value);
        let (lay, data) = self.static_data(leaves, Form::Term(value), ty, rec)?;
        leaves
            .builder_mut()
            .data(lay, data)
            .map_err(|_| internal(origin, "the runtime IR refused a constant"))
    }

    /// The cell of static memory a definition made, which holds the value
    /// form it was given when the program starts (`lang.md` 2.2 and 5). A
    /// cell is made the first time the program mentions it, and it is that
    /// one place at every mention after.
    pub(super) fn static_cell(
        &mut self,
        leaves: &mut Leaves,
        global: GlobalId,
        cell: StaticCell,
        origin: Origin,
        rec: u32,
    ) -> Result<DataId, LowerError> {
        if let Some(found) = self.statics.get(&global) {
            return Ok(*found);
        }
        let ty = self.eval_closed(cell.ty, origin)?;
        let (lay, data) = self.static_data(leaves, Form::Term(cell.value), &ty, rec)?;
        let made = leaves
            .builder_mut()
            .cell(lay, data)
            .map_err(|_| internal(origin, "the runtime IR refused a cell of static memory"))?;
        self.statics.insert(global, made);
        Ok(made)
    }

    /// The place in read-only static data of the value of a top-level
    /// definition, which `.pointer` of it is the address of (`lang.md` 2.15 and
    /// 5). The value goes there once: the place is made the first time the
    /// program takes the address, and it is that one place at every mention
    /// after.
    pub(super) fn constant_data(
        &mut self,
        leaves: &mut Leaves,
        global: GlobalId,
        origin: Origin,
        rec: u32,
    ) -> Result<DataId, LowerError> {
        let global = self.constant_target(global);
        if let Some(found) = self.constants.get(&global) {
            return Ok(*found);
        }
        let decl = *self
            .cx
            .signature()
            .global(global)
            .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
        let ty = self.eval_closed(decl.ty, origin)?;
        let (lay, data) = match decl.body() {
            Some(value) => self.static_data(leaves, Form::Term(value), &ty, rec)?,
            // The name of a cell of static memory, and a declared value,
            // is a constant whose value is the address it names: the place
            // is one word that holds that address (`lang.md` 2.15).
            None => {
                let cx = self.scope.cx().clone();
                let lay = self.constant_lay(leaves, &cx, &ty, origin)?;
                let datum = self.address_named(leaves, global, &ty, origin, rec)?;
                (lay, vec![datum])
            }
        };
        let made = leaves
            .builder_mut()
            .data(lay, data)
            .map_err(|_| internal(origin, "the runtime IR refused a constant"))?;
        self.constants.insert(global, made);
        Ok(made)
    }

    /// The place in read-only static data of the value of a key or of a
    /// local constant, which `.pointer` of it is the address of (`lang.md`
    /// 2.15). The value is the one of this copy of the body. Two of one
    /// value are one place, as the checker reads them.
    pub(super) fn value_data(
        &mut self,
        leaves: &mut Leaves,
        (ty, value): (TermId, TermId),
        origin: Origin,
        rec: u32,
    ) -> Result<DataId, LowerError> {
        // The form carries the type of the constant: the value form of an
        // array is a list, whose own type is no array (`lang.md` 2.15).
        let ty = self.value_here(ty, origin)?;
        // A key that is a constant is the list of its full cells, at any
        // depth (`lang.md` 2.10): its arrays are lowered as literals.
        let held = self.value_here(value, origin)?;
        self.held_data(leaves, &ty, &held, origin, rec)
    }

    /// The place in read-only static data of the closed value `held` of type
    /// `ty`, as [`Self::value_data`] makes it for a form written: the
    /// address a value form `ValueAt` names (`lang.md` 2.15).
    pub(super) fn held_data(
        &mut self,
        leaves: &mut Leaves,
        ty: &Value,
        held: &Value,
        origin: Origin,
        rec: u32,
    ) -> Result<DataId, LowerError> {
        let ty = whnf(self.cx, ty).at(origin)?;
        let (lay, data) = self.static_data(leaves, Form::Value(held, origin), &ty, rec)?;
        if let Some((_, _, found)) = self
            .values
            .iter()
            .find(|(held_lay, held, _)| *held_lay == lay && *held == data)
        {
            return Ok(*found);
        }
        let made = leaves
            .builder_mut()
            .data(lay.clone(), data.clone())
            .map_err(|_| internal(origin, "the runtime IR refused a constant"))?;
        self.values.push((lay, data, made));
        Ok(made)
    }

    /// The address a name with no body is: the data symbol of a cell of
    /// static memory, or the symbol the linker gives a declared value of
    /// type `Pointer(T)` (`lang.md` 2.2 and 5).
    fn address_named(
        &mut self,
        leaves: &mut Leaves,
        global: GlobalId,
        ty: &Value,
        origin: Origin,
        rec: u32,
    ) -> Result<Datum, LowerError> {
        if let Some(cell) = self.cx.signature().static_cell(global).copied() {
            let data = self.static_cell(leaves, global, cell, origin, rec)?;
            return Ok(Datum::Data(data));
        }
        let decl = *self
            .cx
            .signature()
            .global(global)
            .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
        let pointer = self.cx.signature().builtins().global(Known::MemoryPointer);
        let held = match ty.kind() {
            ValueKind::Global(former, spine, ..)
                if decl.kind == GlobalKind::Extern && Some(*former) == pointer =>
            {
                match spine.as_slice() {
                    [super::super::judge::Elim::App(args)] if args.len() == 1 => args[0].clone(),
                    _ => return Err(internal(origin, "a `Ref` that is not applied to one type")),
                }
            }
            _ => return Err(internal(origin, "a constant that has no value")),
        };
        let name = (self.names)(decl.name);
        if !crate::rir::build::is_name(&name) {
            return Err(internal(
                origin,
                "a declared value has a name that is no C symbol",
            ));
        }
        let cx = self.scope.cx().clone();
        let lay = self.constant_lay(leaves, &cx, &held, origin)?;
        Ok(Datum::Declared(leaves.builder_mut().declared(&name, lay)))
    }

    /// The definition whose value the constant `global` is: the one its
    /// aliases end at. A name with no value, the name of a cell of static
    /// memory or a declared value, is an address and not a definition, so
    /// the alias of one is itself the constant: its value is that address
    /// (`lang.md` 2.15).
    fn constant_target(&self, global: GlobalId) -> GlobalId {
        let mut at = global;
        // A name is in scope after its definition, so the aliases end.
        loop {
            let next = alias_target_once(self.cx, at);
            let defined = self
                .cx
                .signature()
                .global(next)
                .is_some_and(|decl| decl.has_body());
            if next == at || !defined {
                return at;
            }
            at = next;
        }
    }

    /// What a place of static data that holds a closed value form of the
    /// type `ty` is: its layout, and the value of each of its leaves.
    fn static_data(
        &mut self,
        leaves: &mut Leaves,
        value: Form<'_>,
        ty: &Value,
        rec: u32,
    ) -> Result<(Lay, Vec<Datum>), LowerError> {
        let origin = match value {
            Form::Term(term) => self.origin(term),
            Form::Value(_, origin) => origin,
        };
        let len = self.scope.len();
        let depth = self.scope.depth();
        let cx = self.scope.cx().clone();
        let lay = self.constant_lay(leaves, &cx, ty, origin)?;
        // An array held in memory is a slot of a frame as a value. In data
        // it is its leaves, however many: the value form is lowered so, and
        // read back leaf by leaf (`lang.md` 5).
        let unbounded = self.holds_held(leaves, &cx, ty, origin)?;
        let results = match unbounded {
            true => memory::every_leaf(leaves, &lay, origin)?,
            false => self.leaves_of(leaves, &cx, ty, origin)?,
        };

        // The value is written into blocks of no function.
        let (mut w, _) = Walk::new(
            leaves,
            Body::scratch(),
            &[],
            depth,
            results.clone(),
            None,
            origin,
        )?;
        let outside = self.unbounded;
        self.unbounded = unbounded || outside;
        let lowered = match value {
            Form::Term(term) => self.lower(&mut w, term, Tail::To(0), rec),
            Form::Value(held, _) => self.lower_value(&mut w, held, ty, origin, Tail::To(0), rec),
        };
        self.unbounded = outside;
        self.scope.truncate(len);
        lowered?;
        let blocks = w
            .body
            .into_blocks()
            .map_err(|_| internal(origin, "the runtime IR refused the value of a constant"))?;
        let data = folded(&blocks, &results, origin)?;
        Ok((lay, data))
    }

    /// What the place of a constant holds: the layout of its type. A value
    /// of a type of no size takes no byte, and has an address all the same,
    /// as the cell of a local has.
    pub(super) fn constant_lay(
        &mut self,
        leaves: &mut Leaves,
        cx: &Context,
        ty: &Value,
        origin: Origin,
    ) -> Result<Lay, LowerError> {
        let ty = self.close_erased(cx, ty)?;
        match self.lay_here(leaves, cx, &ty, origin) {
            Ok(lay) => Ok(lay),
            Err(LowerError::NoLayout {
                why: NoLayout::NoSize,
                ..
            }) => Ok(Lay::array(Lay::Leaf(Ty::I64), 0)),
            Err(error) => Err(error),
        }
    }
}

/// The value of each leaf of a constant, read back from the blocks its
/// value form was lowered into: one block that returns the leaves, each
/// defined by an instruction that is an operand. Anything else computes,
/// and is no value form (`lang.md` 2.15).
fn folded(blocks: &[Block], results: &[Ty], origin: Origin) -> Result<Vec<Datum>, LowerError> {
    let runs = || internal(origin, "a constant whose value is no value form");
    let [block] = blocks else {
        return Err(runs());
    };
    let End::Return(values) = &block.end else {
        return Err(runs());
    };
    if values.len() != results.len() {
        return Err(runs());
    }
    let mut known: BTreeMap<u32, Datum> = BTreeMap::new();
    for inst in &block.insts {
        let datum = match &inst.op {
            Op::ConstI64(word) => Datum::I64(*word),
            Op::Const { ty, bits } => Datum::Int {
                ty: *ty,
                bits: *bits,
            },
            Op::ConstVector { ty, lanes } => Datum::Vector {
                ty: *ty,
                lanes: lanes.clone(),
            },
            Op::ConstNull => Datum::Null,
            Op::ConstString(id) => Datum::String(*id),
            Op::ConstData(id) => Datum::Data(*id),
            Op::ConstCode(id) => Datum::Code(*id),
            // An address inside static memory is a symbol and a constant
            // offset (`lang.md` 2.15): the field and the element are kept
            // as they are written, and the target says the bytes.
            Op::ConstDeclared(id) => Datum::Declared(*id),
            Op::FieldAddr { base, of, field } => Datum::Field {
                base: Box::new(known.get(&base.index()).cloned().ok_or_else(runs)?),
                of: *of,
                field: *field,
            },
            Op::ElemAddr {
                base, of, index, ..
            } => {
                let Some(Datum::I64(index)) = known.get(&index.index()) else {
                    return Err(runs());
                };
                Datum::Elem {
                    base: Box::new(known.get(&base.index()).cloned().ok_or_else(runs)?),
                    of: of.clone(),
                    index: *index,
                }
            }
            Op::Make {
                variant,
                ctor,
                fields,
            } => {
                let fields = fields
                    .iter()
                    .map(|field| known.get(&field.index()).cloned().ok_or_else(runs))
                    .collect::<Result<Vec<Datum>, LowerError>>()?;
                Datum::Make {
                    variant: *variant,
                    ctor: *ctor,
                    fields,
                }
            }
            _ => return Err(runs()),
        };
        let [value] = inst.results.as_slice() else {
            return Err(runs());
        };
        known.insert(value.index(), datum);
    }
    values
        .iter()
        .map(|value| known.get(&value.index()).cloned().ok_or_else(runs))
        .collect()
}
