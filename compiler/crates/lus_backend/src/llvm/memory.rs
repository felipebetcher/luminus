//! Loads, stores and addresses in LLVM IR.
//!
//! Every address is a byte `getelementptr` over the offsets of
//! [`crate::layout`], which is checked against `clang`. Nothing is ever a
//! `ptrtoint`.
//!
//! A variant in memory is the layout of lang.md 5: one word for the tag, then
//! the fields of one constructor as a struct of their own, each leaf where
//! that struct puts it.
//!
//! A variant is *flat* when no constructor holds a variant with fields and no
//! payload offset holds two LLVM types across the constructors. A flat variant
//! moves with no branch, which is what the copy of a C struct does: every
//! payload offset is read and written whatever the tag says. The bytes are the
//! variant's own, so nothing outside it is touched; a `load` of bytes no
//! constructor wrote is `undef` and not undefined behaviour, and the `freeze`
//! after every payload `load` makes the scalar defined. A slot the live
//! constructor does not use then holds whatever was there, which nobody can
//! read: a `switch` gives an arm the fields of its own constructor and nothing
//! else. Where the tag is known, as it is after a `make`, the `select`s fold
//! and a store of what a slot the constructor leaves alone holds, `poison`,
//! writes nothing: the bytes past its fields are padding (`lang.md` 5).
//!
//! A variant that is not flat takes the branch form: a `switch` on the tag, one
//! block for each constructor that moves its own fields, and a join. LLVM does
//! not fold that branch away and cannot, since it may not speculate a load or a
//! store.
//!
//! A tag that is read is frozen in both forms: a tag drives control flow, and a
//! branch on `undef` is undefined with the facts on and off. It costs no
//! instruction.
//!
//! A niche variant is one address in memory, read and written as a leaf.
//!
//! A volatile `load` or `store` makes every access it writes volatile, the
//! tag and the payload alike. Every access says its alignment: the alignment
//! of its scalar on the target, which the layout keeps every scalar of an
//! aligned type at (`lang.md` 5), or `align 1` for one that is not said to
//! be aligned, whose address may be any (`lang.md` 2.10). A variant one of
//! whose constructors holds a field at alignment 1 is moved at `align 1`
//! whole.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::layout::{Held, Layouts, Target};
use crate::llvm::EmitError;
use crate::llvm::text::Names;
use crate::llvm::ty::{scalar_types, tag_text, variant_def};
use crate::llvm::variant::{
    ADDRESS, BIT, BYTE, DOUBLE, FLOAT, HALF, OCTET, SHORT, Slots, UNUSED, WORD, slots_of,
    vector_kind, vector_of_kind,
};
use crate::rir::{Program, Ty, VariantId};

/// Where a load or a store stands: the labels it makes up for the blocks it
/// opens and the block it starts in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Step<'a> {
    /// What the labels of the blocks it opens start with. It is one of a kind
    /// inside its function.
    pub path: &'a str,
    /// The label of the block it starts in.
    pub here: &'a str,
}

impl<'a> Step<'a> {
    /// One variant deeper: a path of its own, and the block that variant's
    /// field is moved in.
    fn below(path: &'a str, here: &'a str) -> Step<'a> {
        Step { path, here }
    }
}

/// A place in memory: a base address and a byte offset from it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct At<'a> {
    /// The address the offset is from.
    pub base: &'a str,
    /// How many bytes past it.
    pub offset: u64,
}

impl<'a> At<'a> {
    /// The same base, another offset.
    fn at(&self, offset: u64) -> At<'a> {
        At {
            base: self.base,
            offset,
        }
    }
}

/// The `getelementptr` of one field of a struct in memory. `inbounds` stands
/// when the facts are on: the permission the lowering wrote the path from is
/// the proof that the field is there.
pub fn field_addr(into: &str, base: &str, offset: u64, inbounds: bool) -> String {
    let flag = if inbounds { " inbounds" } else { "" };
    format!("  {into} = getelementptr{flag} i8, ptr {base}, i64 {offset}\n")
}

/// The `getelementptr` of one element of an array in memory. The element is a
/// block of bytes as large as the layout says, so the index is the element's
/// and the arithmetic is LLVM's.
pub fn elem_addr(into: &str, base: &str, size: u64, index: &str, inbounds: bool) -> String {
    let flag = if inbounds { " inbounds" } else { "" };
    format!("  {into} = getelementptr{flag} [{size} x i8], ptr {base}, i64 {index}\n")
}

/// True when moving a value of this type to or from memory opens blocks of its
/// own, so that what comes after it stands in another block. Only a variant
/// with fields that is not flat does.
pub fn splits(program: &Program, layouts: &Layouts, ty: Ty) -> bool {
    let Ty::Variant(id) = ty else {
        return false;
    };
    // A niche moves as the one address it is.
    if program.variant(id).is_some_and(|def| def.niche().is_some()) {
        return false;
    }
    match plan_of(program, layouts, id, 0) {
        Ok(plan) => plan.flat.is_none() && plan.ctors.iter().any(|ctor| !ctor.fields.is_empty()),
        // A variant the emitter cannot read opens nothing: the instruction
        // that moves it says what is wrong with it.
        Err(_) => false,
    }
}

/// The LLVM type one scalar has in memory. A variant with no field is a word
/// there, and an `i1` in registers when it has two constructors; an integer
/// and a float have their width there, a byte is one byte, and a vector is
/// its lanes.
fn memory_of(kind: &str) -> &'static str {
    if let Some(vector) = vector_of_kind(kind) {
        return vector_kind(vector);
    }
    match kind {
        ADDRESS => ADDRESS,
        OCTET => OCTET,
        SHORT => SHORT,
        HALF => HALF,
        FLOAT => FLOAT,
        DOUBLE => DOUBLE,
        BYTE => BYTE,
        _ => WORD,
    }
}

/// The alignment of a scalar of this LLVM type on the target: the one its
/// type has in the layout (`lang.md` 5). A type that is no scalar of the
/// program says 1, which holds of any address.
pub fn align_of(target: Target, kind: &str) -> u64 {
    if let Some(vector) = vector_of_kind(kind) {
        return target
            .scalar(Ty::Vector(vector))
            .map_or(1, |found| found.align);
    }
    let ty = match kind {
        WORD => Ty::I64,
        HALF => Ty::I32,
        SHORT => Ty::I16,
        OCTET => Ty::I8,
        FLOAT => Ty::F32,
        DOUBLE => Ty::F64,
        BYTE => Ty::Byte,
        ADDRESS => Ty::Ptr,
        _ => return 1,
    };
    target.scalar(ty).map_or(1, |found| found.align)
}

/// What a load and a store of a whole type need: the program, its layout, and
/// the names the emitter makes up.
pub struct Mem<'a> {
    program: &'a Program,
    layouts: &'a Layouts,
    names: &'a mut Names,
    /// What every access carries after `load` or `store`: nothing, or
    /// ` volatile`.
    volatile: &'static str,
    /// Every access is at alignment 1: the address may be any.
    unaligned: bool,
}

impl<'a> Mem<'a> {
    /// A reader and writer of memory for one function.
    pub fn new(program: &'a Program, layouts: &'a Layouts, names: &'a mut Names) -> Mem<'a> {
        Mem {
            program,
            layouts,
            names,
            volatile: "",
            unaligned: false,
        }
    }

    /// The same reader and writer, whose every access is at alignment 1
    /// when `unaligned` says so: the address may be any.
    pub fn unaligned(mut self, unaligned: bool) -> Mem<'a> {
        self.unaligned = unaligned;
        self
    }

    /// The same reader and writer, whose every access is volatile when
    /// `volatile` says so: the memory may change under the program, so each
    /// access is made, once and in order.
    pub fn volatile(mut self, volatile: bool) -> Mem<'a> {
        self.volatile = if volatile { " volatile" } else { "" };
        self
    }

    /// What an access of a scalar of this LLVM type carries after its
    /// address: its alignment.
    fn align(&self, kind: &str) -> String {
        let align = if self.unaligned {
            1
        } else {
            align_of(self.layouts.target(), kind)
        };
        format!(", align {align}")
    }

    /// True when a type moves as one leaf: a scalar, or a niche variant.
    fn is_leaf(&self, ty: Ty) -> bool {
        match ty {
            Ty::Variant(id) => self
                .program
                .variant(id)
                .is_some_and(|def| def.niche().is_some()),
            _ => true,
        }
    }

    /// Reads one value of a runtime type and binds `into`, one name for each of
    /// its scalars. The answer is the label the reading ends in, which is
    /// another block when the type is a variant with fields that is not flat.
    pub fn load(
        &mut self,
        out: &mut String,
        step: Step<'_>,
        at: At<'_>,
        ty: Ty,
        into: &[String],
    ) -> Result<String, EmitError> {
        let kinds = scalar_types(self.program, ty)?;
        if kinds.len() != into.len() {
            return Err(EmitError::Broken(format!(
                "this load gives {} scalars and {} names are ready",
                kinds.len(),
                into.len()
            )));
        }
        let (Ty::Variant(id), false) = (ty, self.is_leaf(ty)) else {
            let (name, kind) = self.first(into, &kinds)?;
            let address = self.address(out, at);
            let (volatile, align) = (self.volatile, self.align(kind));
            let _ = writeln!(
                out,
                "  {name} = load{volatile} {kind}, ptr {address}{align}"
            );
            return Ok(step.here.to_string());
        };
        self.load_variant(out, step, at, id, into)
    }

    /// Writes one value of a runtime type, whose scalars are `values`.
    pub fn store(
        &mut self,
        out: &mut String,
        step: Step<'_>,
        at: At<'_>,
        ty: Ty,
        values: &[String],
    ) -> Result<String, EmitError> {
        let kinds = scalar_types(self.program, ty)?;
        if kinds.len() != values.len() {
            return Err(EmitError::Broken(format!(
                "this store writes {} scalars and {} are given",
                kinds.len(),
                values.len()
            )));
        }
        let (Ty::Variant(id), false) = (ty, self.is_leaf(ty)) else {
            let (value, kind) = self.first(values, &kinds)?;
            let address = self.address(out, at);
            let (volatile, align) = (self.volatile, self.align(kind));
            let _ = writeln!(
                out,
                "  store{volatile} {kind} {value}, ptr {address}{align}"
            );
            return Ok(step.here.to_string());
        };
        self.store_variant(out, step, at, id, values)
    }

    /// Reads a variant: its tag, then its payload, with no branch when it is
    /// flat and one block for each constructor when it is not.
    fn load_variant(
        &mut self,
        out: &mut String,
        step: Step<'_>,
        at: At<'_>,
        id: VariantId,
        into: &[String],
    ) -> Result<String, EmitError> {
        let plan = self.plan(id, at)?;
        let held = self.unaligned;
        self.unaligned |= plan.loose;
        let found = self.load_planned(out, step, at, &plan, into);
        self.unaligned = held;
        found
    }

    /// Reads a variant whose parts are where `plan` says.
    fn load_planned(
        &mut self,
        out: &mut String,
        step: Step<'_>,
        at: At<'_>,
        plan: &Plan,
        into: &[String],
    ) -> Result<String, EmitError> {
        let path = step.path;
        let Some(tag) = into.first().cloned() else {
            return Err(EmitError::Broken(
                "a variant is read into no name at all".to_string(),
            ));
        };
        match plan.held {
            Some(held) => self.load_niche(out, at, plan, held, &tag),
            None => self.load_tag(out, at, plan, &tag),
        }
        if plan.ctors.iter().all(|ctor| ctor.fields.is_empty()) {
            return Ok(step.here.to_string());
        }
        if let Some(flat) = &plan.flat {
            self.load_flat(out, at, plan, flat, &tag, into)?;
            return Ok(step.here.to_string());
        }
        self.switch(out, path, &tag, plan.kind, plan.ctors.len());
        let mut arrivals: Vec<(String, Vec<String>)> = Vec::with_capacity(plan.ctors.len());
        for (number, ctor) in plan.ctors.iter().enumerate() {
            let label = format!("{path}.ctor{number}");
            let _ = writeln!(out, "{label}:");
            let mut end = label;
            let mut scalars: Vec<String> = Vec::new();
            for (field, place) in ctor.fields.iter().enumerate() {
                let mut names = Vec::with_capacity(place.count);
                for _ in 0..place.count {
                    names.push(self.names.take());
                }
                let below = format!("{path}.k{number}f{field}");
                end = self.load(
                    out,
                    Step::below(&below, &end),
                    at.at(place.offset),
                    place.ty,
                    &names,
                )?;
                scalars.extend(names);
            }
            let _ = writeln!(out, "  br label %{path}.join");
            arrivals.push((end, scalars));
        }
        let join = format!("{path}.join");
        let _ = writeln!(out, "{join}:");
        let slots = plan.slots.slots();
        for (index, kind) in slots.iter().enumerate() {
            let Some(name) = into.get(index.saturating_add(1)) else {
                return Err(EmitError::Broken(
                    "a variant is read into too few names".to_string(),
                ));
            };
            let mut line = format!("  {name} = phi {kind}");
            for (number, (label, scalars)) in arrivals.iter().enumerate() {
                let ctor = u32::try_from(number).unwrap_or(u32::MAX);
                let text = match plan
                    .slots
                    .scalar_in(ctor, index)
                    .and_then(|at| scalars.get(at))
                {
                    Some(found) => found.clone(),
                    None => UNUSED.to_string(),
                };
                let separator = if number > 0 { "," } else { "" };
                let _ = write!(line, "{separator} [ {text}, %{label} ]");
            }
            let _ = writeln!(out, "{line}");
        }
        Ok(join)
    }

    /// Writes a variant: its tag, then its payload, with no branch when it is
    /// flat and one block for each constructor when it is not.
    fn store_variant(
        &mut self,
        out: &mut String,
        step: Step<'_>,
        at: At<'_>,
        id: VariantId,
        values: &[String],
    ) -> Result<String, EmitError> {
        let plan = self.plan(id, at)?;
        let held = self.unaligned;
        self.unaligned |= plan.loose;
        let found = self.store_planned(out, step, at, &plan, values);
        self.unaligned = held;
        found
    }

    /// Writes a variant whose parts are where `plan` says.
    fn store_planned(
        &mut self,
        out: &mut String,
        step: Step<'_>,
        at: At<'_>,
        plan: &Plan,
        values: &[String],
    ) -> Result<String, EmitError> {
        let path = step.path;
        let Some(tag) = values.first().cloned() else {
            return Err(EmitError::Broken(
                "a variant is written from no value at all".to_string(),
            ));
        };
        // The niche shape has no tag: a constructor other than the one held
        // is written as its value in the niche, in its own arm below.
        if plan.held.is_none() {
            self.store_tag(out, at, plan, &tag);
        }
        if plan.ctors.iter().all(|ctor| ctor.fields.is_empty()) {
            return Ok(step.here.to_string());
        }
        if let Some(flat) = &plan.flat {
            self.store_flat(out, at, plan, flat, &tag, values)?;
            return Ok(step.here.to_string());
        }
        self.switch(out, path, &tag, plan.kind, plan.ctors.len());
        for (number, ctor) in plan.ctors.iter().enumerate() {
            let label = format!("{path}.ctor{number}");
            let _ = writeln!(out, "{label}:");
            let mut end = label;
            let ctor_number = u32::try_from(number).unwrap_or(u32::MAX);
            let places = plan.slots.ctor(ctor_number).ok_or_else(|| {
                EmitError::Broken(format!("a variant has no constructor {number}"))
            })?;
            for (field, place) in ctor.fields.iter().enumerate() {
                let slots = places.get(field).ok_or_else(|| {
                    EmitError::Broken(format!(
                        "the constructor {number} of a variant has no slot for its field {field}"
                    ))
                })?;
                let mut held = Vec::with_capacity(place.count);
                for slot in slots {
                    let text = values.get(slot.saturating_add(1)).ok_or_else(|| {
                        EmitError::Broken(
                            "a variant that is written is short of a slot".to_string(),
                        )
                    })?;
                    held.push(text.clone());
                }
                let below = format!("{path}.k{number}f{field}");
                end = self.store(
                    out,
                    Step::below(&below, &end),
                    at.at(place.offset),
                    place.ty,
                    &held,
                )?;
            }
            if let Some(held) = plan.held
                && let Some(value) = held.taken(ctor_number)
            {
                self.store_niche(out, at, plan, held, value);
            }
            let _ = writeln!(out, "  br label %{path}.join");
        }
        let join = format!("{path}.join");
        let _ = writeln!(out, "{join}:");
        Ok(join)
    }

    /// Reads the tag of a variant of the tag shape into `tag`: the integer
    /// of its width in memory, frozen, then widened to the word, or
    /// truncated where a variant of two constructors holds it in an `i1`.
    fn load_tag(&mut self, out: &mut String, at: At<'_>, plan: &Plan, tag: &str) {
        let memory = width_type(plan.tag_size);
        let address = self.address(out, at.at(plan.tag));
        let raw = self.names.take();
        let (volatile, align) = (self.volatile, self.align(memory));
        let _ = writeln!(
            out,
            "  {raw} = load{volatile} {memory}, ptr {address}{align}"
        );
        let frozen = self.names.take();
        let _ = writeln!(out, "  {frozen} = freeze {memory} {raw}");
        let kind = plan.kind;
        let _ = match (kind == BIT, memory == WORD) {
            (true, _) => writeln!(out, "  {tag} = trunc {memory} {frozen} to {BIT}"),
            (false, true) => writeln!(out, "  {tag} = freeze {WORD} {frozen}"),
            (false, false) => writeln!(out, "  {tag} = zext {memory} {frozen} to {kind}"),
        };
    }

    /// Writes the tag of a variant of the tag shape as the integer of its
    /// width in memory.
    fn store_tag(&mut self, out: &mut String, at: At<'_>, plan: &Plan, tag: &str) {
        let memory = width_type(plan.tag_size);
        let kind = plan.kind;
        let value = match (kind == BIT, memory == WORD) {
            (false, true) => tag.to_string(),
            (true, _) => {
                let wide = self.names.take();
                let _ = writeln!(out, "  {wide} = zext {BIT} {tag} to {memory}");
                wide
            }
            (false, false) => {
                let narrow = self.names.take();
                let _ = writeln!(out, "  {narrow} = trunc {kind} {tag} to {memory}");
                narrow
            }
        };
        let address = self.address(out, at.at(plan.tag));
        let (volatile, align) = (self.volatile, self.align(memory));
        let _ = writeln!(
            out,
            "  store{volatile} {memory} {value}, ptr {address}{align}"
        );
    }

    /// Reads which constructor a variant of the niche shape is into `tag`:
    /// the scalar of its niche, frozen, then the constructor whose value it
    /// is, or the one held for any other value (`lang.md` 5). An address
    /// leaves out zero alone.
    fn load_niche(&mut self, out: &mut String, at: At<'_>, plan: &Plan, held: Held, tag: &str) {
        let place = at.at(plan.tag.saturating_add(held.niche.at));
        let address = self.address(out, place);
        let memory = match held.niche.address {
            true => ADDRESS,
            false => width_type(held.niche.width),
        };
        let raw = self.names.take();
        let (volatile, align) = (self.volatile, self.align(memory));
        let _ = writeln!(
            out,
            "  {raw} = load{volatile} {memory}, ptr {address}{align}"
        );
        let kind = plan.kind;
        let number = |ctor: u32| match kind == BIT {
            true => if ctor == 0 { "false" } else { "true" }.to_string(),
            false => ctor.to_string(),
        };
        let others: Vec<u32> = (0..u32::try_from(plan.ctors.len()).unwrap_or(u32::MAX))
            .filter(|ctor| *ctor != held.ctor)
            .collect();
        let mut chosen = number(held.ctor);
        for (place, ctor) in others.iter().enumerate().rev() {
            let Some(value) = held.taken(*ctor) else {
                continue;
            };
            let test = self.names.take();
            if held.niche.address {
                let _ = writeln!(out, "  {test} = icmp eq ptr {raw}, null");
            } else {
                let _ = writeln!(
                    out,
                    "  {test} = icmp eq {memory} {raw}, {}",
                    signed(value, held.niche.width)
                );
            }
            let frozen = self.names.take();
            let _ = writeln!(out, "  {frozen} = freeze {BIT} {test}");
            let name = if place == 0 {
                tag.to_string()
            } else {
                self.names.take()
            };
            let _ = writeln!(
                out,
                "  {name} = select {BIT} {frozen}, {kind} {}, {kind} {chosen}",
                number(*ctor)
            );
            chosen = name;
        }
    }

    /// Writes the value `value` in the niche of a variant of the niche
    /// shape: a constructor that is not the one held.
    fn store_niche(&mut self, out: &mut String, at: At<'_>, plan: &Plan, held: Held, value: u128) {
        let place = at.at(plan.tag.saturating_add(held.niche.at));
        let address = self.address(out, place);
        let (memory, text) = match held.niche.address {
            true => (ADDRESS, "null".to_string()),
            false => (
                width_type(held.niche.width),
                signed(value, held.niche.width),
            ),
        };
        let (volatile, align) = (self.volatile, self.align(memory));
        let _ = writeln!(
            out,
            "  store{volatile} {memory} {text}, ptr {address}{align}"
        );
    }

    /// Reads the payload of a flat variant: one `load` for each slot, at the
    /// offset the constructors keep it at, or a `select` on the tag between the
    /// offsets when they differ. Nothing branches.
    fn load_flat(
        &mut self,
        out: &mut String,
        at: At<'_>,
        plan: &Plan,
        flat: &Flat,
        tag: &str,
        into: &[String],
    ) -> Result<(), EmitError> {
        for (index, kind) in plan.slots.slots().iter().enumerate() {
            let short = || EmitError::Broken("a variant is read into too few names".to_string());
            let name = into.get(index.saturating_add(1)).ok_or_else(short)?.clone();
            let uses = flat.slots.get(index).ok_or_else(short)?;
            let mut places: Vec<u64> = Vec::new();
            for (_, offset) in uses {
                if !places.contains(offset) {
                    places.push(*offset);
                }
            }
            match places.as_slice() {
                // Every slot was made for a scalar of some constructor.
                [] => {
                    return Err(EmitError::Broken(
                        "a slot of a variant belongs to no constructor".to_string(),
                    ));
                }
                [only] => self.payload_load(out, at.at(*only), kind, &name),
                many => {
                    let mut read: Vec<(u64, String)> = Vec::with_capacity(many.len());
                    for offset in many {
                        let temporary = self.names.take();
                        self.payload_load(out, at.at(*offset), kind, &temporary);
                        read.push((*offset, temporary));
                    }
                    let mut candidates: Vec<(u32, String)> = Vec::with_capacity(uses.len());
                    for (ctor, offset) in uses {
                        let found = read
                            .iter()
                            .find(|(where_, _)| where_ == offset)
                            .map(|(_, name)| name.clone())
                            .ok_or_else(|| {
                                EmitError::Broken("a slot was not read where it sits".to_string())
                            })?;
                        candidates.push((*ctor, found));
                    }
                    self.pick(out, plan.kind, kind, tag, &candidates, &name)?;
                }
            }
        }
        Ok(())
    }

    /// Writes the payload of a flat variant: one `store` for each offset any
    /// constructor uses, of the slot the live one keeps there, or a `select` on
    /// the tag when the constructors keep another slot there. Nothing branches.
    fn store_flat(
        &mut self,
        out: &mut String,
        at: At<'_>,
        plan: &Plan,
        flat: &Flat,
        tag: &str,
        values: &[String],
    ) -> Result<(), EmitError> {
        for offset in &flat.offsets {
            let mut candidates: Vec<(u32, String)> = Vec::with_capacity(offset.uses.len());
            for (ctor, slot) in &offset.uses {
                let text = values.get(slot.saturating_add(1)).ok_or_else(|| {
                    EmitError::Broken("a variant that is written is short of a slot".to_string())
                })?;
                candidates.push((*ctor, text.clone()));
            }
            let first = match candidates.first() {
                Some((_, text)) => text.clone(),
                // An offset is in the list because a constructor uses it.
                None => {
                    return Err(EmitError::Broken(
                        "an offset of a variant belongs to no constructor".to_string(),
                    ));
                }
            };
            // The constructors that keep a slot at one offset almost always
            // keep the same slot there, and then there is nothing to pick.
            let one = candidates.iter().all(|(_, text)| *text == first);
            let value = if one {
                first
            } else {
                let temporary = self.names.take();
                self.pick(out, plan.kind, offset.kind, tag, &candidates, &temporary)?;
                temporary
            };
            self.payload_store(out, at.at(offset.at), offset.kind, &value);
        }
        Ok(())
    }

    /// Reads one scalar of a payload and binds `into`. The `freeze` is what
    /// makes it defined: the bytes may belong to a constructor that never
    /// wrote them.
    fn payload_load(&mut self, out: &mut String, at: At<'_>, kind: &str, into: &str) {
        let memory = memory_of(kind);
        let address = self.address(out, at);
        let raw = self.names.take();
        let (volatile, align) = (self.volatile, self.align(memory));
        let _ = writeln!(
            out,
            "  {raw} = load{volatile} {memory}, ptr {address}{align}"
        );
        if kind == BIT {
            let frozen = self.names.take();
            let _ = writeln!(out, "  {frozen} = freeze {memory} {raw}");
            let _ = writeln!(out, "  {into} = trunc {memory} {frozen} to {BIT}");
        } else {
            let _ = writeln!(out, "  {into} = freeze {memory} {raw}");
        }
    }

    /// Writes one scalar of a payload.
    fn payload_store(&mut self, out: &mut String, at: At<'_>, kind: &str, value: &str) {
        let memory = memory_of(kind);
        let word = if kind == BIT {
            let wide = self.names.take();
            let _ = writeln!(out, "  {wide} = zext {BIT} {value} to {memory}");
            wide
        } else {
            value.to_string()
        };
        let address = self.address(out, at);
        let (volatile, align) = (self.volatile, self.align(memory));
        let _ = writeln!(
            out,
            "  store{volatile} {memory} {word}, ptr {address}{align}"
        );
    }

    /// Picks the operand of the live constructor out of two or more, by the
    /// tag, and binds `into`. The last constructor of the list is what stands
    /// where no test holds: a tag that is no candidate's is a constructor that
    /// does not use what is being picked, so what comes out cannot be read.
    fn pick(
        &mut self,
        out: &mut String,
        tag_kind: &str,
        kind: &str,
        tag: &str,
        candidates: &[(u32, String)],
        into: &str,
    ) -> Result<(), EmitError> {
        let short = || EmitError::Broken("there is nothing to pick from".to_string());
        if tag_kind == BIT {
            // Two constructors: the tag itself is the test.
            let on_true = candidates
                .iter()
                .find(|(ctor, _)| *ctor == 1)
                .or_else(|| candidates.last())
                .ok_or_else(short)?
                .1
                .clone();
            let on_false = candidates
                .iter()
                .find(|(ctor, _)| *ctor == 0)
                .or_else(|| candidates.first())
                .ok_or_else(short)?
                .1
                .clone();
            let _ = writeln!(
                out,
                "  {into} = select {BIT} {tag}, {kind} {on_true}, {kind} {on_false}"
            );
            return Ok(());
        }
        let (last, rest) = candidates.split_last().ok_or_else(short)?;
        if rest.is_empty() {
            return Err(short());
        }
        let mut held = last.1.clone();
        for (number, (ctor, text)) in rest.iter().enumerate().rev() {
            let test = self.names.take();
            let _ = writeln!(out, "  {test} = icmp eq {WORD} {tag}, {ctor}");
            let name = if number == 0 {
                into.to_string()
            } else {
                self.names.take()
            };
            let _ = writeln!(
                out,
                "  {name} = select {BIT} {test}, {kind} {text}, {kind} {held}"
            );
            held = name;
        }
        Ok(())
    }

    /// The branch over the constructors. A tag of two is a `br`; one of more is
    /// a `switch` whose default is the first constructor, so that a tag no
    /// constructor has is a read of that one and never undefined behaviour.
    fn switch(&mut self, out: &mut String, path: &str, tag: &str, kind: &str, ctors: usize) {
        if kind == BIT {
            let _ = writeln!(
                out,
                "  br {BIT} {tag}, label %{path}.ctor1, label %{path}.ctor0"
            );
            return;
        }
        let _ = writeln!(out, "  switch {WORD} {tag}, label %{path}.ctor0 [");
        for number in 1..ctors {
            let _ = writeln!(out, "    {WORD} {number}, label %{path}.ctor{number}");
        }
        out.push_str("  ]\n");
    }

    /// Where every part of one variant sits in memory, read once.
    fn plan(&self, id: VariantId, at: At<'_>) -> Result<Plan, EmitError> {
        plan_of(self.program, self.layouts, id, at.offset)
    }

    /// The address of a place: the base itself where the offset is zero, and a
    /// byte `getelementptr` otherwise.
    fn address(&mut self, out: &mut String, at: At<'_>) -> String {
        if at.offset == 0 {
            return at.base.to_string();
        }
        let name = self.names.take();
        // No `inbounds` here: this is a step inside one value the program is
        // reading or writing whole, not a path a proof gave.
        out.push_str(&field_addr(&name, at.base, at.offset, false));
        name
    }

    /// The one name and the one LLVM type a leaf is read into or written from.
    fn first(
        &self,
        names: &[String],
        kinds: &[&'static str],
    ) -> Result<(String, &'static str), EmitError> {
        match (names, kinds) {
            ([name], [kind]) => Ok((name.clone(), kind)),
            _ => Err(EmitError::Broken(
                "a leaf of memory is not one scalar".to_string(),
            )),
        }
    }
}

/// Where the parts of one variant sit in memory, with the offsets counted from
/// the address the whole value starts at.
struct Plan {
    /// The LLVM type of the tag in registers.
    kind: &'static str,
    /// The offset of the tag, or of the start of the variant where it has
    /// the niche shape.
    tag: u64,
    /// The bytes of the tag of the tag shape.
    tag_size: u64,
    /// The niche shape, where the variant has it.
    held: Option<Held>,
    /// The slots of the variant.
    slots: Slots,
    /// Its constructors, in order.
    ctors: Vec<Ctor>,
    /// What the flat form needs, when the variant is flat.
    flat: Option<Flat>,
    /// A leaf of a constructor may sit below its own alignment: a field at
    /// alignment 1 holds it, so every access of the variant says `align 1`.
    loose: bool,
}

/// One constructor of a variant in memory.
struct Ctor {
    fields: Vec<Place>,
}

/// One field of a constructor in memory.
struct Place {
    ty: Ty,
    offset: u64,
    count: usize,
}

/// What the flat form of one variant needs.
struct Flat {
    /// For each slot, the constructors that keep it and the offset each of them
    /// keeps it at.
    slots: Vec<Vec<(u32, u64)>>,
    /// Every payload offset a constructor uses, by offset.
    offsets: Vec<Offset>,
}

/// One payload offset of a flat variant.
struct Offset {
    /// The offset itself.
    at: u64,
    /// What it holds, in registers.
    kind: &'static str,
    /// The constructors that use it, each with the slot it keeps there.
    uses: Vec<(u32, usize)>,
}

/// Where every part of one variant sits in memory, `base` bytes from the
/// address the value starts at.
fn plan_of(
    program: &Program,
    layouts: &Layouts,
    id: VariantId,
    base: u64,
) -> Result<Plan, EmitError> {
    let def = variant_def(program, id)?;
    let slots = slots_of(program, id)?;
    let layout = layouts
        .of_variant(id)
        .ok_or_else(|| EmitError::Broken(format!("the variant `{}` has no layout", def.name)))?;
    let past = || EmitError::Broken("an offset in memory does not fit".to_string());
    let mut ctors = Vec::with_capacity(def.ctors.len());
    for (number, ctor) in def.ctors.iter().enumerate() {
        let payload = layout
            .ctor(u32::try_from(number).unwrap_or(u32::MAX))
            .ok_or_else(|| {
                EmitError::Broken(format!(
                    "the constructor {number} of `{}` has no layout",
                    def.name
                ))
            })?;
        let mut fields = Vec::with_capacity(ctor.fields.len());
        for (index, ty) in ctor.fields.iter().enumerate() {
            let inside = payload
                .offset(u32::try_from(index).unwrap_or(u32::MAX))
                .ok_or_else(|| {
                    EmitError::Broken(format!(
                        "the field {index} of the constructor {number} of `{}` has no offset",
                        def.name
                    ))
                })?;
            let offset = base
                .checked_add(layout.payload_offset)
                .and_then(|found| found.checked_add(inside))
                .ok_or_else(past)?;
            fields.push(Place {
                ty: *ty,
                offset,
                count: scalar_types(program, *ty)?.len(),
            });
        }
        ctors.push(Ctor { fields });
    }
    let tag = base.checked_add(layout.tag_offset).ok_or_else(past)?;
    // The niche shape moves in the branch form: which constructor it is
    // decides whether the niche is written.
    let flat = match layout.held {
        Some(_) => None,
        None => flatten(&slots, &ctors),
    };
    // Counted from the start of the variant, which its own alignment
    // divides: a leaf below its alignment there is one a field at alignment
    // 1 holds (`lang.md` 2.10).
    let mut loose = false;
    for (number, ctor) in def.ctors.iter().enumerate() {
        let Some(payload) = layout.ctor(u32::try_from(number).unwrap_or(u32::MAX)) else {
            continue;
        };
        for (ty, inside) in ctor.fields.iter().zip(&payload.offsets) {
            let align = layouts.of_ty(*ty).map_or(1, |found| found.align).max(1);
            let at = layout.payload_offset.saturating_add(*inside);
            if at % align != 0 || layout.align < align {
                loose = true;
            }
        }
    }
    Ok(Plan {
        kind: tag_text(def),
        tag,
        tag_size: layout.tag_size,
        held: layout.held,
        slots,
        ctors,
        flat,
        loose,
    })
}

/// What the flat form needs, or `None` when the variant is not flat: when a
/// constructor holds a variant with fields, whose own tag says what its bytes
/// hold, or when two constructors hold two LLVM types at one payload offset.
fn flatten(slots: &Slots, ctors: &[Ctor]) -> Option<Flat> {
    let mut by_slot: Vec<Vec<(u32, u64)>> = vec![Vec::new(); slots.slots().len()];
    let mut by_offset: BTreeMap<u64, Offset> = BTreeMap::new();
    for (number, ctor) in ctors.iter().enumerate() {
        let which = u32::try_from(number).ok()?;
        let places = slots.ctor(which)?;
        for (index, place) in ctor.fields.iter().enumerate() {
            if place.count != 1 {
                return None;
            }
            let slot = *places.get(index)?.first()?;
            let kind = *slots.slots().get(slot)?;
            by_slot.get_mut(slot)?.push((which, place.offset));
            let found = by_offset.entry(place.offset).or_insert(Offset {
                at: place.offset,
                kind,
                uses: Vec::new(),
            });
            if found.kind != kind {
                return None;
            }
            found.uses.push((which, slot));
        }
    }
    Some(Flat {
        slots: by_slot,
        offsets: by_offset.into_values().collect(),
    })
}

/// The LLVM integer of `bytes` bytes.
fn width_type(bytes: u64) -> &'static str {
    match bytes {
        1 => OCTET,
        2 => SHORT,
        4 => HALF,
        _ => WORD,
    }
}

/// A value of `bytes` bytes, as LLVM reads a literal of that integer type:
/// signed, so the top half is written below zero.
fn signed(value: u128, bytes: u64) -> String {
    let bits = 8 * bytes.min(8);
    let top = 1u128 << bits.saturating_sub(1);
    match value >= top {
        true => format!("-{}", (1u128 << bits) - value),
        false => value.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A reader and writer over an empty program, for the pieces that need no
    /// program at all.
    fn names() -> Names {
        Names::new()
    }

    /// What `pick` writes for one list of candidates.
    fn picked(tag_kind: &str, candidates: &[(u32, &str)], into: &str) -> String {
        let program = Program::new();
        let layouts = Layouts::new(&program, crate::layout::Target::Arm64Apple).expect("layouts");
        let mut names = names();
        let mut mem = Mem::new(&program, &layouts, &mut names);
        let list: Vec<(u32, String)> = candidates
            .iter()
            .map(|(ctor, text)| (*ctor, (*text).to_string()))
            .collect();
        let mut out = String::new();
        mem.pick(&mut out, tag_kind, WORD, "%tag", &list, into)
            .expect("the pick");
        out
    }

    #[test]
    fn a_tag_of_two_constructors_picks_with_the_tag_itself() {
        assert_eq!(
            picked(BIT, &[(0, "%a"), (1, "%b")], "%v0.1"),
            "  %v0.1 = select i1 %tag, i64 %b, i64 %a\n"
        );
    }

    #[test]
    fn a_tag_of_more_constructors_picks_with_a_chain_that_ends_in_the_name() {
        // The last candidate stands where no test holds, and the first test
        // written last is what binds the name.
        assert_eq!(
            picked(WORD, &[(0, "%a"), (2, "%b"), (3, "%c")], "%v0.1"),
            "  %t.0 = icmp eq i64 %tag, 2\n\
             \x20 %t.1 = select i1 %t.0, i64 %b, i64 %c\n\
             \x20 %t.2 = icmp eq i64 %tag, 0\n\
             \x20 %v0.1 = select i1 %t.2, i64 %a, i64 %t.1\n"
        );
    }

    #[test]
    fn nothing_to_pick_from_is_broken() {
        let program = Program::new();
        let layouts = Layouts::new(&program, crate::layout::Target::Arm64Apple).expect("layouts");
        let mut names = names();
        let mut mem = Mem::new(&program, &layouts, &mut names);
        let mut out = String::new();
        assert!(mem.pick(&mut out, WORD, WORD, "%tag", &[], "%v0").is_err());
        assert!(
            mem.pick(
                &mut out,
                WORD,
                WORD,
                "%tag",
                &[(0, "%a".to_string())],
                "%v0"
            )
            .is_err()
        );
    }

    #[test]
    fn a_scalar_of_a_payload_is_a_word_or_an_address_in_memory() {
        assert_eq!(memory_of(BIT), WORD);
        assert_eq!(memory_of(WORD), WORD);
        assert_eq!(memory_of(ADDRESS), ADDRESS);
    }
}
