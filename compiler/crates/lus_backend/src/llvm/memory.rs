//! Loads, stores and addresses in LLVM IR (M5.B7).
//!
//! Every address is a byte `getelementptr` over the offsets of
//! [`crate::layout`], which is checked against `clang`. Nothing is ever a
//! `ptrtoint`.
//!
//! A variant in memory is the layout of m5.md A3: one word for the tag, then
//! the leaves of one constructor. A `load` reads the tag, switches on it, and
//! reads the fields of that constructor alone; a `store` does the same the
//! other way. The slots a constructor does not use are the constants a `make`
//! would put there, never `poison`. LLVM folds all of this at `-O2`.

use std::fmt::Write as _;

use crate::layout::Layouts;
use crate::llvm::EmitError;
use crate::llvm::text::Names;
use crate::llvm::ty::{scalar_types, tag_text, variant_def};
use crate::llvm::variant::{BIT, Slots, WORD, slots_of, zero_of};
use crate::rir::{Program, Ty, VariantId};

/// How deep a variant inside a variant is followed. A variant cannot hold
/// itself, so this is never reached by a program that has any text at all: the
/// text of a load doubles with every level, so a program past a handful of
/// levels has no IR that fits in memory. The stop is here so that the emitter
/// is total.
const MOST_NESTING: usize = 64;

/// Where a load or a store stands: the labels it makes up for the blocks it
/// opens, the block it starts in, and how deep inside a variant it is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Step<'a> {
    /// What the labels of the blocks it opens start with. It is one of a kind
    /// inside its function.
    pub path: &'a str,
    /// The label of the block it starts in.
    pub here: &'a str,
    /// How many variants deep inside the value it is.
    pub depth: usize,
}

impl<'a> Step<'a> {
    /// The same step, one variant deeper, on a path of its own.
    fn below(&self, path: &'a str, here: &'a str) -> Step<'a> {
        Step {
            path,
            here,
            depth: self.depth.saturating_add(1),
        }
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

/// What a load and a store of a whole type need: the program, its layout, and
/// the names the emitter makes up.
pub struct Mem<'a> {
    program: &'a Program,
    layouts: &'a Layouts,
    names: &'a mut Names,
}

impl<'a> Mem<'a> {
    /// A reader and writer of memory for one function.
    pub fn new(program: &'a Program, layouts: &'a Layouts, names: &'a mut Names) -> Mem<'a> {
        Mem {
            program,
            layouts,
            names,
        }
    }

    /// Reads one value of a runtime type and binds `into`, one name for each
    /// of its scalars. `here` is the label of the block the reading starts in
    /// and the answer is the label it ends in, which is another block when the
    /// type is a variant with fields.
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
        let Ty::Variant(id) = ty else {
            let (name, kind) = self.first(into, &kinds)?;
            let address = self.address(out, at);
            let _ = writeln!(out, "  {name} = load {kind}, ptr {address}");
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
        let Ty::Variant(id) = ty else {
            let (value, kind) = self.first(values, &kinds)?;
            let address = self.address(out, at);
            let _ = writeln!(out, "  store {kind} {value}, ptr {address}");
            return Ok(step.here.to_string());
        };
        self.store_variant(out, step, at, id, values)
    }

    /// Reads a variant: its tag, then the fields of the one constructor the
    /// tag names, and a join where the slots meet.
    fn load_variant(
        &mut self,
        out: &mut String,
        step: Step<'_>,
        at: At<'_>,
        id: VariantId,
        into: &[String],
    ) -> Result<String, EmitError> {
        let path = step.path;
        let plan = self.plan(id, at, step.depth)?;
        let Some(tag) = into.first() else {
            return Err(EmitError::Broken(
                "a variant is read into no name at all".to_string(),
            ));
        };
        // The tag is a word in memory and an `i1` in registers when the variant
        // has two constructors.
        let address = self.address(
            out,
            At {
                offset: plan.tag,
                ..at
            },
        );
        if plan.kind == BIT {
            let word = self.names.take();
            let _ = writeln!(out, "  {word} = load {WORD}, ptr {address}");
            let _ = writeln!(out, "  {tag} = trunc {WORD} {word} to {BIT}");
        } else {
            let _ = writeln!(out, "  {tag} = load {WORD}, ptr {address}");
        }
        if plan.ctors.iter().all(|ctor| ctor.fields.is_empty()) {
            return Ok(step.here.to_string());
        }
        self.switch(out, path, tag, plan.kind, plan.ctors.len());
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
                    step.below(&below, &end),
                    At {
                        offset: place.offset,
                        ..at
                    },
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
                    None => zero_of(kind).to_string(),
                };
                let separator = if number > 0 { "," } else { "" };
                let _ = write!(line, "{separator} [ {text}, %{label} ]");
            }
            let _ = writeln!(out, "{line}");
        }
        Ok(join)
    }

    /// Writes a variant: its tag, then the fields of the one constructor the
    /// tag names.
    fn store_variant(
        &mut self,
        out: &mut String,
        step: Step<'_>,
        at: At<'_>,
        id: VariantId,
        values: &[String],
    ) -> Result<String, EmitError> {
        let path = step.path;
        let plan = self.plan(id, at, step.depth)?;
        let Some(tag) = values.first() else {
            return Err(EmitError::Broken(
                "a variant is written from no value at all".to_string(),
            ));
        };
        let address = self.address(
            out,
            At {
                offset: plan.tag,
                ..at
            },
        );
        if plan.kind == BIT {
            let word = self.names.take();
            let _ = writeln!(out, "  {word} = zext {BIT} {tag} to {WORD}");
            let _ = writeln!(out, "  store {WORD} {word}, ptr {address}");
        } else {
            let _ = writeln!(out, "  store {WORD} {tag}, ptr {address}");
        }
        if plan.ctors.iter().all(|ctor| ctor.fields.is_empty()) {
            return Ok(step.here.to_string());
        }
        self.switch(out, path, tag, plan.kind, plan.ctors.len());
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
                    step.below(&below, &end),
                    At {
                        offset: place.offset,
                        ..at
                    },
                    place.ty,
                    &held,
                )?;
            }
            let _ = writeln!(out, "  br label %{path}.join");
        }
        let join = format!("{path}.join");
        let _ = writeln!(out, "{join}:");
        Ok(join)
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
    fn plan(&self, id: VariantId, at: At<'_>, depth: usize) -> Result<Plan, EmitError> {
        if depth >= MOST_NESTING {
            return Err(EmitError::Broken(format!(
                "a variant holds a variant more than {MOST_NESTING} levels deep"
            )));
        }
        let def = variant_def(self.program, id)?;
        let slots = slots_of(self.program, id)?;
        let layout = self.layouts.of_variant(id).ok_or_else(|| {
            EmitError::Broken(format!("the variant `{}` has no layout", def.name))
        })?;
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
                let offset = at
                    .offset
                    .checked_add(layout.payload_offset)
                    .and_then(|found| found.checked_add(inside))
                    .ok_or_else(|| {
                        EmitError::Broken("an offset in memory does not fit".to_string())
                    })?;
                fields.push(Place {
                    ty: *ty,
                    offset,
                    count: scalar_types(self.program, *ty)?.len(),
                });
            }
            ctors.push(Ctor { fields });
        }
        let tag = at
            .offset
            .checked_add(layout.tag_offset)
            .ok_or_else(|| EmitError::Broken("an offset in memory does not fit".to_string()))?;
        Ok(Plan {
            kind: tag_text(def),
            tag,
            slots,
            ctors,
        })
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

/// Where the parts of one variant sit in memory.
struct Plan {
    /// The LLVM type of the tag in registers.
    kind: &'static str,
    /// The offset of the tag from the base.
    tag: u64,
    /// The slots of the variant.
    slots: Slots,
    /// Its constructors, in order.
    ctors: Vec<Ctor>,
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
