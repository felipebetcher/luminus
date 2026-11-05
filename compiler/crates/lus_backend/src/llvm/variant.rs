//! A variant in registers: the scalars it is held in and the slots its
//! constructors share.
//!
//! A variant with fields is always a list of SSA scalars: its tag, then its
//! slots. It never lives in an `alloca`, because the address of one's own
//! `alloca` must not reach a `musttail` callee, and a variant is exactly what
//! the state of a loop in a cycle carries.
//!
//! The slots follow one rule: go through the constructors in order and through
//! the scalars of each in order; a scalar takes the first slot of its LLVM type
//! that this constructor has not taken yet, and a new slot at the end when
//! there is none. The tag beside fields is a word
//! ([`crate::llvm::ty::tag_text`]). So
//! `Option` of `i64` is `i64, i64`, and `A(i64) | B(ptr)` is `i64, i64, ptr`.
//!
//! A niche variant ([`crate::rir::VariantDef::niche`]) has no tag and no slot:
//! it is its one address, and null is the constructor that holds nothing.

use std::collections::{BTreeMap, BTreeSet};

use crate::llvm::EmitError;
use crate::llvm::ty::{tag_text, variant_def};
use crate::rir::{Program, Ty, VariantDef, VariantId, VectorTy};

/// The LLVM type of a machine word.
pub const WORD: &str = "i64";

/// The LLVM type of an address.
pub const ADDRESS: &str = "ptr";

/// The LLVM type of a tag of two constructors and no field.
pub const BIT: &str = "i1";

/// The LLVM type of a number of eight bits.
pub const OCTET: &str = "i8";

/// The LLVM type of a number of sixteen bits.
pub const SHORT: &str = "i16";

/// The LLVM type of a number of thirty-two bits.
pub const HALF: &str = "i32";

/// The LLVM type of a binary32 float.
pub const FLOAT: &str = "float";

/// The LLVM type of a binary64 float.
pub const DOUBLE: &str = "double";

/// The LLVM types of the vectors, in the order of [`VectorTy::all`]: by
/// lane from the narrowest, then by count.
const VECTORS: [&str; 24] = [
    "<2 x i8>",
    "<4 x i8>",
    "<8 x i8>",
    "<16 x i8>",
    "<32 x i8>",
    "<64 x i8>",
    "<2 x i16>",
    "<4 x i16>",
    "<8 x i16>",
    "<16 x i16>",
    "<32 x i16>",
    "<64 x i16>",
    "<2 x i32>",
    "<4 x i32>",
    "<8 x i32>",
    "<16 x i32>",
    "<32 x i32>",
    "<64 x i32>",
    "<2 x i64>",
    "<4 x i64>",
    "<8 x i64>",
    "<16 x i64>",
    "<32 x i64>",
    "<64 x i64>",
];

/// The LLVM type of a vector, `<4 x i32>` and its like.
pub fn vector_kind(ty: VectorTy) -> &'static str {
    VectorTy::all()
        .zip(VECTORS)
        .find_map(|(found, kind)| (found == ty).then_some(kind))
        .unwrap_or(WORD)
}

/// A vector constant of LLVM, `<i32 10, i32 20, i32 30, i32 40>`: one
/// constant, which needs no instruction to build. Each lane is the unsigned
/// number of its bits, which LLVM reads at any width.
pub fn vector_constant(ty: VectorTy, lanes: &[u64]) -> String {
    let lane = ty.lane();
    let kind = lane.integer_text().unwrap_or(WORD);
    let lanes: Vec<String> = lanes
        .iter()
        .map(|bits| format!("{kind} {}", crate::rir::int::number(lane, false, *bits)))
        .collect();
    format!("<{}>", lanes.join(", "))
}

/// The vector type of an LLVM type, or `None` for a type that is no vector.
pub fn vector_of_kind(kind: &str) -> Option<VectorTy> {
    VectorTy::all()
        .zip(VECTORS)
        .find_map(|(found, text)| (text == kind).then_some(found))
}

/// The LLVM type of an integer of the runtime IR, or `None` for a type that
/// is no integer.
pub fn integer_kind(ty: Ty) -> Option<&'static str> {
    match ty {
        Ty::I64 => Some(WORD),
        Ty::I32 => Some(HALF),
        Ty::I16 => Some(SHORT),
        Ty::I8 => Some(OCTET),
        Ty::F32 | Ty::F64 | Ty::Vector(_) | Ty::Byte | Ty::Ptr | Ty::Code | Ty::Variant(_) => None,
    }
}

/// The type of a byte of memory, under a name of its own: no text of a
/// module holds it but as that type, since a name of the program is letters,
/// digits and `_`, and a string constant writes what is not printable in
/// hexadecimal. [`spell_bytes`] writes it as the LLVM in use spells it once
/// the module is whole, so nothing that writes a type has to know which
/// LLVM reads it.
pub const BYTE: &str = "\u{1}byte";

/// The module with the type of a byte as LLVM spells it: `b8` where it has
/// the byte type, and `i8` where it has not (`lang.md` 5).
pub fn spell_bytes(module: &str, byte_type: bool) -> String {
    module.replace(BYTE, if byte_type { "b8" } else { OCTET })
}

/// ` noundef` for a scalar that is always defined, and nothing for a byte:
/// a byte says nothing of the bits it holds (`lang.md` 5).
pub fn defined(kind: &str) -> &'static str {
    if kind.contains(BYTE) { "" } else { " noundef" }
}

/// What a slot holds where a constructor does not use it: nothing. Its bytes
/// in memory are padding, as those of a member of a C union that is not the
/// one assigned (`lang.md` 5), so a store of it writes nothing, and a slot
/// that holds it is never said `noundef` ([`crate::llvm::ty::scalars_defined`]).
pub const UNUSED: &str = "poison";

/// The zero of an LLVM type: null for an address, as the constructor of a
/// niche that holds nothing is.
pub fn zero_of(kind: &str) -> &'static str {
    match kind {
        BIT => "false",
        ADDRESS => "null",
        FLOAT | DOUBLE => "0.0",
        // The one zero LLVM writes the same for every type.
        BYTE => "zeroinitializer",
        _ if vector_of_kind(kind).is_some() => "zeroinitializer",
        _ => "0",
    }
}

/// Where every scalar of a variant sits: the type of the tag, the type of each
/// slot, and the slots each field of each constructor takes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Slots {
    tag: &'static str,
    slots: Vec<&'static str>,
    /// For each constructor, for each of its fields, the slot of each scalar of
    /// that field.
    ctors: Vec<Vec<Vec<usize>>>,
    /// The constructor that holds the address, when the variant is a niche.
    niche: Option<u32>,
}

impl Slots {
    /// The LLVM type of the tag: an `i1` for two constructors and no field,
    /// an `i64` otherwise.
    pub fn tag(&self) -> &'static str {
        self.tag
    }

    /// The LLVM type of each slot, in order.
    pub fn slots(&self) -> &[&'static str] {
        &self.slots
    }

    /// The constructor that holds the address, when the variant is a niche and
    /// is that one address.
    pub fn niche(&self) -> Option<u32> {
        self.niche
    }

    /// The LLVM type of every scalar a value of the variant takes: the tag,
    /// then the slots. A niche is its one address.
    pub fn scalar_types(&self) -> Vec<&'static str> {
        if self.niche.is_some() {
            return vec![ADDRESS];
        }
        let mut out = Vec::with_capacity(self.slots.len() + 1);
        out.push(self.tag);
        out.extend_from_slice(&self.slots);
        out
    }

    /// The slots each field of one constructor takes, or `None` when the
    /// variant has no such constructor.
    pub fn ctor(&self, ctor: u32) -> Option<&[Vec<usize>]> {
        self.ctors.get(ctor as usize).map(Vec::as_slice)
    }

    /// The tag of one constructor, as LLVM reads it.
    pub fn tag_value(&self, ctor: u32) -> String {
        if self.tag == BIT {
            if ctor == 0 { "false" } else { "true" }.to_string()
        } else {
            ctor.to_string()
        }
    }

    /// Which scalar of a constructor takes one slot, as the index of that
    /// scalar among all the scalars of the constructor, or `None` when the
    /// constructor leaves the slot alone.
    pub fn scalar_in(&self, ctor: u32, slot: usize) -> Option<usize> {
        let fields = self.ctor(ctor)?;
        let mut number = 0usize;
        for field in fields {
            for taken in field {
                if *taken == slot {
                    return Some(number);
                }
                number += 1;
            }
        }
        None
    }
}

/// How deep one variant may hold another: the one limit of nesting of the
/// runtime IR. A program that goes deeper is refused here and by the
/// verifier, so what `verify` accepts, `emit` builds.
pub const MOST_NESTING: usize = crate::rir::MOST_NESTING;

/// How many LLVM scalars one variant may take, the tag counted. The same two
/// limits hold in the verifier.
pub const MOST_SCALARS: usize = 4096;

/// The slots of a variant. Every variant it holds by value is laid out first,
/// with no recursion on the Rust stack; one that holds itself is a broken
/// program, never a crash.
///
/// This is the one place the limits of a variant are enforced, because every
/// reader of a variant comes through here.
pub fn slots_of(program: &Program, id: VariantId) -> Result<Slots, EmitError> {
    let name_of = |id: VariantId| match program.variant(id) {
        Some(def) => def.name.clone(),
        None => format!("{}", id.index()),
    };
    let mut done: BTreeMap<u32, Slots> = BTreeMap::new();
    let mut on_stack: BTreeSet<u32> = BTreeSet::new();
    let mut stack: Vec<(VariantId, usize)> = vec![(id, 0)];
    on_stack.insert(id.index());
    while let Some(&(current, next)) = stack.last() {
        let def = variant_def(program, current)?;
        let held = held_by(def);
        match held.get(next) {
            Some(kid) => {
                if let Some(top) = stack.last_mut() {
                    top.1 = next + 1;
                }
                if done.contains_key(&kid.index()) {
                    continue;
                }
                if !on_stack.insert(kid.index()) {
                    return Err(EmitError::Broken(format!(
                        "the variant `{}` holds itself by value",
                        name_of(*kid)
                    )));
                }
                if stack.len() >= MOST_NESTING {
                    return Err(EmitError::Broken(format!(
                        "the variant `{}` holds a variant more than {MOST_NESTING} levels deep",
                        name_of(*kid)
                    )));
                }
                stack.push((*kid, 0));
            }
            None => {
                let found = assign(def, &done)?;
                if found.slots.len().saturating_add(1) > MOST_SCALARS {
                    return Err(EmitError::Broken(format!(
                        "the variant `{}` takes more than {MOST_SCALARS} LLVM scalars",
                        def.name
                    )));
                }
                done.insert(current.index(), found);
                on_stack.remove(&current.index());
                stack.pop();
            }
        }
    }
    done.remove(&id.index())
        .ok_or_else(|| EmitError::Broken(format!("the variant {} has no slots", id.index())))
}

/// The variants one variant holds by value, in the order its constructors
/// name them.
fn held_by(def: &VariantDef) -> Vec<VariantId> {
    let mut found = Vec::new();
    for ctor in &def.ctors {
        for field in &ctor.fields {
            if let Ty::Variant(id) = field {
                found.push(*id);
            }
        }
    }
    found
}

/// The LLVM types a scalar can have but a vector, as places in a small
/// table. Each vector type has a place of its own after them.
const KINDS: [&str; 9] = [BIT, WORD, ADDRESS, OCTET, BYTE, SHORT, HALF, FLOAT, DOUBLE];

/// How many places that table has, the vectors counted.
const KIND_PLACES: usize = KINDS.len() + VECTORS.len();

/// Where one LLVM type sits in that table.
fn kind_index(kind: &str) -> usize {
    if let Some(place) = VECTORS.iter().position(|vector| *vector == kind) {
        return KINDS.len() + place;
    }
    match kind {
        BIT => 0,
        WORD => 1,
        OCTET => 3,
        BYTE => 4,
        SHORT => 5,
        HALF => 6,
        FLOAT => 7,
        DOUBLE => 8,
        _ => 2,
    }
}

/// The slots of one variant, whose fields are all laid out already.
///
/// The slots of one LLVM type are handed out in order, so a constructor only
/// has to count how many of that type it has taken: the next one is the next
/// slot of that type, or a new slot when there is none left. This is linear in
/// the scalars of the variant, with no search.
fn assign(def: &VariantDef, done: &BTreeMap<u32, Slots>) -> Result<Slots, EmitError> {
    if let Some(niche) = def.niche() {
        // The address is the whole value: its field is the one scalar.
        let ctors = def
            .ctors
            .iter()
            .map(|ctor| ctor.fields.iter().map(|_| vec![0]).collect())
            .collect();
        return Ok(Slots {
            tag: ADDRESS,
            slots: Vec::new(),
            ctors,
            niche: Some(niche),
        });
    }
    let tag = tag_text(def);
    let mut slots: Vec<&'static str> = Vec::new();
    // The slots of each LLVM type, in the order they were made.
    let mut of_kind: Vec<Vec<usize>> = vec![Vec::new(); KIND_PLACES];
    let mut ctors = Vec::with_capacity(def.ctors.len());
    for ctor in &def.ctors {
        // How many slots of each type this constructor has taken so far.
        let mut taken = [0usize; KIND_PLACES];
        let mut fields = Vec::with_capacity(ctor.fields.len());
        for field in &ctor.fields {
            let kinds = scalars_of_field(*field, done)?;
            let mut places = Vec::with_capacity(kinds.len());
            for kind in kinds {
                let which = kind_index(kind);
                let (Some(made), Some(count)) = (of_kind.get_mut(which), taken.get_mut(which))
                else {
                    return Err(EmitError::Broken(format!(
                        "the variant `{}` holds a scalar of no known type",
                        def.name
                    )));
                };
                let place = match made.get(*count) {
                    Some(found) => *found,
                    None => {
                        slots.push(kind);
                        let index = slots.len().saturating_sub(1);
                        made.push(index);
                        index
                    }
                };
                *count = count.saturating_add(1);
                places.push(place);
            }
            fields.push(places);
        }
        ctors.push(fields);
    }
    Ok(Slots {
        tag,
        slots,
        ctors,
        niche: None,
    })
}

/// The LLVM scalars one field of a constructor takes.
fn scalars_of_field(ty: Ty, done: &BTreeMap<u32, Slots>) -> Result<Vec<&'static str>, EmitError> {
    match ty {
        Ty::I64 => Ok(vec![WORD]),
        Ty::I32 => Ok(vec![HALF]),
        Ty::I16 => Ok(vec![SHORT]),
        Ty::I8 => Ok(vec![OCTET]),
        Ty::F32 => Ok(vec![FLOAT]),
        Ty::F64 => Ok(vec![DOUBLE]),
        Ty::Vector(vector) => Ok(vec![vector_kind(vector)]),
        Ty::Byte => Ok(vec![BYTE]),
        Ty::Ptr | Ty::Code => Ok(vec![ADDRESS]),
        Ty::Variant(id) => match done.get(&id.index()) {
            Some(found) => Ok(found.scalar_types()),
            None => Err(EmitError::Broken(format!(
                "the variant {} is held before it is laid out",
                id.index()
            ))),
        },
    }
}

/// The operands a `make` comes out as: the tag, then the fields in their slots
/// and [`UNUSED`] in every slot the constructor leaves alone. `fields` holds the
/// operands of each field, in order.
pub fn make_operands(
    program: &Program,
    variant: VariantId,
    ctor: u32,
    fields: &[Vec<String>],
) -> Result<Vec<String>, EmitError> {
    let def = variant_def(program, variant)?;
    let slots = slots_of(program, variant)?;
    let Some(places) = slots.ctor(ctor) else {
        return Err(EmitError::Broken(format!(
            "the variant `{}` has no constructor {ctor}",
            def.name
        )));
    };
    if places.len() != fields.len() {
        return Err(EmitError::Broken(format!(
            "the constructor {ctor} of `{}` holds {} fields and {} are given",
            def.name,
            places.len(),
            fields.len()
        )));
    }
    if slots.niche().is_some() {
        // The address, or null for the constructor that holds nothing.
        return Ok(match fields {
            [] => vec![zero_of(ADDRESS).to_string()],
            [one] => one.clone(),
            _ => {
                return Err(EmitError::Broken(format!(
                    "the constructor {ctor} of the niche `{}` holds one field at most",
                    def.name
                )));
            }
        });
    }
    // The scalars of every field of this constructor, in the order the slots
    // were handed out.
    let mut scalars: Vec<String> = Vec::new();
    for (place, operands) in places.iter().zip(fields) {
        if place.len() != operands.len() {
            return Err(EmitError::Broken(format!(
                "a field of the constructor {ctor} of `{}` takes {} scalars and {} are given",
                def.name,
                place.len(),
                operands.len()
            )));
        }
        scalars.extend(operands.iter().cloned());
    }
    let mut out = Vec::with_capacity(slots.slots().len() + 1);
    out.push(slots.tag_value(ctor));
    for index in 0..slots.slots().len() {
        let text = match slots.scalar_in(ctor, index).and_then(|at| scalars.get(at)) {
            Some(found) => found.clone(),
            None => UNUSED.to_string(),
        };
        out.push(text);
    }
    Ok(out)
}

/// The operands of each field of one constructor, taken out of the operands of
/// a whole variant value: the tag, then the slots.
pub fn fields_of(
    program: &Program,
    variant: VariantId,
    ctor: u32,
    operands: &[String],
) -> Result<Vec<Vec<String>>, EmitError> {
    let def = variant_def(program, variant)?;
    let slots = slots_of(program, variant)?;
    let Some(places) = slots.ctor(ctor) else {
        return Err(EmitError::Broken(format!(
            "the variant `{}` has no constructor {ctor}",
            def.name
        )));
    };
    if slots.niche().is_some() {
        // The one field of the constructor that holds it is the address.
        return Ok(match places {
            [] => Vec::new(),
            _ => vec![operands.first().cloned().into_iter().collect()],
        });
    }
    let mut found = Vec::with_capacity(places.len());
    for field in places {
        let mut list = Vec::with_capacity(field.len());
        for slot in field {
            let text = operands.get(slot.saturating_add(1)).ok_or_else(|| {
                EmitError::Broken(format!(
                    "a value of the variant `{}` is short of a slot",
                    def.name
                ))
            })?;
            list.push(text.clone());
        }
        found.push(list);
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_type_of_a_byte_is_spelled_as_the_llvm_in_use_spells_it() {
        let module = format!("  %v1 = load {BYTE}, ptr %v0\nb8:\n  ret {BYTE} %v1\n");
        assert_eq!(
            spell_bytes(&module, true),
            "  %v1 = load b8, ptr %v0\nb8:\n  ret b8 %v1\n"
        );
        assert_eq!(
            spell_bytes(&module, false),
            "  %v1 = load i8, ptr %v0\nb8:\n  ret i8 %v1\n"
        );
        // No name of a program and no string constant holds the name the
        // type goes under until then.
        assert!(!crate::rir::build::is_name(BYTE));
        assert!(!crate::llvm::text::string_constant(BYTE.as_bytes()).contains(BYTE));
        assert_eq!(defined(BYTE), "");
        assert_eq!(defined(OCTET), " noundef");
        assert_eq!(defined(&format!("{{ i64, {BYTE} }}")), "");
    }

    #[test]
    fn a_number_of_eight_bits_and_a_byte_take_slots_of_their_own() {
        let mut program = Program::new();
        program.variants = vec![VariantDef {
            name: "Small".to_string(),
            ctors: vec![
                CtorDef {
                    name: "number".to_string(),
                    fields: vec![Ty::I8, Ty::I64],
                    memory: None,
                },
                CtorDef {
                    name: "piece".to_string(),
                    fields: vec![Ty::Byte, Ty::I8],
                    memory: None,
                },
            ],
            untagged: false,
            tagged: None,
        }];
        let slots = slots_of(&program, VariantId::new(0)).expect("the slots");
        assert_eq!(slots.scalar_types(), vec![WORD, OCTET, WORD, BYTE]);
        // A slot a constructor leaves alone holds a zero of its type.
        assert_eq!(zero_of(OCTET), "0");
        assert_eq!(zero_of(BYTE), "zeroinitializer");
    }
    use crate::rir::CtorDef;

    /// A constructor and the leaves it holds.
    fn ctor(name: &str, fields: Vec<Ty>) -> CtorDef {
        CtorDef {
            name: name.to_string(),
            fields,
            memory: None,
        }
    }

    /// A program with one variant of each shape the rules name.
    fn program() -> Program {
        let mut program = Program::new();
        program.variants = vec![
            // 0: a decision.
            VariantDef {
                name: "Decision".to_string(),
                ctors: vec![ctor("yes", vec![]), ctor("no", vec![])],
                untagged: false,
                tagged: None,
            },
            // 1: an option of a word.
            VariantDef {
                name: "OptionI64".to_string(),
                ctors: vec![ctor("some", vec![Ty::I64]), ctor("none", vec![])],
                untagged: false,
                tagged: None,
            },
            // 2: two constructors of two types.
            VariantDef {
                name: "Either".to_string(),
                ctors: vec![ctor("a", vec![Ty::I64]), ctor("b", vec![Ty::Ptr])],
                untagged: false,
                tagged: None,
            },
            // 3: three constructors.
            VariantDef {
                name: "Three".to_string(),
                ctors: vec![
                    ctor("one", vec![Ty::I64]),
                    ctor("two", vec![Ty::Ptr, Ty::I64]),
                    ctor("none", vec![]),
                ],
                untagged: false,
                tagged: None,
            },
            // 4: a constructor with two fields of one type.
            VariantDef {
                name: "Pair".to_string(),
                ctors: vec![
                    ctor("both", vec![Ty::I64, Ty::I64]),
                    ctor("neither", vec![]),
                ],
                untagged: false,
                tagged: None,
            },
            // 5: a field that is itself a variant.
            VariantDef {
                name: "OptionOption".to_string(),
                ctors: vec![
                    ctor("outer", vec![Ty::Variant(VariantId::new(1))]),
                    ctor("nothing", vec![]),
                ],
                untagged: false,
                tagged: None,
            },
            // 6: a variant of code addresses.
            VariantDef {
                name: "Fun".to_string(),
                ctors: vec![ctor("here", vec![Ty::Code]), ctor("away", vec![Ty::Ptr])],
                untagged: false,
                tagged: None,
            },
        ];
        program
    }

    /// The scalars of a variant of this program.
    fn scalars(index: u32) -> Vec<&'static str> {
        match slots_of(&program(), VariantId::new(index)) {
            Ok(found) => found.scalar_types(),
            Err(error) => panic!("the variant {index} has no slots: {error}"),
        }
    }

    #[test]
    fn a_variant_with_no_field_is_its_tag_alone() {
        assert_eq!(scalars(0), vec!["i1"]);
    }

    #[test]
    fn an_option_of_a_word_is_two_words() {
        // The tag is a word beside a field, even of two constructors.
        assert_eq!(scalars(1), vec!["i64", "i64"]);
    }

    #[test]
    fn two_constructors_of_two_types_take_a_slot_each() {
        assert_eq!(scalars(2), vec!["i64", "i64", "ptr"]);
    }

    #[test]
    fn three_constructors_share_what_they_can_and_the_tag_is_a_word() {
        // `one` takes the first `i64`; `two` takes the `ptr` and then the same
        // `i64`, which it has not used yet.
        assert_eq!(scalars(3), vec!["i64", "i64", "ptr"]);
        let slots = slots_of(&program(), VariantId::new(3)).expect("the slots");
        assert_eq!(
            slots.ctor(0).map(<[Vec<usize>]>::to_vec),
            Some(vec![vec![0]])
        );
        assert_eq!(
            slots.ctor(1).map(<[Vec<usize>]>::to_vec),
            Some(vec![vec![1], vec![0]])
        );
        assert_eq!(slots.ctor(2).map(<[Vec<usize>]>::to_vec), Some(Vec::new()));
    }

    #[test]
    fn two_fields_of_one_type_take_two_slots() {
        assert_eq!(scalars(4), vec!["i64", "i64", "i64"]);
        let slots = slots_of(&program(), VariantId::new(4)).expect("the slots");
        assert_eq!(
            slots.ctor(0).map(<[Vec<usize>]>::to_vec),
            Some(vec![vec![0], vec![1]])
        );
    }

    #[test]
    fn a_field_that_is_a_variant_is_the_scalars_of_that_variant() {
        assert_eq!(scalars(5), vec!["i64", "i64", "i64"]);
        let slots = slots_of(&program(), VariantId::new(5)).expect("the slots");
        // The one field of `outer` takes both scalars of the OptionI64.
        assert_eq!(
            slots.ctor(0).map(<[Vec<usize>]>::to_vec),
            Some(vec![vec![0, 1]])
        );
    }

    #[test]
    fn a_code_address_is_a_slot_like_any_other_address() {
        assert_eq!(scalars(6), vec!["i64", "ptr"]);
    }

    #[test]
    fn the_same_variant_always_gives_the_same_slots() {
        for index in 0..7 {
            let once = slots_of(&program(), VariantId::new(index));
            let again = slots_of(&program(), VariantId::new(index));
            assert_eq!(once, again, "the variant {index} moved");
        }
    }

    #[test]
    fn a_variant_that_holds_itself_is_broken() {
        let mut program = Program::new();
        program.variants = vec![
            VariantDef {
                name: "Loop".to_string(),
                ctors: vec![
                    ctor("on", vec![Ty::Variant(VariantId::new(0))]),
                    ctor("off", vec![]),
                ],
                untagged: false,
                tagged: None,
            },
            VariantDef {
                name: "There".to_string(),
                ctors: vec![
                    ctor("on", vec![Ty::Variant(VariantId::new(2))]),
                    ctor("off", vec![]),
                ],
                untagged: false,
                tagged: None,
            },
            VariantDef {
                name: "Back".to_string(),
                ctors: vec![
                    ctor("on", vec![Ty::Variant(VariantId::new(1))]),
                    ctor("off", vec![]),
                ],
                untagged: false,
                tagged: None,
            },
        ];
        for index in [0, 1, 2] {
            assert!(
                matches!(
                    slots_of(&program, VariantId::new(index)),
                    Err(EmitError::Broken(_))
                ),
                "the variant {index} came out"
            );
        }
    }

    /// A chain of variants where each one holds two of the one below, so the
    /// scalars double at every level.
    fn doubling(levels: u32) -> Program {
        let mut program = Program::new();
        program.variants.push(VariantDef {
            name: "L0".to_string(),
            ctors: vec![ctor("some", vec![Ty::I64]), ctor("none", vec![])],
            untagged: false,
            tagged: None,
        });
        for level in 1..levels {
            let below = Ty::Variant(VariantId::new(level - 1));
            program.variants.push(VariantDef {
                name: format!("L{level}"),
                ctors: vec![ctor("both", vec![below, below]), ctor("neither", vec![])],
                untagged: false,
                tagged: None,
            });
        }
        program
    }

    #[test]
    fn a_variant_of_too_many_scalars_is_broken_and_is_not_waited_for() {
        // A doubling chain of variants: level 12 is 8192 scalars, past the
        // most a variant may take. The answer comes at once, because a
        // variant is read once and the count is checked before anything
        // holds it.
        let program = doubling(16);
        let found = slots_of(&program, VariantId::new(15));
        assert!(
            matches!(&found, Err(EmitError::Broken(where_)) if where_.contains("scalars")),
            "{found:?}"
        );
        // What fits still comes out. A level is twice the one below it and its
        // own tag, so level 10 is 3071 scalars and level 11 is the first past
        // the limit.
        let ten = slots_of(&program, VariantId::new(10)).expect("the slots");
        assert_eq!(ten.scalar_types().len(), 3071);
        assert!(slots_of(&program, VariantId::new(11)).is_err());
    }

    #[test]
    fn a_variant_nested_deeper_than_the_emitter_goes_is_broken() {
        // A chain of one field a level: nothing grows but the depth.
        let mut program = Program::new();
        program.variants.push(VariantDef {
            name: "L0".to_string(),
            ctors: vec![ctor("some", vec![Ty::I64]), ctor("none", vec![])],
            untagged: false,
            tagged: None,
        });
        for level in 1..300u32 {
            let below = Ty::Variant(VariantId::new(level - 1));
            program.variants.push(VariantDef {
                name: format!("L{level}"),
                ctors: vec![ctor("one", vec![below]), ctor("none", vec![])],
                untagged: false,
                tagged: None,
            });
        }
        let found = slots_of(&program, VariantId::new(299));
        assert!(
            matches!(&found, Err(EmitError::Broken(where_)) if where_.contains("levels deep")),
            "{found:?}"
        );
        // A chain that stops before the limit comes out.
        assert!(slots_of(&program, VariantId::new(200)).is_ok());
    }

    #[test]
    fn the_variant_that_holds_itself_is_the_one_the_message_names() {
        let mut program = Program::new();
        program.variants = vec![
            VariantDef {
                name: "Top".to_string(),
                ctors: vec![
                    ctor("down", vec![Ty::Variant(VariantId::new(1))]),
                    ctor("no", vec![]),
                ],
                untagged: false,
                tagged: None,
            },
            VariantDef {
                name: "Loop".to_string(),
                ctors: vec![
                    ctor("on", vec![Ty::Variant(VariantId::new(1))]),
                    ctor("off", vec![]),
                ],
                untagged: false,
                tagged: None,
            },
        ];
        let found = slots_of(&program, VariantId::new(0));
        assert!(
            matches!(&found, Err(EmitError::Broken(where_)) if where_.contains("`Loop`")),
            "{found:?}"
        );
    }

    #[test]
    fn a_make_puts_its_fields_in_its_slots_and_nothing_everywhere_else() {
        let program = program();
        let some = make_operands(&program, VariantId::new(1), 0, &[vec!["%v0".to_string()]]);
        assert_eq!(some, Ok(vec!["0".to_string(), "%v0".to_string()]));
        let none = make_operands(&program, VariantId::new(1), 1, &[]);
        assert_eq!(none, Ok(vec!["1".to_string(), "poison".to_string()]));
        // The `ptr` slot of `Either` holds nothing where `a` stands.
        let left = make_operands(&program, VariantId::new(2), 0, &[vec!["7".to_string()]]);
        assert_eq!(
            left,
            Ok(vec!["0".to_string(), "7".to_string(), "poison".to_string()])
        );
        // Three constructors: the tag is the number, as it is for two.
        let two = make_operands(
            &program,
            VariantId::new(3),
            1,
            &[vec!["%v1".to_string()], vec!["%v2".to_string()]],
        );
        assert_eq!(
            two,
            Ok(vec!["1".to_string(), "%v2".to_string(), "%v1".to_string()])
        );
    }

    #[test]
    fn a_make_of_the_wrong_number_of_fields_is_broken() {
        let program = program();
        let found = make_operands(&program, VariantId::new(1), 0, &[]);
        assert!(matches!(found, Err(EmitError::Broken(_))), "{found:?}");
        let found = make_operands(&program, VariantId::new(1), 4, &[]);
        assert!(matches!(found, Err(EmitError::Broken(_))), "{found:?}");
    }

    #[test]
    fn the_fields_of_a_constructor_come_back_out_of_the_slots() {
        let program = program();
        let value = vec![
            "%v0.0".to_string(),
            "%v0.1".to_string(),
            "%v0.2".to_string(),
        ];
        // `two` of `Three` holds a `ptr` and then an `i64`.
        let found = fields_of(&program, VariantId::new(3), 1, &value);
        assert_eq!(
            found,
            Ok(vec![vec!["%v0.2".to_string()], vec!["%v0.1".to_string()]])
        );
        // The one field of `outer` is a whole OptionI64.
        let found = fields_of(&program, VariantId::new(5), 0, &value);
        assert_eq!(
            found,
            Ok(vec![vec!["%v0.1".to_string(), "%v0.2".to_string()]])
        );
        // A constructor that holds nothing takes nothing out.
        assert_eq!(
            fields_of(&program, VariantId::new(5), 1, &value),
            Ok(Vec::new())
        );
    }

    #[test]
    fn a_zero_is_the_one_of_its_type() {
        assert_eq!(zero_of("i1"), "false");
        assert_eq!(zero_of("i64"), "0");
        assert_eq!(zero_of("ptr"), "null");
    }
}
