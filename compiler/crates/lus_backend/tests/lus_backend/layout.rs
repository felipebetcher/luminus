//! Layout: size, alignment and field offsets.
//!
//! The struct rule is checked on hand computed cases with mixed sizes, the
//! rest on programs written in the text form. The last test asks the C
//! compiler of this machine what it does with the same structs, since "as the
//! C compiler of the target does" is the specification (lang.md 5).

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use lus_backend::layout::{
    LayoutError, Layouts, Niche, Scalar, SizeAlign, StructLayout, Target, VariantLayout,
    struct_layout,
};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::{
    DataId, FuncId, Lay, LayoutId, Program, StringId, StructDef, Ty, VariantId,
};

/// A one byte scalar, as `uint8_t`.
const U8: SizeAlign = SizeAlign { size: 1, align: 1 };
/// A two byte scalar, as `uint16_t`.
const U16: SizeAlign = SizeAlign { size: 2, align: 2 };
/// A four byte scalar, as `uint32_t`.
const U32: SizeAlign = SizeAlign { size: 4, align: 4 };
/// A machine word, as `uint64_t`.
const U64: SizeAlign = SizeAlign { size: 8, align: 8 };

/// The layout of a struct, or the test fails.
fn lay(fields: &[SizeAlign]) -> StructLayout {
    match struct_layout(fields) {
        Ok(found) => found,
        Err(error) => panic!("these fields have no layout: {error}"),
    }
}

/// Reads a program in the text form, or the test fails.
fn read(text: &str) -> Program {
    match parse_program(text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("the program does not read:\n{}", lines.join("\n"));
        }
    }
}

/// The layouts of a program on one target, or the test fails.
fn layouts(program: &Program, target: Target) -> Layouts {
    match Layouts::new(program, target) {
        Ok(found) => found,
        Err(error) => panic!("the program has no layout: {error}"),
    }
}

/// The id of the struct layout of a name.
fn layout_named(program: &Program, name: &str) -> LayoutId {
    for (index, layout) in program.layouts.iter().enumerate() {
        if layout.name == name {
            return LayoutId::new(index as u32);
        }
    }
    panic!("the program has no layout named `{name}`");
}

/// The id of the variant of a name.
fn variant_named(program: &Program, name: &str) -> VariantId {
    for (index, variant) in program.variants.iter().enumerate() {
        if variant.name == name {
            return VariantId::new(index as u32);
        }
    }
    panic!("the program has no variant named `{name}`");
}

/// The struct layout of a name, copied out.
fn struct_named(program: &Program, found: &Layouts, name: &str) -> StructLayout {
    let id = layout_named(program, name);
    match found.of_struct(id) {
        Some(layout) => layout.clone(),
        None => panic!("`{name}` has no struct layout"),
    }
}

/// The variant layout of a name, copied out.
fn variant_layout(program: &Program, found: &Layouts, name: &str) -> VariantLayout {
    let id = variant_named(program, name);
    match found.of_variant(id) {
        Some(layout) => layout.clone(),
        None => panic!("`{name}` has no layout"),
    }
}

#[test]
fn a_struct_of_one_byte_and_one_word_pads_the_first() {
    let found = lay(&[U8, U64]);
    assert_eq!(found.offsets, vec![0, 8]);
    assert_eq!(found.size, 16);
    assert_eq!(found.align, 8);
}

#[test]
fn a_struct_fills_the_hole_its_fields_leave() {
    // {4, 1, 1, 8}: the two bytes sit in the padding after the word of four.
    let found = lay(&[U32, U8, U8, U64]);
    assert_eq!(found.offsets, vec![0, 4, 5, 8]);
    assert_eq!(found.size, 16);
    assert_eq!(found.align, 8);
}

#[test]
fn a_struct_is_rounded_up_at_its_end() {
    let found = lay(&[U64, U8]);
    assert_eq!(found.offsets, vec![0, 8]);
    assert_eq!(found.size, 16);
    assert_eq!(found.align, 8);
}

#[test]
fn a_small_struct_is_rounded_up_to_its_own_alignment() {
    let found = lay(&[U16, U8]);
    assert_eq!(found.offsets, vec![0, 2]);
    assert_eq!(found.size, 4);
    assert_eq!(found.align, 2);
}

#[test]
fn a_struct_with_no_field_has_no_size_and_the_least_alignment() {
    let found = lay(&[]);
    assert_eq!(found.offsets, Vec::<u64>::new());
    assert_eq!(found.size, 0);
    assert_eq!(found.align, 1);
}

#[test]
fn a_struct_of_one_field_is_that_field() {
    let found = lay(&[U64]);
    assert_eq!(found.offsets, vec![0]);
    assert_eq!(found.size_align(), U64);
    assert_eq!(found.offset(0), Some(0));
    assert_eq!(found.offset(1), None);
}

#[test]
fn a_nested_struct_keeps_its_own_alignment_inside_its_parent() {
    // `struct Small { uint8_t, uint8_t }` is two bytes aligned to one, so it
    // sits right after the word of its parent and the next byte right after
    // it.
    let small = lay(&[U8, U8]);
    assert_eq!(small.size_align(), SizeAlign::new(2, 1));
    let parent = lay(&[U64, small.size_align(), U8]);
    assert_eq!(parent.offsets, vec![0, 8, 10]);
    assert_eq!(parent.size, 16);
    assert_eq!(parent.align, 8);
}

#[test]
fn a_size_that_does_not_fit_is_an_error() {
    let huge = SizeAlign::new(u64::MAX, 1);
    assert_eq!(
        struct_layout(&[huge, U8]),
        Err(LayoutError::Overflow),
        "the end of the second field is past the word"
    );
    assert_eq!(
        struct_layout(&[SizeAlign::new(u64::MAX - 1, 8)]),
        Err(LayoutError::Overflow),
        "rounding the size up is past the word"
    );
    assert_eq!(struct_layout(&[huge]), Ok(lay(&[huge])), "this one fits");
}

#[test]
fn an_alignment_of_zero_is_read_as_one() {
    let found = lay(&[SizeAlign::new(3, 0), U8]);
    assert_eq!(found.offsets, vec![0, 3]);
    assert_eq!(found.size, 4);
    assert_eq!(found.align, 1);
}

#[test]
fn every_scalar_is_one_word_on_both_targets() {
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        for ty in [Ty::I64, Ty::Ptr, Ty::Code] {
            assert_eq!(target.scalar(ty), Some(U64), "{ty:?} on {target:?}");
        }
        assert_eq!(target.scalar(Ty::Variant(VariantId::new(0))), None);
        assert_eq!(target.word(), U64);
    }
    assert_eq!(Target::Arm64Apple.triple(), "arm64-apple-macosx");
    assert_eq!(Target::X8664Linux.triple(), "x86_64-unknown-linux-gnu");
}

/// The program every test below reads: a struct, a struct that holds another,
/// a struct with no field, four variants and a struct that holds a variant.
const PROGRAM: &str = r#"variant Decision { yes; no; }
variant OptionI64 { some(i64); none; }
variant Shape { small(i64); big(i64, i64, i64); }
variant Inner { x(i64, i64); y; }
variant Outer { p(Inner); q(i64); }
layout Node = struct { i64, ptr }
layout Pair = struct { i64, Node }
layout Unit = struct { }
layout Cell = struct { i64, OptionI64 }
"#;

#[test]
fn a_struct_layout_is_its_fields_in_order() {
    let program = read(PROGRAM);
    let found = layouts(&program, Target::Arm64Apple);
    let node = struct_named(&program, &found, "Node");
    assert_eq!(node.offsets, vec![0, 8]);
    assert_eq!(node.size_align(), SizeAlign::new(16, 8));
    assert_eq!(
        found.of_layout(layout_named(&program, "Node")),
        Some(SizeAlign::new(16, 8))
    );
}

#[test]
fn a_nested_struct_layout_stays_nested() {
    let program = read(PROGRAM);
    let found = layouts(&program, Target::Arm64Apple);
    // `Pair = struct { i64, Node }` has two fields, not three, and the second
    // is the whole of `Node`.
    let pair = struct_named(&program, &found, "Pair");
    assert_eq!(pair.offsets, vec![0, 8]);
    assert_eq!(pair.size_align(), SizeAlign::new(24, 8));
}

#[test]
fn a_struct_layout_with_no_field_has_no_size() {
    let program = read(PROGRAM);
    let found = layouts(&program, Target::Arm64Apple);
    let unit = struct_named(&program, &found, "Unit");
    assert_eq!(unit.offsets, Vec::<u64>::new());
    assert_eq!(unit.size_align(), SizeAlign::new(0, 1));
}

#[test]
fn a_variant_whose_constructors_have_no_field_is_its_tag_of_one_byte() {
    // `lang.md` 5: the tag is the smallest of 1, 2, 4 and 8 bytes that holds
    // the number of the last constructor, and a type whose constructors have
    // no field is the tag alone.
    let program = read(PROGRAM);
    let found = layouts(&program, Target::Arm64Apple);
    let dec = variant_layout(&program, &found, "Decision");
    assert_eq!(dec.size_align(), SizeAlign::new(1, 1));
    assert_eq!(dec.tag_offset, 0);
    assert_eq!(dec.tag_size, 1);
    assert_eq!(dec.payload_offset, 1);
    assert_eq!(dec.ctors.len(), 2);
    for ctor in &dec.ctors {
        assert_eq!(ctor.size_align(), SizeAlign::new(0, 1));
        assert_eq!(ctor.offsets, Vec::<u64>::new());
    }
}

#[test]
fn an_option_of_a_word_is_two_words() {
    let program = read(PROGRAM);
    let found = layouts(&program, Target::Arm64Apple);
    let option = variant_layout(&program, &found, "OptionI64");
    assert_eq!(option.size_align(), SizeAlign::new(16, 8));
    assert_eq!(option.tag_offset, 0);
    assert_eq!(option.payload_offset, 8);
    assert_eq!(
        option.ctor(0).map(|some| some.offsets.clone()),
        Some(vec![0])
    );
    assert_eq!(
        option.ctor(0).map(StructLayout::size_align),
        Some(SizeAlign::new(8, 8))
    );
    assert_eq!(
        option.ctor(1).map(StructLayout::size_align),
        Some(SizeAlign::new(0, 1))
    );
    assert_eq!(option.ctor(2), None);
    assert_eq!(
        found.of_ty(Ty::Variant(variant_named(&program, "OptionI64"))),
        Some(SizeAlign::new(16, 8))
    );
}

#[test]
fn a_variant_covers_its_largest_constructor_wherever_it_is() {
    let program = read(PROGRAM);
    let found = layouts(&program, Target::Arm64Apple);
    // `big`, the second constructor, is what the size has to cover.
    let shape = variant_layout(&program, &found, "Shape");
    assert_eq!(shape.size_align(), SizeAlign::new(32, 8));
    assert_eq!(shape.payload_offset, 8);
    assert_eq!(
        shape.ctor(1).map(|big| big.offsets.clone()),
        Some(vec![0, 8, 16])
    );
}

#[test]
fn a_variant_may_hold_a_variant() {
    let program = read(PROGRAM);
    let found = layouts(&program, Target::Arm64Apple);
    let inner = variant_layout(&program, &found, "Inner");
    assert_eq!(inner.size_align(), SizeAlign::new(24, 8));
    // `p(Inner)` holds all of `Inner`, so `Outer` is one word more.
    let outer = variant_layout(&program, &found, "Outer");
    assert_eq!(outer.size_align(), SizeAlign::new(32, 8));
    assert_eq!(
        outer.ctor(0).map(StructLayout::size_align),
        Some(SizeAlign::new(24, 8))
    );
}

#[test]
fn a_struct_may_hold_a_variant_leaf() {
    let program = read(PROGRAM);
    let found = layouts(&program, Target::Arm64Apple);
    let cell = struct_named(&program, &found, "Cell");
    assert_eq!(cell.offsets, vec![0, 8]);
    assert_eq!(cell.size_align(), SizeAlign::new(24, 8));
}

/// The memory shapes of `lang.md` 5: an option of one address, and records
/// that hold arrays in place.
const MEMORY: &str = r#"variant niche OptionPtr { some(ptr); none; }
variant niche Found { none; some(ptr); }
layout Boxed = struct { i64, OptionPtr }
layout Row = struct { i64, [i64; 3] }
layout Grid = struct { ptr, [[i64; 3]; 2], i64 }
layout Rows = struct { [Row; 2] }
"#;

#[test]
fn an_option_of_one_address_is_one_word_with_null_for_the_other() {
    let program = read(MEMORY);
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let found = layouts(&program, target);
        for (name, holds) in [("OptionPtr", 0), ("Found", 1)] {
            let niche = variant_layout(&program, &found, name);
            assert_eq!(niche.size_align(), SizeAlign::new(8, 8), "{name}");
            assert_eq!(niche.niche, Some(holds), "{name}");
            assert_eq!(niche.payload_offset, 0, "{name}");
        }
        // A struct holds it as the word it is.
        let boxed = struct_named(&program, &found, "Boxed");
        assert_eq!(boxed.offsets, vec![0, 8]);
        assert_eq!(boxed.size_align(), SizeAlign::new(16, 8));
    }
}

#[test]
fn a_field_at_alignment_one_sits_right_after_the_one_before_it() {
    let program = read(
        "layout Node = struct { i64, ptr }
layout Packed = struct { i8, unaligned i32, i16 }
layout Tight = struct { unaligned i32, i8, unaligned i64, unaligned Node }
layout Cells = struct { i8, [unaligned i16; 3], unaligned [i32; 2], i32 }
",
    );
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let found = layouts(&program, target);
        // The tail keeps its own alignment, and so does the struct.
        let packed = struct_named(&program, &found, "Packed");
        assert_eq!(packed.offsets, vec![0, 1, 6]);
        assert_eq!(packed.size_align(), SizeAlign::new(8, 2));
        // Every field at alignment 1, or of one byte: no padding at all.
        let tight = struct_named(&program, &found, "Tight");
        assert_eq!(tight.offsets, vec![0, 4, 5, 13]);
        assert_eq!(tight.size_align(), SizeAlign::new(29, 1));
        // An array of what is at alignment 1 is, and so is what is marked
        // around an array.
        let cells = struct_named(&program, &found, "Cells");
        assert_eq!(cells.offsets, vec![0, 1, 7, 16]);
        assert_eq!(cells.size_align(), SizeAlign::new(20, 4));
        let half = Lay::unaligned(Lay::Leaf(Ty::I32));
        assert_eq!(found.of_lay(&half), Some(SizeAlign::new(4, 1)));
        assert_eq!(
            found.of_lay(Lay::array(half, 3)),
            Some(SizeAlign::new(12, 1))
        );
        let node = Lay::Struct(layout_named(&program, "Node"));
        assert_eq!(found.of_lay(&node), Some(SizeAlign::new(16, 8)));
        assert_eq!(
            found.of_lay(Lay::unaligned(node)),
            Some(SizeAlign::new(16, 1))
        );
        // The leaves of a struct sit where its fields do.
        let places = found
            .leaf_offsets(&program, &Lay::Struct(layout_named(&program, "Tight")), 16)
            .expect("the leaves of the struct");
        assert_eq!(
            places,
            vec![
                (0, Ty::I32),
                (4, Ty::I8),
                (5, Ty::I64),
                (13, Ty::I64),
                (21, Ty::Ptr)
            ]
        );
    }
}

#[test]
fn an_array_in_a_struct_is_its_elements_in_a_row() {
    let program = read(MEMORY);
    let found = layouts(&program, Target::X8664Linux);
    let row = struct_named(&program, &found, "Row");
    assert_eq!(row.offsets, vec![0, 8]);
    assert_eq!(row.size_align(), SizeAlign::new(32, 8));
    let grid = struct_named(&program, &found, "Grid");
    assert_eq!(grid.offsets, vec![0, 8, 56]);
    assert_eq!(grid.size_align(), SizeAlign::new(64, 8));
    let rows = struct_named(&program, &found, "Rows");
    assert_eq!(rows.offsets, vec![0]);
    assert_eq!(rows.size_align(), SizeAlign::new(64, 8));
    assert_eq!(
        found.of_lay(Lay::array(Lay::Leaf(Ty::I64), 0)),
        Some(SizeAlign::new(0, 8))
    );
}

#[test]
fn both_targets_agree_while_every_scalar_is_a_word() {
    let program = read(PROGRAM);
    let arm = layouts(&program, Target::Arm64Apple);
    let x86 = layouts(&program, Target::X8664Linux);
    assert_eq!(arm.target(), Target::Arm64Apple);
    for index in 0..program.layouts.len() as u32 {
        let id = LayoutId::new(index);
        assert_eq!(arm.of_layout(id), x86.of_layout(id));
        assert_eq!(arm.of_struct(id), x86.of_struct(id));
    }
    for index in 0..program.variants.len() as u32 {
        let id = VariantId::new(index);
        assert_eq!(arm.of_variant(id), x86.of_variant(id));
    }
}

#[test]
fn a_reader_of_an_unknown_id_gives_none() {
    let program = read(PROGRAM);
    let found = layouts(&program, Target::Arm64Apple);
    let past = LayoutId::new(program.layouts.len() as u32);
    assert_eq!(found.of_layout(past), None);
    assert_eq!(found.of_struct(past), None);
    let past = VariantId::new(program.variants.len() as u32);
    assert_eq!(found.of_variant(past), None);
    assert_eq!(found.of_ty(Ty::Variant(past)), None);
    // A leaf has a size of its own and no fields.
    let node = layout_named(&program, "Node");
    let leaf = match program.layout(node) {
        Some(def) => def.fields.first().cloned(),
        None => None,
    };
    let Some(leaf) = leaf else {
        panic!("`Node` has no field");
    };
    assert_eq!(found.of_lay(leaf), Some(SizeAlign::new(8, 8)));
    assert_eq!(found.of_lay(Lay::Leaf(Ty::Ptr)), Some(SizeAlign::new(8, 8)));
    let no_layout = LayoutId::new(program.layouts.len() as u32);
    assert_eq!(found.of_lay(Lay::Struct(no_layout)), None);
}

#[test]
fn two_layouts_that_hold_each_other_are_an_error() {
    let program = read("layout A = struct { B }\nlayout B = struct { A }\n");
    let error = Layouts::new(&program, Target::Arm64Apple).err();
    let id = layout_named(&program, "A");
    assert_eq!(
        error,
        Some(LayoutError::LayoutCycle {
            id,
            name: "A".to_string()
        })
    );
}

#[test]
fn a_layout_that_holds_itself_is_an_error() {
    let program = read("layout A = struct { i64, A }\n");
    let error = Layouts::new(&program, Target::Arm64Apple).err();
    assert!(
        matches!(error, Some(LayoutError::LayoutCycle { .. })),
        "{error:?}"
    );
}

#[test]
fn two_variants_that_hold_each_other_are_an_error() {
    let program = read("variant A { x(B); n; }\nvariant B { y(A); m; }\n");
    let error = Layouts::new(&program, Target::Arm64Apple).err();
    assert_eq!(
        error,
        Some(LayoutError::VariantCycle {
            id: variant_named(&program, "A"),
            name: "A".to_string()
        })
    );
}

#[test]
fn a_layout_that_shares_its_parts_is_laid_out_once() {
    // Fifty levels of `struct { A, A }` have a thousand million million
    // leaves. A walk that followed each of them would never end.
    let program = doubling(50);
    let found = layouts(&program, Target::Arm64Apple);
    let top = LayoutId::new(program.layouts.len() as u32 - 1);
    assert_eq!(found.of_layout(top), Some(SizeAlign::new(8u64 << 50, 8)));
}

#[test]
fn a_size_past_the_machine_word_is_an_error() {
    // The level above `8 * 2^60` bytes does not fit in a `u64`.
    let program = doubling(61);
    assert_eq!(
        Layouts::new(&program, Target::Arm64Apple),
        Err(LayoutError::Overflow)
    );
}

/// A program of `levels` layouts above one `i64`, each `struct { A, A }` over
/// the one below.
fn doubling(levels: u32) -> Program {
    let mut program = Program::new();
    program.layouts.push(StructDef {
        name: "L0".to_string(),
        fields: vec![Lay::Leaf(Ty::I64)],
    });
    for level in 1..=levels {
        let below = Lay::Struct(LayoutId::new(level - 1));
        program.layouts.push(StructDef {
            name: format!("L{level}"),
            fields: vec![below.clone(), below],
        });
    }
    program
}

#[test]
fn an_unknown_id_in_a_program_is_an_error() {
    let mut program = Program::new();
    program.layouts.push(StructDef {
        name: "A".to_string(),
        fields: vec![Lay::Struct(LayoutId::new(7))],
    });
    assert_eq!(
        Layouts::new(&program, Target::Arm64Apple),
        Err(LayoutError::UnknownLayout(LayoutId::new(7)))
    );
    let mut program = Program::new();
    program.layouts.push(StructDef {
        name: "A".to_string(),
        fields: vec![Lay::Leaf(Ty::Variant(VariantId::new(3)))],
    });
    assert_eq!(
        Layouts::new(&program, Target::Arm64Apple),
        Err(LayoutError::UnknownVariant(VariantId::new(3)))
    );
}

// What follows asks the C compiler of this machine the same questions.

/// One thing the C compiler and this crate must agree on: a C declaration, the
/// type to measure, the fields to locate, and what this crate says.
struct Mirror {
    /// What the line of output is called.
    name: String,
    /// The declarations the C file needs, in order.
    declaration: String,
    /// The C type to measure.
    ty: String,
    /// The fields of that type, in the order of the offsets.
    fields: Vec<String>,
    /// The size, the alignment and the offsets this crate computes.
    expected: StructLayout,
}

/// A C struct of scalars, measured against `struct_layout` of the same fields.
fn mirror_struct(name: &str, fields: &[(&str, SizeAlign)]) -> Mirror {
    let mut declaration = format!("struct {name} {{");
    let mut names = Vec::new();
    let mut sizes = Vec::new();
    for (index, (ty, size)) in fields.iter().enumerate() {
        let field = format!("f{index}");
        let _ = write!(declaration, " {ty} {field};");
        names.push(field);
        sizes.push(*size);
    }
    declaration.push_str(" };\n");
    Mirror {
        name: name.to_string(),
        declaration,
        ty: format!("struct {name}"),
        fields: names,
        expected: lay(&sizes),
    }
}

/// A variant of the program as C: the tag of one byte, which holds the
/// number of every constructor here, then a union of the payloads. A
/// constructor with no field holds nothing and is left out, since C has no
/// empty struct.
fn mirror_variant(name: &str, ctors: &[(&str, &[&str])], found: &VariantLayout) -> Mirror {
    let mut declaration = String::new();
    let mut payloads = String::new();
    for (ctor, fields) in ctors {
        if fields.is_empty() {
            continue;
        }
        let _ = write!(declaration, "struct {name}_{ctor} {{");
        for (index, ty) in fields.iter().enumerate() {
            let _ = write!(declaration, " {ty} f{index};");
        }
        declaration.push_str(" };\n");
        let _ = writeln!(payloads, "    struct {name}_{ctor} {ctor};");
    }
    let _ = writeln!(
        declaration,
        "struct {name} {{ uint8_t tag; union {{\n{payloads}}} payload; }};"
    );
    Mirror {
        name: name.to_string(),
        declaration,
        ty: format!("struct {name}"),
        fields: vec!["tag".to_string(), "payload".to_string()],
        expected: StructLayout {
            size: found.size,
            align: found.align,
            offsets: vec![found.tag_offset, found.payload_offset],
        },
    }
}

/// A struct of the program as C, measured against what `Layouts` says.
fn mirror_program_struct(name: &str, fields: &[&str], found: &StructLayout) -> Mirror {
    let mut declaration = format!("struct {name} {{");
    let mut names = Vec::new();
    for (index, ty) in fields.iter().enumerate() {
        let field = format!("f{index}");
        let _ = write!(declaration, " {ty} {field};");
        names.push(field);
    }
    declaration.push_str(" };\n");
    Mirror {
        name: name.to_string(),
        declaration,
        ty: format!("struct {name}"),
        fields: names,
        expected: found.clone(),
    }
}

/// Every mirror, in the order the C file declares them.
fn mirrors(program: &Program, found: &Layouts) -> Vec<Mirror> {
    let small = mirror_struct("small", &[("uint8_t", U8), ("uint8_t", U8)]);
    let small_size = small.expected.size_align();
    let option = variant_layout(program, found, "OptionI64");
    let mut all = vec![
        mirror_struct("byte_then_word", &[("uint8_t", U8), ("uint64_t", U64)]),
        mirror_struct(
            "four_one_one_eight",
            &[
                ("uint32_t", U32),
                ("uint8_t", U8),
                ("uint8_t", U8),
                ("uint64_t", U64),
            ],
        ),
        mirror_struct("word_then_byte", &[("uint64_t", U64), ("uint8_t", U8)]),
        mirror_struct("half_then_byte", &[("uint16_t", U16), ("uint8_t", U8)]),
        mirror_struct("one_word", &[("uint64_t", U64)]),
        small,
        mirror_struct(
            "holds_small",
            &[
                ("uint64_t", U64),
                ("struct small", small_size),
                ("uint8_t", U8),
            ],
        ),
        mirror_program_struct(
            "Node",
            &["uint64_t", "void *"],
            &struct_named(program, found, "Node"),
        ),
        mirror_program_struct(
            "Pair",
            &["uint64_t", "struct Node"],
            &struct_named(program, found, "Pair"),
        ),
        mirror_variant(
            "OptionI64",
            &[("some", &["uint64_t"]), ("none", &[])],
            &option,
        ),
        mirror_variant(
            "Shape",
            &[
                ("small", &["uint64_t"]),
                ("big", &["uint64_t", "uint64_t", "uint64_t"]),
            ],
            &variant_layout(program, found, "Shape"),
        ),
        mirror_variant(
            "Inner",
            &[("x", &["uint64_t", "uint64_t"]), ("y", &[])],
            &variant_layout(program, found, "Inner"),
        ),
        mirror_variant(
            "Outer",
            &[("p", &["struct Inner"]), ("q", &["uint64_t"])],
            &variant_layout(program, found, "Outer"),
        ),
    ];
    all.push(mirror_program_struct(
        "Cell",
        &["uint64_t", "struct OptionI64"],
        &struct_named(program, found, "Cell"),
    ));
    all
}

/// The C file that prints what the C compiler makes of every mirror.
fn c_source(mirrors: &[Mirror]) -> String {
    let mut source = String::from("#include <stdint.h>\n#include <stddef.h>\n#include <stdio.h>\n");
    for mirror in mirrors {
        source.push_str(&mirror.declaration);
    }
    source.push_str("\nint main(void) {\n");
    for mirror in mirrors {
        let _ = writeln!(
            source,
            "    printf(\"{} %llu %llu\", (unsigned long long)sizeof({}), (unsigned long long)_Alignof({}));",
            mirror.name, mirror.ty, mirror.ty
        );
        for field in &mirror.fields {
            let _ = writeln!(
                source,
                "    printf(\" %llu\", (unsigned long long)offsetof({}, {}));",
                mirror.ty, field
            );
        }
        source.push_str("    printf(\"\\n\");\n");
    }
    source.push_str("    return 0;\n}\n");
    source
}

/// The C compiler: `$LUS_CLANG`, else `clang` on the path.
fn clang() -> String {
    std::env::var("LUS_CLANG").unwrap_or_else(|_| "clang".to_string())
}

/// Builds and runs the C file and gives what it printed.
fn run_c(source: &str) -> String {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let file = dir.join("layout_mirror.c");
    let binary = dir.join("layout_mirror");
    if let Err(error) = fs::create_dir_all(&dir) {
        panic!("{} cannot be made: {error}", dir.display());
    }
    if let Err(error) = fs::write(&file, source) {
        panic!("{} cannot be written: {error}", file.display());
    }
    let compiler = clang();
    let built = Command::new(&compiler)
        .arg("-std=c17")
        .arg("-o")
        .arg(&binary)
        .arg(&file)
        .output();
    let built = match built {
        Ok(built) => built,
        Err(error) => panic!(
            "no C compiler: `{compiler}` does not run ({error}). \
             Put `clang` on the path or name one in LUS_CLANG."
        ),
    };
    if !built.status.success() {
        panic!(
            "`{compiler}` refused {}:\n{}",
            file.display(),
            String::from_utf8_lossy(&built.stderr)
        );
    }
    let ran = match Command::new(&binary).output() {
        Ok(ran) => ran,
        Err(error) => panic!("{} does not run: {error}", binary.display()),
    };
    if !ran.status.success() {
        panic!("{} ended with {}", binary.display(), ran.status);
    }
    String::from_utf8_lossy(&ran.stdout).into_owned()
}

/// One line of the output: the name, then the numbers.
fn read_line(line: &str) -> Option<(String, Vec<u64>)> {
    let mut words = line.split_whitespace();
    let name = words.next()?.to_string();
    let mut numbers = Vec::new();
    for word in words {
        numbers.push(word.parse::<u64>().ok()?);
    }
    Some((name, numbers))
}

#[test]
fn the_c_compiler_of_this_machine_agrees() {
    let Some(target) = Target::host() else {
        panic!(
            "this machine is neither arm64 Apple nor x86-64 Linux, \
             so there is nothing to compare the host layouts with"
        );
    };
    let program = read(PROGRAM);
    let found = layouts(&program, target);
    let mirrors = mirrors(&program, &found);
    let printed = run_c(&c_source(&mirrors));
    let lines: Vec<&str> = printed.lines().collect();
    assert_eq!(lines.len(), mirrors.len(), "printed:\n{printed}");
    for (mirror, line) in mirrors.iter().zip(&lines) {
        let Some((name, numbers)) = read_line(line) else {
            panic!("this line of the C program makes no sense: `{line}`");
        };
        assert_eq!(name, mirror.name);
        let mut wanted = vec![mirror.expected.size, mirror.expected.align];
        wanted.extend(mirror.expected.offsets.iter().copied());
        assert_eq!(
            numbers, wanted,
            "`{}`: C says size, alignment and offsets {numbers:?}, \
             this crate says {wanted:?}",
            mirror.name
        );
    }
}

#[test]
fn the_scalars_of_a_constant_sit_where_its_layout_puts_its_leaves() {
    let program = read(
        "variant niche Link { next(ptr); end; }
variant Shape { dot; circle(i64); rect(i64, ptr); }
layout Point = struct { i64, i64 }
layout Empty = struct { }
layout Row = struct { Shape, [Point; 2], Link, [Empty; 7], code, Link }
string s0 = \"text\"
data d0: Row = { Shape.rect(5, string s0), 1, 2, 3, 4, Link.next(data d1), code f, Link.end() }
data d1: Shape = { Shape.dot() }
function f() -> () {
b0():
    return
}
",
    );
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let found = layouts(&program, target);
        let row = Lay::Struct(LayoutId::new(1 + 1));
        // The leaves of the row, each at its offset: a variant with fields
        // is three words, its tag of one byte in the first and the largest
        // constructor after it.
        let leaves = found.leaf_offsets(&program, &row, usize::MAX);
        let shape = Ty::Variant(VariantId::new(1));
        let link = Ty::Variant(VariantId::new(0));
        assert_eq!(
            leaves,
            Some(vec![
                (0, shape),
                (24, Ty::I64),
                (32, Ty::I64),
                (40, Ty::I64),
                (48, Ty::I64),
                (56, link),
                (64, Ty::Code),
                (72, link),
            ])
        );
        assert_eq!(
            found.leaf_offsets(&program, &row, 3).map(|some| some.len()),
            Some(3)
        );
        let scalars = found.data_scalars(&program, &program.data[0]);
        assert_eq!(
            scalars,
            Some(vec![
                // The tag of `rect`, one byte, then its two fields.
                (0, Scalar::Int(Ty::I8, 2)),
                (8, Scalar::Word(5)),
                (16, Scalar::String(StringId::new(0))),
                (24, Scalar::Word(1)),
                (32, Scalar::Word(2)),
                (40, Scalar::Word(3)),
                (48, Scalar::Word(4)),
                // A niche is its one address, or null.
                (56, Scalar::Data(DataId::new(1))),
                (64, Scalar::Code(FuncId::new(0))),
                (72, Scalar::Null),
            ])
        );
        // A constructor with no field is its tag of one byte alone.
        assert_eq!(
            found.data_scalars(&program, &program.data[1]),
            Some(vec![(0, Scalar::Int(Ty::I8, 0))])
        );
    }
    // A struct that holds no leaf holds none however many times it stands.
    let counts = program.leaf_counts();
    assert_eq!(counts, vec![Some(2), Some(0), Some(8)]);
    let many = Lay::array(Lay::Struct(LayoutId::new(1)), u64::MAX);
    assert_eq!(program.leaf_count(&counts, &many), Some(0));
    assert_eq!(program.first_leaves(&counts, &many, 4), Some(Vec::new()));
    let huge = Lay::array(Lay::Struct(LayoutId::new(0)), u64::MAX);
    assert_eq!(program.leaf_count(&counts, &huge), None);
}

#[test]
fn an_address_inside_static_data_is_its_symbol_and_the_offset_of_its_field_or_element() {
    let program = read(
        "layout Pair = struct { i32, i64 }
layout Wide = struct { i8, Pair, [Pair; 3] }
declared gate: i64
declared block: Wide
cell d0: Wide = { i8 1, i32 2, 3, i32 4, 5, i32 6, 7, i32 8, 9 }
data d1: [ptr; 6] = {
    data d0, declared gate, fieldaddr(data d0, Wide, 1),
    fieldaddr(elemaddr(fieldaddr(data d0, Wide, 2), Pair, 2), Pair, 1),
    elemaddr(fieldaddr(declared block, Wide, 2), Pair, 3),
    elemaddr(data d0, Wide, 0)
}
",
    );
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let found = layouts(&program, target);
        let d0 = DataId::new(0);
        let gate = lus_backend::rir::DeclaredId::new(0);
        let block = lus_backend::rir::DeclaredId::new(1);
        assert_eq!(
            found.data_scalars(&program, &program.data[1]),
            Some(vec![
                (0, Scalar::Data(d0)),
                (8, Scalar::Declared(gate)),
                // The pair starts at 8, after the byte and its padding.
                (16, Scalar::DataAt(d0, 8)),
                // The array starts at 24, each pair is 16 bytes, and the
                // second field of a pair is 8 into it.
                (24, Scalar::DataAt(d0, 24 + 2 * 16 + 8)),
                // One past the last element is an address too.
                (32, Scalar::DeclaredAt(block, 24 + 3 * 16)),
                // No offset is the symbol itself.
                (40, Scalar::Data(d0)),
            ])
        );
    }
}

#[test]
fn a_variant_with_no_tag_is_its_largest_constructor_at_offset_zero() {
    // `lang.md` 5: each constructor's fields are a struct at offset 0, the
    // size is the largest of theirs, rounded up to the largest alignment.
    let program = read(
        "variant untagged Pick { wide(i64, i64); narrow(i32); }
variant untagged Odd { bytes(i8, i8, i8); half(i16); }
data d0: Pick = { Pick.narrow(i32 7) }
data d1: Pick = { Pick.wide(3, 4) }
",
    );
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let found = layouts(&program, target);
        let pick = variant_layout(&program, &found, "Pick");
        assert!(pick.untagged);
        assert_eq!(pick.niche, None);
        assert_eq!(pick.payload_offset, 0);
        assert_eq!(pick.size_align(), SizeAlign::new(16, 8));
        assert_eq!(
            pick.ctor(0).map(|wide| wide.offsets.clone()),
            Some(vec![0, 8])
        );
        assert_eq!(
            pick.ctor(1).map(|narrow| narrow.offsets.clone()),
            Some(vec![0])
        );
        // Three bytes are rounded up to the alignment of the half word.
        let odd = variant_layout(&program, &found, "Odd");
        assert_eq!(odd.size_align(), SizeAlign::new(4, 2));
        // A constant writes the fields of its constructor and no tag.
        assert_eq!(
            found.data_scalars(&program, &program.data[0]),
            Some(vec![(0, Scalar::Int(Ty::I32, 7))])
        );
        assert_eq!(
            found.data_scalars(&program, &program.data[1]),
            Some(vec![(0, Scalar::Word(3)), (8, Scalar::Word(4))])
        );
    }
}

#[test]
fn a_constructor_lays_its_fields_out_as_a_struct_of_their_own() {
    // `lang.md` 5: `wide(Pair, i8)` puts the byte after the whole `Pair`,
    // padding and all, at 16 and not at 9; an array of pairs keeps the
    // padding of each; a field at alignment 1 sits right after the one
    // before it.
    let program = read(
        "layout Pair = struct { i64, i8 }
variant Shape { wide(Pair, i8); narrow(i32); }
variant untagged Pick { wide(Pair, i8); narrow(i32); }
variant Rows { rows([Pair; 2], i8); none; }
variant Loose { packed(i8, unaligned i64); none; }
data d0: Shape = { Shape.wide(1, i8 2, i8 3) }
",
    );
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let found = layouts(&program, target);
        let shape = variant_layout(&program, &found, "Shape");
        assert_eq!(shape.payload_offset, 8);
        assert_eq!(
            shape.ctor(0).map(|wide| wide.offsets.clone()),
            Some(vec![0, 8, 16])
        );
        assert_eq!(
            shape.ctor(0).map(StructLayout::size_align),
            Some(SizeAlign::new(24, 8))
        );
        assert_eq!(shape.size_align(), SizeAlign::new(32, 8));
        let pick = variant_layout(&program, &found, "Pick");
        assert_eq!(
            pick.ctor(0).map(|wide| wide.offsets.clone()),
            Some(vec![0, 8, 16])
        );
        assert_eq!(pick.size_align(), SizeAlign::new(24, 8));
        let rows = variant_layout(&program, &found, "Rows");
        assert_eq!(
            rows.ctor(0).map(|row| row.offsets.clone()),
            Some(vec![0, 8, 16, 24, 32])
        );
        let loose = variant_layout(&program, &found, "Loose");
        assert_eq!(
            loose.ctor(0).map(|packed| packed.offsets.clone()),
            Some(vec![0, 1])
        );
        assert_eq!(
            loose.ctor(0).map(StructLayout::size_align),
            Some(SizeAlign::new(9, 1))
        );
        // A constant writes each leaf where its constructor's struct puts it,
        // after a tag of one byte.
        assert_eq!(
            found.data_scalars(&program, &program.data[0]),
            Some(vec![
                (0, Scalar::Int(Ty::I8, 0)),
                (8, Scalar::Word(1)),
                (16, Scalar::Int(Ty::I8, 2)),
                (24, Scalar::Int(Ty::I8, 3)),
            ])
        );
    }
}

#[test]
fn an_integer_that_proofs_bound_gives_its_niche_to_the_type_that_holds_it() {
    // `lang.md` 5: the values a bound leaves out are the niche of the
    // integer, and a type of one constructor with bytes beside others
    // takes the ones just below `lo`, wrapping. An array has no niche.
    let program = read(
        "layout Digit = struct { i8, i64 in 0..=9 }
variant Maybe { some(i64 in 0..=9); none; }
variant NonZero { some(i64 in 1..=18446744073709551615); none; }
variant Held { some(Digit); none; }
variant Three { a; some(i8 in 0..=252); b; c; }
variant Plain { some(i64); none; }
variant Rows { some([i64 in 0..=9; 2]); none; }
data d0: Maybe = { Maybe.none() }
data d1: Three = { Three.b() }
data d2: Three = { Three.some(i8 7) }
",
    );
    let top = u128::from(u64::MAX);
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let found = layouts(&program, target);
        let niche = |name: &str| {
            let laid = variant_layout(&program, &found, name);
            (
                laid.size_align(),
                laid.held.map(|held| (held.ctor, held.niche)),
            )
        };
        let word = |at, width, lo, hi| Niche {
            at,
            width,
            address: false,
            lo,
            hi,
        };
        assert_eq!(
            niche("Maybe"),
            (SizeAlign::new(8, 8), Some((0, word(0, 8, top, 9))))
        );
        assert_eq!(
            niche("NonZero"),
            (SizeAlign::new(8, 8), Some((0, word(0, 8, 0, top))))
        );
        assert_eq!(
            niche("Held"),
            (SizeAlign::new(16, 8), Some((0, word(8, 8, top, 9))))
        );
        assert_eq!(
            niche("Three"),
            (SizeAlign::new(1, 1), Some((1, word(0, 1, 253, 252))))
        );
        assert_eq!(niche("Plain"), (SizeAlign::new(16, 8), None));
        assert_eq!(niche("Rows"), (SizeAlign::new(24, 8), None));
        let three = variant_layout(&program, &found, "Three");
        let taken: Vec<Option<u128>> = (0..4)
            .map(|ctor| three.held.and_then(|held| held.taken(ctor)))
            .collect();
        assert_eq!(taken, vec![Some(253), None, Some(254), Some(255)]);
        // A constant of another constructor is the value it takes, written
        // in the scalar of the niche, and the one held is its record.
        let scalars = |at: usize| found.data_scalars(&program, &program.data[at]);
        assert_eq!(scalars(0), Some(vec![(0, Scalar::Word(u64::MAX))]));
        assert_eq!(scalars(1), Some(vec![(0, Scalar::Int(Ty::I8, 254))]));
        assert_eq!(scalars(2), Some(vec![(0, Scalar::Int(Ty::I8, 7))]));
    }
}
