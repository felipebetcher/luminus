//! The verifier of the runtime IR.
//!
//! Most programs below are written in the text form and each breaks one
//! rule. What the reader of the text form already refuses cannot be written
//! there, so the programs that name an id nothing defines, that define a value
//! twice, or that give an instruction the wrong number of results, are built
//! here as `Program` values.

use std::fmt::Write as _;
use std::path::PathBuf;

use lus_backend::rir::build::Builder;
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::verify::{
    CPlace, Count, RirError, RirErrorKind, VARIANT_DEPTH_LIMIT, Want, verify,
};
use lus_backend::rir::{
    Block, BlockId, CArg, CType, CtorDef, DataDef, DataId, Datum, DeclaredId, End, FuncId,
    Function, FunctionFacts, Inst, Lay, LayoutId, Op, Order, ParamFacts, Program, StringId,
    StructDef, Symbol, SymbolId, Ty, ValueId, VariantDef, VariantId,
};

// ---- helpers --------------------------------------------------------------

/// Reads a program in the text form. A text that does not read is a mistake in
/// the test itself.
fn program(text: &str) -> Program {
    match parse_program(text) {
        Ok(program) => program,
        Err(found) => {
            let lines: Vec<String> = found.iter().map(|error| error.to_string()).collect();
            panic!("this text does not read:\n{text}\n{}", lines.join("\n"));
        }
    }
}

/// Every error of a text program.
fn errors(text: &str) -> Vec<RirError> {
    match verify(&program(text)) {
        Ok(()) => Vec::new(),
        Err(found) => found,
    }
}

/// The one error of a text program, with everything else asserted away.
fn one(text: &str) -> RirError {
    let found = errors(text);
    assert_eq!(found.len(), 1, "{}", shown(&found));
    match found.first() {
        Some(error) => *error,
        None => panic!("there is no error"),
    }
}

/// The one error of a program built here.
fn one_of(built: &Program) -> RirError {
    let found = match verify(built) {
        Ok(()) => Vec::new(),
        Err(found) => found,
    };
    assert_eq!(found.len(), 1, "{}", shown(&found));
    match found.first() {
        Some(error) => *error,
        None => panic!("there is no error"),
    }
}

/// An error at a place, to compare with what came out.
fn at(
    function: Option<u32>,
    block: Option<u32>,
    inst: Option<u32>,
    kind: RirErrorKind,
) -> RirError {
    RirError {
        function: function.map(FuncId::new),
        block: block.map(BlockId::new),
        inst,
        kind,
    }
}

/// The errors of a program, one to a line, for a failing assertion.
fn shown(found: &[RirError]) -> String {
    let lines: Vec<String> = found.iter().map(|error| error.to_string()).collect();
    lines.join("\n")
}

/// Says a text program has nothing wrong with it.
fn clean(text: &str) {
    let found = errors(text);
    assert!(found.is_empty(), "{}", shown(&found));
}

/// A function with one block, built here rather than written.
fn with_insts(results: Vec<Ty>, insts: Vec<Inst>, end: End) -> Program {
    let mut built = Program::new();
    built.functions.push(Function {
        name: "f".to_string(),
        results,
        blocks: vec![Block {
            params: Vec::new(),
            insts,
            end,
        }],
        cycle: None,
        facts: FunctionFacts::default(),
    });
    built
}

// ---- the programs that already exist --------------------------------------

/// Where the snapshots of the text form are.
fn snapshots() -> PathBuf {
    lus_testkit::repo_root().join("compiler/crates/lus_backend/tests/snapshots/rir")
}

#[test]
fn every_snapshot_of_the_text_form_verifies() {
    let directory = snapshots();
    let mut names: Vec<String> = Vec::new();
    let listing = std::fs::read_dir(&directory).expect("the snapshots are there");
    for entry in listing {
        let entry = entry.expect("the entry reads");
        if let Some(name) = entry.file_name().to_str() {
            names.push(name.to_string());
        }
    }
    names.sort();
    assert!(names.len() >= 5, "{names:?}");
    for name in names {
        let text = std::fs::read_to_string(directory.join(&name)).expect("the snapshot reads");
        let found = errors(&text);
        assert!(found.is_empty(), "{name}:\n{}", shown(&found));
    }
}

#[test]
fn every_program_of_the_suite_verifies() {
    let paths = lus_testkit::rir::programs();
    assert!(paths.len() >= 10, "{paths:?}");
    for path in paths {
        let name = lus_testkit::rir::name_of(&path);
        let found = errors(&lus_testkit::read_text(&path));
        assert!(found.is_empty(), "{name}:\n{}", shown(&found));
    }
}

// ---- what a value sees ----------------------------------------------------

#[test]
fn a_value_used_above_its_definition_is_out_of_scope() {
    let text = "function f() -> (i64) {\nb0():\n    v0 = int add i64 v1, v1\n    v1 = const 1\n    return v1\n}\n";
    let found = errors(text);
    let want = at(
        Some(0),
        Some(0),
        Some(0),
        RirErrorKind::ValueOutOfScope {
            value: ValueId::new(1),
            defined: BlockId::new(0),
        },
    );
    assert_eq!(found, vec![want, want], "{}", shown(&found));
}

#[test]
fn an_instruction_does_not_see_the_value_it_defines() {
    let text = "function f() -> (i64) {\nb0():\n    v0 = int add i64 v0, v0\n    return v0\n}\n";
    let found = errors(text);
    let want = at(
        Some(0),
        Some(0),
        Some(0),
        RirErrorKind::ValueOutOfScope {
            value: ValueId::new(0),
            defined: BlockId::new(0),
        },
    );
    assert_eq!(found, vec![want, want], "{}", shown(&found));
}

#[test]
fn a_value_made_in_a_block_the_entry_does_not_reach_is_out_of_scope() {
    let text = "function f() -> (i64) {\nb0():\n    return v0\nb1():\n    v0 = const 1\n    return v0\n}\n";
    let found = errors(text);
    assert_eq!(
        found,
        vec![
            at(
                Some(0),
                Some(0),
                None,
                RirErrorKind::ValueOutOfScope {
                    value: ValueId::new(0),
                    defined: BlockId::new(1),
                },
            ),
            at(Some(0), Some(1), None, RirErrorKind::BlockNotReachable),
        ],
        "{}",
        shown(&found)
    );
}

/// A `switch` that goes two ways, with a block for each side and a join.
const BRANCHES: &str = "variant Decision { yes; no; }

function f(v0: i64) -> (i64) {
b0(v0: i64):
    v1 = compare ult i64 v0, v0 : Decision
    switch v1 { yes => b1, no => b2 }
b1():
    v2 = const 1
    jump b3()
b2():
    jump b3()
b3():
    return v2
}
";

#[test]
fn a_value_of_one_branch_is_not_in_the_other() {
    let text = BRANCHES.replace("b2():\n    jump b3()", "b2():\n    return v2");
    let found = errors(&text);
    assert_eq!(
        found,
        vec![at(
            Some(0),
            Some(2),
            None,
            RirErrorKind::ValueOutOfScope {
                value: ValueId::new(2),
                defined: BlockId::new(1),
            },
        )],
        "{}",
        shown(&found)
    );
}

#[test]
fn a_value_of_one_branch_is_not_below_the_join() {
    let found = errors(BRANCHES);
    assert_eq!(
        found,
        vec![at(
            Some(0),
            Some(3),
            None,
            RirErrorKind::ValueOutOfScope {
                value: ValueId::new(2),
                defined: BlockId::new(1),
            },
        )],
        "{}",
        shown(&found)
    );
}

#[test]
fn a_value_that_the_branches_pass_on_is_in_scope_below_the_join() {
    clean(
        "variant Decision { yes; no; }

function f(v0: i64) -> (i64) {
b0(v0: i64):
    v1 = compare ult i64 v0, v0 : Decision
    switch v1 { yes => b1, no => b2 }
b1():
    v2 = const 1
    jump b3(v2)
b2():
    v3 = const 2
    jump b3(v3)
b3(v4: i64):
    return v4
}
",
    );
}

/// A loop whose body uses a value made before the loop.
const LOOP: &str = "variant Decision { yes; no; }

function f(v0: i64) -> (i64) {
b0(v0: i64):
    v1 = const 0
    jump b1(v1)
b1(v2: i64):
    v3 = compare ult i64 v2, v0 : Decision
    switch v3 { yes => b2, no => b3 }
b2():
    v4 = const 1
    v5 = int add i64 v2, v4
    jump b1(v5)
b3():
    return v2
}
";

#[test]
fn the_body_of_a_loop_sees_what_was_made_before_it() {
    clean(LOOP);
}

#[test]
fn the_header_of_a_loop_does_not_see_what_its_body_makes() {
    let text = LOOP.replace(
        "v3 = compare ult i64 v2, v0 : Decision",
        "v3 = compare ult i64 v5, v0 : Decision",
    );
    let found = errors(&text);
    assert_eq!(
        found,
        vec![at(
            Some(0),
            Some(1),
            Some(0),
            RirErrorKind::ValueOutOfScope {
                value: ValueId::new(5),
                defined: BlockId::new(2),
            },
        )],
        "{}",
        shown(&found)
    );
}

#[test]
fn a_block_the_entry_does_not_reach_is_an_error_and_is_not_read_further() {
    // The block below holds a use of a value above its own definition,
    // which is not reported.
    let text = "function f() -> () {\nb0():\n    return\nb1():\n    v0 = int add i64 v0, v0\n    return\n}\n";
    assert_eq!(
        one(text),
        at(Some(0), Some(1), None, RirErrorKind::BlockNotReachable)
    );
}

#[test]
fn a_chain_of_fifty_thousand_blocks_verifies_without_the_rust_stack() {
    let count = 50_000u32;
    let mut builder = Builder::new();
    let func = builder
        .declare_function("chain", Vec::new())
        .expect("the name is free");
    let mut body = builder.function(func).expect("the function is declared");
    for _ in 0..count {
        body.block(&[]).expect("a block with no parameter");
    }
    for index in 0..count {
        body.at(BlockId::new(index)).expect("the block is there");
        let end = match index + 1 < count {
            true => End::Jump {
                to: BlockId::new(index + 1),
                args: Vec::new(),
            },
            false => End::Return(Vec::new()),
        };
        body.end(end).expect("the block ends once");
    }
    body.finish().expect("every block ends");
    let built = builder.finish().expect("every function has a block");
    assert_eq!(
        built.functions.first().map(|f| f.blocks.len()),
        Some(50_000)
    );
    let started = std::time::Instant::now();
    let found = verify(&built);
    let took = started.elapsed();
    assert!(found.is_ok(), "the chain does not verify");
    // The walk is linear in the blocks. The bound is loose, so that a loaded
    // machine does not fail the test, and a walk that is not linear still does.
    assert!(took < std::time::Duration::from_secs(5), "{took:?}");
}

// ---- the declarations of a program ----------------------------------------

#[test]
fn a_variant_has_two_constructors_or_more() {
    // The reader refuses each of these, so the programs are built here. The
    // variant is reported although no function names it.
    let want = at(
        None,
        None,
        None,
        RirErrorKind::TooFewCtors(VariantId::new(0)),
    );
    // No constructor at all: the type has no value.
    assert_eq!(one_of(&with_ctors(Vec::new())), want);
    // One constructor with no field.
    assert_eq!(one_of(&one_ctor()), want);
    // One constructor with fields: that is a record, which is flattened before
    // the RIR.
    assert_eq!(
        one_of(&with_ctors(vec![CtorDef {
            name: "only".to_string(),
            fields: vec![Ty::I64, Ty::Ptr],
            memory: None,
        }])),
        want
    );
}

#[test]
fn a_variant_of_two_constructors_passes_although_nothing_uses_it() {
    let built = with_ctors(vec![
        CtorDef {
            name: "yes".to_string(),
            fields: Vec::new(),
            memory: None,
        },
        CtorDef {
            name: "no".to_string(),
            fields: vec![Ty::I64],
            memory: None,
        },
    ]);
    assert!(verify(&built).is_ok());
}

#[test]
fn a_bound_is_a_range_of_the_values_of_an_integer() {
    // `lang.md` 5: the bound of a field is values its integer holds.
    for (of, lo, hi) in [
        (Ty::I8, 0, 256),
        (Ty::I64, 9, 0),
        (Ty::Ptr, 1, 2),
        (Ty::I32, 0, u128::from(u32::MAX) + 1),
    ] {
        let mut built = Program::new();
        built.layouts.push(StructDef {
            name: "Pair".to_string(),
            fields: vec![Lay::Bounded { of, lo, hi }, Lay::Leaf(Ty::I8)],
        });
        let want = at(None, None, None, RirErrorKind::BadBound { ty: of, lo, hi });
        assert_eq!(one_of(&built), want);
    }
    clean("layout Pair = struct { i8 in 0..=255, i64 in 0..=18446744073709551615 }\n");
}

/// A program whose only variant has the constructors it is given.
fn with_ctors(ctors: Vec<CtorDef>) -> Program {
    let mut built = Program::new();
    built.variants.push(VariantDef {
        name: "One".to_string(),
        ctors,
        untagged: false,
        tagged: None,
    });
    built
}

/// A program whose only variant has one constructor.
fn one_ctor() -> Program {
    with_ctors(vec![CtorDef {
        name: "only".to_string(),
        fields: Vec::new(),
        memory: None,
    }])
}

/// `L0` and then one variant for each level, each holding `held` of the level
/// below. With one, the depth grows; with two, the scalars double.
fn nested_variants(levels: u32, held: usize) -> String {
    let mut text = String::from("variant L0 { a; b; }\n");
    for level in 1..=levels {
        let below = level - 1;
        let fields: Vec<String> = (0..held).map(|_| format!("L{below}")).collect();
        let _ = writeln!(
            text,
            "variant L{level} {{ one({}); two; }}",
            fields.join(", ")
        );
    }
    text
}

#[test]
fn variants_nest_sixty_four_levels_deep() {
    // `L63` is the sixty-fourth level, counting `L0` as the first.
    clean(&nested_variants(63, 1));
}

#[test]
fn variants_do_not_nest_past_the_limit() {
    // Only the outermost is reported: the one below it is at the limit.
    assert_eq!(
        one(&nested_variants(VARIANT_DEPTH_LIMIT, 1)),
        at(
            None,
            None,
            None,
            RirErrorKind::VariantTooDeep(VariantId::new(VARIANT_DEPTH_LIMIT))
        )
    );
}

#[test]
fn a_variant_holds_four_thousand_scalars() {
    // A level that holds two of the level below has 2^(n+1) - 1 scalars, so
    // `L11` has 4095 and `L12` has 8191.
    clean(&nested_variants(11, 2));
}

/// The text with a function that takes a value of the variant `name`, so
/// that a value holds it in registers.
fn held_by(text: &str, name: &str) -> String {
    format!("{text}\nfunction take(v0: {name}) -> () {{\nb0(v0: {name}):\n    return\n}}\n")
}

#[test]
fn a_variant_does_not_hold_more_scalars_than_the_limit() {
    assert_eq!(
        one(&held_by(&nested_variants(12, 2), "L12")),
        at(
            None,
            None,
            None,
            RirErrorKind::VariantTooBig(VariantId::new(12))
        )
    );
}

#[test]
fn a_chain_that_doubles_three_hundred_times_is_answered_at_once() {
    // The scalars saturate instead of overflowing, and the walk reads each
    // variant once. Every level from 12 up is too big and every level from
    // the limit up is too deep as well, the depth before the count.
    let started = std::time::Instant::now();
    let found = errors(&held_by(&nested_variants(300, 2), "L300"));
    let took = started.elapsed();
    let mut want = Vec::new();
    for level in 12..=300u32 {
        if level >= VARIANT_DEPTH_LIMIT {
            want.push(at(
                None,
                None,
                None,
                RirErrorKind::VariantTooDeep(VariantId::new(level)),
            ));
        }
        want.push(at(
            None,
            None,
            None,
            RirErrorKind::VariantTooBig(VariantId::new(level)),
        ));
    }
    assert_eq!(found, want, "{}", shown(&found));
    assert!(took < std::time::Duration::from_secs(5), "{took:?}");
}

#[test]
fn a_variant_no_value_holds_is_a_layout_and_has_no_count() {
    // The place in memory of a type held whole (`lang.md` 5) is a variant no
    // value holds in registers: the emitter makes no slots for it.
    clean(&nested_variants(12, 2));
    // A value of the level below holds less, and the level above it is
    // still held by none.
    clean(&held_by(&nested_variants(12, 2), "L11"));
}

#[test]
fn a_variant_with_no_tag_is_held_by_no_value() {
    // No byte of it tells its constructor, so it is a layout of memory alone
    // (`lang.md` 5): no value holds it, straight or inside another variant.
    let text = "variant untagged Pick { wide(i64, i64); narrow(i32); }\n";
    clean(text);
    let refused = at(
        None,
        None,
        None,
        RirErrorKind::UntaggedInRegisters(VariantId::new(0)),
    );
    assert_eq!(one(&held_by(text, "Pick")), refused);
    let outer = format!("{text}variant Outer {{ a(Pick); b; }}\n");
    assert_eq!(one(&held_by(&outer, "Outer")), refused);
}

#[test]
fn what_a_constructor_holds_in_memory_holds_its_fields() {
    // The text lists the leaves from the struct, so the program is built by
    // hand with a leaf too many.
    let text = "variant Shape { wide(Pair, i8); none; }\nlayout Pair = struct { i64, i8 }\n";
    clean(text);
    let mut built = program(text);
    built.variants[0].ctors[0].fields.push(Ty::I64);
    assert_eq!(
        one_of(&built),
        at(
            None,
            None,
            None,
            RirErrorKind::CtorMemory {
                variant: VariantId::new(0),
                ctor: 0
            }
        )
    );
}

#[test]
fn a_variant_that_holds_itself_gets_no_depth_and_no_count() {
    // It is refused for holding itself, and once.
    assert_eq!(
        one("variant Loop { a(Loop); b; }\n"),
        at(
            None,
            None,
            None,
            RirErrorKind::VariantHoldsItself(VariantId::new(0))
        )
    );
    // The one that holds it has no size of its own either, so it is not
    // reported a second time for a depth nobody can measure.
    let found = errors("variant Loop { a(Loop); b; }\nvariant Holder { one(Loop); two; }\n");
    assert_eq!(
        found,
        vec![at(
            None,
            None,
            None,
            RirErrorKind::VariantHoldsItself(VariantId::new(0))
        )],
        "{}",
        shown(&found)
    );
}

#[test]
fn the_scalars_of_a_variant_count_every_constructor_and_the_tag() {
    // Eight scalar fields over two constructors, plus the tag, is nine; a
    // variant field counts what that variant counts, not one.
    let text = "variant Flat { a(i64, ptr, i64, ptr); b(i64, ptr, code, code); }\n";
    clean(text);
    // A variant that holds four of the level below: `L0` is 1, `L1` is 5, and
    // then 21, 85, 341, `L5` 1365, all under the limit.
    clean(&nested_variants(5, 4));
    // `L6` is 1365 * 4 + 1, which is 5461, and crosses it.
    assert_eq!(
        one(&held_by(&nested_variants(6, 4), "L6")),
        at(
            None,
            None,
            None,
            RirErrorKind::VariantTooBig(VariantId::new(6))
        )
    );
}

#[test]
fn a_code_address_may_not_cross_to_c_as_a_parameter() {
    let text = "symbol take(code)\n";
    let error = one(text);
    assert_eq!(
        error,
        at(
            None,
            None,
            None,
            RirErrorKind::CodeCrossesToC {
                symbol: SymbolId::new(0),
                place: CPlace::Param(0),
            }
        )
    );
    let told = error.describe(&program(text));
    assert!(told.contains("the symbol take"), "{told}");
    assert!(told.starts_with("parameter 0 of the symbol take"), "{told}");
}

#[test]
fn a_code_address_may_not_cross_to_c_as_a_later_parameter() {
    assert_eq!(
        one("symbol take(ptr, i64, code) -> int\n"),
        at(
            None,
            None,
            None,
            RirErrorKind::CodeCrossesToC {
                symbol: SymbolId::new(0),
                place: CPlace::Param(2),
            }
        )
    );
}

#[test]
fn a_code_address_may_not_cross_to_c_as_the_result() {
    let text = "symbol give(i64) -> code\n";
    let error = one(text);
    assert_eq!(
        error,
        at(
            None,
            None,
            None,
            RirErrorKind::CodeCrossesToC {
                symbol: SymbolId::new(0),
                place: CPlace::Result,
            }
        )
    );
    let told = error.describe(&program(text));
    assert!(told.starts_with("the result of the symbol give"), "{told}");
}

#[test]
fn a_code_address_may_not_cross_to_c_inside_a_struct() {
    assert_eq!(
        one("layout Holder = struct { i64, code }\nsymbol take(Holder)\n"),
        at(
            None,
            None,
            None,
            RirErrorKind::CodeCrossesToC {
                symbol: SymbolId::new(0),
                place: CPlace::Param(0),
            }
        )
    );
}

#[test]
fn a_code_address_may_not_cross_to_c_inside_a_struct_of_a_struct() {
    let text = "layout Inner = struct { ptr, code }
layout Middle = struct { i64, Inner }
layout Outer = struct { Middle, i64 }
symbol give() -> Outer
";
    assert_eq!(
        one(text),
        at(
            None,
            None,
            None,
            RirErrorKind::CodeCrossesToC {
                symbol: SymbolId::new(0),
                place: CPlace::Result,
            }
        )
    );
}

#[test]
fn a_code_address_may_not_cross_to_c_inside_a_variant() {
    let text = "variant Callback { some(code); none; }\n";
    // As a parameter.
    assert_eq!(
        one(&format!("{text}symbol take(Callback)\n")),
        at(
            None,
            None,
            None,
            RirErrorKind::CodeCrossesToC {
                symbol: SymbolId::new(0),
                place: CPlace::Param(0),
            }
        )
    );
    // As the result.
    assert_eq!(
        one(&format!("{text}symbol give(i64) -> Callback\n")),
        at(
            None,
            None,
            None,
            RirErrorKind::CodeCrossesToC {
                symbol: SymbolId::new(0),
                place: CPlace::Result,
            }
        )
    );
    // Inside a struct, under a leaf that is no variant.
    assert_eq!(
        one(&format!(
            "{text}layout Holder = struct {{ i64, Callback }}\nsymbol take(ptr, Holder)\n"
        )),
        at(
            None,
            None,
            None,
            RirErrorKind::CodeCrossesToC {
                symbol: SymbolId::new(0),
                place: CPlace::Param(1),
            }
        )
    );
}

#[test]
fn a_code_address_may_not_cross_to_c_inside_a_variant_of_a_variant() {
    let text = "variant Callback { some(code); none; }
variant Held { one(i64, Callback); two; }
variant Outer { deep(Held); flat(ptr); }
symbol take(Outer)
";
    assert_eq!(
        one(text),
        at(
            None,
            None,
            None,
            RirErrorKind::CodeCrossesToC {
                symbol: SymbolId::new(0),
                place: CPlace::Param(0),
            }
        )
    );
}

#[test]
fn a_variant_that_holds_itself_does_not_loop_the_walk_for_a_code_address() {
    // The variant is an error of its own, and the walk into it stops there.
    assert_eq!(
        one("variant Loop { a(Loop); b; }\nsymbol take(Loop)\n"),
        at(
            None,
            None,
            None,
            RirErrorKind::VariantHoldsItself(VariantId::new(0))
        )
    );
}

#[test]
fn what_is_no_code_address_still_crosses_to_c() {
    // An address, a machine word, C's `int`, a struct of them, and a variant
    // of two constructors all cross, with fields or without.
    clean(
        "variant Decision { yes; no; }
variant OptionI64 { some(i64); none; }
variant Tree { node(ptr, OptionI64); leaf(i64); }
layout Pair = struct { i64, ptr }
layout Deep = struct { Pair, i64 }
layout Holder = struct { Tree, Decision }
symbol puts(ptr) -> int
symbol take(Pair, Decision, i64, int)
symbol give(Deep) -> ptr
symbol hold(Holder) -> OptionI64
",
    );
}

#[test]
fn a_struct_that_holds_itself_does_not_loop_the_walk_for_a_code_address() {
    // The struct is an error of its own, and the walk into it stops there.
    assert_eq!(
        one("layout Loop = struct { i64, Loop }\nsymbol take(Loop)\n"),
        at(
            None,
            None,
            None,
            RirErrorKind::LayoutHoldsItself(LayoutId::new(0))
        )
    );
}

#[test]
fn a_variant_may_not_hold_itself() {
    assert_eq!(
        one("variant Loop { a(Loop); b; }\n"),
        at(
            None,
            None,
            None,
            RirErrorKind::VariantHoldsItself(VariantId::new(0))
        )
    );
}

#[test]
fn a_variant_may_not_hold_itself_through_another() {
    let found = errors("variant A { one(B); two; }\nvariant B { one(A); two; }\n");
    assert_eq!(
        found,
        vec![
            at(
                None,
                None,
                None,
                RirErrorKind::VariantHoldsItself(VariantId::new(0))
            ),
            at(
                None,
                None,
                None,
                RirErrorKind::VariantHoldsItself(VariantId::new(1))
            ),
        ],
        "{}",
        shown(&found)
    );
}

#[test]
fn a_variant_that_holds_one_that_holds_itself_is_not_itself_at_fault() {
    let found = errors("variant Loop { a(Loop); b; }\nvariant Holder { a(Loop); b; }\n");
    assert_eq!(
        found,
        vec![at(
            None,
            None,
            None,
            RirErrorKind::VariantHoldsItself(VariantId::new(0))
        )],
        "{}",
        shown(&found)
    );
}

#[test]
fn a_layout_may_not_hold_itself() {
    assert_eq!(
        one("layout A = struct { A }\n"),
        at(
            None,
            None,
            None,
            RirErrorKind::LayoutHoldsItself(LayoutId::new(0))
        )
    );
}

#[test]
fn a_layout_may_not_hold_itself_through_another() {
    let found = errors("layout A = struct { B }\nlayout B = struct { A }\n");
    assert_eq!(found.len(), 2, "{}", shown(&found));
    assert_eq!(
        found.first(),
        Some(&at(
            None,
            None,
            None,
            RirErrorKind::LayoutHoldsItself(LayoutId::new(0))
        ))
    );
}

#[test]
fn main_takes_nothing_and_returns_nothing() {
    let text = "function f(v0: i64) -> () {\nb0(v0: i64):\n    return\n}\n\nmain = f\n";
    assert_eq!(
        one(text),
        at(
            Some(0),
            None,
            None,
            RirErrorKind::MainIsNotEmpty {
                params: 1,
                results: 0,
            }
        )
    );
}

#[test]
fn main_that_no_function_has_is_reported() {
    let mut built = Program::new();
    built.main = Some(FuncId::new(0));
    assert_eq!(
        one_of(&built),
        at(
            None,
            None,
            None,
            RirErrorKind::UnknownFunction(FuncId::new(0))
        )
    );
}

#[test]
fn a_function_has_an_entry_block() {
    // The reader refuses a function with no block, so this one is built here.
    let mut built = Program::new();
    built.functions.push(Function {
        name: "f".to_string(),
        results: Vec::new(),
        blocks: Vec::new(),
        cycle: None,
        facts: FunctionFacts::default(),
    });
    assert_eq!(
        one_of(&built),
        at(Some(0), None, None, RirErrorKind::NoEntryBlock)
    );
}

#[test]
fn a_fact_sits_only_on_an_address() {
    let text = "function f(v0: i64 nonnull) -> () {\nb0(v0: i64):\n    return\n}\n";
    assert_eq!(
        one(text),
        at(
            Some(0),
            None,
            None,
            RirErrorKind::FactOnALeaf {
                param: 0,
                ty: Ty::I64,
            }
        )
    );
}

#[test]
fn a_result_is_never_null_only_when_it_is_one_address() {
    for results in ["i64", "ptr, ptr"] {
        let text = format!("function f() -> ({results} nonnull) {{\nb0():\n    unreachable\n}}\n");
        assert_eq!(
            one(&text),
            at(Some(0), None, None, RirErrorKind::FactOnAResult),
            "{results}"
        );
    }
}

#[test]
fn the_facts_of_the_parameters_are_none_or_one_for_each() {
    let mut built = Program::new();
    built.functions.push(Function {
        name: "f".to_string(),
        results: Vec::new(),
        blocks: vec![Block {
            params: vec![(ValueId::new(0), Ty::Ptr)],
            insts: Vec::new(),
            end: End::Return(Vec::new()),
        }],
        cycle: None,
        facts: FunctionFacts {
            total: false,
            params: vec![ParamFacts::default(), ParamFacts::default()],
            nonnull_result: false,
            ..FunctionFacts::default()
        },
    });
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            None,
            None,
            RirErrorKind::WrongCount {
                of: Count::ParamFacts,
                want: 1,
                got: 2,
            }
        )
    );
}

// ---- the operands of an instruction ---------------------------------------

/// A program with one block, around the instructions of a test.
fn around(insts: &str) -> String {
    format!(
        "variant Decision {{ yes; no; }}
variant OptionI64 {{ some(i64); none; }}
variant Option3 {{ some(i64); none; extra; }}
layout Node = struct {{ i64, ptr }}
layout Pair = struct {{ i64, i64 }}
symbol puts(ptr) -> i64
symbol take(Node)
symbol putchar(int) -> int
string s0 = \"hi\\n\"

function f(v0: i64, v1: ptr) -> () {{
b0(v0: i64, v1: ptr):
{insts}    return
}}
"
    )
}

/// The one error of the instructions of a block, with the lines before them.
fn one_around(insts: &str) -> RirError {
    one(&around(insts))
}

#[test]
fn arithmetic_is_on_machine_words() {
    assert_eq!(
        one_around("    v2 = int add i64 v1, v0\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(1),
                want: Want::Is(Ty::I64),
                got: Ty::Ptr,
            }
        )
    );
    assert_eq!(
        one_around("    v2 = int sub i64 v0, v1\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(1),
                want: Want::Is(Ty::I64),
                got: Ty::Ptr,
            }
        )
    );
    assert_eq!(
        one_around("    v2 = int mul i64 v0, v1\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(1),
                want: Want::Is(Ty::I64),
                got: Ty::Ptr,
            }
        )
    );
}

#[test]
fn an_atomic_instruction_is_at_an_order_it_admits() {
    let refused = |inst: &str, order: Order| {
        assert_eq!(
            one_around(inst),
            at(
                Some(0),
                Some(0),
                Some(0),
                RirErrorKind::OrderNotAdmitted(order)
            ),
            "{inst}"
        );
    };
    // A load releases nothing, a store acquires nothing, and so the read of
    // an exchange that found another value; a fence orders something, and a
    // sequential cell has no fence of its own.
    refused("    v2 = atomicload release v1\n", Order::Release);
    refused("    v2 = atomicload acqrel v1\n", Order::AcquireRelease);
    refused("    atomicstore acquire v1, v0\n", Order::Acquire);
    refused("    atomicstore acqrel v1, v0\n", Order::AcquireRelease);
    refused(
        "    v2, v3 = atomicexchange seqcst release v1, v0, v0 : Decision\n",
        Order::Release,
    );
    refused("    fence relaxed\n", Order::Relaxed);
    refused("    fence seqcell\n", Order::SequentialCell);
    // Every order an instruction admits, each value under a number of its
    // own.
    let mut every = String::new();
    let mut next = 10u32;
    let mut value = || {
        next += 1;
        next
    };
    for order in ["relaxed", "acquire", "seqcst", "seqcell"] {
        every.push_str(&format!("    v{} = atomicload {order} v1\n", value()));
    }
    for order in ["relaxed", "release", "seqcst", "seqcell"] {
        every.push_str(&format!("    atomicstore {order} v1, v0\n"));
    }
    for order in Order::ALL {
        let order = order.text();
        let (found, ok) = (value(), value());
        every.push_str(&format!(
            "    v{found}, v{ok} = atomicexchange {order} relaxed v1, v0, v0 : Decision\n"
        ));
        every.push_str(&format!("    v{} = atomicadd {order} v1, v0\n", value()));
        every.push_str(&format!("    v{} = atomicsub {order} v1, v0\n", value()));
    }
    for order in ["acquire", "release", "acqrel", "seqcst"] {
        every.push_str(&format!("    fence {order}\n"));
    }
    clean(&around(&every));
}

#[test]
fn an_atomic_instruction_is_on_an_address_and_machine_words() {
    let wrong = |value: u32, want: Ty, got: Ty| {
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(value),
                want: Want::Is(want),
                got,
            },
        )
    };
    assert_eq!(
        one_around("    v2 = atomicload seqcst v0\n"),
        wrong(0, Ty::Ptr, Ty::I64)
    );
    assert_eq!(
        one_around("    atomicstore seqcst v1, v1\n"),
        wrong(1, Ty::I64, Ty::Ptr)
    );
    assert_eq!(
        one_around("    v2 = atomicadd seqcst v1, v1\n"),
        wrong(1, Ty::I64, Ty::Ptr)
    );
    assert_eq!(
        one_around("    v2, v3 = atomicexchange seqcst seqcst v1, v0, v1 : Decision\n"),
        wrong(1, Ty::I64, Ty::Ptr)
    );
    assert_eq!(
        one_around("    v2, v3 = atomicexchange seqcst seqcst v1, v0, v0 : OptionI64\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::NotADecision(VariantId::new(1))
        )
    );
}

#[test]
fn the_number_of_an_address_is_a_word_and_an_offset_is_in_bytes() {
    let wrong = |value: u32, want: Ty, got: Ty| {
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(value),
                want: Want::Is(want),
                got,
            },
        )
    };
    clean(&around(
        "    v2 = address v1\n    v3 = offset v1, v2\n    v4 = expose v3\n    v5 = fromexposed v4\n",
    ));
    assert_eq!(
        one_around("    v2 = address v0\n"),
        wrong(0, Ty::Ptr, Ty::I64)
    );
    assert_eq!(
        one_around("    v2 = expose v0\n"),
        wrong(0, Ty::Ptr, Ty::I64)
    );
    assert_eq!(
        one_around("    v2 = offset v0, v0\n"),
        wrong(0, Ty::Ptr, Ty::I64)
    );
    assert_eq!(
        one_around("    v2 = offset v1, v1\n"),
        wrong(1, Ty::I64, Ty::Ptr)
    );
    assert_eq!(
        one_around("    v2 = fromexposed v1\n"),
        wrong(1, Ty::I64, Ty::Ptr)
    );
}

#[test]
fn a_number_of_eight_bits_and_a_byte_are_two_types() {
    let wrong = |inst: u32, value: u32, want: Ty, got: Ty| {
        at(
            Some(0),
            Some(0),
            Some(inst),
            RirErrorKind::WrongType {
                value: ValueId::new(value),
                want: Want::Is(want),
                got,
            },
        )
    };
    clean(&around(
        "    v2 = convert i64 to i8 v0\n    v3 = convert i8 to i64 v2\n    v4 = byteof v2\n    v5 = numberof v4\n    v6 = freeze v4\n    store v1, v6\n    v7 = load v1 : byte\n    v8 = load v1 : i8\n",
    ));
    assert_eq!(
        one_around("    v2 = convert i64 to i8 v1\n"),
        wrong(0, 1, Ty::I64, Ty::Ptr)
    );
    assert_eq!(
        one_around("    v2 = convert i8 to i64 v0\n"),
        wrong(0, 0, Ty::I8, Ty::I64)
    );
    assert_eq!(
        one_around("    v2 = byteof v0\n"),
        wrong(0, 0, Ty::I8, Ty::I64)
    );
    // A number is no byte and a byte is no number: each is turned into the
    // other by its own instruction.
    assert_eq!(
        one_around("    v2 = convert i64 to i8 v0\n    v3 = numberof v2\n"),
        wrong(1, 2, Ty::Byte, Ty::I8)
    );
    assert_eq!(
        one_around("    v2 = convert i64 to i8 v0\n    v3 = freeze v2\n"),
        wrong(1, 2, Ty::Byte, Ty::I8)
    );
    assert_eq!(
        one_around(
            "    v2 = convert i64 to i8 v0\n    v3 = byteof v2\n    v4 = convert i8 to i64 v3\n"
        ),
        wrong(2, 3, Ty::I8, Ty::Byte)
    );
    // Nothing computes with either.
    assert_eq!(
        one_around("    v2 = convert i64 to i8 v0\n    v3 = int add i64 v0, v2\n"),
        wrong(1, 2, Ty::I64, Ty::I8)
    );
}

#[test]
fn an_integer_of_any_width_and_a_byte_cross_to_c() {
    let text = "variant Small { number(i8); none; }
layout Raw = struct { i64, [byte; 8], i16, i32 }
symbol putc(i8) -> signed i8
symbol peek(ptr) -> byte
symbol fill(Raw, signed i16, i32)
symbol small() -> Small
symbol fine(ptr, i64) -> int
";
    assert_eq!(errors(text), Vec::new());
    // A signed integer of C is an integer, and the value given for it is of
    // its width.
    let mut program = Program::new();
    program.symbols.push(Symbol {
        name: "f".to_string(),
        params: vec![CType::Signed(Ty::Ptr)],
        variadic: false,
        result: None,
    });
    let found = match verify(&program) {
        Ok(()) => Vec::new(),
        Err(found) => found,
    };
    assert_eq!(
        found,
        vec![at(None, None, None, RirErrorKind::NotAnInteger(Ty::Ptr))]
    );
    let text = "symbol take(signed i16)

function f(v0: i16, v1: i32) -> () {
b0(v0: i16, v1: i32):
    callsymbol take(v0)
    callsymbol take(v1)
    return
}
";
    assert_eq!(
        errors(text),
        vec![at(
            Some(0),
            Some(0),
            Some(1),
            RirErrorKind::WrongType {
                value: ValueId::new(1),
                want: Want::Is(Ty::I16),
                got: Ty::I32,
            },
        )]
    );
}

/// A function of these instructions, with the functions a thread may and
/// may not run.
fn threads(insts: &str) -> String {
    format!(
        "function f(v0: ptr, v1: i64) -> () {{
b0(v0: ptr, v1: i64):
{insts}    return
}}

function worker(v0: ptr) -> () {{
b0(v0: ptr):
    return
}}

function gives(v0: ptr) -> (ptr) {{
b0(v0: ptr):
    return v0
}}

function takes_a_word(v0: i64) -> () {{
b0(v0: i64):
    return
}}

function turns(v0: ptr) -> () cycle 0 {{
b0(v0: ptr):
    tailcall turns(v0)
}}
"
    )
}

#[test]
fn a_thread_runs_a_function_that_takes_one_address_and_gives_nothing_back() {
    clean(&threads(
        "    v2 = threadcreate v0, worker, v0\n    threadjoin v2\n",
    ));
    for (entry, id) in [("gives", 2), ("takes_a_word", 3)] {
        assert_eq!(
            one(&threads(&format!(
                "    v2 = threadcreate v0, {entry}, v0\n"
            ))),
            at(
                Some(0),
                Some(0),
                Some(0),
                RirErrorKind::NotAThreadEntry(FuncId::new(id))
            ),
            "{entry}"
        );
    }
    // C calls the entry through the plain convention, as a code address is
    // called.
    assert_eq!(
        one(&threads("    v2 = threadcreate v0, turns, v0\n")),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::CodeInACycle(FuncId::new(4))
        )
    );
}

#[test]
fn a_thread_is_made_on_two_addresses_and_joined_by_its_word() {
    let wrong = |value: u32, want: Ty, got: Ty| {
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(value),
                want: Want::Is(want),
                got,
            },
        )
    };
    assert_eq!(
        one(&threads("    v2 = threadcreate v1, worker, v0\n")),
        wrong(1, Ty::Ptr, Ty::I64)
    );
    assert_eq!(
        one(&threads("    v2 = threadcreate v0, worker, v1\n")),
        wrong(1, Ty::Ptr, Ty::I64)
    );
    assert_eq!(
        one(&threads("    threadjoin v0\n")),
        wrong(0, Ty::I64, Ty::Ptr)
    );
}

#[test]
fn a_checked_operation_names_an_option() {
    assert_eq!(
        one_around("    v2 = checked add i64 v0, v0 : Decision\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::NotAnOptionOf {
                variant: VariantId::new(0),
                ty: Ty::I64,
            }
        )
    );
    assert_eq!(
        one_around("    v2 = checked mul i64 v0, v0 : Decision\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::NotAnOptionOf {
                variant: VariantId::new(0),
                ty: Ty::I64,
            }
        )
    );
    // Exactly two constructors, as a comparison wants exactly two.
    assert_eq!(
        one_around("    v2 = checked add i64 v0, v0 : Option3\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::NotAnOptionOf {
                variant: VariantId::new(2),
                ty: Ty::I64,
            }
        )
    );
    clean(&around("    v2 = checked add i64 v0, v0 : OptionI64\n"));
}

#[test]
fn a_comparison_names_a_decision() {
    assert_eq!(
        one_around("    v2 = compare ult i64 v0, v0 : OptionI64\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::NotADecision(VariantId::new(1))
        )
    );
    assert_eq!(
        one_around("    v2 = equal v1, v1 : OptionI64\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::NotADecision(VariantId::new(1))
        )
    );
}

#[test]
fn less_is_on_two_machine_words() {
    // Both operands are wrong, and both are reported.
    let found = errors(&around("    v2 = compare ult i64 v1, v1 : Decision\n"));
    let want = at(
        Some(0),
        Some(0),
        Some(0),
        RirErrorKind::WrongType {
            value: ValueId::new(1),
            want: Want::Is(Ty::I64),
            got: Ty::Ptr,
        },
    );
    assert_eq!(found, vec![want, want], "{}", shown(&found));
}

#[test]
fn equal_is_on_two_addresses() {
    assert_eq!(
        one_around("    v2 = equal v1, v0 : Decision\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(0),
                want: Want::Is(Ty::Ptr),
                got: Ty::I64,
            }
        )
    );
    clean(&around("    v2 = compare eq i64 v0, v0 : Decision\n"));
    clean(&around("    v2 = equal v1, v1 : Decision\n"));
}

#[test]
fn equal_is_on_no_variant() {
    let found = errors(&around(
        "    v2 = compare ult i64 v0, v0 : Decision\n    v3 = equal v2, v2 : Decision\n",
    ));
    // Both operands are addresses.
    let want = at(
        Some(0),
        Some(0),
        Some(1),
        RirErrorKind::WrongType {
            value: ValueId::new(2),
            want: Want::Is(Ty::Ptr),
            got: Ty::Variant(VariantId::new(0)),
        },
    );
    assert_eq!(found, vec![want, want], "{}", shown(&found));
}

#[test]
fn make_takes_the_fields_of_its_constructor() {
    assert_eq!(
        one_around("    v2 = make OptionI64.some()\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongCount {
                of: Count::CtorFields,
                want: 1,
                got: 0,
            }
        )
    );
    assert_eq!(
        one_around("    v2 = make OptionI64.some(v1)\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(1),
                want: Want::Is(Ty::I64),
                got: Ty::Ptr,
            }
        )
    );
}

#[test]
fn fieldaddr_names_a_field_of_a_struct() {
    assert_eq!(
        one_around("    v2 = fieldaddr v1, Node, 2\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::UnknownField {
                layout: LayoutId::new(0),
                field: 2,
            }
        )
    );
    assert_eq!(
        one_around("    v2 = fieldaddr v0, Node, 0\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(0),
                want: Want::Is(Ty::Ptr),
                got: Ty::I64,
            }
        )
    );
}

#[test]
fn elemaddr_takes_an_address_and_a_machine_word() {
    assert_eq!(
        one_around("    v2 = elemaddr v1, i64, v1\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(1),
                want: Want::Is(Ty::I64),
                got: Ty::Ptr,
            }
        )
    );
    clean(&around("    v2 = elemaddr inbounds v1, Node, v0\n"));
}

#[test]
fn a_load_and_a_store_go_through_an_address() {
    assert_eq!(
        one_around("    v2 = load v0 : i64\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(0),
                want: Want::Is(Ty::Ptr),
                got: Ty::I64,
            }
        )
    );
    assert_eq!(
        one_around("    store v0, v0\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(0),
                want: Want::Is(Ty::Ptr),
                got: Ty::I64,
            }
        )
    );
    // What is stored is any leaf.
    clean(&around("    store v1, v1\n"));
}

#[test]
fn a_call_takes_what_its_callee_takes() {
    let text = "function f() -> () {
b0():
    call g()
    return
}

function g(v0: i64) -> () {
b0(v0: i64):
    return
}
";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongCount {
                of: Count::Arguments,
                want: 1,
                got: 0,
            }
        )
    );
}

#[test]
fn a_call_takes_the_types_its_callee_takes() {
    let text = "function f(v0: ptr) -> () {
b0(v0: ptr):
    call g(v0)
    return
}

function g(v0: i64) -> () {
b0(v0: i64):
    return
}
";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(0),
                want: Want::Is(Ty::I64),
                got: Ty::Ptr,
            }
        )
    );
}

#[test]
fn a_call_through_an_address_goes_through_a_code_value() {
    assert_eq!(
        one_around("    v2 = callcode v1() : () -> (i64)\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(1),
                want: Want::Is(Ty::Code),
                got: Ty::Ptr,
            }
        )
    );
}

#[test]
fn a_call_through_an_address_takes_what_it_says_it_takes() {
    let insts = "    v2 = code f\n    v3 = callcode v2(v1) : (i64) -> (i64)\n";
    assert_eq!(
        one_around(insts),
        at(
            Some(0),
            Some(0),
            Some(1),
            RirErrorKind::WrongType {
                value: ValueId::new(1),
                want: Want::Is(Ty::I64),
                got: Ty::Ptr,
            }
        )
    );
    clean(&around(
        "    v2 = code f\n    v3 = callcode v2(v0) : (i64) -> (i64)\n",
    ));
}

#[test]
fn a_symbol_takes_what_its_c_types_say() {
    assert_eq!(
        one_around("    v2 = callsymbol puts()\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongCount {
                of: Count::Arguments,
                want: 1,
                got: 0,
            }
        )
    );
    assert_eq!(
        one_around("    v2 = callsymbol puts(v0)\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(0),
                want: Want::Is(Ty::Ptr),
                got: Ty::I64,
            }
        )
    );
}

#[test]
fn a_struct_that_crosses_to_c_is_built_from_the_leaves_of_its_layout() {
    assert_eq!(
        one_around("    callsymbol take(Node{v0})\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongCount {
                of: Count::StructLeaves,
                want: 2,
                got: 1,
            }
        )
    );
    // The leaves of `Node` are an `i64` and a `ptr`, in that order, so a pair
    // the other way round is wrong twice.
    let found = errors(&around("    callsymbol take(Node{v1, v0})\n"));
    assert_eq!(
        found,
        vec![
            at(
                Some(0),
                Some(0),
                Some(0),
                RirErrorKind::WrongType {
                    value: ValueId::new(1),
                    want: Want::Is(Ty::I64),
                    got: Ty::Ptr,
                }
            ),
            at(
                Some(0),
                Some(0),
                Some(0),
                RirErrorKind::WrongType {
                    value: ValueId::new(0),
                    want: Want::Is(Ty::Ptr),
                    got: Ty::I64,
                }
            ),
        ],
        "{}",
        shown(&found)
    );
    clean(&around("    callsymbol take(Node{v0, v1})\n"));
}

#[test]
fn a_leaf_where_a_struct_crosses_to_c_is_refused() {
    assert_eq!(
        one_around("    callsymbol take(v1)\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongCArg { param: 0 }
        )
    );
    assert_eq!(
        one_around("    v2 = callsymbol puts(Node{v0, v1})\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongCArg { param: 0 }
        )
    );
}

#[test]
fn every_kind_of_argument_meets_every_kind_of_c_type() {
    let wrong_kind = at(
        Some(0),
        Some(0),
        Some(0),
        RirErrorKind::WrongCArg { param: 0 },
    );
    // A leaf against a leaf is a value of that very type.
    clean(&around("    v2 = callsymbol puts(v1)\n"));
    assert_eq!(
        one_around("    v2 = callsymbol puts(v0)\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(0),
                want: Want::Is(Ty::Ptr),
                got: Ty::I64,
            }
        )
    );
    // A leaf against C's `int` is an `i64`, which the emitter truncates.
    clean(&around("    v2 = callsymbol putchar(v0)\n"));
    assert_eq!(
        one_around("    v2 = callsymbol putchar(v1)\n"),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongType {
                value: ValueId::new(1),
                want: Want::Is(Ty::I64),
                got: Ty::Ptr,
            }
        )
    );
    // A leaf against a struct is the wrong kind.
    assert_eq!(one_around("    callsymbol take(v0)\n"), wrong_kind);
    // A struct against its own layout holds the leaves of that layout.
    clean(&around("    callsymbol take(Node{v0, v1})\n"));
    // A struct against another layout, against a leaf, and against an `int`
    // are all the wrong kind.
    assert_eq!(
        one_around("    callsymbol take(Pair{v0, v0})\n"),
        wrong_kind
    );
    assert_eq!(
        one_around("    v2 = callsymbol puts(Node{v0, v1})\n"),
        wrong_kind
    );
    assert_eq!(
        one_around("    v2 = callsymbol putchar(Node{v0, v1})\n"),
        wrong_kind
    );
}

#[test]
fn a_struct_argument_of_a_layout_the_program_does_not_have_is_reported() {
    // The symbol's own C type is reported once for the program and once for
    // the argument that crosses as it.
    let mut built = with_insts(
        Vec::new(),
        vec![Inst {
            results: Vec::new(),
            op: Op::CallSymbol {
                symbol: SymbolId::new(0),
                args: vec![CArg::Struct(LayoutId::new(0), Vec::new())],
            },
        }],
        End::Return(Vec::new()),
    );
    built.symbols.push(Symbol {
        name: "take".to_string(),
        params: vec![CType::Struct(LayoutId::new(0))],
        variadic: false,
        result: None,
    });
    let found = match verify(&built) {
        Ok(()) => Vec::new(),
        Err(found) => found,
    };
    assert_eq!(
        found,
        vec![
            at(
                None,
                None,
                None,
                RirErrorKind::UnknownLayout(LayoutId::new(0))
            ),
            at(
                Some(0),
                Some(0),
                Some(0),
                RirErrorKind::UnknownLayout(LayoutId::new(0))
            ),
        ],
        "{}",
        shown(&found)
    );
}

// ---- how a block ends -----------------------------------------------------

#[test]
fn a_jump_gives_a_block_what_it_takes() {
    let text =
        "function f(v0: i64) -> () {\nb0(v0: i64):\n    jump b1()\nb1(v1: i64):\n    return\n}\n";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::WrongCount {
                of: Count::BlockArguments,
                want: 1,
                got: 0,
            }
        )
    );
}

#[test]
fn a_jump_gives_a_block_the_types_it_takes() {
    let text =
        "function f(v0: ptr) -> () {\nb0(v0: ptr):\n    jump b1(v0)\nb1(v1: i64):\n    return\n}\n";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::WrongType {
                value: ValueId::new(0),
                want: Want::Is(Ty::I64),
                got: Ty::Ptr,
            }
        )
    );
}

#[test]
fn nothing_goes_back_to_the_entry_block() {
    // A loop is a block below the entry, so that the entry keeps no
    // predecessor: LLVM's entry block may have none.
    let text = "function f(v0: i64) -> () {\nb0(v0: i64):\n    jump b0(v0)\n}\n";
    assert_eq!(
        one(text),
        at(Some(0), Some(0), None, RirErrorKind::JumpToTheEntry)
    );
    let text =
        "function f(v0: i64) -> () {\nb0(v0: i64):\n    jump b1()\nb1():\n    jump b0(v0)\n}\n";
    assert_eq!(
        one(text),
        at(Some(0), Some(1), None, RirErrorKind::JumpToTheEntry)
    );
}

#[test]
fn no_arm_of_a_switch_goes_to_the_entry_block() {
    // The entry takes nothing, so that the arm that goes to it is wrong in
    // this one way alone.
    let text = "variant Decision { yes; no; }

function f() -> () {
b0():
    v0 = const 1
    v1 = compare ult i64 v0, v0 : Decision
    switch v1 { yes => b0, no => b1 }
b1():
    return
}
";
    assert_eq!(
        one(text),
        at(Some(0), Some(0), None, RirErrorKind::JumpToTheEntry)
    );
}

#[test]
fn the_address_of_a_function_of_a_cycle_is_not_taken() {
    let text = "function f() -> () {
b0():
    v0 = code g
    return
}

function g(v0: i64) -> (i64) cycle 0 {
b0(v0: i64):
    return v0
}
";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::CodeInACycle(FuncId::new(1))
        )
    );
    clean(&text.replace(" cycle 0 {", " {"));
}

#[test]
fn a_switch_is_on_a_variant() {
    let text = "function f(v0: i64) -> () {\nb0(v0: i64):\n    switch v0 { 0 => b1 }\nb1():\n    return\n}\n";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::WrongType {
                value: ValueId::new(0),
                want: Want::SomeVariant,
                got: Ty::I64,
            }
        )
    );
}

#[test]
fn a_switch_names_a_constructor_its_variant_has() {
    let text = "variant Decision { yes; no; }\n\nfunction f(v0: i64) -> () {\nb0(v0: i64):\n    v1 = compare ult i64 v0, v0 : Decision\n    switch v1 { 0 => b1, 4 => b1 }\nb1():\n    return\n}\n";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::UnknownCtor {
                variant: VariantId::new(0),
                ctor: 4,
            }
        )
    );
}

#[test]
fn a_switch_names_a_constructor_at_most_once() {
    let text = "variant Decision { yes; no; }\n\nfunction f(v0: i64) -> () {\nb0(v0: i64):\n    v1 = compare ult i64 v0, v0 : Decision\n    switch v1 { yes => b1, yes => b1 }\nb1():\n    return\n}\n";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::CtorTwice {
                variant: VariantId::new(0),
                ctor: 0,
            }
        )
    );
}

#[test]
fn the_block_of_an_arm_takes_the_fields_of_its_constructor() {
    let text = "variant OptionI64 { some(i64); none; }

function f(v0: i64) -> () {
b0(v0: i64):
    v1 = make OptionI64.some(v0)
    switch v1 { some => b1, none => b2 }
b1():
    return
b2():
    return
}
";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::WrongCount {
                of: Count::BlockArguments,
                want: 1,
                got: 0,
            }
        )
    );
}

#[test]
fn the_block_of_an_arm_takes_the_types_of_its_constructor() {
    let text = "variant OptionI64 { some(i64); none; }

function f(v0: i64) -> () {
b0(v0: i64):
    v1 = make OptionI64.some(v0)
    switch v1 { some => b1, none => b2 }
b1(v2: ptr):
    return
b2():
    return
}
";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::WrongType {
                value: ValueId::new(2),
                want: Want::Is(Ty::I64),
                got: Ty::Ptr,
            }
        )
    );
}

#[test]
fn a_return_gives_back_what_the_function_says() {
    let text = "function f(v0: i64) -> (i64) {\nb0(v0: i64):\n    return\n}\n";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::WrongCount {
                of: Count::ReturnValues,
                want: 1,
                got: 0,
            }
        )
    );
    let text = "function f(v0: ptr) -> (i64) {\nb0(v0: ptr):\n    return v0\n}\n";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::WrongType {
                value: ValueId::new(0),
                want: Want::Is(Ty::I64),
                got: Ty::Ptr,
            }
        )
    );
}

#[test]
fn a_tailcall_goes_to_a_function_with_the_same_results() {
    let text = "function f(v0: i64) -> (i64) cycle 0 {
b0(v0: i64):
    tailcall g(v0)
}

function g(v0: i64) -> (ptr) cycle 0 {
b0(v0: i64):
    v1 = null
    return v1
}
";
    assert_eq!(
        one(text),
        at(Some(0), Some(0), None, RirErrorKind::TailCallResults)
    );
}

#[test]
fn a_tailcall_and_its_function_are_in_one_cycle() {
    let text = "function f(v0: i64) -> (i64) {
b0(v0: i64):
    tailcall g(v0)
}

function g(v0: i64) -> (i64) cycle 0 {
b0(v0: i64):
    return v0
}
";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::TailCallCycle {
                here: None,
                there: Some(0),
            }
        )
    );
}

#[test]
fn a_tailcall_between_two_cycles_is_refused() {
    let text = "function f(v0: i64) -> (i64) cycle 1 {
b0(v0: i64):
    tailcall g(v0)
}

function g(v0: i64) -> (i64) cycle 0 {
b0(v0: i64):
    return v0
}
";
    assert_eq!(
        one(text),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::TailCallCycle {
                here: Some(1),
                there: Some(0),
            }
        )
    );
}

#[test]
fn a_tailcall_inside_one_cycle_is_clean() {
    clean(
        "function f(v0: i64) -> (i64) cycle 0 {
b0(v0: i64):
    tailcall g(v0)
}

function g(v0: i64) -> (i64) cycle 0 {
b0(v0: i64):
    tailcall f(v0)
}
",
    );
}

// ---- ids that nothing defines ---------------------------------------------

#[test]
fn a_value_the_function_does_not_define_is_reported() {
    let built = with_insts(
        Vec::new(),
        vec![Inst {
            results: vec![ValueId::new(1)],
            op: Op::Load {
                from: ValueId::new(0),
                ty: Ty::I64,
                volatile: false,
                unaligned: false,
            },
        }],
        End::Return(Vec::new()),
    );
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::UnknownValue(ValueId::new(0))
        )
    );
}

#[test]
fn a_function_the_program_does_not_have_is_reported() {
    let built = with_insts(
        Vec::new(),
        vec![Inst {
            results: Vec::new(),
            op: Op::Call {
                func: FuncId::new(3),
                args: Vec::new(),
            },
        }],
        End::Return(Vec::new()),
    );
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::UnknownFunction(FuncId::new(3))
        )
    );
}

#[test]
fn a_block_the_function_does_not_have_is_reported() {
    let built = with_insts(
        Vec::new(),
        Vec::new(),
        End::Jump {
            to: BlockId::new(5),
            args: Vec::new(),
        },
    );
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            Some(0),
            None,
            RirErrorKind::UnknownBlock(BlockId::new(5))
        )
    );
}

#[test]
fn a_variant_the_program_does_not_have_is_reported() {
    let built = with_insts(
        Vec::new(),
        vec![Inst {
            results: vec![ValueId::new(0)],
            op: Op::Make {
                variant: VariantId::new(0),
                ctor: 0,
                fields: Vec::new(),
            },
        }],
        End::Return(Vec::new()),
    );
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::UnknownVariant(VariantId::new(0))
        )
    );
}

#[test]
fn a_constructor_the_variant_does_not_have_is_reported() {
    let text = "variant Decision { yes; no; }\n";
    let mut built = program(text);
    built.functions.push(Function {
        name: "f".to_string(),
        results: Vec::new(),
        blocks: vec![Block {
            params: Vec::new(),
            insts: vec![Inst {
                results: vec![ValueId::new(0)],
                op: Op::Make {
                    variant: VariantId::new(0),
                    ctor: 7,
                    fields: Vec::new(),
                },
            }],
            end: End::Return(Vec::new()),
        }],
        cycle: None,
        facts: FunctionFacts::default(),
    });
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::UnknownCtor {
                variant: VariantId::new(0),
                ctor: 7,
            }
        )
    );
}

#[test]
fn a_layout_the_program_does_not_have_is_reported() {
    let built = with_insts(
        Vec::new(),
        vec![Inst {
            results: vec![ValueId::new(0)],
            op: Op::SizeOf(Lay::Struct(LayoutId::new(2))),
        }],
        End::Return(Vec::new()),
    );
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::UnknownLayout(LayoutId::new(2))
        )
    );
}

#[test]
fn a_symbol_the_program_does_not_have_is_reported() {
    let built = with_insts(
        Vec::new(),
        vec![Inst {
            results: Vec::new(),
            op: Op::CallSymbol {
                symbol: SymbolId::new(0),
                args: Vec::new(),
            },
        }],
        End::Return(Vec::new()),
    );
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::UnknownSymbol(SymbolId::new(0))
        )
    );
}

#[test]
fn a_declared_value_the_program_does_not_have_is_reported() {
    let built = with_insts(
        Vec::new(),
        vec![Inst {
            results: vec![ValueId::new(0)],
            op: Op::ConstDeclared(DeclaredId::new(1)),
        }],
        End::Return(Vec::new()),
    );
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::UnknownDeclared(DeclaredId::new(1))
        )
    );
}

#[test]
fn a_string_the_program_does_not_have_is_reported() {
    let built = with_insts(
        Vec::new(),
        vec![Inst {
            results: vec![ValueId::new(0)],
            op: Op::ConstString(StringId::new(1)),
        }],
        End::Return(Vec::new()),
    );
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::UnknownString(StringId::new(1))
        )
    );
}

#[test]
fn a_value_is_defined_once() {
    let built = with_insts(
        Vec::new(),
        vec![
            Inst {
                results: vec![ValueId::new(0)],
                op: Op::ConstI64(1),
            },
            Inst {
                results: vec![ValueId::new(0)],
                op: Op::ConstI64(2),
            },
        ],
        End::Return(Vec::new()),
    );
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            Some(0),
            Some(1),
            RirErrorKind::ValueDefinedTwice(ValueId::new(0))
        )
    );
}

#[test]
fn an_instruction_defines_as_many_values_as_it_gives() {
    let built = with_insts(
        Vec::new(),
        vec![Inst {
            results: vec![ValueId::new(0), ValueId::new(1)],
            op: Op::ConstI64(1),
        }],
        End::Return(Vec::new()),
    );
    assert_eq!(
        one_of(&built),
        at(
            Some(0),
            Some(0),
            Some(0),
            RirErrorKind::WrongCount {
                of: Count::Results,
                want: 1,
                got: 2,
            }
        )
    );
}

// ---- everything at once ---------------------------------------------------

#[test]
fn every_error_comes_out_in_the_order_of_the_program() {
    let text = "function f(v0: i64) -> (i64) {
b0(v0: i64):
    v1 = const i8 300
    v2 = load v0 : i64
    return v0, v0
b1():
    return v0
}

function g() -> () {
b0():
    v0 = null
    store v0, v0
    return v0
}
";
    // A variant of one constructor cannot be written in the text form, so the
    // program's own error is put in by hand, ahead of the functions.
    let mut built = program(text);
    built.variants = one_ctor().variants;
    let found = match verify(&built) {
        Ok(()) => Vec::new(),
        Err(found) => found,
    };
    assert_eq!(
        found,
        vec![
            at(
                None,
                None,
                None,
                RirErrorKind::TooFewCtors(VariantId::new(0))
            ),
            at(
                Some(0),
                Some(0),
                Some(0),
                RirErrorKind::ConstTooWide {
                    ty: Ty::I8,
                    bits: 300,
                }
            ),
            at(
                Some(0),
                Some(0),
                Some(1),
                RirErrorKind::WrongType {
                    value: ValueId::new(0),
                    want: Want::Is(Ty::Ptr),
                    got: Ty::I64,
                }
            ),
            at(
                Some(0),
                Some(0),
                None,
                RirErrorKind::WrongCount {
                    of: Count::ReturnValues,
                    want: 1,
                    got: 2,
                }
            ),
            at(Some(0), Some(1), None, RirErrorKind::BlockNotReachable),
            at(
                Some(1),
                Some(0),
                None,
                RirErrorKind::WrongCount {
                    of: Count::ReturnValues,
                    want: 0,
                    got: 1,
                }
            ),
        ],
        "{}",
        shown(&found)
    );
}

#[test]
fn an_error_says_where_it_is_and_what_is_wrong() {
    let error = at(
        Some(2),
        Some(3),
        Some(4),
        RirErrorKind::ConstTooWide {
            ty: Ty::I8,
            bits: 700,
        },
    );
    let text = error.to_string();
    assert!(text.contains("function 2"), "{text}");
    assert!(text.contains("b3"), "{text}");
    assert!(text.contains("instruction 4"), "{text}");
    assert!(text.contains("700"), "{text}");
    let value = at(
        None,
        Some(1),
        None,
        RirErrorKind::ValueOutOfScope {
            value: ValueId::new(12),
            defined: BlockId::new(5),
        },
    );
    let text = value.to_string();
    assert!(text.starts_with("in b1: "), "{text}");
    assert!(text.contains("v12"), "{text}");
    assert!(text.contains("b5"), "{text}");
}

/// A program with a name for everything an error can hold.
const NAMED: &str = "variant OptionI64 { some(i64); none; }
layout Node = struct { i64, ptr }
symbol puts(ptr) -> int

function search(v0: i64) -> () {
b0(v0: i64):
    return
}
";

#[test]
fn describe_writes_the_same_sentence_with_the_names_of_the_program() {
    let named = program(NAMED);
    let cases: Vec<(RirErrorKind, &str, &str)> = vec![
        (
            RirErrorKind::CodeInACycle(FuncId::new(0)),
            "function 0",
            "function search",
        ),
        (
            RirErrorKind::TooFewCtors(VariantId::new(0)),
            "the variant 0",
            "the variant OptionI64",
        ),
        (
            RirErrorKind::UnknownCtor {
                variant: VariantId::new(0),
                ctor: 1,
            },
            "no constructor 1",
            "no constructor none",
        ),
        (
            RirErrorKind::UnknownField {
                layout: LayoutId::new(0),
                field: 9,
            },
            "the layout 0",
            "the layout Node",
        ),
        (
            RirErrorKind::UnknownSymbol(SymbolId::new(0)),
            "no symbol 0",
            "no symbol puts",
        ),
        (
            RirErrorKind::WrongType {
                value: ValueId::new(3),
                want: Want::Is(Ty::Variant(VariantId::new(0))),
                got: Ty::I64,
            },
            "the variant 0",
            "the variant OptionI64",
        ),
    ];
    for (kind, plain, named_text) in cases {
        let error = at(Some(0), Some(1), Some(2), kind);
        let bare = error.to_string();
        let told = error.describe(&named);
        assert!(bare.contains(plain), "{bare}");
        assert!(told.contains(named_text), "{told}");
        assert!(
            told.starts_with("in function search, b1, instruction 2: "),
            "{told}"
        );
    }
}

#[test]
fn describe_writes_an_id_the_program_does_not_have_with_a_question_mark() {
    let named = program(NAMED);
    let error = at(
        None,
        None,
        None,
        RirErrorKind::UnknownFunction(FuncId::new(7)),
    );
    assert_eq!(error.to_string(), "the program has no function 7");
    assert_eq!(error.describe(&named), "the program has no function ?7");
}

// ---- arrays, the stack and the niche --------------------------------------

/// The head of every program of the stack below.
const STACK_HEAD: &str = "variant Decision { yes; no; }\nvariant niche Link { next(ptr); end; }\n";

/// A program of the stack: the head, then the function.
fn stack_program(body: &str) -> String {
    format!("{STACK_HEAD}{body}")
}

/// The kind of the one error of a program of the stack.
fn stack_error(body: &str) -> RirErrorKind {
    one(&stack_program(body)).kind
}

#[test]
fn an_array_on_the_stack_may_be_used_in_every_block_its_block_dominates() {
    clean(&stack_program(
        "function f(v0: i64) -> (i64) {
b0(v0: i64):
    v1 = alloca i64, v0
    v2 = const 0
    v3 = elemaddr inbounds v1, i64, v2
    v4 = compare ult i64 v2, v0 : Decision
    switch v4 { yes => b1, no => b2 }
b1():
    store v3, v0
    jump b3(v3)
b2():
    jump b3(v1)
b3(v5: ptr):
    v6 = load v5 : i64
    v7 = make Link.next(v5)
    call g(v5)
    return v6
}

function g(v0: ptr) -> () {
b0(v0: ptr):
    return
}
",
    ));
}

#[test]
fn the_address_of_an_array_on_the_stack_is_returned() {
    // An address may outlive its cell: the access to the array died with
    // its block, so nothing loads or stores through it (`lang.md` 4.2).
    clean(&stack_program(
        "function f(v0: i64) -> (ptr) {
b0(v0: i64):
    v1 = alloca i64, v0
    v2 = const 1
    v3 = elemaddr v1, i64, v2
    return v3
}
",
    ));
}

#[test]
fn the_address_of_an_array_on_the_stack_is_handed_to_a_tail_call_in_a_variant_too() {
    clean(&stack_program(
        "function f(v0: i64) -> () cycle 0 {
b0(v0: i64):
    v1 = alloca i64, v0
    v2 = make Link.next(v1)
    tailcall g(v2)
}

function g(v0: Link) -> () cycle 0 {
b0(v0: Link):
    return
}
",
    ));
}

#[test]
fn the_address_of_an_array_on_the_stack_is_written_to_memory_and_written_to() {
    clean(&stack_program(
        "function f(v0: i64, v1: ptr) -> () {
b0(v0: i64, v1: ptr):
    v2 = alloca ptr, v0
    store v2, v1
    store v1, v2
    return
}
",
    ));
}

#[test]
fn the_address_of_an_array_on_the_stack_goes_back_to_the_head_of_its_loop() {
    // The jump back restores the stack, so what it carries points at
    // nothing, and it is a word all the same.
    clean(&stack_program(
        "function f(v0: i64, v1: ptr) -> () {
b0(v0: i64, v1: ptr):
    jump b1(v1)
b1(v2: ptr):
    v3 = alloca i64, v0
    v4 = compare ult i64 v0, v0 : Decision
    switch v4 { yes => b2, no => b3 }
b2():
    jump b1(v3)
b3():
    return
}
",
    ));
}

#[test]
fn the_address_of_an_array_on_the_stack_reaches_a_join_its_block_does_not_dominate() {
    clean(&stack_program(
        "function f(v0: i64, v1: ptr) -> () {
b0(v0: i64, v1: ptr):
    v2 = compare ult i64 v0, v0 : Decision
    switch v2 { yes => b1, no => b2 }
b1():
    v3 = alloca i64, v0
    v4 = make Link.next(v3)
    jump b3(v4)
b2():
    v5 = make Link.end()
    jump b3(v5)
b3(v6: Link):
    switch v6 { next => b4, end => b5 }
b4(v7: ptr):
    return
b5():
    return
}
",
    ));
}

#[test]
fn the_field_of_an_arm_on_a_variant_that_holds_the_array_goes_past_its_blocks() {
    // `b5` is reached from the head of the loop too, so the arm that goes
    // there carries the address past the restore.
    clean(&stack_program(
        "function f(v0: i64) -> () {
b0(v0: i64):
    jump b1()
b1():
    v1 = compare ult i64 v0, v0 : Decision
    switch v1 { yes => b2, no => b4 }
b2():
    v2 = alloca i64, v0
    v3 = make Link.next(v2)
    switch v3 { next => b5, end => b3 }
b3():
    jump b1()
b4():
    v4 = null
    jump b5(v4)
b5(v5: ptr):
    return
}
",
    ));
}

#[test]
fn a_slot_lives_for_the_call_and_goes_anywhere_inside_it() {
    clean(&stack_program(
        "function f(v0: i64) -> () {
b0(v0: i64):
    jump b1(v0)
b1(v1: i64):
    v2 = slot [i64; 2]
    v3 = slot i64
    store v3, v2
    v4 = compare ult i64 v1, v0 : Decision
    switch v4 { yes => b2, no => b3 }
b2():
    jump b1(v1)
b3():
    return
}
",
    ));
}

#[test]
fn the_address_of_a_slot_is_returned_and_handed_to_a_tail_call() {
    // An address may outlive its cell: it is a word, and nothing loads or
    // stores through it once the slot is gone (`lang.md` 2.10).
    clean(&stack_program(
        "function f() -> (ptr) cycle 0 {
b0():
    v0 = slot i64
    v1 = fieldaddr v0, Pair, 0
    v2 = null
    v3 = equal v2, v2 : Decision
    switch v3 { yes => b1, no => b2 }
b1():
    return v1
b2():
    tailcall g(v0)
}

function g(v0: ptr) -> (ptr) cycle 0 {
b0(v0: ptr):
    return v0
}
layout Pair = struct { i64, i64 }
",
    ));
}

/// A function that gives back the address it takes.
const IDENTITY: &str = "function id(v0: ptr) -> (ptr) {
b0(v0: ptr):
    return v0
}
";

#[test]
fn the_address_of_an_array_on_the_stack_that_a_call_gives_back_is_returned() {
    // The callee may give back what it was given: through `id`, the address
    // of an array is still a word.
    clean(&stack_program(&format!(
        "{IDENTITY}function f() -> (ptr) {{
b0():
    v0 = const 4
    v1 = alloca i64, v0
    v2 = call id(v1)
    return v2
}}
"
    )));
    // And so is the address of a slot.
    clean(&stack_program(&format!(
        "{IDENTITY}function f() -> (ptr) {{
b0():
    v1 = slot i64
    v2 = call id(v1)
    return v2
}}
"
    )));
}

#[test]
fn an_address_of_the_stack_through_a_code_address_or_c_is_returned_too() {
    clean(&stack_program(
        "symbol keep(ptr) -> ptr
function f(v0: code, v4: i64) -> (ptr, Link) {
b0(v0: code, v4: i64):
    v1 = alloca i64, v4
    v2 = callcode v0(v1) : (ptr) -> (Link)
    v3 = callsymbol keep(v1)
    return v3, v2
}
",
    ));
}

#[test]
fn a_call_whose_arguments_hold_no_address_of_the_stack_gives_none() {
    // No argument is on the stack, and a number is no address even when the
    // arguments are.
    clean(&stack_program(&format!(
        "{IDENTITY}symbol count(ptr) -> i64
function f(v0: ptr) -> (ptr, i64) {{
b0(v0: ptr):
    v1 = call id(v0)
    v2 = null
    v3 = call id(v2)
    v4 = slot i64
    v5 = callsymbol count(v4)
    return v1, v5
}}
"
    )));
}

#[test]
fn an_address_read_back_from_an_array_on_the_stack_is_a_word() {
    // The address of a slot may be stored into an array on the stack; read
    // back, it is the slot's, which goes anywhere.
    clean(&stack_program(
        "function h(v0: i64) -> (ptr) {
b0(v0: i64):
    v1 = slot i64
    v2 = alloca ptr, v0
    store v2, v1
    v3 = load v2 : ptr
    return v3
}
",
    ));
}

#[test]
fn a_variant_read_through_the_stack_is_returned() {
    clean(&stack_program(
        "function h(v0: i64) -> (Link, Link) {
b0(v0: i64):
    v1 = slot Link
    v2 = make Link.next(v1)
    store v1, v2
    v3 = load v1 : Link
    v4 = alloca Link, v0
    store v4, v2
    v5 = load v4 : Link
    return v3, v5
}
",
    ));
    // A number read through the stack holds no address.
    clean(&stack_program(
        "function h(v0: i64) -> (i64) {
b0(v0: i64):
    v1 = alloca i64, v0
    store v1, v0
    v2 = load v1 : i64
    return v2
}
",
    ));
}

#[test]
fn the_address_of_a_slot_read_through_the_slot_is_returned() {
    clean(&stack_program(
        "function h() -> (ptr) {
b0():
    v1 = slot ptr
    store v1, v1
    v2 = load v1 : ptr
    return v2
}
",
    ));
    clean(&stack_program(
        "function h(v0: ptr) -> (i64, ptr) {
b0(v0: ptr):
    v1 = slot i64
    store v1, v1
    v2 = load v1 : i64
    v3 = load v0 : ptr
    return v2, v3
}
",
    ));
}

#[test]
fn an_array_on_the_stack_given_back_by_a_call_goes_back_to_its_loop() {
    clean(&stack_program(&format!(
        "{IDENTITY}function start() -> () {{
b0():
    v0 = const 4
    v9 = null
    jump b1(v9, v0)
b1(v1: ptr, v2: i64):
    v3 = alloca i64, v2
    v4 = call id(v3)
    v5 = const 0
    v6 = compare ult i64 v5, v2 : Decision
    switch v6 {{ yes => b2, no => b3 }}
b2():
    jump b1(v4, v5)
b3():
    v7 = load v1 : i64
    return
}}
"
    )));
}

/// A variant with an address in one constructor and a number in the other.
const EITHER: &str = "variant Either { addr(ptr); num(i64); }\n";

#[test]
fn the_arm_of_a_field_that_is_a_number_takes_no_address() {
    clean(&stack_program(&format!(
        "{EITHER}function f(v0: i64, v1: Either) -> (i64) {{
b0(v0: i64, v1: Either):
    v2 = alloca i64, v0
    v3 = make Either.addr(v2)
    jump b1(v3)
b1(v4: Either):
    switch v4 {{ addr => b2, num => b3 }}
b2(v5: ptr):
    v6 = load v5 : i64
    return v6
b3(v7: i64):
    return v7
}}
"
    )));
}

#[test]
fn the_arm_of_a_field_that_is_an_address_takes_it_anywhere() {
    clean(&stack_program(&format!(
        "{EITHER}function f(v0: i64) -> (ptr) {{
b0(v0: i64):
    v1 = alloca i64, v0
    v2 = make Either.addr(v1)
    switch v2 {{ addr => b1, num => b2 }}
b1(v3: ptr):
    return v3
b2(v4: i64):
    v5 = null
    return v5
}}
"
    )));
    // The arms of a `switch` that leaves the blocks of the `alloca`: the one
    // whose field is an address carries it past the restore.
    clean(&stack_program(&format!(
        "{EITHER}function f(v0: i64) -> (i64) {{
b0(v0: i64):
    jump b1()
b1():
    v1 = compare ult i64 v0, v0 : Decision
    switch v1 {{ yes => b2, no => b3 }}
b2():
    v2 = alloca i64, v0
    v3 = make Either.addr(v2)
    switch v3 {{ addr => b5, num => b6 }}
b3():
    v4 = null
    v7 = const 0
    v8 = compare ult i64 v0, v0 : Decision
    switch v8 {{ yes => b4, no => b7 }}
b4():
    jump b5(v4)
b5(v5: ptr):
    return v0
b6(v6: i64):
    return v6
b7():
    jump b6(v7)
}}
"
    )));
}

#[test]
fn the_count_of_an_alloca_is_a_word_and_its_layout_exists() {
    let found = errors(&stack_program(
        "function f(v0: ptr) -> () {
b0(v0: ptr):
    v1 = alloca i64, v0
    return
}
",
    ));
    assert!(
        matches!(
            found.first().map(|error| error.kind),
            Some(RirErrorKind::WrongType { .. })
        ),
        "{}",
        shown(&found)
    );
    let built = with_insts(
        Vec::new(),
        vec![Inst {
            results: vec![ValueId::new(0)],
            op: Op::Slot(Lay::array(Lay::Struct(LayoutId::new(4)), 3)),
        }],
        End::Return(Vec::new()),
    );
    assert_eq!(
        one_of(&built).kind,
        RirErrorKind::UnknownLayout(LayoutId::new(4))
    );
}

#[test]
fn a_struct_that_holds_itself_through_an_array_holds_itself() {
    let found = errors("layout A = struct { i64, [A; 2] }\n");
    assert_eq!(
        found.first().map(|error| error.kind),
        Some(RirErrorKind::LayoutHoldsItself(LayoutId::new(0))),
        "{}",
        shown(&found)
    );
}

#[test]
fn a_code_address_in_an_array_still_cannot_cross_to_c() {
    let found = errors("layout A = struct { [code; 2] }\nsymbol f(A)\n");
    assert!(
        matches!(
            found.first().map(|error| error.kind),
            Some(RirErrorKind::CodeCrossesToC { .. })
        ),
        "{}",
        shown(&found)
    );
}

#[test]
fn a_struct_of_too_many_leaves_crosses_to_c_only_through_a_block() {
    // A symbol may take and give back one: it crosses through memory.
    clean("layout Big = struct { [i64; 100000] }\nsymbol f(Big) -> Big\n");
    // Handed over from a block and taken back into one, it crosses.
    clean(
        "layout Big = struct { [i64; 100000] }
symbol f(Big) -> Big
function g() -> () {
b0():
    v0 = slot Big
    v1 = slot Big
    callsymbol f(at v0) into v1
    return
}
",
    );
    // Handed over as its leaves, it has too many, however they are nested:
    // the bound is 4096 leaves.
    let as_leaves = |layouts: &str| {
        format!(
            "{layouts}symbol f(Big)
function g() -> () {{
b0():
    v0 = const 0
    callsymbol f(Big{{v0}})
    return
}}
"
        )
    };
    let found = errors(&as_leaves("layout Big = struct { [i64; 100000] }\n"));
    assert_eq!(
        found.first().map(|error| error.kind),
        Some(RirErrorKind::TooManyLeaves(LayoutId::new(0))),
        "{}",
        shown(&found)
    );
    let found = errors(&as_leaves(
        "layout One = struct { i64 }\nlayout Big = struct { [[One; 64]; 64], ptr }\n",
    ));
    assert_eq!(
        found.first().map(|error| error.kind),
        Some(RirErrorKind::TooManyLeaves(LayoutId::new(1))),
        "{}",
        shown(&found)
    );
    // Taken back as its leaves, it has too many too. The text form cannot
    // count them, so the call is built here.
    let mut built = program("layout Big = struct { [i64; 100000] }\nsymbol give() -> Big\n");
    built.functions = with_insts(
        Vec::new(),
        vec![Inst {
            results: Vec::new(),
            op: Op::CallSymbol {
                symbol: SymbolId::new(0),
                args: Vec::new(),
            },
        }],
        End::Return(Vec::new()),
    )
    .functions;
    assert_eq!(
        one_of(&built).kind,
        RirErrorKind::TooManyLeaves(LayoutId::new(0))
    );
}

#[test]
fn a_block_crosses_only_where_the_c_type_crosses_through_memory() {
    let found = errors(
        "symbol f(i64) -> i64
function g() -> () {
b0():
    v0 = slot i64
    v1 = callsymbol f(at v0)
    return
}
",
    );
    assert_eq!(
        found.first().map(|error| error.kind),
        Some(RirErrorKind::WrongCArg { param: 0 }),
        "{}",
        shown(&found)
    );
    let found = errors(
        "symbol f() -> i64
function g() -> () {
b0():
    v0 = slot i64
    callsymbol f() into v0
    return
}
",
    );
    assert_eq!(
        found.first().map(|error| error.kind),
        Some(RirErrorKind::WrongCResult(SymbolId::new(0))),
        "{}",
        shown(&found)
    );
}

#[test]
fn the_error_of_a_struct_too_large_to_cross_reads_as_a_sentence() {
    let text = RirErrorKind::TooManyLeaves(LayoutId::new(0)).to_string();
    assert!(text.contains("4096"), "{text}");
}

#[test]
fn the_address_of_a_niche_is_not_made_from_null() {
    let kind = stack_error(
        "function f() -> (Link) {
b0():
    v0 = null
    v1 = make Link.next(v0)
    return v1
}
",
    );
    assert_eq!(kind, RirErrorKind::NullInNiche(VariantId::new(1)));
    assert!(kind.to_string().contains("made from null"), "{kind}");
    // An address the program does not know to be null is taken as it is.
    clean(&stack_program(
        "function f(v0: ptr) -> (Link) {
b0(v0: ptr):
    v1 = make Link.next(v0)
    return v1
}
",
    ));
}

// ---- constants in static data ------------------------------------------------

/// The head of every program of constants below.
const DATA_HEAD: &str = "variant niche Link { next(ptr); end; }
variant Shape { circle(i64); rect(i64, i64); }
layout Point = struct { i64, i64 }
layout Empty = struct { }
string s0 = \"text\"
";

/// A program of constants: the head, then the constants and the functions.
fn data_program(body: &str) -> String {
    format!("{DATA_HEAD}{body}")
}

/// The kind of the one error of a program of constants.
fn data_error(body: &str) -> RirErrorKind {
    one(&data_program(body)).kind
}

#[test]
fn a_constant_holds_one_value_for_each_leaf_of_its_layout() {
    clean(&data_program(
        "layout Row = struct { Point, [ptr; 2], Link, Shape, code, [Empty; 9] }
data d0: Point = { 3, 4 }
data d1: [Point; 2] = { 1, 2, 3, 4 }
data d2: Row = { 1, 2, data d0, string s0, Link.next(data d3), Shape.rect(5, 6), code f }
data d3: Link = { Link.end() }
data d4: [Empty; 100000] = { }
data d5: ptr = { null }
function f() -> (ptr) {
b0():
    v0 = data d2
    return v0
}
",
    ));
}

#[test]
fn a_constant_with_too_few_or_too_many_values_is_refused() {
    for (text, got) in [("{ 3 }", 1), ("{ 3, 4, 5 }", 3)] {
        assert_eq!(
            data_error(&format!("data d0: Point = {text}\n")),
            RirErrorKind::DataLeaves {
                data: DataId::new(0),
                want: 2,
                got
            }
        );
    }
    // An array of a struct with no leaf holds no value, however long it is.
    assert_eq!(
        data_error("data d0: [Empty; 4] = { 0 }\n"),
        RirErrorKind::DataLeaves {
            data: DataId::new(0),
            want: 0,
            got: 1
        }
    );
}

#[test]
fn a_value_of_a_constant_has_the_type_of_its_leaf() {
    let leaf = |leaf, want| RirErrorKind::DataLeaf {
        data: DataId::new(0),
        leaf,
        want,
    };
    let cases = [
        ("data d0: Point = { 3, null }\n", leaf(1, Ty::I64)),
        ("data d0: Point = { string s0, 4 }\n", leaf(0, Ty::I64)),
        ("data d0: ptr = { 7 }\n", leaf(0, Ty::Ptr)),
        (
            "data d0: ptr = { data d0 }\ndata d1: i64 = { data d0 }\n",
            RirErrorKind::DataLeaf {
                data: DataId::new(1),
                leaf: 0,
                want: Ty::I64,
            },
        ),
        ("data d0: code = { null }\n", leaf(0, Ty::Code)),
        (
            "data d0: Shape = { Link.end() }\n",
            leaf(0, Ty::Variant(VariantId::new(1))),
        ),
        // The field of a constructor is a leaf too.
        (
            "data d0: Shape = { Shape.circle(null) }\n",
            leaf(0, Ty::I64),
        ),
        ("data d0: i64 = { Shape.circle(1) }\n", leaf(0, Ty::I64)),
    ];
    for (text, kind) in cases {
        assert_eq!(data_error(text), kind, "{text}");
    }
    // A constant may hold its own address, and that of one declared later.
    clean(&data_program(
        "data d0: [ptr; 2] = { data d0, data d1 }\ndata d1: i64 = { 0 }\n",
    ));
}

#[test]
fn a_constructor_in_a_constant_takes_its_fields_and_a_niche_no_null() {
    assert_eq!(
        data_error("data d0: Shape = { Shape.rect(1) }\n"),
        RirErrorKind::WrongCount {
            of: Count::CtorFields,
            want: 2,
            got: 1
        }
    );
    assert_eq!(
        data_error("data d0: Link = { Link.next(null) }\n"),
        RirErrorKind::NullInNiche(VariantId::new(0))
    );
}

#[test]
fn a_constant_holds_no_address_of_a_function_of_a_cycle() {
    let kind = data_error(
        "data d0: code = { code f }
function f() -> () cycle 0 {
b0():
    return
}
",
    );
    assert_eq!(kind, RirErrorKind::CodeInACycle(FuncId::new(0)));
}

#[test]
fn a_constant_that_no_definition_has_is_reported() {
    let built = with_insts(
        vec![Ty::Ptr],
        vec![Inst {
            results: vec![ValueId::new(0)],
            op: Op::ConstData(DataId::new(3)),
        }],
        End::Return(vec![ValueId::new(0)]),
    );
    assert_eq!(
        one_of(&built).kind,
        RirErrorKind::UnknownData(DataId::new(3))
    );
    let mut built = Program::new();
    built.data.push(DataDef {
        lay: Lay::Leaf(Ty::Ptr),
        leaves: vec![Datum::Data(DataId::new(1))],
        cell: false,
    });
    assert_eq!(
        one_of(&built).kind,
        RirErrorKind::UnknownData(DataId::new(1))
    );
    let mut built = Program::new();
    built.data.push(DataDef {
        lay: Lay::Leaf(Ty::Ptr),
        leaves: vec![Datum::String(StringId::new(0))],
        cell: false,
    });
    assert_eq!(
        one_of(&built).kind,
        RirErrorKind::UnknownString(StringId::new(0))
    );
    let mut built = Program::new();
    built.data.push(DataDef {
        lay: Lay::Struct(LayoutId::new(2)),
        leaves: Vec::new(),
        cell: false,
    });
    assert_eq!(
        one_of(&built).kind,
        RirErrorKind::UnknownLayout(LayoutId::new(2))
    );
}

#[test]
fn the_errors_of_a_constant_read_as_sentences() {
    let named = program(&data_program("data d0: Point = { 3, 4 }\n"));
    let count = RirErrorKind::DataLeaves {
        data: DataId::new(0),
        want: 2,
        got: 3,
    };
    assert_eq!(
        count.to_string(),
        "the constant d0 holds 3 values and its layout has 2 leaves"
    );
    let leaf = at(
        None,
        None,
        None,
        RirErrorKind::DataLeaf {
            data: DataId::new(0),
            leaf: 1,
            want: Ty::Variant(VariantId::new(1)),
        },
    );
    assert_eq!(
        leaf.describe(&named),
        "value 1 of the constant d0 stands where the variant Shape is held, and is none"
    );
    assert_eq!(
        RirErrorKind::UnknownData(DataId::new(4)).to_string(),
        "the program has no constant d4"
    );
}

// ---- an address inside static data --------------------------------------------------

#[test]
fn an_address_inside_static_data_verifies() {
    clean(
        "layout Pair = struct { i64, i64 }
declared gate: Pair
cell d0: Pair = { 1, 2 }
data d1: [ptr; 4] = {
    declared gate, fieldaddr(data d0, Pair, 1), elemaddr(data d0, i64, 1),
    fieldaddr(declared gate, Pair, 0)
}
",
    );
}

#[test]
fn an_address_inside_static_data_names_a_field_its_struct_has() {
    let found = one("layout Pair = struct { i64, i64 }
cell d0: Pair = { 1, 2 }
data d1: ptr = { fieldaddr(data d0, Pair, 2) }
");
    assert!(
        matches!(found.kind, RirErrorKind::UnknownField { field: 2, .. }),
        "{found:?}"
    );
}

#[test]
fn an_address_inside_static_data_starts_at_a_symbol() {
    let found = one("layout Pair = struct { i64, i64 }
data d0: ptr = { fieldaddr(null, Pair, 1) }
");
    assert!(
        matches!(found.kind, RirErrorKind::DataLeaf { .. }),
        "{found:?}"
    );
}

#[test]
fn an_address_inside_static_data_is_the_value_of_an_address_leaf() {
    let found = one("declared gate: i64
data d0: i64 = { declared gate }
");
    assert!(
        matches!(found.kind, RirErrorKind::DataLeaf { .. }),
        "{found:?}"
    );
}
