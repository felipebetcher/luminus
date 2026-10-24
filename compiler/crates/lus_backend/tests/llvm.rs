//! The LLVM IR of a program.
//!
//! Every snapshot under `tests/snapshots/llvm/` is the text the emitter gives
//! back for one program, and one test hands every one of them to the real
//! `clang`, for the host and for Linux. The programs of `compiler/tests/rir/`
//! are the ones the compiler has to build; the small programs here are written
//! for one rule each.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use lus_backend::layout::Target;
use lus_backend::llvm::{EmitError, EmitOptions, emit};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::verify::verify;
use lus_backend::rir::{
    Block, CArg, CType, CtorDef, End, FuncId, Function, FunctionFacts, Inst, IntOp, Op, Program,
    Symbol, SymbolId, Ty, ValueId, VariantDef, VariantId, Wrap,
};

/// The programs of `compiler/tests/rir/`. Every one of them is built; nothing
/// waits for a later implementation.
const BUILT: [&str; 38] = [
    "add_checked",
    "array_sum",
    "array_to_c",
    "binary_search",
    "closure",
    "cycle_many_results",
    "declared",
    "exit_status",
    "facts",
    "hello",
    "nested_variant",
    "niche",
    "option",
    "slot_returned",
    "slot_tail_call",
    "stack_array",
    "stack_array_returned",
    "stack_slot",
    "static_addresses",
    "static_cell",
    "static_data",
    "struct_after_six",
    "struct_from_block",
    "struct_memory",
    "struct_nested",
    "struct_to_c",
    "struct_words",
    "sum_loop",
    "switch_less",
    "tail_cycle",
    "three_results",
    "unreachable_arm",
    "variant_across_c",
    "variant_bytes",
    "variant_flat",
    "variant_memory",
    "variant_moves",
    "volatile",
];

/// Where the snapshots live.
fn snapshots() -> PathBuf {
    lus_testkit::repo_root().join("compiler/crates/lus_backend/tests/snapshots/llvm")
}

/// The text of a program of `compiler/tests/rir/`.
fn test_program(name: &str) -> String {
    let path = lus_testkit::repo_root().join(format!("compiler/tests/rir/{name}.rir"));
    match fs::read_to_string(&path) {
        Ok(text) => text,
        Err(error) => panic!("cannot read {}: {error}", path.display()),
    }
}

/// Reads a program and checks that the verifier takes it: the emitter is only
/// promised a program the verifier accepted.
fn read(name: &str, text: &str) -> Program {
    let program = match parse_program(text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("{name} does not read:\n{}", lines.join("\n"));
        }
    };
    if let Err(found) = verify(&program) {
        let lines: Vec<String> = found.iter().map(ToString::to_string).collect();
        panic!("{name} does not verify:\n{}", lines.join("\n"));
    }
    program
}

/// The LLVM IR of a program, or what stopped the emitter.
fn ir(name: &str, text: &str, target: Target, facts: bool) -> Result<String, EmitError> {
    let program = read(name, text);
    emit(&program, target, EmitOptions { facts })
}

/// Emits a program and writes its snapshot. A program that does not come out
/// is a failure of the test, not a snapshot.
fn snapshot(name: &str, text: &str, target: Target, facts: bool) {
    let found = match ir(name, text, target, facts) {
        Ok(found) => found,
        Err(error) => panic!("{name} has no LLVM IR: {error}"),
    };
    lus_testkit::snapshot(&snapshots().join(format!("{name}.ll")), &found);
}

/// Emits one of the programs of `compiler/tests/rir/` for the Apple target.
fn snapshot_test_program(name: &str) {
    snapshot(name, &test_program(name), Target::Arm64Apple, true);
}

// The programs of `compiler/tests/rir/` this module builds.

#[test]
fn exit_status_has_its_ir() {
    snapshot_test_program("exit_status");
}

#[test]
fn sum_loop_has_its_ir() {
    snapshot_test_program("sum_loop");
}

#[test]
fn switch_less_has_its_ir() {
    snapshot_test_program("switch_less");
}

#[test]
fn three_results_has_its_ir() {
    snapshot_test_program("three_results");
}

#[test]
fn tail_cycle_has_its_ir() {
    snapshot_test_program("tail_cycle");
}

#[test]
fn hello_has_its_ir() {
    snapshot_test_program("hello");
}

#[test]
fn closure_has_its_ir() {
    snapshot_test_program("closure");
}

#[test]
fn cycle_many_results_has_its_ir() {
    snapshot_test_program("cycle_many_results");
}

#[test]
fn option_has_its_ir() {
    snapshot_test_program("option");
}

#[test]
fn nested_variant_has_its_ir() {
    snapshot_test_program("nested_variant");
}

#[test]
fn add_checked_has_its_ir() {
    snapshot_test_program("add_checked");
}

#[test]
fn unreachable_arm_has_its_ir() {
    snapshot_test_program("unreachable_arm");
}

#[test]
fn array_sum_has_its_ir() {
    snapshot_test_program("array_sum");
}

#[test]
fn binary_search_has_its_ir() {
    snapshot_test_program("binary_search");
}

#[test]
fn struct_memory_has_its_ir() {
    snapshot_test_program("struct_memory");
}

#[test]
fn variant_moves_has_its_ir() {
    snapshot_test_program("variant_moves");
}

#[test]
fn variant_memory_has_its_ir() {
    snapshot_test_program("variant_memory");
}

#[test]
fn variant_flat_has_its_ir() {
    snapshot_test_program("variant_flat");
}

#[test]
fn variant_bytes_has_its_ir() {
    snapshot_test_program("variant_bytes");
}

#[test]
fn static_data_has_its_ir() {
    snapshot_test_program("static_data");
}

/// A cell of static memory is a data symbol the program writes, with the
/// value it starts with, and each cell is a symbol of its own
/// (`lang.md` 2.2 and 5).
#[test]
fn static_cell_has_its_ir() {
    snapshot_test_program("static_cell");
    let found = program_ir("static_cell");
    assert!(
        found.contains("@d.0 = private global <{ i64 }> <{ i64 0 }>, align 8"),
        "{found}"
    );
    assert!(
        found.contains("@d.1 = private global <{ i64 }> <{ i64 0 }>, align 8"),
        "{found}"
    );
    assert!(found.contains("store i64 %v3, ptr @d.0"), "{found}");
}

/// A load and a store of a variant that is flat, and of one that is not.
const MOVES: &str = r#"
variant OptionI64 { some(i64); none; }
variant Mixed { both(i64, ptr); swapped(ptr, i64); }

// An Option of a word is flat: one payload offset, one LLVM type.
function get(v0: ptr) -> (OptionI64) {
b0(v0: ptr):
    v1 = load v0 : OptionI64
    return v1
}

function put(v0: ptr, v1: OptionI64) -> () {
b0(v0: ptr, v1: OptionI64):
    store v0, v1
    return
}

// The first payload offset of Mixed holds a word in one constructor and an
// address in the other, so the tag says which one is there.
function get_mixed(v0: ptr) -> (Mixed) {
b0(v0: ptr):
    v1 = load v0 : Mixed
    return v1
}

function put_mixed(v0: ptr, v1: Mixed) -> () {
b0(v0: ptr, v1: Mixed):
    store v0, v1
    return
}

function start() -> () {
b0():
    return
}

main = start
"#;

/// The text of one function of a module, from its comment line to the brace
/// that closes it.
fn body(module: &str, name: &str) -> String {
    let head = format!("; function {name}\n");
    let Some(at) = module.find(&head) else {
        panic!("the module has no function `{name}`:\n{module}");
    };
    let rest = module.get(at..).unwrap_or_default();
    let Some(end) = rest.find("\n}\n") else {
        panic!("the function `{name}` does not end:\n{rest}");
    };
    rest.get(..end).unwrap_or_default().to_string()
}

#[test]
fn a_flat_variant_moves_with_no_branch_and_another_one_with_one() {
    snapshot("moves", MOVES, Target::Arm64Apple, true);
    let found = match ir("moves", MOVES, Target::Arm64Apple, true) {
        Ok(found) => found,
        Err(error) => panic!("moves has no LLVM IR: {error}"),
    };
    // A flat variant is loads and stores and nothing else. LLVM may not
    // speculate either, so the branch has to be gone before it gets there.
    for name in ["get", "put"] {
        let text = body(&found, name);
        assert!(!text.contains("  br "), "`{name}` branches:\n{text}");
        assert!(!text.contains("switch"), "`{name}` branches:\n{text}");
        assert!(!text.contains("phi"), "`{name}` joins:\n{text}");
    }
    // Every payload the flat load reads is frozen, and so is every tag.
    assert_eq!(body(&found, "get").matches("freeze").count(), 2);
    // One that is not flat keeps the branch and the join.
    for name in ["get_mixed", "put_mixed"] {
        let text = body(&found, name);
        assert!(text.contains("  br "), "`{name}` does not branch:\n{text}");
    }
    assert!(body(&found, "get_mixed").contains("phi"));
    // The tag of the branch form is frozen too: it decides where control goes.
    assert!(body(&found, "get_mixed").contains("freeze i64"));
}

/// A variant whose constructor holds a struct in memory, and one whose
/// constructor holds a word at alignment 1.
const NESTED: &str = r#"
variant Shape { wide(Pair, i8); narrow(i32); }
variant Loose { packed(i8, unaligned i64); none; }
layout Pair = struct { i64, i8 }

function put(v0: ptr, v1: Shape) -> () {
b0(v0: ptr, v1: Shape):
    store v0, v1
    return
}

function get_loose(v0: ptr) -> (Loose) {
b0(v0: ptr):
    v1 = load v0 : Loose
    return v1
}

function start() -> () {
b0():
    return
}

main = start
"#;

#[test]
fn a_constructor_in_memory_puts_each_leaf_where_its_struct_does() {
    let found = match ir("nested", NESTED, Target::Arm64Apple, true) {
        Ok(found) => found,
        Err(error) => panic!("nested has no LLVM IR: {error}"),
    };
    // The tag at 0, the pair at 8 and 16, and the byte after the whole pair,
    // at 24 and not at 17.
    let put = body(&found, "put");
    for offset in ["i64 8", "i64 16", "i64 24"] {
        assert!(put.contains(offset), "no store at {offset}:\n{put}");
    }
    assert!(!put.contains("i64 17"), "a store at 17:\n{put}");
    // A word at offset 9 is read at alignment 1, and so is the whole of its
    // variant: nothing says the address of the variant is more aligned.
    let get = body(&found, "get_loose");
    assert!(get.contains("i64 9"), "no load at 9:\n{get}");
    for line in get.lines().filter(|line| line.contains(" load ")) {
        assert!(line.ends_with("align 1"), "{line}");
    }
}

#[test]
fn without_the_facts_no_address_is_inbounds() {
    // `inbounds` on a field address and on an element address is a fact a
    // proof gave, so `--no-attributes` drops both.
    for (name, address) in [
        ("struct_memory", "getelementptr i8, ptr"),
        ("array_sum", "getelementptr [8 x i8], ptr"),
    ] {
        let found = match ir(name, &test_program(name), Target::Arm64Apple, false) {
            Ok(found) => found,
            Err(error) => panic!("{name} has no LLVM IR: {error}"),
        };
        lus_testkit::snapshot(&snapshots().join(format!("{name}_no_facts.ll")), &found);
        assert!(found.contains(address), "{name} came out as:\n{found}");
        // Neither program has a result through memory, which is the one
        // `inbounds` that is no fact of a proof.
        assert!(
            !found.contains("getelementptr inbounds"),
            "{name} came out as:\n{found}"
        );
    }
    // With the facts on, both kinds of address are `inbounds`.
    let found = match ir(
        "struct_memory",
        &test_program("struct_memory"),
        Target::Arm64Apple,
        true,
    ) {
        Ok(found) => found,
        Err(error) => panic!("struct_memory has no LLVM IR: {error}"),
    };
    assert!(found.contains("getelementptr inbounds i8, ptr"), "{found}");
    let found = match ir(
        "array_sum",
        &test_program("array_sum"),
        Target::Arm64Apple,
        true,
    ) {
        Ok(found) => found,
        Err(error) => panic!("array_sum has no LLVM IR: {error}"),
    };
    assert!(
        found.contains("getelementptr inbounds [8 x i8], ptr"),
        "{found}"
    );
}

#[test]
fn a_target_is_the_triple_of_the_module() {
    snapshot(
        "hello_linux",
        &test_program("hello"),
        Target::X8664Linux,
        true,
    );
    let apple = ir("hello", &test_program("hello"), Target::Arm64Apple, true);
    let linux = ir("hello", &test_program("hello"), Target::X8664Linux, true);
    assert_ne!(apple, linux);
}

// One small program for each rule.

/// A `switch` on a variant of three constructors with one of them ruled out, a
/// `switch` on a variant of two with one of them ruled out, and an end a proof
/// says control never gets to.
const RULED_OUT: &str = r#"
variant Dec { yes; no; }
variant Colour { red; green; blue; }
symbol puts(ptr) -> int
string s0 = "red"
string s1 = "green"

// A proof ruled `blue` out, so the switch has no arm for it.
function show(v0: Colour) -> () {
b0(v0: Colour):
    switch v0 { red => b1, green => b2 }
b1():
    v1 = string s0
    v2 = callsymbol puts(v1)
    return
b2():
    v3 = string s1
    v4 = callsymbol puts(v3)
    return
}

// A proof ruled `no` out, so the switch of two constructors has one arm.
function first(v0: i64, v1: i64) -> (i64) {
b0(v0: i64, v1: i64):
    v2 = compare ult i64 v0, v1 : Dec
    switch v2 { yes => b1 }
b1():
    return v0
}

// A proof says control never gets here.
function nowhere() -> (i64) {
b0():
    unreachable
}

function start() -> () {
b0():
    v0 = make Colour.red()
    call show(v0)
    v1 = make Colour.green()
    call show(v1)
    v2 = make Colour.blue()
    v3 = const 1
    v4 = const 2
    v5 = call first(v3, v4)
    return
}

main = start
"#;

#[test]
fn a_constructor_a_proof_ruled_out_goes_nowhere() {
    snapshot("ruled_out", RULED_OUT, Target::Arm64Apple, true);
}

#[test]
fn without_the_proofs_the_program_stops_where_it_cannot_go() {
    let found = match ir("ruled_out", RULED_OUT, Target::Arm64Apple, false) {
        Ok(found) => found,
        Err(error) => panic!("ruled_out has no LLVM IR: {error}"),
    };
    lus_testkit::snapshot(&snapshots().join("ruled_out_no_facts.ll"), &found);
    assert!(found.contains("declare void @llvm.trap()"));
    assert!(found.contains("call void @llvm.trap()"));
}

/// A block two jumps meet at, and a `switch` whose two arms go to one block.
const TWO_EDGES: &str = r#"
variant Dec { yes; no; }
symbol putchar(int) -> int

// b3 is reached from b1 and from b2, so its parameter is a phi of two edges.
// Both arms of the switch of b3 go to b4, which is two edges from one block
// into a block that takes nothing.
function pick(v0: i64, v1: i64) -> (i64) {
b0(v0: i64, v1: i64):
    v2 = compare ult i64 v0, v1 : Dec
    switch v2 { yes => b1, no => b2 }
b1():
    jump b3(v0)
b2():
    jump b3(v1)
b3(v3: i64):
    v4 = compare ult i64 v3, v3 : Dec
    switch v4 { yes => b4, no => b4 }
b4():
    return v3
}

function start() -> () {
b0():
    v0 = const 51
    v1 = const 52
    v2 = call pick(v0, v1)
    v3 = callsymbol putchar(v2)
    return
}

main = start
"#;

#[test]
fn a_block_parameter_is_a_phi_with_one_entry_for_each_edge() {
    snapshot("two_edges", TWO_EDGES, Target::Arm64Apple, true);
}

/// A call through a code address that is a parameter, so nothing can fold it
/// into a direct call.
const CALL_CODE: &str = r#"
symbol putchar(int) -> int

function twice(v0: i64) -> (i64) {
b0(v0: i64):
    v1 = const 2
    v2 = int mulnuw i64 v0, v1
    return v2
}

// The code address comes in as a parameter, so the call is really indirect.
function apply(v0: code, v1: i64) -> (i64) {
b0(v0: code, v1: i64):
    v2 = callcode v0(v1) : (i64) -> (i64)
    return v2
}

function start() -> () {
b0():
    v0 = code twice
    v1 = const 25
    v2 = call apply(v0, v1)
    v3 = callsymbol putchar(v2)
    return
}

main = start
"#;

#[test]
fn a_code_address_is_called_through() {
    snapshot("call_code", CALL_CODE, Target::Arm64Apple, true);
}

/// C's `int` in and out, a C function that gives back an address, one that
/// gives back nothing, `null`, `sizeof` and `equal` on two addresses.
const C_TYPES: &str = r#"
variant Dec { yes; no; }
layout Pair = struct { i64, i64 }
symbol malloc(i64) -> ptr
symbol free(ptr)
symbol putchar(int) -> int
symbol exit(int)

// `sizeof` is a constant, `null` is an operand, and `equal` on two addresses
// is an icmp like any other.
function start() -> () {
b0():
    v0 = sizeof Pair
    v1 = callsymbol malloc(v0)
    v2 = null
    v3 = equal v1, v2 : Dec
    switch v3 { yes => b1, no => b2 }
b1():
    v4 = const 1
    callsymbol exit(v4)
    return
b2():
    callsymbol free(v1)
    v5 = const 65
    v6 = callsymbol putchar(v5)
    return
}

main = start
"#;

#[test]
fn a_c_int_is_truncated_going_in_and_sign_extended_coming_out() {
    snapshot("c_types", C_TYPES, Target::Arm64Apple, true);
}

/// Every `nuw` a proof gave, and a shift.
const NO_WRAP: &str = r#"
symbol putchar(int) -> int

// Each `nuw` is a fact a proof gave, so `--no-attributes` drops them all.
function mix(v0: i64, v1: i64) -> (i64) {
b0(v0: i64, v1: i64):
    v2 = int addnuw i64 v0, v1
    v3 = int subnuw i64 v2, v1
    v4 = int mulnuw i64 v3, v0
    v5 = const 1
    v6 = int lshr i64 v4, v5
    v7 = int add i64 v6, v1
    return v7
}

function start() -> () {
b0():
    v0 = const 3
    v1 = const 4
    v2 = call mix(v0, v1)
    v3 = callsymbol putchar(v2)
    return
}

main = start
"#;

#[test]
fn a_no_wrap_a_proof_gave_is_nuw() {
    snapshot("no_wrap", NO_WRAP, Target::Arm64Apple, true);
    let found = match ir("no_wrap", NO_WRAP, Target::Arm64Apple, false) {
        Ok(found) => found,
        Err(error) => panic!("no_wrap has no LLVM IR: {error}"),
    };
    lus_testkit::snapshot(&snapshots().join("no_wrap_no_facts.ll"), &found);
    assert!(!found.contains("nuw"));
}

/// A function with no parameter and no result, one with three results of
/// three types, and the largest word there is.
const PLAIN: &str = r#"
function nothing() -> () {
b0():
    return
}

function three() -> (i64, ptr, code) {
b0():
    v0 = const 18446744073709551615
    v1 = null
    v2 = code nothing
    return v0, v1, v2
}

function start() -> () {
b0():
    call nothing()
    v0, v1, v2 = call three()
    callcode v2() : () -> ()
    return
}

main = start
"#;

#[test]
fn a_function_may_take_nothing_and_give_back_nothing_or_several_things() {
    snapshot("plain", PLAIN, Target::Arm64Apple, true);
}

/// A cycle of two functions that `musttail` each other and give back `count`
/// leaves, with a call into it from outside. This is the shape that tells the
/// emitter's choice apart: up to three scalars the results come back in
/// registers, above that through an address the cycle is handed.
fn cycle_with_results(count: usize) -> String {
    let types = vec!["i64"; count].join(", ");
    let same = vec!["v0"; count].join(", ");
    let taken: Vec<String> = (1..=count).map(|slot| format!("v{slot}")).collect();
    let half = |name: &str, other: &str| {
        format!(
            "function {name}(v0: i64) -> ({types}) cycle 0 {{\n\
             b0(v0: i64):\n\
             \x20   v1 = const 0\n\
             \x20   v2 = compare eq i64 v0, v1 : Dec\n\
             \x20   switch v2 {{ yes => b1, no => b2 }}\n\
             b1():\n\
             \x20   return {same}\n\
             b2():\n\
             \x20   v3 = const 1\n\
             \x20   v4 = int subnuw i64 v0, v3\n\
             \x20   tailcall {other}(v4)\n\
             }}\n"
        )
    };
    format!(
        "variant Dec {{ yes; no; }}\n\n\
         {}\n\
         {}\n\
         function start() -> () {{\n\
         b0():\n\
         \x20   v0 = const 3\n\
         \x20   {} = call down(v0)\n\
         \x20   return\n\
         }}\n\n\
         main = start\n",
        half("down", "up"),
        half("up", "down"),
        taken.join(", ")
    )
}

#[test]
fn a_cycle_of_up_to_three_results_stays_in_registers_and_a_larger_one_does_not() {
    // Two `tailcc` functions that `musttail` each other and give back a
    // literal struct stop building at four scalars on Linux and at nine on
    // Apple, so the emitter hands such a cycle the address of the place its
    // results go. Both sides of that line are compiled here, for both targets.
    let folder = temporary("llvm_cycle_results");
    for count in [1usize, 2, 3, 4, 9] {
        let name = format!("cycle_{count}");
        let text = cycle_with_results(count);
        let found = match ir(&name, &text, Target::Arm64Apple, true) {
            Ok(found) => found,
            Err(error) => panic!("{name} has no LLVM IR: {error}"),
        };
        let through_memory = count > 3;
        assert_eq!(
            found.contains("ptr noundef %ret"),
            through_memory,
            "{name} came out as:\n{found}"
        );
        assert_eq!(
            found.contains("musttail call tailcc void"),
            through_memory,
            "{name} came out as:\n{found}"
        );
        let path = folder.join(format!("{name}.ll"));
        if let Err(error) = fs::write(&path, &found) {
            panic!("cannot write {}: {error}", path.display());
        }
        compiles(&path, &["-O0"], &folder.join(format!("{name}.host.o")));
        compiles(
            &path,
            &["-O0", "-target", "x86_64-unknown-linux-gnu"],
            &folder.join(format!("{name}.linux.o")),
        );
    }
}

#[test]
fn a_cycle_that_carries_a_variant_builds_without_the_optimiser() {
    // A `musttail` whose result is a literal struct is the one shape where
    // LLVM draws a size threshold: past it the call would have to return
    // through memory of its own, which `musttail` refuses, and `-O2` hides
    // it. `variant_moves` has both sides of that line: a cycle that gives
    // back one Option, which is two scalars and comes back in registers, and
    // one that gives back two, which is four and goes through the address
    // the cycle is handed. The suite runs the program; this builds it at
    // `-O0` for both targets, where LLVM refuses the over-threshold
    // `musttail`.
    let folder = temporary("llvm_variant_cycle");
    let text = test_program("variant_moves");
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let found = match ir("variant_moves", &text, target, true) {
            Ok(found) => found,
            Err(error) => panic!("variant_moves has no LLVM IR for {target:?}: {error}"),
        };
        assert!(
            found.contains("musttail call tailcc noundef { i64, i64 }"),
            "the small cycle does not keep its results in registers:\n{found}"
        );
        assert!(
            found.contains("musttail call tailcc void @f.wide_up(ptr noundef %ret"),
            "the wide cycle does not pass the address on:\n{found}"
        );
        let path = folder.join(format!("variant_moves.{}.ll", target.triple()));
        if let Err(error) = fs::write(&path, &found) {
            panic!("cannot write {}: {error}", path.display());
        }
        let mut extra = vec!["-O0"];
        if target == Target::X8664Linux {
            extra.extend(["-target", "x86_64-unknown-linux-gnu"]);
        }
        compiles(
            &path,
            &extra,
            &folder.join(format!("variant_moves.{}.o", target.triple())),
        );
    }
}

/// A cycle whose functions give nothing back, called from outside it.
const VOID_CYCLE: &str = r#"
variant Dec { yes; no; }

// Two functions of one cycle that give nothing back: the `musttail` of a
// `void` result is the call and a bare `ret void`. `start` is outside the
// cycle and still calls into it with the cycle's convention.
function ping(v0: i64) -> () cycle 0 {
b0(v0: i64):
    v1 = const 0
    v2 = compare eq i64 v0, v1 : Dec
    switch v2 { yes => b1, no => b2 }
b1():
    return
b2():
    v3 = const 1
    v4 = int subnuw i64 v0, v3
    tailcall pong(v4)
}

function pong(v0: i64) -> () cycle 0 {
b0(v0: i64):
    tailcall ping(v0)
}

function start() -> () {
b0():
    v0 = const 4
    call ping(v0)
    return
}

main = start
"#;

#[test]
fn a_call_from_outside_a_cycle_uses_the_cycle_s_convention() {
    snapshot("void_cycle", VOID_CYCLE, Target::Arm64Apple, true);
}

/// A cycle whose one result is a variant of four scalars.
const WIDE_VARIANT: &str = r#"
variant Dec { yes; no; }
variant Wide { full(i64, ptr, i64); empty; }

// One result, and four scalars: more than the registers of a `musttail` hold,
// so the cycle writes to the address it is given and the literal struct of
// that one result is a struct all the same.
function walk(v0: i64, v1: ptr) -> (Wide) cycle 0 {
b0(v0: i64, v1: ptr):
    v2 = const 0
    v3 = compare eq i64 v0, v2 : Dec
    switch v3 { yes => b1, no => b2 }
b1():
    v4 = make Wide.full(v0, v1, v0)
    return v4
b2():
    v5 = const 1
    v6 = int subnuw i64 v0, v5
    tailcall back(v6, v1)
}

function back(v0: i64, v1: ptr) -> (Wide) cycle 0 {
b0(v0: i64, v1: ptr):
    tailcall walk(v0, v1)
}

function start() -> () {
b0():
    v0 = const 2
    v1 = null
    v2 = call walk(v0, v1)
    switch v2 { full => b1, empty => b2 }
b1(v3: i64, v4: ptr, v5: i64):
    return
b2():
    return
}

main = start
"#;

#[test]
fn one_result_of_many_scalars_in_a_cycle_goes_through_memory() {
    snapshot("wide_variant", WIDE_VARIANT, Target::Arm64Apple, true);
    let found = match ir("wide_variant", WIDE_VARIANT, Target::Arm64Apple, true) {
        Ok(found) => found,
        Err(error) => panic!("wide_variant has no LLVM IR: {error}"),
    };
    // The struct of one result is a struct, and the cycle hands its address on.
    assert!(found.contains("alloca { i64, i64, ptr, i64 }"), "{found}");
    assert!(
        // `%ret` gets the facts of its construction, on the definition and
        // not at the call site (see `llvm::facts`).
        found.contains("define internal tailcc void @f.walk(ptr noundef nonnull noalias %ret"),
        "{found}"
    );
    assert!(
        found.contains("musttail call tailcc void @f.back(ptr noundef %ret"),
        "{found}"
    );
}

/// A variant with no field on both sides of the C boundary.
const VARIANT_TO_C: &str = r#"
variant Dec { yes; no; }
variant Colour { red; green; blue; }
symbol ask(Dec) -> Dec
symbol paint(Colour) -> Colour

// A variant with no field is a word where it crosses to C: the `i1` of two
// constructors is extended on the way out and truncated on the way in, and
// the `i64` of three is a word already.
function start() -> () {
b0():
    v0 = make Dec.yes()
    v1 = callsymbol ask(v0)
    switch v1 { yes => b1, no => b2 }
b1():
    v2 = make Colour.green()
    v3 = callsymbol paint(v2)
    return
b2():
    return
}

main = start
"#;

#[test]
fn a_variant_with_no_field_crosses_to_c_as_a_word() {
    snapshot("variant_to_c", VARIANT_TO_C, Target::Arm64Apple, true);
    let found = match ir("variant_to_c", VARIANT_TO_C, Target::Arm64Apple, true) {
        Ok(found) => found,
        Err(error) => panic!("variant_to_c has no LLVM IR: {error}"),
    };
    assert!(found.contains("declare i64 @ask(i64 noundef)"), "{found}");
    assert!(found.contains("zext i1 false to i64"), "{found}");
    assert!(found.contains("trunc i64"), "{found}");
    // The variant of three constructors is a word on both sides.
    assert!(found.contains("call i64 @paint(i64 noundef 1)"), "{found}");
}

// What is broken.

#[test]
fn every_program_of_the_folder_is_built() {
    let folder = lus_testkit::repo_root().join("compiler/tests/rir");
    let listing = match fs::read_dir(&folder) {
        Ok(listing) => listing,
        Err(error) => panic!("cannot read {}: {error}", folder.display()),
    };
    let mut names: Vec<String> = listing
        .filter_map(|entry| entry.ok())
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|found| found == "rir"))
        .filter_map(|path| {
            path.file_stem()
                .map(|stem| stem.to_string_lossy().to_string())
        })
        .collect();
    names.sort();
    let mut together: Vec<String> = BUILT.iter().map(|name| (*name).to_string()).collect();
    together.sort();
    assert_eq!(names, together);
}

#[test]
fn everything_this_module_builds_comes_out_on_both_targets() {
    for name in BUILT {
        let text = test_program(name);
        for target in [Target::Arm64Apple, Target::X8664Linux] {
            for facts in [true, false] {
                if let Err(error) = ir(name, &text, target, facts) {
                    panic!("{name} has no LLVM IR for {target:?}: {error}");
                }
            }
        }
    }
}

#[test]
fn a_value_that_is_defined_nowhere_is_broken() {
    // A function that adds a value no instruction and no parameter defines.
    // It is built by hand, because neither the reader nor the verifier lets
    // such a program through.
    let mut program = Program::new();
    program.functions.push(Function {
        name: "start".to_string(),
        results: Vec::new(),
        blocks: vec![Block {
            params: Vec::new(),
            insts: vec![
                Inst {
                    results: vec![ValueId::new(0)],
                    op: Op::ConstI64(1),
                },
                Inst {
                    results: vec![ValueId::new(1)],
                    op: Op::Int {
                        op: IntOp::Add(Wrap::May),
                        ty: Ty::I64,
                        a: ValueId::new(0),
                        b: ValueId::new(7),
                    },
                },
            ],
            end: End::Return(Vec::new()),
        }],
        cycle: None,
        facts: FunctionFacts::default(),
    });
    program.main = Some(FuncId::new(0));
    let found = emit(&program, Target::Arm64Apple, EmitOptions { facts: true });
    let Err(EmitError::Broken(where_)) = found else {
        panic!("a dangling value is not broken: {found:?}");
    };
    assert!(where_.contains("v7"), "{where_}");
    assert!(where_.contains("start"), "{where_}");
}

#[test]
fn a_jump_to_the_entry_block_is_broken() {
    // LLVM's entry block may have no predecessor. The verifier refuses such a
    // program; the emitter says where instead of writing IR LLVM refuses.
    let mut program = Program::new();
    program.functions.push(Function {
        name: "start".to_string(),
        results: Vec::new(),
        blocks: vec![Block {
            params: Vec::new(),
            insts: Vec::new(),
            end: End::Jump {
                to: lus_backend::rir::BlockId::new(0),
                args: Vec::new(),
            },
        }],
        cycle: None,
        facts: FunctionFacts::default(),
    });
    let found = emit(&program, Target::Arm64Apple, EmitOptions { facts: true });
    assert!(
        matches!(&found, Err(EmitError::Broken(where_)) if where_.contains("b0")),
        "{found:?}"
    );
}

#[test]
fn a_function_with_no_block_is_broken() {
    let mut program = Program::new();
    program.functions.push(Function {
        name: "start".to_string(),
        results: vec![Ty::I64],
        blocks: Vec::new(),
        cycle: None,
        facts: FunctionFacts::default(),
    });
    let found = emit(&program, Target::Arm64Apple, EmitOptions { facts: true });
    assert!(
        matches!(&found, Err(EmitError::Broken(where_)) if where_.contains("no block")),
        "{found:?}"
    );
}

/// A function of one block whose instructions are `insts` and that ends by
/// returning nothing. It is built by hand, because the reader and the verifier
/// both refuse the programs these tests are about.
fn one_block(insts: Vec<Inst>) -> Program {
    let mut program = Program::new();
    program.functions.push(Function {
        name: "start".to_string(),
        results: Vec::new(),
        blocks: vec![Block {
            params: Vec::new(),
            insts,
            end: End::Return(Vec::new()),
        }],
        cycle: None,
        facts: FunctionFacts::default(),
    });
    program
}

/// What the emitter says about a program, or the test fails because it came
/// out as text.
fn broken_place(program: &Program) -> String {
    let found = emit(program, Target::Arm64Apple, EmitOptions { facts: true });
    match found {
        Err(EmitError::Broken(where_)) => where_,
        other => panic!("this program is not broken: {other:?}"),
    }
}

#[test]
fn an_op_on_the_wrong_type_is_broken() {
    // An `int add i64` is on two machine words. An address as an operand
    // would write `add ptr`, which says one thing and means another.
    let program = one_block(vec![
        Inst {
            results: vec![ValueId::new(0)],
            op: Op::ConstNull,
        },
        Inst {
            results: vec![ValueId::new(1)],
            op: Op::ConstI64(1),
        },
        Inst {
            results: vec![ValueId::new(2)],
            op: Op::Int {
                op: IntOp::Add(Wrap::May),
                ty: Ty::I64,
                a: ValueId::new(0),
                b: ValueId::new(1),
            },
        },
    ]);
    let where_ = broken_place(&program);
    assert!(where_.contains("v0") && where_.contains("int"), "{where_}");
}

#[test]
fn an_equal_of_two_types_is_broken() {
    // An `equal` is on two addresses.
    let mut program = one_block(vec![
        Inst {
            results: vec![ValueId::new(0)],
            op: Op::ConstNull,
        },
        Inst {
            results: vec![ValueId::new(1)],
            op: Op::ConstI64(1),
        },
        Inst {
            results: vec![ValueId::new(2)],
            op: Op::Equal {
                a: ValueId::new(0),
                b: ValueId::new(1),
                dec: VariantId::new(0),
            },
        },
    ]);
    program.variants.push(decision());
    let where_ = broken_place(&program);
    assert!(
        where_.contains("v1") && where_.contains("equal"),
        "{where_}"
    );
}

/// `Dec`, a variant of two constructors that hold nothing.
fn decision() -> VariantDef {
    VariantDef {
        name: "Dec".to_string(),
        ctors: vec![
            CtorDef {
                name: "yes".to_string(),
                fields: Vec::new(),
                memory: None,
            },
            CtorDef {
                name: "no".to_string(),
                fields: Vec::new(),
                memory: None,
            },
        ],
        untagged: false,
    }
}

#[test]
fn a_variant_of_fewer_than_two_constructors_is_broken() {
    // A variant has two constructors or more: one is a record, which is
    // flattened away before the RIR, and none at all has no value.
    let mut program = one_block(vec![Inst {
        results: vec![ValueId::new(0)],
        op: Op::Make {
            variant: VariantId::new(0),
            ctor: 0,
            fields: Vec::new(),
        },
    }]);
    program.variants.push(VariantDef {
        name: "One".to_string(),
        ctors: vec![CtorDef {
            name: "only".to_string(),
            fields: Vec::new(),
            memory: None,
        }],
        untagged: false,
    });
    let where_ = broken_place(&program);
    assert!(where_.contains("One"), "{where_}");
}

/// `OptionI64`, whose first constructor holds one machine word.
fn option() -> VariantDef {
    VariantDef {
        name: "OptionI64".to_string(),
        ctors: vec![
            CtorDef {
                name: "some".to_string(),
                fields: vec![Ty::I64],
                memory: None,
            },
            CtorDef {
                name: "none".to_string(),
                fields: Vec::new(),
                memory: None,
            },
        ],
        untagged: false,
    }
}

#[test]
fn a_make_of_the_wrong_number_of_fields_is_broken() {
    let mut program = one_block(vec![Inst {
        results: vec![ValueId::new(0)],
        op: Op::Make {
            variant: VariantId::new(0),
            ctor: 0,
            fields: Vec::new(),
        },
    }]);
    program.variants.push(option());
    let where_ = broken_place(&program);
    assert!(
        where_.contains("OptionI64") && where_.contains("1 fields"),
        "{where_}"
    );
}

#[test]
fn a_make_of_a_field_of_the_wrong_type_is_broken() {
    let mut program = one_block(vec![
        Inst {
            results: vec![ValueId::new(0)],
            op: Op::ConstNull,
        },
        Inst {
            results: vec![ValueId::new(1)],
            op: Op::Make {
                variant: VariantId::new(0),
                ctor: 0,
                fields: vec![ValueId::new(0)],
            },
        },
    ]);
    program.variants.push(option());
    let where_ = broken_place(&program);
    assert!(
        where_.contains("v0") && where_.contains("OptionI64"),
        "{where_}"
    );
}

#[test]
fn a_load_from_something_that_is_not_an_address_is_broken() {
    let program = one_block(vec![
        Inst {
            results: vec![ValueId::new(0)],
            op: Op::ConstI64(8),
        },
        Inst {
            results: vec![ValueId::new(1)],
            op: Op::Load {
                from: ValueId::new(0),
                ty: Ty::I64,
                volatile: false,
                unaligned: false,
            },
        },
    ]);
    let where_ = broken_place(&program);
    assert!(where_.contains("v0") && where_.contains("load"), "{where_}");
}

#[test]
fn a_store_of_a_value_that_is_defined_nowhere_is_broken() {
    let program = one_block(vec![
        Inst {
            results: vec![ValueId::new(0)],
            op: Op::ConstNull,
        },
        Inst {
            results: Vec::new(),
            op: Op::Store {
                to: ValueId::new(0),
                value: ValueId::new(4),
                volatile: false,
                unaligned: false,
            },
        },
    ]);
    let where_ = broken_place(&program);
    assert!(where_.contains("v4"), "{where_}");
}

#[test]
fn a_store_that_names_a_result_is_broken() {
    // A store gives nothing back, so a value bound to one is a program the
    // emitter cannot write.
    let program = one_block(vec![
        Inst {
            results: vec![ValueId::new(0)],
            op: Op::ConstNull,
        },
        Inst {
            results: vec![ValueId::new(1)],
            op: Op::Store {
                to: ValueId::new(0),
                value: ValueId::new(0),
                volatile: false,
                unaligned: false,
            },
        },
    ]);
    let where_ = broken_place(&program);
    assert!(where_.contains("store"), "{where_}");
}

#[test]
fn a_field_a_struct_does_not_have_is_broken() {
    let mut program = one_block(vec![
        Inst {
            results: vec![ValueId::new(0)],
            op: Op::ConstNull,
        },
        Inst {
            results: vec![ValueId::new(1)],
            op: Op::FieldAddr {
                base: ValueId::new(0),
                of: lus_backend::rir::LayoutId::new(0),
                field: 5,
            },
        },
    ]);
    program.layouts.push(lus_backend::rir::StructDef {
        name: "Pair".to_string(),
        fields: vec![
            lus_backend::rir::Lay::Leaf(Ty::I64),
            lus_backend::rir::Lay::Leaf(Ty::I64),
        ],
    });
    let where_ = broken_place(&program);
    assert!(where_.contains("field 5"), "{where_}");
}

#[test]
fn an_arm_for_a_constructor_the_variant_does_not_have_is_broken() {
    let mut program = Program::new();
    program.variants.push(decision());
    program.functions.push(Function {
        name: "start".to_string(),
        results: Vec::new(),
        blocks: vec![
            Block {
                params: Vec::new(),
                insts: vec![Inst {
                    results: vec![ValueId::new(0)],
                    op: Op::Make {
                        variant: VariantId::new(0),
                        ctor: 0,
                        fields: Vec::new(),
                    },
                }],
                end: End::Switch {
                    on: ValueId::new(0),
                    arms: vec![(7, lus_backend::rir::BlockId::new(1))],
                },
            },
            Block {
                params: Vec::new(),
                insts: Vec::new(),
                end: End::Return(Vec::new()),
            },
        ],
        cycle: None,
        facts: FunctionFacts::default(),
    });
    let where_ = broken_place(&program);
    assert!(
        where_.contains("Dec") && where_.contains("constructor 7"),
        "{where_}"
    );
}

/// A function whose entry makes an `OptionI64` of a word and switches on it,
/// with the one arm for `some` going to a block that takes `params`.
fn arm_into(params: Vec<(ValueId, Ty)>) -> Program {
    let mut program = Program::new();
    program.variants.push(option());
    program.functions.push(Function {
        name: "start".to_string(),
        results: Vec::new(),
        blocks: vec![
            Block {
                params: Vec::new(),
                insts: vec![
                    Inst {
                        results: vec![ValueId::new(0)],
                        op: Op::ConstI64(7),
                    },
                    Inst {
                        results: vec![ValueId::new(1)],
                        op: Op::Make {
                            variant: VariantId::new(0),
                            ctor: 0,
                            fields: vec![ValueId::new(0)],
                        },
                    },
                ],
                end: End::Switch {
                    on: ValueId::new(1),
                    arms: vec![(0, lus_backend::rir::BlockId::new(1))],
                },
            },
            Block {
                params,
                insts: Vec::new(),
                end: End::Return(Vec::new()),
            },
        ],
        cycle: None,
        facts: FunctionFacts::default(),
    });
    program
}

#[test]
fn an_arm_that_carries_a_field_into_a_block_that_takes_nothing_is_broken() {
    // The field would be dropped without a word, and the block of the arm is
    // written before the `switch` that goes to it, so the count is checked
    // before anything is written.
    let program = arm_into(Vec::new());
    let where_ = broken_place(&program);
    assert!(
        where_.contains("OptionI64") && where_.contains("b1"),
        "{where_}"
    );
}

#[test]
fn an_arm_that_carries_a_field_into_a_parameter_of_another_type_is_broken() {
    // A `phi` of an `i64` into a `ptr` is IR `clang` refuses.
    let program = arm_into(vec![(ValueId::new(2), Ty::Ptr)]);
    let where_ = broken_place(&program);
    assert!(
        where_.contains("OptionI64") && where_.contains("Ptr"),
        "{where_}"
    );
}

#[test]
fn an_arm_that_carries_its_field_into_the_parameter_it_fits_comes_out() {
    let program = arm_into(vec![(ValueId::new(2), Ty::I64)]);
    let found = emit(&program, Target::Arm64Apple, EmitOptions { facts: true });
    assert!(found.is_ok(), "{found:?}");
}

#[test]
fn a_code_address_that_crosses_into_c_is_broken() {
    // Every function of the program is `fastcc` or `tailcc`, and C would call
    // one with its own convention.
    let mut program = one_block(vec![
        Inst {
            results: vec![ValueId::new(0)],
            op: Op::ConstCode(FuncId::new(0)),
        },
        Inst {
            results: Vec::new(),
            op: Op::CallSymbol {
                symbol: SymbolId::new(0),
                args: vec![CArg::Leaf(ValueId::new(0))],
            },
        },
    ]);
    program.symbols.push(Symbol {
        name: "take_code".to_string(),
        params: vec![CType::Leaf(Ty::Code)],
        result: None,
    });
    let where_ = broken_place(&program);
    assert!(where_.contains("take_code"), "{where_}");
}

#[test]
fn the_same_program_comes_out_the_same_twice() {
    for name in BUILT {
        let text = test_program(name);
        let once = ir(name, &text, Target::Arm64Apple, true);
        let again = ir(name, &text, Target::Arm64Apple, true);
        assert_eq!(once, again, "{name} does not come out the same twice");
    }
    let once = ir("ruled_out", RULED_OUT, Target::Arm64Apple, true);
    let again = ir("ruled_out", RULED_OUT, Target::Arm64Apple, true);
    assert_eq!(once, again);
}

// Every snapshot, read by the real `clang`.

/// The `clang` to run: `$LUS_CLANG`, then `clang` on the path.
fn clang() -> String {
    match std::env::var("LUS_CLANG") {
        Ok(found) if !found.is_empty() => found,
        _ => "clang".to_string(),
    }
}

/// Every snapshot, sorted by name.
fn snapshot_files() -> Vec<PathBuf> {
    let folder = snapshots();
    let listing = match fs::read_dir(&folder) {
        Ok(listing) => listing,
        Err(error) => panic!("cannot read {}: {error}", folder.display()),
    };
    let mut found: Vec<PathBuf> = listing
        .filter_map(|entry| entry.ok())
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|found| found == "ll"))
        .collect();
    found.sort();
    found
}

/// Hands one module to `clang`, which reads it and writes an object file.
/// `extra` names a target other than the host.
fn compiles(path: &Path, extra: &[&str], object: &Path) {
    let clang = clang();
    let found = Command::new(&clang)
        .args(["-x", "ir", "-Wno-override-module", "-c", "-o"])
        .arg(object)
        .args(extra)
        .arg(path)
        .output();
    let found = match found {
        Ok(found) => found,
        Err(error) => panic!(
            "cannot run `{clang}`: {error}. The test needs clang: name it in \
             $LUS_CLANG or put it on the path."
        ),
    };
    assert!(
        found.status.success(),
        "`{clang}` does not read {}:\n{}",
        path.display(),
        String::from_utf8_lossy(&found.stderr)
    );
}

/// A folder of this test's own, under the temporary directory of the build.
fn temporary(name: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    if let Err(error) = fs::create_dir_all(&folder) {
        panic!("cannot make {}: {error}", folder.display());
    }
    folder
}

#[test]
fn clang_reads_every_snapshot() {
    let files = snapshot_files();
    assert!(files.len() >= 15, "{files:?}");
    let folder = temporary("llvm");
    for path in files {
        let stem = path.file_stem().unwrap_or_default().to_string_lossy();
        compiles(&path, &[], &folder.join(format!("{stem}.host.o")));
        compiles(
            &path,
            &["-target", "x86_64-unknown-linux-gnu"],
            &folder.join(format!("{stem}.linux.o")),
        );
    }
}

#[test]
fn clang_reads_what_comes_out_without_the_facts() {
    // The snapshots are the IR with the facts on. `--no-attributes` is the
    // other half of the suite, so what it gives goes to `clang` too.
    let folder = temporary("llvm_no_facts");
    for name in BUILT {
        let text = match ir(name, &test_program(name), Target::Arm64Apple, false) {
            Ok(text) => text,
            Err(error) => panic!("{name} has no LLVM IR without the facts: {error}"),
        };
        let path = folder.join(format!("{name}.ll"));
        if let Err(error) = fs::write(&path, &text) {
            panic!("cannot write {}: {error}", path.display());
        }
        compiles(&path, &[], &folder.join(format!("{name}.host.o")));
        compiles(
            &path,
            &["-target", "x86_64-unknown-linux-gnu"],
            &folder.join(format!("{name}.linux.o")),
        );
    }
}

// Arrays, the stack and the niche.

#[test]
fn array_to_c_has_its_ir() {
    snapshot_test_program("array_to_c");
}

#[test]
fn niche_has_its_ir() {
    snapshot_test_program("niche");
}

#[test]
fn stack_array_has_its_ir() {
    snapshot_test_program("stack_array");
}

#[test]
fn stack_slot_has_its_ir() {
    snapshot_test_program("stack_slot");
}

#[test]
fn volatile_has_its_ir() {
    snapshot_test_program("volatile");
}

#[test]
fn declared_has_its_ir() {
    snapshot_test_program("declared");
}

#[test]
fn static_addresses_has_its_ir() {
    snapshot_test_program("static_addresses");
}

/// An address stored inside static data is an address constant: a symbol,
/// or a symbol and an offset in bytes that the target gives the field or
/// the element (`lang.md` 2.15 and 5).
#[test]
fn an_address_inside_static_data_is_a_symbol_and_a_constant_offset() {
    let found = program_ir("static_addresses");
    assert!(
        found.contains(
            "<{ ptr @d.0, ptr getelementptr (i8, ptr @d.1, i64 8), \
             ptr getelementptr (i8, ptr @d.2, i64 24), ptr @gate, \
             ptr getelementptr (i8, ptr @block, i64 8) }>"
        ),
        "{found}"
    );
    // A field and then an element at 0 add up to the offset of the field.
    assert!(
        found.contains(
            "@d.4 = private global <{ ptr }> <{ ptr getelementptr (i8, ptr @d.1, i64 8) }>"
        ),
        "{found}"
    );
}

/// A declared value is a data symbol the module does not define, with the
/// bytes and the alignment of what is at its address, and every access to
/// it is volatile at the width of what is read or written: two stores of
/// one value are two stores, and a load nothing reads is a load.
#[test]
fn a_declared_value_is_an_external_symbol_read_and_written_as_written() {
    let found = program_ir("declared");
    assert!(
        found.contains("@port = external global [8 x i8], align 8"),
        "{found}"
    );
    assert!(
        found.contains("@status = external global [4 x i8], align 4"),
        "{found}"
    );
    assert_eq!(
        found.matches("store volatile i64 7, ptr @port").count(),
        2,
        "{found}"
    );
    assert_eq!(
        found.matches("= load volatile i64, ptr @port").count(),
        2,
        "{found}"
    );
    assert!(
        found.contains("store volatile i32 3, ptr @status"),
        "{found}"
    );
    assert!(
        found.contains("= load volatile i32, ptr @status"),
        "{found}"
    );
}

/// The IR of one of the programs of `compiler/tests/rir/` for the Apple
/// target, or the test fails.
fn program_ir(name: &str) -> String {
    match ir(name, &test_program(name), Target::Arm64Apple, true) {
        Ok(found) => found,
        Err(error) => panic!("{name} has no LLVM IR: {error}"),
    }
}

/// The lines of one function of a module, from its `define` to its `}`.
fn function_lines<'a>(module: &'a str, name: &str) -> Vec<&'a str> {
    let head = format!("@f.{name}(");
    module
        .lines()
        .skip_while(|line| !(line.starts_with("define") && line.contains(&head)))
        .take_while(|line| *line != "}")
        .collect()
}

#[test]
fn an_array_on_the_stack_saves_the_stack_before_it_and_restores_it_on_the_way_out() {
    let found = program_ir("stack_array");
    assert!(
        found.contains("declare ptr @llvm.stacksave.p0()"),
        "{found}"
    );
    assert!(
        found.contains("declare void @llvm.stackrestore.p0(ptr)"),
        "{found}"
    );
    let lines = function_lines(&found, "start");
    let text = lines.join("\n");
    // The save stands in b2, before the dynamic `alloca`.
    let save = lines
        .iter()
        .position(|line| line.contains("%stack.b2 = call ptr @llvm.stacksave.p0()"))
        .unwrap_or_else(|| panic!("no save in b2:\n{text}"));
    let array = lines
        .iter()
        .position(|line| line.contains("%v6 = alloca [8 x i8], i64 100, align 8"))
        .unwrap_or_else(|| panic!("no alloca of the array:\n{text}"));
    assert!(save < array, "{text}");
    // The jump back to the head of the loop and the arm to the exit restore
    // it; the arm that stays inside does not.
    let restores = lines
        .iter()
        .filter(|line| line.contains("call void @llvm.stackrestore.p0(ptr %stack.b2)"))
        .count();
    assert_eq!(restores, 2, "{text}");
    assert!(
        text.contains("b5.arm1:\n  call void @llvm.stackrestore.p0(ptr %stack.b2)\n  br label %b7"),
        "{text}"
    );
    assert!(
        text.contains("call void @llvm.stackrestore.p0(ptr %stack.b2)\n  br label %b1"),
        "{text}"
    );
}

#[test]
fn a_slot_is_an_alloca_of_the_entry_block() {
    let found = program_ir("stack_slot");
    let lines = function_lines(&found, "start");
    let text = lines.join("\n");
    // Every slot stands at the top of the entry, before anything else.
    let entry: Vec<&str> = lines.iter().skip(2).take(3).copied().collect();
    assert_eq!(
        entry,
        vec![
            "  %v0 = alloca [8 x i8], align 8",
            "  %v7 = alloca [8 x i8], align 8",
            "  %v15 = alloca [32 x i8], align 8",
        ],
        "{text}"
    );
    assert!(!found.contains("stacksave"), "{found}");
}

#[test]
fn a_volatile_load_and_store_say_so() {
    let found = program_ir("volatile");
    assert!(found.contains("store volatile i64 9, ptr %v1"), "{found}");
    assert!(
        found.contains("%v6 = load volatile i64, ptr %v1"),
        "{found}"
    );
}

#[test]
fn a_niche_is_one_address_and_its_switch_compares_with_null() {
    let found = program_ir("niche");
    let lines = function_lines(&found, "read_or");
    let text = lines.join("\n");
    assert!(
        text.contains("@f.read_or(ptr noundef %v0, i64 noundef %v1)"),
        "{text}"
    );
    assert!(text.contains("icmp eq ptr %v0, null"), "{text}");
    // `none` is a null operand, `some` the address itself, and in memory the
    // niche is one `ptr`.
    assert!(
        found.contains("@f.read_or(ptr noundef null, i64 noundef 7)"),
        "{found}"
    );
    assert!(
        found.contains("@f.read_or(ptr noundef %v1, i64 noundef 7)"),
        "{found}"
    );
    assert!(found.contains("store ptr %v1, ptr %v11"), "{found}");
    assert!(found.contains("%v12 = load ptr, ptr %v11"), "{found}");
}

#[test]
fn a_variant_that_holds_a_niche_takes_one_slot_for_it() {
    let text = r#"variant niche Link { next(ptr); end; }
variant Found { at(Link, i64); missing; }

function pick(v0: Found) -> (i64) {
b0(v0: Found):
    switch v0 { at => b1, missing => b2 }
b1(v1: Link, v2: i64):
    return v2
b2():
    v3 = const 0
    return v3
}
"#;
    let found = match ir("holds_a_niche", text, Target::Arm64Apple, true) {
        Ok(found) => found,
        Err(error) => panic!("no LLVM IR: {error}"),
    };
    assert!(
        found.contains("@f.pick(i64 noundef %v0.0, ptr noundef %v0.1, i64 noundef %v0.2)"),
        "{found}"
    );
}

#[test]
fn an_array_of_an_empty_struct_of_the_largest_count_is_read_verified_and_emitted() {
    // The element holds no leaf, so the count is never walked: each step
    // ends, whatever it answers.
    let text = "layout E = struct { }
layout H = struct { [E; 18446744073709551615] }
symbol f(H)
function start() -> () {
b0():
    return
}
main = start
";
    let program = match parse_program(text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("it does not read:\n{}", lines.join("\n"));
        }
    };
    let verified = verify(&program);
    assert!(verified.is_ok(), "{verified:?}");
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        // No call names the symbol, so nothing of it is declared.
        let emitted = emit(&program, target, EmitOptions { facts: true });
        assert!(emitted.is_ok(), "{emitted:?}");
    }
}
