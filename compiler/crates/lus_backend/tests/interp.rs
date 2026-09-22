//! The interpreter of the runtime IR: every program of `compiler/tests/rir/`
//! gives the transcript of its `NAME.expected`, as the run through `clang`
//! does, and each way a run goes wrong is an error of its own kind.

use std::fs;
use std::path::{Path, PathBuf};

use lus_backend::layout::Target;
use lus_backend::rir::Program;
use lus_backend::rir::interp::{InterpError, MOST_FRAMES, Outcome, Steps, run};
use lus_backend::rir::parse::parse_program;

/// The programs that call C code of their own, in a `NAME.c` beside them. The
/// interpreter has none of that code, so each stops at the first symbol it does
/// not know.
const NEED_C: &[&str] = &[
    "struct_after_six",
    "struct_nested",
    "struct_to_c",
    "struct_words",
    "variant_across_c",
    "variant_bytes",
];

/// The folder of the test programs.
fn programs() -> PathBuf {
    lus_testkit::repo_root().join("compiler/tests/rir")
}

/// Every `NAME.rir` of the folder, sorted by name.
fn every_program() -> Vec<PathBuf> {
    let dir = programs();
    let listing = match fs::read_dir(&dir) {
        Ok(listing) => listing,
        Err(error) => panic!("cannot read {}: {error}", dir.display()),
    };
    let mut found: Vec<PathBuf> = listing
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|found| found == "rir"))
        .collect();
    found.sort();
    found
}

fn name_of(path: &Path) -> String {
    path.file_stem()
        .map(|stem| stem.to_string_lossy().into_owned())
        .unwrap_or_default()
}

fn read_bytes(path: &Path) -> Vec<u8> {
    match fs::read(path) {
        Ok(bytes) => bytes,
        Err(error) => panic!("cannot read {}: {error}", path.display()),
    }
}

/// Reads a program in the text form, or the test fails.
fn program(text: &str) -> Program {
    match parse_program(text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("the program does not read:\n{}", lines.join("\n"));
        }
    }
}

/// What a `NAME.expected` file holds: everything the program printed, then a
/// last line with its status. It is the transcript the run through `clang`
/// makes, so the two are compared with the same bytes.
fn transcript(outcome: &Outcome) -> Vec<u8> {
    let mut bytes = outcome.output.clone();
    bytes.extend_from_slice(format!("exit {}\n", outcome.exit).as_bytes());
    bytes
}

fn shown(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

fn outcome(text: &str) -> Outcome {
    match run(&program(text), Target::Arm64Apple, Steps::DEFAULT) {
        Ok(outcome) => outcome,
        Err(error) => panic!("the run failed: {error}"),
    }
}

fn failure(text: &str) -> InterpError {
    failure_within(text, Steps::DEFAULT)
}

fn failure_within(text: &str, limit: Steps) -> InterpError {
    match run(&program(text), Target::Arm64Apple, limit) {
        Ok(outcome) => panic!(
            "the run should have failed, and it gave:\n{}",
            shown(&transcript(&outcome))
        ),
        Err(error) => error,
    }
}

#[test]
fn every_program_gives_its_expected_transcript() {
    let mut ran = 0;
    for path in every_program() {
        let name = name_of(&path);
        let text = match fs::read_to_string(&path) {
            Ok(text) => text,
            Err(error) => panic!("cannot read {}: {error}", path.display()),
        };
        let program = program(&text);
        let needs_c = path.with_extension("c").is_file();
        assert_eq!(
            needs_c,
            NEED_C.contains(&name.as_str()),
            "`{name}` and the list of programs with C code of their own have drifted apart"
        );
        for target in [Target::Arm64Apple, Target::X8664Linux] {
            let found = run(&program, target, Steps::DEFAULT);
            if needs_c {
                // The C code is not here, so the run stops at a symbol it
                // defines, or at one of the C library the interpreter lacks.
                assert!(
                    matches!(found, Err(InterpError::UnknownSymbol(_))),
                    "`{name}` needs C code, and ran to {found:?}"
                );
                continue;
            }
            let outcome = match found {
                Ok(outcome) => outcome,
                Err(error) => panic!("`{name}` on {target:?} failed: {error}"),
            };
            let expected = read_bytes(&path.with_extension("expected"));
            let transcript = transcript(&outcome);
            assert_eq!(
                transcript,
                expected,
                "`{name}` on {target:?} printed:\n{}\nand not:\n{}",
                shown(&transcript),
                shown(&expected)
            );
        }
        if !needs_c {
            ran += 1;
        }
    }
    assert_eq!(ran, 19, "the count of programs the interpreter runs");
}

#[test]
fn a_run_is_the_same_every_time() {
    let path = programs().join("variant_memory.rir");
    let text = match fs::read_to_string(&path) {
        Ok(text) => text,
        Err(error) => panic!("cannot read {}: {error}", path.display()),
    };
    assert_eq!(outcome(&text), outcome(&text));
}

/// A program that prints each word it is given as one digit, for the tests
/// below. It is prepended to each of their texts.
const DIGIT: &str = "
variant Dec { yes; no; }
variant OptionI64 { some(i64); none; }
variant Mixed { both(i64, ptr); swapped(ptr, i64); }
variant Deep { outer(OptionI64); nothing; }
variant Shape { dot; line(i64); box(i64, ptr); }
layout Pair = struct { i64, i64 }
symbol malloc(i64) -> ptr
symbol free(ptr)
symbol memmove(ptr, ptr, i64) -> ptr
symbol putchar(int) -> int
symbol puts(ptr) -> int
symbol exit(int)
string s0 = \"ok\"

function digit(v0: i64) -> () {
b0(v0: i64):
    v1 = const 48
    v2 = add v0, v1
    v3 = callsymbol putchar(v2)
    return
}
";

fn with_digit(body: &str) -> String {
    format!("{DIGIT}\n{body}\nmain = start\n")
}

#[test]
fn a_variant_round_trips_through_memory_in_the_layout_of_the_target() {
    // `both(3, p)` of `Mixed`: the tag word 0 at 0, the word at 8 and the
    // address at 16. The words are read back one by one, and the variant as a
    // whole.
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 64
    v1 = callsymbol malloc(v0)
    v2 = const 3
    v3 = make Mixed.both(v2, v1)
    store v1, v3
    v4 = load v1 : i64
    call digit(v4)
    v5 = const 1
    v6 = elemaddr v1, i64, v5
    v7 = load v6 : i64
    call digit(v7)
    v8 = const 2
    v9 = elemaddr v1, i64, v8
    v10 = load v9 : ptr
    v11 = equal v10, v1 : Dec
    switch v11 { yes => b1, no => b6 }
b1():
    v12 = make Mixed.swapped(v1, v5)
    store v1, v12
    v13 = load v6 : ptr
    v14 = load v9 : i64
    call digit(v14)
    v15 = load v1 : Mixed
    switch v15 { both => b2, swapped => b3 }
b2(v16: i64, v17: ptr):
    unreachable
b3(v18: ptr, v19: i64):
    call digit(v19)
    v20 = equal v18, v1 : Dec
    switch v20 { yes => b4, no => b5 }
b4():
    v21 = string s0
    v22 = callsymbol puts(v21)
    callsymbol free(v1)
    return
b5():
    unreachable
b6():
    unreachable
}
",
    );
    // `b1` is reached only when the address at 16 is the one stored.
    let found = outcome(&text);
    assert_eq!(shown(&transcript(&found)), "0311ok\nexit 0\n");
}

#[test]
fn a_nested_variant_sits_inside_the_payload_of_its_holder() {
    // `outer(some(7))` of `Deep`: the outer tag at 0, the inner tag at 8 and
    // the word at 16.
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 64
    v1 = callsymbol malloc(v0)
    v2 = const 7
    v3 = make OptionI64.some(v2)
    v4 = make Deep.outer(v3)
    store v1, v4
    v5 = const 0
    v6 = elemaddr v1, i64, v5
    v7 = load v6 : i64
    call digit(v7)
    v8 = const 1
    v9 = elemaddr v1, i64, v8
    v10 = load v9 : i64
    call digit(v10)
    v11 = const 2
    v12 = elemaddr v1, i64, v11
    v13 = load v12 : i64
    call digit(v13)
    v14 = load v1 : Deep
    switch v14 { outer => b1 }
b1(v15: OptionI64):
    switch v15 { some => b2 }
b2(v16: i64):
    call digit(v16)
    v17 = sizeof Deep
    call digit(v17)
    return
}
",
    );
    let found = outcome(&text);
    // Deep is 24 bytes: printed as a digit, 24 is the byte 48 + 24, `H`.
    assert_eq!(shown(&transcript(&found)), "0077Hexit 0\n");
}

#[test]
fn a_code_address_round_trips_through_memory() {
    let text = with_digit(
        "
function four() -> (i64) {
b0():
    v0 = const 4
    return v0
}

function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    v2 = code four
    store v1, v2
    v3 = load v1 : code
    v4 = callcode v3() : () -> (i64)
    call digit(v4)
    v5 = load v1 : i64
    call digit(v5)
    return
}
",
    );
    // `four` is the second function, so its code word is 2.
    assert_eq!(shown(&transcript(&outcome(&text))), "42exit 0\n");
}

#[test]
fn memmove_copies_overlapping_bytes() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 32
    v1 = callsymbol malloc(v0)
    v2 = const 0
    v3 = const 1
    v4 = const 2
    v5 = elemaddr v1, i64, v2
    v6 = elemaddr v1, i64, v3
    v7 = elemaddr v1, i64, v4
    store v5, v3
    store v6, v4
    v8 = const 16
    v9 = callsymbol memmove(v6, v5, v8)
    v10 = load v5 : i64
    call digit(v10)
    v11 = load v6 : i64
    call digit(v11)
    v12 = load v7 : i64
    call digit(v12)
    return
}
",
    );
    assert_eq!(shown(&transcript(&outcome(&text))), "112exit 0\n");
}

#[test]
fn exit_ends_the_run_with_the_low_byte_of_its_status() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 300
    callsymbol exit(v0)
    unreachable
}
",
    );
    assert_eq!(outcome(&text).exit, 44);
}

#[test]
fn a_load_after_free_is_a_use_after_free() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    callsymbol free(v1)
    v2 = load v1 : i64
    return
}
",
    );
    assert!(matches!(failure(&text), InterpError::UseAfterFree { .. }));
}

#[test]
fn a_second_free_is_a_double_free() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    callsymbol free(v1)
    callsymbol free(v1)
    return
}
",
    );
    assert!(matches!(failure(&text), InterpError::DoubleFree { .. }));
}

#[test]
fn a_free_inside_a_block_is_refused() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 16
    v1 = callsymbol malloc(v0)
    v2 = fieldaddr v1, Pair, 1
    callsymbol free(v2)
    return
}
",
    );
    assert!(matches!(failure(&text), InterpError::InvalidFree { .. }));
}

#[test]
fn a_load_through_null_is_a_null_access() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = null
    v1 = load v0 : i64
    return
}
",
    );
    assert_eq!(failure(&text), InterpError::Null { address: 0 });
}

#[test]
fn a_field_of_null_is_a_null_access_too() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = null
    v1 = fieldaddr v0, Pair, 1
    v2 = const 5
    store v1, v2
    return
}
",
    );
    assert_eq!(failure(&text), InterpError::Null { address: 8 });
}

#[test]
fn a_load_past_the_end_of_a_block_is_out_of_bounds() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    v2 = const 1
    v3 = elemaddr inbounds v1, i64, v2
    v4 = load v3 : i64
    return
}
",
    );
    assert!(matches!(
        failure(&text),
        InterpError::OutOfBounds { size: 8, .. }
    ));
}

#[test]
fn a_variant_that_does_not_fit_its_block_is_out_of_bounds() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    v2 = make OptionI64.none()
    store v1, v2
    return
}
",
    );
    assert!(matches!(
        failure(&text),
        InterpError::OutOfBounds { size: 16, .. }
    ));
}

#[test]
fn a_write_to_a_string_is_refused() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = string s0
    v1 = const 0
    store v0, v1
    return
}
",
    );
    assert!(matches!(failure(&text), InterpError::ReadOnly { .. }));
}

#[test]
fn a_tag_that_names_no_constructor_is_refused() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 16
    v1 = callsymbol malloc(v0)
    v2 = const 5
    store v1, v2
    v3 = load v1 : OptionI64
    return
}
",
    );
    assert_eq!(
        failure(&text),
        InterpError::BadTag {
            variant: "OptionI64".to_string(),
            tag: 5
        }
    );
}

#[test]
fn a_code_word_that_names_no_function_is_refused() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    v2 = load v1 : code
    return
}
",
    );
    assert_eq!(failure(&text), InterpError::BadCode { word: 0 });
}

#[test]
fn a_call_through_code_of_other_types_is_refused() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = code digit
    callcode v0() : () -> ()
    return
}
",
    );
    assert_eq!(
        failure(&text),
        InterpError::CodeMismatch {
            function: "digit".to_string()
        }
    );
}

#[test]
fn an_unknown_symbol_is_named() {
    let text = "
symbol mystery(i64) -> i64

function start() -> () {
b0():
    v0 = const 1
    v1 = callsymbol mystery(v0)
    return
}

main = start
";
    assert_eq!(
        failure(text),
        InterpError::UnknownSymbol("mystery".to_string())
    );
}

#[test]
fn a_known_symbol_declared_with_other_types_is_refused() {
    let text = "
symbol malloc(ptr) -> ptr

function start() -> () {
b0():
    v0 = null
    v1 = callsymbol malloc(v0)
    return
}

main = start
";
    assert_eq!(
        failure(text),
        InterpError::SymbolSignature("malloc".to_string())
    );
}

#[test]
fn reaching_unreachable_is_an_error() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 1
    jump b1()
b1():
    unreachable
}
",
    );
    assert_eq!(
        failure(&text),
        InterpError::Unreachable {
            function: "start".to_string(),
            block: 1
        }
    );
}

#[test]
fn a_switch_with_no_arm_for_the_constructor_met_is_an_error() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = make OptionI64.none()
    switch v0 { some => b1 }
b1(v1: i64):
    return
}
",
    );
    assert_eq!(
        failure(&text),
        InterpError::NoArm {
            function: "start".to_string(),
            block: 0,
            ctor: "none".to_string()
        }
    );
}

#[test]
fn a_loop_that_never_ends_runs_out_of_steps() {
    let text = with_digit(
        "
function start() -> () {
b0():
    jump b1()
b1():
    jump b1()
}
",
    );
    assert_eq!(failure_within(&text, Steps(1000)), InterpError::OutOfSteps);
}

#[test]
fn the_bound_counts_every_instruction_and_every_end() {
    // Two instructions and two ends.
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 1
    v1 = const 2
    jump b1()
b1():
    return
}
",
    );
    let program = program(&text);
    assert!(run(&program, Target::Arm64Apple, Steps(4)).is_ok());
    assert_eq!(
        run(&program, Target::Arm64Apple, Steps(3)),
        Err(InterpError::OutOfSteps)
    );
}

#[test]
fn a_recursion_that_never_ends_overflows_the_stack() {
    let text = "
function down() -> () {
b0():
    call down()
    return
}

function start() -> () {
b0():
    call down()
    return
}

main = start
";
    assert_eq!(failure(text), InterpError::StackOverflow);
}

#[test]
fn a_tail_call_never_grows_the_stack() {
    // Twice as many turns as there may be frames.
    let turns = MOST_FRAMES * 2;
    let text = format!(
        "
variant Dec {{ yes; no; }}
symbol exit(int)

function spin(v0: i64) -> () cycle 0 {{
b0(v0: i64):
    v1 = const 0
    v2 = equal v0, v1 : Dec
    switch v2 {{ yes => b1, no => b2 }}
b1():
    return
b2():
    v3 = const 1
    v4 = sub v0, v3
    tailcall spin(v4)
}}

function start() -> () {{
b0():
    v0 = const {turns}
    call spin(v0)
    v1 = const 5
    callsymbol exit(v1)
    unreachable
}}

main = start
"
    );
    assert_eq!(outcome(&text).exit, 5);
}

#[test]
fn a_program_the_verifier_refuses_is_invalid() {
    // `add` of an address.
    let text = "
function start() -> () {
b0():
    v0 = null
    v1 = add v0, v0
    return
}

main = start
";
    assert!(matches!(failure(text), InterpError::Invalid(errors) if !errors.is_empty()));
}

#[test]
fn a_program_with_no_main_does_not_run() {
    let text = "
function start() -> () {
b0():
    return
}
";
    assert_eq!(failure(text), InterpError::NoMain);
}

#[test]
fn checked_arithmetic_sees_the_real_overflow() {
    let text = with_digit(
        "
function show(v0: OptionI64) -> () {
b0(v0: OptionI64):
    switch v0 { some => b1, none => b2 }
b1(v1: i64):
    call digit(v1)
    return
b2():
    v2 = const 30
    call digit(v2)
    return
}

function start() -> () {
b0():
    v0 = const 3
    v1 = const 2
    v2 = mul checked v0, v1 : OptionI64
    call show(v2)
    v3 = const 4294967296
    v4 = mul checked v3, v3 : OptionI64
    call show(v4)
    v5 = const 18446744073709551615
    v6 = add checked v5, v1 : OptionI64
    call show(v6)
    return
}
",
    );
    // 30 printed as a digit is the byte 78, `N`.
    assert_eq!(shown(&transcript(&outcome(&text))), "6NNexit 0\n");
}

#[test]
fn a_malloc_too_large_gives_null() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 18446744073709551615
    v1 = callsymbol malloc(v0)
    v2 = null
    v3 = equal v1, v2 : Dec
    switch v3 { yes => b1, no => b2 }
b1():
    v4 = const 1
    call digit(v4)
    return
b2():
    v5 = const 0
    call digit(v5)
    return
}
",
    );
    assert_eq!(shown(&transcript(&outcome(&text))), "1exit 0\n");
}
