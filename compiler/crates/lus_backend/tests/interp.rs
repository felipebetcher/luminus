//! The interpreter of the runtime IR: every program of `compiler/tests/rir/`
//! gives the transcript of its `NAME.expected`, as the run through `clang`
//! does, and each way a run goes wrong is an error of its own kind. A strict
//! run checks the facts a proof gave, and one function may be run on its own.

use std::fs;
use std::path::{Path, PathBuf};

use lus_backend::layout::Target;
use lus_backend::rir::interp::{
    InterpError, MOST_FRAMES, Outcome, Steps, Strict, Value, run, run_function, run_with,
};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::{FuncId, Program};

/// The programs that call C code of their own, in a `NAME.c` beside them. The
/// interpreter has none of that code, so each stops at the first symbol it does
/// not know.
const NEED_C: &[&str] = &[
    "array_to_c",
    "struct_after_six",
    "struct_from_block",
    "struct_nested",
    "struct_to_c",
    "struct_words",
    "variant_across_c",
    "variant_bytes",
];

/// The programs whose `NAME.c` defines data and no function. The
/// interpreter gives each declared value a place of its own that starts
/// with zeros, as the C file does, so these run here.
const C_DATA_ONLY: &[&str] = &["declared", "static_addresses"];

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
        let has_c = path.with_extension("c").is_file();
        let needs_c = has_c && !C_DATA_ONLY.contains(&name.as_str());
        assert_eq!(
            has_c,
            NEED_C.contains(&name.as_str()) || C_DATA_ONLY.contains(&name.as_str()),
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
    assert_eq!(ran, 30, "the count of programs the interpreter runs");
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
    v2 = int add i64 v0, v1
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

/// A program over `malloc`, `realloc` and `free` alone, `body` its `start`.
fn reallocating(body: &str) -> String {
    format!(
        "symbol malloc(i64) -> ptr\nsymbol realloc(ptr, i64) -> ptr\nsymbol free(ptr)\nsymbol exit(int)\n{body}\nmain = start\n"
    )
}

#[test]
fn realloc_moves_the_block_keeps_what_both_sizes_hold_and_frees_the_old_one() {
    // Two words 11 and 22, grown to four: the words stay, and the old block
    // is dead. `realloc` of null is `malloc`.
    let body = "
function start() -> () {
b0():
    v0 = const 16
    v1 = callsymbol malloc(v0)
    v2 = const 11
    store v1, v2
    v3 = const 1
    v4 = elemaddr v1, i64, v3
    v5 = const 22
    store v4, v5
    v6 = const 32
    v7 = callsymbol realloc(v1, v6)
    v8 = const 3
    v9 = elemaddr v7, i64, v8
    store v9, v3
    v10 = load v7 : i64
    v11 = elemaddr v7, i64, v3
    v12 = load v11 : i64
    v13 = int add i64 v10, v12
    v14 = null
    v15 = callsymbol realloc(v14, v0)
    callsymbol free(v15)
    callsymbol free(v7)
    callsymbol exit(v13)
    unreachable
}
";
    let found = outcome(&reallocating(body));
    assert_eq!(found.exit, 33);
    // The old address is dead once `realloc` moved it.
    let stale = "
function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    v2 = const 16
    v3 = callsymbol realloc(v1, v2)
    v4 = load v1 : i64
    return
}
";
    assert!(matches!(
        failure(&reallocating(stale)),
        InterpError::UseAfterFree { .. }
    ));
}

#[test]
fn realloc_of_a_dead_block_or_to_zero_bytes_is_an_error() {
    let freed = "
function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    callsymbol free(v1)
    v2 = callsymbol realloc(v1, v0)
    return
}
";
    assert!(matches!(
        failure(&reallocating(freed)),
        InterpError::DoubleFree { .. }
    ));
    // C leaves to the library whether `realloc` to zero bytes frees the
    // block, so a program that asks for it is refused.
    let zero = "
function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    v2 = const 0
    v3 = callsymbol realloc(v1, v2)
    return
}
";
    let error = failure(&reallocating(zero));
    assert!(
        matches!(error, InterpError::ReallocToZero { .. }),
        "{error:?}"
    );
    assert!(error.to_string().contains("zero bytes"), "{error}");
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
fn a_write_to_a_constant_is_refused_and_a_read_past_it_too() {
    let text = "
data d0: [i64; 2] = { 5, 6 }
function start() -> () {
b0():
    v0 = data d0
    v1 = const 0
    store v0, v1
    return
}
main = start
";
    assert!(matches!(failure(text), InterpError::ReadOnly { .. }));
    let text = "
data d0: [i64; 2] = { 5, 6 }
function start() -> () {
b0():
    v0 = data d0
    v1 = const 2
    v2 = elemaddr v0, i64, v1
    v3 = load v2 : i64
    return
}
main = start
";
    assert!(matches!(failure(text), InterpError::OutOfBounds { .. }));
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
    v2 = compare eq i64 v0, v1 : Dec
    switch v2 {{ yes => b1, no => b2 }}
b1():
    return
b2():
    v3 = const 1
    v4 = int sub i64 v0, v3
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
    v1 = int add i64 v0, v0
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
    v2 = checked mul i64 v0, v1 : OptionI64
    call show(v2)
    v3 = const 4294967296
    v4 = checked mul i64 v3, v3 : OptionI64
    call show(v4)
    v5 = const 18446744073709551615
    v6 = checked add i64 v5, v1 : OptionI64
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

// ---- strict runs and single functions -----------------------------------------

fn strict_failure(text: &str) -> InterpError {
    match run_with(
        &program(text),
        Target::Arm64Apple,
        Steps::DEFAULT,
        Strict::Yes,
    ) {
        Ok(outcome) => panic!(
            "the strict run should have failed, and it gave:\n{}",
            shown(&transcript(&outcome))
        ),
        Err(error) => error,
    }
}

fn strict_outcome(text: &str) -> Outcome {
    match run_with(
        &program(text),
        Target::Arm64Apple,
        Steps::DEFAULT,
        Strict::Yes,
    ) {
        Ok(outcome) => outcome,
        Err(error) => panic!("the strict run failed: {error}"),
    }
}

/// A function of a program by its name.
fn function_id(program: &Program, name: &str) -> FuncId {
    let index = program.functions.iter().position(|f| f.name == name);
    match index.and_then(|index| u32::try_from(index).ok()) {
        Some(index) => FuncId::new(index),
        None => panic!("no function is named `{name}`"),
    }
}

#[test]
fn every_program_runs_the_same_with_its_facts_checked() {
    let mut ran = 0;
    for path in every_program() {
        if path.with_extension("c").is_file() {
            continue;
        }
        let text = match fs::read_to_string(&path) {
            Ok(text) => text,
            Err(error) => panic!("cannot read {}: {error}", path.display()),
        };
        let program = program(&text);
        let trusted = run(&program, Target::Arm64Apple, Steps::DEFAULT);
        let checked = run_with(&program, Target::Arm64Apple, Steps::DEFAULT, Strict::Yes);
        assert_eq!(checked, trusted, "`{}`", name_of(&path));
        ran += 1;
    }
    assert_eq!(ran, 28);
}

#[test]
fn an_add_marked_nuw_that_wraps_is_a_wrong_fact_when_strict() {
    // The largest word plus one: a proof said it fits, and it does not.
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 18446744073709551615
    v1 = const 1
    jump b1(v0, v1)
b1(v2: i64, v3: i64):
    v4 = int addnuw i64 v2, v3
    call digit(v4)
    return
}
",
    );
    // Trusted, the sum wraps to 0 as the machine would.
    assert_eq!(outcome(&text).output, b"0");
    assert_eq!(
        strict_failure(&text),
        InterpError::FactWasWrong {
            function: "start".to_string(),
            block: 1,
            fact: "`int addnuw` of 18446744073709551615 and 1 wraps".to_string(),
        }
    );
}

#[test]
fn a_sub_or_a_mul_marked_nuw_that_wraps_is_a_wrong_fact_when_strict() {
    let sub = with_digit(
        "
function start() -> () {
b0():
    v0 = const 2
    v1 = const 3
    v2 = int subnuw i64 v0, v1
    return
}
",
    );
    assert!(matches!(
        strict_failure(&sub),
        InterpError::FactWasWrong { ref fact, block: 0, .. } if fact.starts_with("`int subnuw`")
    ));
    let mul = with_digit(
        "
function start() -> () {
b0():
    v0 = const 4294967296
    v1 = int mulnuw i64 v0, v0
    return
}
",
    );
    assert!(matches!(
        strict_failure(&mul),
        InterpError::FactWasWrong { ref fact, .. } if fact.starts_with("`int mulnuw`")
    ));
}

#[test]
fn a_plain_add_may_wrap_when_strict() {
    // Without `nuw` there is no fact to be wrong: the add of a checked sum
    // and of a hash wraps on purpose.
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 18446744073709551615
    v1 = const 2
    v2 = int add i64 v0, v1
    call digit(v2)
    return
}
",
    );
    assert_eq!(strict_outcome(&text).output, b"1");
}

#[test]
fn an_inbounds_address_that_leaves_its_block_is_a_wrong_fact_when_strict() {
    // Two words: element 2 is one past the end, which `inbounds` allows;
    // element 3 is past that.
    let text = |index: u64| {
        with_digit(&format!(
            "
function start() -> () {{
b0():
    v0 = const 16
    v1 = callsymbol malloc(v0)
    v2 = const {index}
    v3 = elemaddr inbounds v1, i64, v2
    return
}}
"
        ))
    };
    assert_eq!(strict_outcome(&text(2)).exit, 0);
    assert!(matches!(
        strict_failure(&text(3)),
        InterpError::FactWasWrong { ref function, block: 0, ref fact }
            if function == "start" && fact.starts_with("`elemaddr inbounds`")
    ));
    // Trusted, the address is only computed, never used.
    assert_eq!(outcome(&text(3)).exit, 0);
}

#[test]
fn an_address_with_no_inbounds_may_leave_its_block_when_strict() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 16
    v1 = callsymbol malloc(v0)
    v2 = const 9
    v3 = elemaddr v1, i64, v2
    return
}
",
    );
    assert_eq!(strict_outcome(&text).exit, 0);
}

#[test]
fn reaching_unreachable_is_a_wrong_fact_when_strict() {
    let text = with_digit(
        "
function start() -> () {
b0():
    jump b1()
b1():
    unreachable
}
",
    );
    assert_eq!(
        strict_failure(&text),
        InterpError::FactWasWrong {
            function: "start".to_string(),
            block: 1,
            fact: "`unreachable` was reached".to_string(),
        }
    );
}

#[test]
fn run_function_gives_what_add_base_of_closure_returns() {
    let path = programs().join("closure.rir");
    let text = match fs::read_to_string(&path) {
        Ok(text) => text,
        Err(error) => panic!("cannot read {}: {error}", path.display()),
    };
    let program = program(&text);
    let add_base = function_id(&program, "add_base");
    // The capture 10 first, then the argument 5, as `start` passes them.
    let found = run_function(
        &program,
        Target::Arm64Apple,
        add_base,
        &[Value::I64(10), Value::I64(5)],
        Steps::DEFAULT,
        Strict::Yes,
    );
    match found {
        Ok((values, outcome)) => {
            assert_eq!(values, vec![Value::I64(15)]);
            assert!(outcome.output.is_empty());
            assert_eq!(outcome.exit, 0);
        }
        Err(error) => panic!("the run failed: {error}"),
    }
}

#[test]
fn run_function_refuses_values_its_parameters_do_not_take() {
    let path = programs().join("closure.rir");
    let text = fs::read_to_string(&path).unwrap_or_default();
    let program = program(&text);
    let add_base = function_id(&program, "add_base");
    for args in [
        vec![Value::I64(10)],
        vec![Value::I64(10), Value::Ptr(5)],
        vec![Value::I64(10), Value::I64(5), Value::I64(1)],
    ] {
        let found = run_function(
            &program,
            Target::Arm64Apple,
            add_base,
            &args,
            Steps::DEFAULT,
            Strict::No,
        );
        assert_eq!(
            found,
            Err(InterpError::Arguments {
                function: "add_base".to_string()
            }),
            "{args:?}"
        );
    }
}

#[test]
fn run_function_gives_a_variant_and_what_was_printed() {
    let text = with_digit(
        "
function pick(v0: i64) -> (OptionI64) {
b0(v0: i64):
    call digit(v0)
    v1 = const 5
    v2 = compare ult i64 v0, v1 : Dec
    switch v2 { yes => b1, no => b2 }
b1():
    v3 = make OptionI64.some(v0)
    return v3
b2():
    v4 = make OptionI64.none()
    return v4
}

function start() -> () {
b0():
    return
}
",
    );
    let program = program(&text);
    let pick = function_id(&program, "pick");
    let run_pick = |number: u64| match run_function(
        &program,
        Target::Arm64Apple,
        pick,
        &[Value::I64(number)],
        Steps::DEFAULT,
        Strict::Yes,
    ) {
        Ok(found) => found,
        Err(error) => panic!("the run failed: {error}"),
    };
    let (values, outcome) = run_pick(3);
    assert_eq!(outcome.output, b"3");
    let [Value::Variant { ctor, fields, .. }] = values.as_slice() else {
        panic!("{values:?}");
    };
    assert_eq!((*ctor, fields.clone()), (0, vec![Value::I64(3)]));
    let (values, _) = run_pick(7);
    assert!(matches!(
        values.as_slice(),
        [Value::Variant { ctor: 1, fields, .. }] if fields.is_empty()
    ));
}

#[test]
fn run_function_that_exits_gives_no_values_and_the_status() {
    let text = with_digit(
        "
function stop(v0: i64) -> (i64) {
b0(v0: i64):
    callsymbol exit(v0)
    unreachable
}

function start() -> () {
b0():
    return
}
",
    );
    let program = program(&text);
    let stop = function_id(&program, "stop");
    let found = run_function(
        &program,
        Target::Arm64Apple,
        stop,
        &[Value::I64(3)],
        Steps::DEFAULT,
        Strict::Yes,
    );
    match found {
        Ok((values, outcome)) => {
            assert!(values.is_empty());
            assert_eq!(outcome.exit, 3);
        }
        Err(error) => panic!("the run failed: {error}"),
    }
}

// ---- the stack and the niche ------------------------------------------------

#[test]
fn a_slot_that_outlives_its_call_is_a_use_after_free() {
    // `keep` writes the address of its own slot where it is told to, which the
    // verifier cannot see from inside `start`, and `start` reads it after
    // `keep` returned.
    let error = failure(
        "symbol malloc(i64) -> ptr

function keep(v0: ptr) -> () {
b0(v0: ptr):
    v1 = slot i64
    store v0, v1
    return
}

function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    call keep(v1)
    v2 = load v1 : ptr
    v3 = load v2 : i64
    return
}

main = start
",
    );
    assert!(matches!(error, InterpError::UseAfterFree { .. }), "{error}");
}

#[test]
fn an_alloca_that_runs_again_ends_the_array_it_made_before() {
    let error = failure(
        "variant Dec { yes; no; }
symbol malloc(i64) -> ptr

function keep(v0: ptr, v1: ptr) -> () {
b0(v0: ptr, v1: ptr):
    store v0, v1
    return
}

function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    v2 = const 0
    jump b1(v2)
b1(v3: i64):
    v4 = const 1
    v5 = alloca i64, v4
    v6 = compare eq i64 v3, v2 : Dec
    switch v6 { yes => b2, no => b3 }
b2():
    call keep(v1, v5)
    v7 = int addnuw i64 v3, v4
    jump b1(v7)
b3():
    v8 = load v1 : ptr
    v9 = load v8 : i64
    return
}

main = start
",
    );
    assert!(matches!(error, InterpError::UseAfterFree { .. }), "{error}");
}

#[test]
fn a_slot_is_not_one_free_takes() {
    let error = failure(
        "symbol free(ptr)

function start() -> () {
b0():
    v0 = slot [i64; 2]
    callsymbol free(v0)
    return
}

main = start
",
    );
    assert!(matches!(error, InterpError::InvalidFree { .. }), "{error}");
}

#[test]
fn an_alloca_larger_than_the_memory_fills_the_stack() {
    let error = failure(
        "function start() -> () {
b0():
    v0 = const 1000000000000
    v1 = alloca [i64; 4], v0
    return
}

main = start
",
    );
    assert_eq!(error, InterpError::StackFull);
    let error = failure(
        "function start() -> () {
b0():
    v0 = const 18446744073709551615
    v1 = alloca [i64; 4], v0
    return
}

main = start
",
    );
    assert_eq!(error, InterpError::StackFull);
}

#[test]
fn a_cycle_of_tail_calls_that_makes_an_array_at_each_turn_fills_the_stack_of_the_interpreter() {
    // One frame at a time, far from the depth bound: the memory the arrays
    // took is never given back, so that a use after their end is caught, and
    // it is the memory that runs out.
    let text = "variant Dec { yes; no; }

function f(v0: i64) -> (i64) cycle 0 {
b0(v0: i64):
    v1 = const 0
    v2 = compare eq i64 v0, v1 : Dec
    switch v2 { yes => b1, no => b2 }
b1():
    return v0
b2():
    v3 = const 1000
    v4 = alloca i64, v3
    store v4, v0
    v5 = load v4 : i64
    v6 = const 1
    v7 = int subnuw i64 v5, v6
    tailcall f(v7)
}

function start() -> () {
b0():
    v0 = const 1000000
    v1 = call f(v0)
    return
}

main = start
";
    let error = failure(text);
    assert_eq!(error, InterpError::StackFull);
    assert_eq!(error.to_string(), "the interpreter's stack is full");
    let deep = InterpError::StackOverflow.to_string();
    assert!(!deep.contains("stack is full"), "{deep}");
}

#[test]
fn the_address_of_a_niche_is_never_null() {
    let error = failure(
        "variant niche Link { next(ptr); end; }

function wrap(v0: ptr) -> (Link) {
b0(v0: ptr):
    v1 = make Link.next(v0)
    return v1
}

function start() -> () {
b0():
    v0 = null
    v1 = call wrap(v0)
    return
}

main = start
",
    );
    assert_eq!(
        error,
        InterpError::NullInNiche {
            variant: "Link".to_string()
        }
    );
    assert!(error.to_string().contains("`Link`"), "{error}");
}

#[test]
fn a_niche_in_memory_is_its_address_and_null() {
    // The word under a niche is the address itself, so a `load` of an `i64`
    // there reads it back, and `end` is the word 0.
    let program = program(
        "variant niche Link { end; next(ptr); }
symbol malloc(i64) -> ptr

function start(v0: i64) -> (i64, i64) {
b0(v0: i64):
    v1 = const 8
    v2 = callsymbol malloc(v1)
    v3 = make Link.next(v2)
    store v2, v3
    v4 = load v2 : i64
    v5 = make Link.end()
    store v2, v5
    v6 = load v2 : i64
    return v4, v6
}
",
    );
    let found = run_function(
        &program,
        Target::Arm64Apple,
        FuncId::new(0),
        &[Value::I64(0)],
        Steps::DEFAULT,
        Strict::Yes,
    );
    match found {
        Ok((values, _)) => match values.as_slice() {
            [Value::I64(address), Value::I64(zero)] => {
                assert!(*address != 0);
                assert_eq!(*zero, 0);
            }
            other => panic!("the run gave {other:?}"),
        },
        Err(error) => panic!("the run failed: {error}"),
    }
}

#[test]
fn a_volatile_access_reads_and_writes_as_any_other() {
    let program = program(
        "function start(v0: ptr) -> (i64) {
b0(v0: ptr):
    v1 = slot i64
    store volatile v1, v0
    v2 = load volatile v1 : i64
    return v2
}
",
    );
    let found = run_function(
        &program,
        Target::X8664Linux,
        FuncId::new(0),
        &[Value::Ptr(4096)],
        Steps::DEFAULT,
        Strict::No,
    );
    assert_eq!(found.map(|(values, _)| values), Ok(vec![Value::I64(4096)]));
}

#[test]
fn an_exposed_address_comes_back_from_its_number() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = slot i64
    v1 = const 7
    store v0, v1
    v2 = expose v0
    v3 = fromexposed v2
    v4 = load v3 : i64
    callsymbol exit(v4)
    unreachable
}
",
    );
    assert_eq!(outcome(&text).exit, 7);
}

#[test]
fn a_number_that_was_never_exposed_names_no_cell() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = slot i64
    v1 = address v0
    v2 = fromexposed v1
    return
}
",
    );
    assert!(matches!(failure(&text), InterpError::NotExposed { .. }));
}

#[test]
fn the_number_of_a_freed_cell_names_no_cell() {
    let text = with_digit(
        "
function start() -> () {
b0():
    v0 = const 8
    v1 = callsymbol malloc(v0)
    v2 = expose v1
    callsymbol free(v1)
    v3 = fromexposed v2
    return
}
",
    );
    assert!(matches!(failure(&text), InterpError::NotExposed { .. }));
}
