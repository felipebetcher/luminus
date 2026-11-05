//! The exports of a program: the functions C calls, under the names the
//! linker sees (`lang.md` 5).
//!
//! `tests/exports/library.rir` has no `main`. Its exports are read, verified
//! and emitted, and `caller.c` beside it, which holds `main`, is compiled by
//! `clang` and linked with the program: what it prints is what C saw of
//! every export. The other first target takes the same program as an
//! object. The rest of the file is the rules of the text form and of the
//! verifier, one at a time.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use lus_backend::driver::{BuildJob, Clang, Link, OptLevel, run};
use lus_backend::layout::Target;
use lus_backend::llvm::{EmitError, EmitOptions, emit};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::{RirErrorKind, verify};
use lus_backend::rir::{CType, Program, Ty};

/// The folder of the program and of its C caller.
fn folder() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/exports")
}

fn read_text(path: &Path) -> String {
    match fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) => panic!("cannot read {}: {error}", path.display()),
    }
}

/// Reads a program, or the test fails.
fn read(text: &str) -> Program {
    match parse_program(text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("the program does not read:\n{}", lines.join("\n"));
        }
    }
}

/// Reads a program and verifies it, or the test fails.
fn checked(text: &str) -> Program {
    let program = read(text);
    if let Err(found) = verify(&program) {
        let lines: Vec<String> = found.iter().map(|error| error.describe(&program)).collect();
        panic!("the program does not verify:\n{}", lines.join("\n"));
    }
    program
}

/// The program of the folder.
fn library() -> Program {
    checked(&read_text(&folder().join("library.rir")))
}

/// The LLVM IR of a program for one target, or the test fails.
fn ir(program: &Program, target: Target, facts: bool) -> String {
    match emit(program, target, EmitOptions { facts }) {
        Ok(ir) => ir,
        Err(error) => panic!("the program has no LLVM IR: {error:?}"),
    }
}

/// What the verifier says of a program that reads.
fn refusals(text: &str) -> Vec<RirErrorKind> {
    let program = read(text);
    match verify(&program) {
        Ok(()) => Vec::new(),
        Err(errors) => errors.iter().map(|error| error.kind).collect(),
    }
}

fn host() -> Target {
    match Target::host() {
        Some(target) => target,
        None => panic!("this machine is neither arm64 Apple nor x86-64 Linux"),
    }
}

fn clang() -> Clang {
    match Clang::find() {
        Ok(found) => found,
        Err(error) => panic!("{error}"),
    }
}

/// A fresh directory for one build.
fn work(parts: &[&str]) -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("exports");
    for part in parts {
        dir.push(part);
    }
    // A stale file of an earlier run would be read as this run's.
    let _ = fs::remove_dir_all(&dir);
    if let Err(error) = fs::create_dir_all(&dir) {
        panic!("cannot make {}: {error}", dir.display());
    }
    dir
}

// ---- C calls the program ------------------------------------------------------

#[test]
fn a_c_caller_compiled_by_clang_calls_every_export() {
    let clang = clang();
    let program = library();
    let expected = read_text(&folder().join("caller.expected"));
    let link = vec![Link::Input(folder().join("caller.c"))];
    for facts in [true, false] {
        let ir = ir(&program, host(), facts);
        let marks = if facts { "facts" } else { "no_facts" };
        for opt in [OptLevel::O0, OptLevel::O2] {
            let dir = work(&["caller", marks, opt.name()]);
            let out = dir.join("caller");
            let job = BuildJob {
                ir: &ir,
                link: &link,
                out: out.clone(),
                target: host(),
                opt,
                object_only: false,
            };
            if let Err(error) = clang.build(&job) {
                panic!("at {} with {marks}: {error}", opt.name());
            }
            let result = match run(&out, Duration::from_secs(20)) {
                Ok(result) => result,
                Err(error) => panic!("at {} with {marks}: {error}", opt.name()),
            };
            let mut found = String::from_utf8_lossy(&result.stdout).into_owned();
            match result.status {
                Some(status) => found.push_str(&format!("exit {status}\n")),
                None => found.push_str("killed by a signal\n"),
            }
            assert_eq!(found, expected, "at {} with {marks}", opt.name());
        }
    }
}

#[test]
fn the_other_first_target_takes_the_exports_as_an_object() {
    let clang = clang();
    let other = match host() {
        Target::Arm64Apple => Target::X8664Linux,
        Target::X8664Linux => Target::Arm64Apple,
    };
    let ir = ir(&library(), other, true);
    let dir = work(&["object", other.triple()]);
    let out = dir.join("library.o");
    let job = BuildJob {
        ir: &ir,
        link: &[],
        out: out.clone(),
        target: other,
        opt: OptLevel::O2,
        object_only: true,
    };
    if let Err(error) = clang.build(&job) {
        panic!("no object for {}: {error}", other.triple());
    }
    assert!(out.is_file(), "{} was not written", out.display());
}

// ---- the LLVM an export is ------------------------------------------------------

/// The line of a module that starts so.
fn line<'a>(module: &'a str, start: &str) -> &'a str {
    module
        .lines()
        .find(|line| line.starts_with(start))
        .unwrap_or_else(|| panic!("no line starts with `{start}` in:\n{module}"))
}

#[test]
fn an_export_is_a_function_of_c_that_calls_the_function_of_the_program() {
    let module = ir(&library(), Target::Arm64Apple, true);
    // The entry has the name the linker sees, the convention of C, which is
    // the one LLVM gives a function that names none, and no `internal`.
    assert_eq!(
        line(&module, "define i64 @lus_add("),
        "define i64 @lus_add(i64 %a0, i64 %a1) nounwind {"
    );
    // The function of the program keeps its own name, linkage and convention.
    assert_eq!(
        line(&module, "define internal fastcc noundef i64 @f.add("),
        "define internal fastcc noundef i64 @f.add(i64 noundef %v0, i64 noundef %v1) nounwind {"
    );
    let entry: Vec<&str> = module
        .lines()
        .skip_while(|line| !line.starts_with("define i64 @lus_add("))
        .take_while(|line| *line != "}")
        .collect();
    assert_eq!(
        entry,
        vec![
            "define i64 @lus_add(i64 %a0, i64 %a1) nounwind {",
            "b0:",
            "  %t.0 = freeze i64 %a0",
            "  %t.1 = freeze i64 %a1",
            "  %t.2 = call fastcc noundef i64 @f.add(i64 noundef %t.0, i64 noundef %t.1)",
            "  ret i64 %t.2",
        ]
    );
}

#[test]
fn a_second_export_of_one_function_is_an_alias_of_the_first() {
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let module = ir(&library(), target, true);
        assert_eq!(
            line(&module, "@lus_sum = "),
            "@lus_sum = alias i64 (i64, i64), ptr @lus_add"
        );
        assert!(!module.contains("@lus_sum("), "{module}");
    }
}

#[test]
fn an_export_takes_and_gives_back_a_struct_as_the_c_abi_of_the_target_does() {
    let arm = ir(&library(), Target::Arm64Apple, true);
    let linux = ir(&library(), Target::X8664Linux, true);
    // Two words: in registers on both, whole on arm64 and word by word on
    // x86-64.
    assert_eq!(
        line(&arm, "define [2 x i64] @lus_swap("),
        "define [2 x i64] @lus_swap([2 x i64] %a0) nounwind {"
    );
    assert_eq!(
        line(&linux, "define { i64, i64 } @lus_swap("),
        "define { i64, i64 } @lus_swap(i64 %a0.0, i64 %a0.1) nounwind {"
    );
    // Three words: through memory both ways. The caller of arm64 passes the
    // address of a copy, and the one of x86-64 the copy itself.
    assert_eq!(
        line(&arm, "define void @lus_rotate("),
        "define void @lus_rotate(ptr sret([3 x i64]) align 8 %result, ptr noundef %a0) nounwind {"
    );
    assert_eq!(
        line(&linux, "define void @lus_rotate("),
        "define void @lus_rotate(ptr sret([3 x i64]) align 8 %result, \
         ptr noundef byval([3 x i64]) align 8 %a0) nounwind {"
    );
    // A signed integer narrower than a register is extended by its sign,
    // going in and coming back.
    assert_eq!(
        line(&arm, "define signext i16 @lus_halve("),
        "define signext i16 @lus_halve(i16 signext %a0) nounwind {"
    );
    // A struct after six words finds no register on x86-64 and is on the
    // stack.
    assert!(
        line(&linux, "define i64 @lus_seven(").contains("ptr noundef byval([2 x i64]) align 8 %a6"),
        "{}",
        line(&linux, "define i64 @lus_seven(")
    );
}

#[test]
fn a_symbol_an_export_defines_is_not_declared_too() {
    let text = "\
symbol twice(i64) -> i64

function twice_of(v0: i64) -> (i64) {
b0(v0: i64):
    v1 = int add i64 v0, v0
    return v1
}

function start() -> () {
b0():
    v0 = const 2
    v1 = callsymbol twice(v0)
    return
}

export twice(i64) -> i64 = twice_of

main = start
";
    let module = ir(&checked(text), Target::Arm64Apple, true);
    assert!(
        module.contains("define i64 @twice(i64 %a0) nounwind {"),
        "{module}"
    );
    assert!(!module.contains("declare"), "{module}");
    assert!(module.contains("call i64 @twice(i64 noundef"), "{module}");
}

// ---- the text form ----------------------------------------------------------------

#[test]
fn the_exports_print_after_the_functions_and_read_back() {
    let program = library();
    assert_eq!(program.exports.len(), 16);
    let first = &program.exports[0];
    assert_eq!(first.name, "lus_add");
    assert_eq!(
        first.params,
        vec![CType::Leaf(Ty::I64), CType::Leaf(Ty::I64)]
    );
    assert_eq!(first.result, Some(CType::Leaf(Ty::I64)));
    assert_eq!(program.exports[1].func, first.func);

    let printed = print_program(&program);
    assert!(
        printed.ends_with(
            "export lus_nothing() = nothing\n\
             export lus_wide_last(at Wide) -> i64 = wide_last\n\
             export lus_wide_of(i64) -> into Wide = wide_of\n\
             export lus_pair_flip(at Pair) -> into Pair = pair_flip\n"
        ),
        "{printed}"
    );
    assert!(
        printed.contains("export lus_seven(i64, i64, i64, i64, i64, i64, Pair) -> i64 = seven\n")
    );
    assert!(printed.contains("}\n\nexport lus_add(i64, i64) -> i64 = add\n"));
    assert!(printed.contains("export lus_halve(signed i16) -> signed i16 = halve\n"));
    assert_eq!(read(&printed), program);
}

#[test]
fn a_layout_named_as_a_mark_is_a_c_type() {
    let text = "\
layout at = struct { i64, i64 }
layout into = struct { i64, i64 }
function f(v0: i64, v1: i64) -> (i64, i64) {
b0(v0: i64, v1: i64):
    return v0, v1
}
function g(v0: ptr, v1: ptr) -> () {
b0(v0: ptr, v1: ptr):
    return
}
export plain(at) -> into = f
export marked(at at) -> into into = g
";
    let program = checked(text);
    assert_eq!(program.exports[0].at, vec![false]);
    assert!(!program.exports[0].into);
    assert_eq!(program.exports[1].at, vec![true]);
    assert!(program.exports[1].into);
    assert_eq!(read(&print_program(&program)), program);
}

#[test]
fn an_export_of_a_function_that_is_not_there_does_not_read() {
    let errors = parse_program("export out() = nobody\n")
        .err()
        .unwrap_or_default();
    let texts: Vec<String> = errors.iter().map(ToString::to_string).collect();
    assert_eq!(texts.len(), 1, "{texts:?}");
    assert!(
        texts[0].contains("no function is named `nobody`"),
        "{texts:?}"
    );
}

#[test]
fn two_exports_of_one_name_do_not_read() {
    let text = "\
function f() -> () {
b0():
    return
}
export out() = f
export out() = f
";
    let errors = parse_program(text).err().unwrap_or_default();
    let texts: Vec<String> = errors.iter().map(ToString::to_string).collect();
    assert_eq!(texts.len(), 1, "{texts:?}");
    assert!(
        texts[0].contains("an export is already named `out`"),
        "{texts:?}"
    );
}

// ---- the verifier -------------------------------------------------------------------

/// One function `f` of these parameters and results that returns what it
/// was given first, and the lines after it.
fn with_f(rest: &str) -> String {
    format!(
        "\
variant Decision {{ yes; no; }}
layout Pair = struct {{ i64, i64 }}
layout Holder = struct {{ i64, code }}

function f(v0: i64, v1: i64) -> (i64) {{
b0(v0: i64, v1: i64):
    return v0
}}

function g(v0: code) -> () {{
b0(v0: code):
    return
}}

function turn(v0: i64) -> (i64) cycle 0 {{
b0(v0: i64):
    tailcall turn(v0)
}}

{rest}"
    )
}

#[test]
fn the_c_types_of_an_export_hold_what_its_function_takes_and_gives_back() {
    assert_eq!(
        refusals(&with_f("export out(i64, i64) -> i64 = f\n")),
        vec![]
    );
    assert_eq!(refusals(&with_f("export out(Pair) -> i64 = f\n")), vec![]);
    assert_eq!(
        refusals(&with_f("export out(i64, int) -> i64 = f\n")),
        vec![]
    );
    for wrong in [
        "export out(i64) -> i64 = f\n",
        "export out(i64, i64) = f\n",
        "export out(i64, i64) -> ptr = f\n",
        "export out(i64, i32) -> i64 = f\n",
        "export out(Pair) -> Pair = f\n",
    ] {
        assert_eq!(
            refusals(&with_f(wrong)),
            vec![RirErrorKind::ExportTypes { export: 0 }],
            "{wrong}"
        );
    }
}

#[test]
fn a_c_type_that_crosses_through_a_block_is_one_address() {
    let text = |rest: &str| {
        with_f(&format!(
            "\
layout Wide = struct {{ i64, [i64; 5000] }}

function h(v0: ptr, v1: ptr) -> () {{
b0(v0: ptr, v1: ptr):
    return
}}

function k(v0: ptr, v1: i64) -> (i64) {{
b0(v0: ptr, v1: i64):
    return v1
}}

{rest}"
        ))
    };
    for right in [
        "export out(at Pair) -> into Pair = h\n",
        "export out(at Wide) -> into Wide = h\n",
        "export out(at Wide, i64) -> i64 = k\n",
    ] {
        assert_eq!(refusals(&text(right)), vec![], "{right}");
    }
    for wrong in [
        // A leaf crosses on its own, never through a block.
        "export out(at i64, i64) -> i64 = k\n",
        "export out(at Pair) -> into i64 = h\n",
        // The block of the result comes after the arguments.
        "export out(at Pair) -> into Pair = k\n",
        "export out(Pair) -> into Pair = h\n",
    ] {
        assert_eq!(
            refusals(&text(wrong)),
            vec![RirErrorKind::ExportTypes { export: 0 }],
            "{wrong}"
        );
    }
    // A struct of more leaves than a struct lists crosses through a block
    // alone.
    assert!(
        refusals(&text("export out(Wide, i64) -> i64 = k\n"))
            .iter()
            .any(|kind| matches!(kind, RirErrorKind::TooManyLeaves(_)))
    );
}

#[test]
fn an_export_names_a_function_with_no_cycle() {
    assert_eq!(
        refusals(&with_f("export out(i64) -> i64 = turn\n")),
        vec![RirErrorKind::ExportInACycle { export: 0 }]
    );
}

#[test]
fn no_code_address_crosses_to_c_through_an_export() {
    let found = refusals(&with_f("export out(code) = g\n"));
    assert!(
        matches!(
            found.as_slice(),
            [RirErrorKind::CodeCrossesFromC { export: 0, .. }]
        ),
        "{found:?}"
    );
    let found = refusals(&with_f("export out(Holder) -> i64 = f\n"));
    assert!(
        matches!(
            found.first(),
            Some(RirErrorKind::CodeCrossesFromC { export: 0, .. })
        ),
        "{found:?}"
    );
}

#[test]
fn the_name_of_an_export_is_one_c_has_for_it_alone() {
    // `main` is the entry point of a program that has one.
    let text = with_f(
        "function start() -> () {\nb0():\n    return\n}\n\nexport main(i64, i64) -> i64 = f\n\nmain = start\n",
    );
    assert_eq!(
        refusals(&text),
        vec![RirErrorKind::ExportName { export: 0 }]
    );
    // With no `main` the name is free: C looks for it there.
    assert_eq!(
        refusals(&with_f("export main(i64, i64) -> i64 = f\n")),
        vec![]
    );
    // A symbol of the name with other C types is another function to C.
    let text = with_f("export out(i64, i64) -> i64 = f\n").replacen(
        "layout Pair",
        "symbol out(i64) -> i64\nlayout Pair",
        1,
    );
    assert_eq!(
        refusals(&text),
        vec![RirErrorKind::ExportName { export: 0 }]
    );
    let text = with_f("export out(i64, i64) -> i64 = f\n").replacen(
        "layout Pair",
        "symbol out(i64, i64) -> i64\nlayout Pair",
        1,
    );
    assert_eq!(refusals(&text), vec![]);
}

#[test]
fn an_export_of_a_function_of_a_cycle_has_no_llvm() {
    let program = read(&with_f("export out(i64) -> i64 = turn\n"));
    let found = emit(&program, Target::Arm64Apple, EmitOptions { facts: true });
    assert!(
        matches!(&found, Err(EmitError::Broken(text)) if text.contains("a function of a cycle")),
        "{found:?}"
    );
}
