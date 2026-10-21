//! The run harness: every program of `compiler/tests/rir/` is read,
//! verified, emitted, built by `clang` and run, and what it prints and the
//! status it ends with are compared with its `NAME.expected` file.
//!
//! [`RUNS`] is every program of the folder, which a test checks: a program
//! that is added has to be one the emitter builds.
//!
//! The LLVM IR written by hand under `tests/run/` proves the harness apart
//! from the emitter: it goes through [`build_and_run`], the very same function
//! the programs do.
//!
//! `clang` is never skipped. A machine with no `clang` fails these tests with
//! the driver's message, which says where to put one.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use libtest_mimic::{Arguments, Trial};
use lus_backend::driver::{BuildJob, Clang, DriverError, OptLevel, RunResult, Supported, run};
use lus_backend::layout::Target;
use lus_backend::llvm::{EmitOptions, emit};
use lus_backend::rir::Program;
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::verify::verify;

/// The programs the emitter builds, which is every program of the folder. A
/// test says so, so a program that is added and cannot be built is caught.
const RUNS: &[&str] = &[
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

/// The time a test program gets before it is killed. Every program of the
/// folder is a fraction of a second; this is only there so that a program that
/// loops cannot hang the suite.
const LIMIT: Duration = Duration::from_secs(20);

/// The folder of the test programs.
fn programs() -> PathBuf {
    lus_testkit::repo_root().join("compiler/tests/rir")
}

/// The folder of the LLVM IR written by hand for this test.
fn by_hand() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run")
}

/// The target this machine runs, or the test fails: there is nothing to build
/// and run on a third one.
fn host() -> Target {
    match Target::host() {
        Some(target) => target,
        None => panic!(
            "this machine is neither arm64 Apple nor x86-64 Linux, \
             so no program of the suite can be built for it"
        ),
    }
}

/// The C compiler, or the test fails with the message the driver wrote. A
/// missing `clang` is a failure, never a skip.
fn clang() -> Clang {
    match Clang::find() {
        Ok(found) => found,
        Err(error) => panic!("{error}"),
    }
}

/// A fresh directory for one build, under the temporary folder Cargo gives
/// this crate. One folder per program and variant, so that tests may run
/// beside each other.
fn work(parts: &[&str]) -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("run");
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

/// The bytes of a file, or the test fails.
fn read_bytes(path: &Path) -> Vec<u8> {
    match fs::read(path) {
        Ok(bytes) => bytes,
        Err(error) => panic!("cannot read {}: {error}", path.display()),
    }
}

/// The text of a file, or the test fails.
fn read_text(path: &Path) -> String {
    match fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) => panic!("cannot read {}: {error}", path.display()),
    }
}

/// LLVM IR in, what the program printed and the status it ended with out.
///
/// This is the one path from IR to a result. The programs of
/// `compiler/tests/rir/` and the IR written by hand both go through it, so
/// what the hand-written files prove holds for the programs too.
fn build_and_run(
    clang: &Clang,
    dir: &Path,
    name: &str,
    ir: &str,
    extra_c: &[PathBuf],
    opt: OptLevel,
    limit: Duration,
) -> Result<RunResult, DriverError> {
    let out = dir.join(name);
    clang.build(&BuildJob {
        ir,
        extra_c,
        out: out.clone(),
        target: host(),
        opt,
        object_only: false,
    })?;
    run(&out, limit)
}

/// The same, but the test fails with the driver's message when anything on the
/// way does.
fn must_run(
    clang: &Clang,
    dir: &Path,
    name: &str,
    ir: &str,
    extra_c: &[PathBuf],
    opt: OptLevel,
    limit: Duration,
) -> RunResult {
    match build_and_run(clang, dir, name, ir, extra_c, opt, limit) {
        Ok(result) => result,
        Err(error) => panic!("{name} at {}: {error}", opt.name()),
    }
}

/// What a `NAME.expected` file holds: everything the program printed, then a
/// last line with its status.
fn transcript(result: &RunResult) -> Vec<u8> {
    let mut bytes = result.stdout.clone();
    match result.status {
        Some(status) => bytes.extend_from_slice(format!("exit {status}\n").as_bytes()),
        None => bytes.extend_from_slice(b"killed by a signal\n"),
    }
    bytes
}

/// Says what two transcripts are, for a failure that a person has to read.
fn shown(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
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

/// The name of a program, from its path.
fn name_of(path: &Path) -> String {
    path.file_stem()
        .map(|stem| stem.to_string_lossy().into_owned())
        .unwrap_or_default()
}

/// Reads a program and verifies it, or the test fails.
fn checked_program(path: &Path) -> Program {
    let text = read_text(path);
    let program = match parse_program(&text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("{} does not read:\n{}", path.display(), lines.join("\n"));
        }
    };
    if let Err(found) = verify(&program) {
        let lines: Vec<String> = found.iter().map(ToString::to_string).collect();
        panic!("{} does not verify:\n{}", path.display(), lines.join("\n"));
    }
    program
}

fn the_list_is_the_programs_of_the_folder() {
    let mut listed: Vec<&str> = RUNS.to_vec();
    let before = listed.len();
    listed.sort_unstable();
    listed.dedup();
    assert_eq!(before, listed.len(), "a name is listed twice: {listed:?}");

    let mut names: Vec<String> = every_program().iter().map(|path| name_of(path)).collect();
    names.sort();
    let listed: Vec<String> = listed.iter().map(|name| (*name).to_string()).collect();
    assert_eq!(
        listed,
        names,
        "the list of this file and {} have drifted apart",
        programs().display()
    );
}

/// The comparison of a program's run is byte for byte, so what the harness
/// builds out of a run has to be exactly what its expected file holds. This
/// says so without needing an emitter: the file is taken apart into the run
/// it stands for, and put back together again.
fn a_transcript_is_the_shape_of_the_expected_file(path: &Path) {
    let expected = path.with_extension("expected");
    let bytes = read_bytes(&expected);
    let text = String::from_utf8_lossy(&bytes).into_owned();
    let Some(last) = text.lines().next_back() else {
        panic!("{} is empty", expected.display());
    };
    let Some(status) = last.strip_prefix("exit ") else {
        panic!("{} does not end in `exit N`", expected.display());
    };
    let Ok(status) = status.parse::<i32>() else {
        panic!("the status of {} is not a number", expected.display());
    };
    // Everything before the last line, and the line end that ends it.
    let cut = bytes.len().saturating_sub(last.len() + 1);
    let stdout = bytes.get(..cut).unwrap_or_default().to_vec();
    let result = RunResult {
        stdout,
        stderr: Vec::new(),
        status: Some(status),
    };
    assert_eq!(
        transcript(&result),
        bytes,
        "{} is not a transcript of a run",
        expected.display()
    );
}

fn this_machine_has_a_clang_the_driver_can_use() {
    let clang = clang();
    // Nothing here can fail on a supported `clang`; the point is that the
    // warning reaches a person when the version is not known to be one.
    if clang.version_is_supported() != Supported::Yes {
        let warning = clang.version_warning().unwrap_or_default();
        eprintln!("warning: {warning}");
        assert!(!warning.is_empty(), "an unsupported version says nothing");
    }
    assert!(
        !clang.version_line().is_empty(),
        "no line gave the version of {}",
        clang.program().display()
    );
}

/// A program is built at each level, with and without facts, and prints
/// what its expected file holds; the IR of one on the list compiles for
/// the other first target.
fn is_on_the_list_that_fits_it(path: &Path) {
    let clang = clang();
    let name = name_of(path);
    let program = checked_program(path);
    let expected = read_bytes(&path.with_extension("expected"));
    let c_file = path.with_extension("c");
    let extra_c: Vec<PathBuf> = if c_file.is_file() {
        vec![c_file]
    } else {
        Vec::new()
    };

    // `facts` off is `--no-attributes`: the same program, with nothing a
    // proof gave. It has to print the same thing.
    for facts in [true, false] {
        let options = EmitOptions { facts };
        let ir = match emit(&program, host(), options) {
            Ok(ir) => ir,
            Err(error) => panic!("`{name}` has no LLVM IR: {error:?}"),
        };
        let marks = if facts { "facts" } else { "no_facts" };
        for opt in [OptLevel::O0, OptLevel::O2] {
            let dir = work(&[&name, marks, opt.name()]);
            let result = must_run(&clang, &dir, &name, &ir, &extra_c, opt, LIMIT);
            let found = transcript(&result);
            assert_eq!(
                found,
                expected,
                "`{name}` at {} with {marks} printed:\n{}\nand not:\n{}\nits standard error was:\n{}",
                opt.name(),
                shown(&found),
                shown(&expected),
                shown(&result.stderr)
            );
        }
    }

    // The other first target cannot be linked here, but its IR can be
    // compiled, which is what tells us the emitter wrote IR that fits it.
    if RUNS.contains(&name.as_str()) {
        let ir = match emit(&program, Target::X8664Linux, EmitOptions { facts: true }) {
            Ok(ir) => ir,
            Err(error) => panic!("`{name}` has no LLVM IR for the other target: {error:?}"),
        };
        build_object(&clang, &name, &ir, Target::X8664Linux);
    }
}

/// Compiles IR to an object for one target, or the test fails. Nothing is
/// linked, so a target this machine cannot link for is still checked.
fn build_object(clang: &Clang, name: &str, ir: &str, target: Target) {
    if Target::host() == Some(target) {
        return;
    }
    let dir = work(&[name, "object", target.triple()]);
    let out = dir.join(format!("{name}.o"));
    let job = BuildJob {
        ir,
        extra_c: &[],
        out: out.clone(),
        target,
        opt: OptLevel::O2,
        object_only: true,
    };
    if let Err(error) = clang.build(&job) {
        panic!("`{name}` gives no object for {}: {error}", target.triple());
    }
    assert!(out.is_file(), "{} was not written", out.display());
}

/// The IR of a file written by hand for this test.
fn hand_written(name: &str) -> String {
    read_text(&by_hand().join(format!("{name}.ll")))
}

fn ir_written_by_hand_prints_and_ends_at_zero() {
    let clang = clang();
    let ir = hand_written("hello");
    for opt in [OptLevel::O0, OptLevel::O2] {
        let dir = work(&["by_hand", "hello", opt.name()]);
        let result = must_run(&clang, &dir, "hello", &ir, &[], opt, LIMIT);
        assert_eq!(shown(&transcript(&result)), "hello world\nexit 0\n");
    }
}

fn a_status_above_zero_comes_back_as_it_is() {
    let clang = clang();
    let ir = hand_written("exit3");
    let dir = work(&["by_hand", "exit3"]);
    let result = must_run(&clang, &dir, "exit3", &ir, &[], OptLevel::O2, LIMIT);
    assert_eq!(result.status, Some(3));
    assert_eq!(shown(&transcript(&result)), "exit 3\n");
}

fn a_program_a_signal_killed_has_no_status() {
    let clang = clang();
    let ir = hand_written("abort");
    let dir = work(&["by_hand", "abort"]);
    let result = must_run(&clang, &dir, "abort", &ir, &[], OptLevel::O0, LIMIT);
    assert_eq!(result.status, None, "it ended on its own");
    assert_eq!(shown(&transcript(&result)), "killed by a signal\n");
}

fn a_program_that_never_ends_is_killed_at_the_limit() {
    let clang = clang();
    let ir = hand_written("spin");
    let dir = work(&["by_hand", "spin"]);
    // A short limit: the point is the kill, and the suite should not wait.
    let limit = Duration::from_secs(2);
    let found = build_and_run(&clang, &dir, "spin", &ir, &[], OptLevel::O0, limit);
    let Err(DriverError::Timeout { limit: passed, .. }) = &found else {
        panic!("it should have been killed, and instead: {found:?}");
    };
    assert_eq!(*passed, limit);
    let text = match &found {
        Err(error) => error.to_string(),
        Ok(_) => String::new(),
    };
    assert!(text.contains("did not end"), "{text}");
}

fn ir_that_does_not_compile_carries_what_clang_said() {
    let clang = clang();
    let ir = hand_written("broken");
    let dir = work(&["by_hand", "broken"]);
    let found = build_and_run(&clang, &dir, "broken", &ir, &[], OptLevel::O0, LIMIT);
    let Err(DriverError::Failed {
        stderr, command, ..
    }) = &found
    else {
        panic!("`clang` should have refused it, and instead: {found:?}");
    };
    assert!(
        stderr.contains("nope"),
        "the error does not carry what `clang` said:\n{stderr}"
    );
    assert!(command.contains("broken.ll"), "{command}");
    // The IR is written before the build, so a person can read the file the
    // message names.
    assert!(dir.join("broken.ll").is_file(), "the IR was not written");
}

fn a_c_file_on_the_command_line_is_compiled_and_linked() {
    let clang = clang();
    let ir = hand_written("with_c");
    let extra_c = vec![by_hand().join("with_c.c")];
    for opt in [OptLevel::O0, OptLevel::O2] {
        let dir = work(&["by_hand", "with_c", opt.name()]);
        let result = must_run(&clang, &dir, "with_c", &ir, &extra_c, opt, LIMIT);
        assert_eq!(shown(&transcript(&result)), "sum 42\nexit 42\n");
    }
}

fn the_other_first_target_takes_the_same_ir_as_an_object() {
    let clang = clang();
    let other = match Target::host() {
        Some(Target::Arm64Apple) => Target::X8664Linux,
        Some(Target::X8664Linux) => Target::Arm64Apple,
        None => panic!("this machine is neither first target"),
    };
    // Nothing links here for the other target, so the object is the check.
    build_object(&clang, "hello", &hand_written("hello"), other);
}

/// A check of one program.
type OnProgram = fn(&Path);

/// A test of its own, under its name.
fn plain(name: &str, check: fn()) -> Trial {
    Trial::test(name, move || {
        check();
        Ok(())
    })
}

/// One test for each program of the folder, named `<check>::<program>`,
/// beside the tests of their own.
fn main() {
    let arguments = Arguments::from_args();
    let mut trials = vec![
        plain(
            "the_list_is_the_programs_of_the_folder",
            the_list_is_the_programs_of_the_folder,
        ),
        plain(
            "this_machine_has_a_clang_the_driver_can_use",
            this_machine_has_a_clang_the_driver_can_use,
        ),
        plain(
            "ir_written_by_hand_prints_and_ends_at_zero",
            ir_written_by_hand_prints_and_ends_at_zero,
        ),
        plain(
            "a_status_above_zero_comes_back_as_it_is",
            a_status_above_zero_comes_back_as_it_is,
        ),
        plain(
            "a_program_a_signal_killed_has_no_status",
            a_program_a_signal_killed_has_no_status,
        ),
        plain(
            "a_program_that_never_ends_is_killed_at_the_limit",
            a_program_that_never_ends_is_killed_at_the_limit,
        ),
        plain(
            "ir_that_does_not_compile_carries_what_clang_said",
            ir_that_does_not_compile_carries_what_clang_said,
        ),
        plain(
            "a_c_file_on_the_command_line_is_compiled_and_linked",
            a_c_file_on_the_command_line_is_compiled_and_linked,
        ),
        plain(
            "the_other_first_target_takes_the_same_ir_as_an_object",
            the_other_first_target_takes_the_same_ir_as_an_object,
        ),
    ];
    let cases: [(&str, OnProgram); 2] = [
        (
            "a_transcript_is_the_shape_of_every_expected_file",
            a_transcript_is_the_shape_of_the_expected_file,
        ),
        (
            "every_program_is_on_the_list_that_fits_it",
            is_on_the_list_that_fits_it,
        ),
    ];
    for (test, check) in cases {
        for path in every_program() {
            let name = format!("{test}::{}", name_of(&path));
            trials.push(Trial::test(name, move || {
                check(&path);
                Ok(())
            }));
        }
    }
    libtest_mimic::run(&arguments, trials).exit();
}
