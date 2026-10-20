//! The programs of `compiler/tests/build/`, through the command: each
//! `NAME/main.lus` is built with `lus build`, with the facts of its proofs
//! and without them (`--no-attributes`), on this machine's target, and run.
//! Every program is given `std/` and `examples/` as roots, so it may import
//! the library and the whole programs of the repository.
//! A case may be one of those whole programs: `NAME.example` holds its path
//! from the repository root, and the program is built from where it is.
//! What it prints and the status it ends with are its `NAME.expected`. What
//! `lus dump rir` prints of it is its `NAME.rir`. A case with a `NAME.c`
//! beside it declares symbols that file defines: the command writes the IR,
//! and the IR is built with the C file at the level the command builds.
//!
//! `clang` is never skipped. A machine with no `clang` fails these tests with
//! the driver's message, which says where to put one.
//!
//! `fail/` holds programs that `lus check` accepts and `lus build` refuses,
//! each with `//~ ERROR` markers on the lines that owe an error. The build
//! has to report exactly the codes and lines the markers expect, and what it
//! writes is the snapshot `NAME.expected` beside the case.
//!
//! Write `LUS_BLESS=1` in the environment to record the `.rir` and the
//! `fail/` snapshots again, and read each one against its program before it
//! is kept.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use lus_backend::driver::{BuildJob, Clang, OptLevel, RunResult, ir_path, run};
use lus_backend::layout::Target;
use lus_backend::rir::interp::{Steps, Strict, run_with, run_with_threads};
use lus_backend::rir::parse::parse_program;
use lus_testkit::{expectations, repo_root, snapshot};

/// The programs the command cannot build yet, each with the code of the
/// first error it gives. The test asserts this list is exact.
const WAITS: &[(&str, &str)] = &[];

/// The time a program gets before it is killed. Every program of the folder
/// takes a fraction of a second; the limit only keeps a loop from hanging the
/// suite.
const LIMIT: Duration = Duration::from_secs(20);

/// Where the programs are.
fn cases_dir() -> PathBuf {
    repo_root().join("compiler").join("tests").join("build")
}

/// The path of the whole program a case names, when `NAME.example` is there:
/// its one line, from the repository root.
fn example_of(name: &str) -> Option<PathBuf> {
    let named = fs::read_to_string(cases_dir().join(format!("{name}.example"))).ok()?;
    Some(repo_root().join(named.trim()))
}

/// The name of every program, in order, and none when the folder is not
/// there: a folder with a `main.lus`, or a `NAME.example`.
fn cases() -> Vec<String> {
    let Ok(listing) = fs::read_dir(cases_dir()) else {
        return Vec::new();
    };
    let mut found: Vec<String> = listing
        .filter_map(Result::ok)
        .filter_map(|entry| {
            let path = entry.path();
            if path.join("main.lus").is_file() {
                return Some(entry.file_name().to_string_lossy().into_owned());
            }
            let is_example = path.extension().is_some_and(|ext| ext == "example");
            let stem = path.file_stem().filter(|_| is_example)?;
            Some(stem.to_string_lossy().into_owned())
        })
        .collect();
    found.sort();
    found
}

/// The file of a program, as the command is given it.
fn main_of(name: &str) -> String {
    example_of(name)
        .unwrap_or_else(|| cases_dir().join(name).join("main.lus"))
        .to_string_lossy()
        .into_owned()
}

/// The directory the programs import the library from.
fn std_root() -> String {
    repo_root().join("std").to_string_lossy().into_owned()
}

/// The directory of the whole programs of the repository, so that a program
/// here may import one of them.
fn examples_root() -> String {
    repo_root().join("examples").to_string_lossy().into_owned()
}

/// The value of `--root` for the library: its name and its directory.
fn std_arg() -> String {
    format!("std={}", std_root())
}

/// The value of `--root` for the whole programs: their name and directory.
fn examples_arg() -> String {
    format!("examples={}", examples_root())
}

/// Runs the command on these arguments and gives the status, the standard
/// output and the standard error.
fn call(args: &[&str]) -> (u8, String, String) {
    let args: Vec<String> = args.iter().map(|arg| (*arg).to_string()).collect();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run(&args, &mut out, &mut err);
    (
        status,
        String::from_utf8(out).unwrap_or_default(),
        String::from_utf8(err).unwrap_or_default(),
    )
}

/// A fresh directory of this test, under the one Cargo gives the test binary.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("build")
        .join(name);
    // A stale program of an earlier run would be run as this one.
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)
        .unwrap_or_else(|error| panic!("cannot make {}: {error}", dir.display()));
    dir
}

/// The C compiler, or the test fails with the message the driver wrote. A
/// missing `clang` is a failure, never a skip.
fn require_clang() {
    if let Err(error) = Clang::find() {
        panic!("{error}");
    }
}

/// The code of the first error the command wrote, as `LUSnnnn`.
fn first_code(err: &str) -> String {
    err.split("error[")
        .nth(1)
        .and_then(|rest| rest.split(']').next())
        .unwrap_or("no code")
        .to_string()
}

/// What a `NAME.expected` file holds: everything the program printed, then a
/// last line with its status.
fn transcript(result: &RunResult) -> String {
    let mut text = String::from_utf8_lossy(&result.stdout).into_owned();
    match result.status {
        Some(status) => text.push_str(&format!("exit {status}\n")),
        None => text.push_str("killed by a signal\n"),
    }
    text
}

/// Builds one program with the command, with or without the facts, runs it,
/// and says what went wrong, if anything. A build that fails gives the code of
/// its first error, which is how a program waits.
fn build_and_run(dir: &Path, name: &str, attributes: bool) -> Result<String, BuildFailed> {
    let variant = if attributes { "facts" } else { "no-facts" };
    let out = dir.join(format!("{name}-{variant}"));
    let out_arg = out.to_string_lossy().into_owned();
    let std = std_arg();
    let examples = examples_arg();
    let file = main_of(name);
    let mut args = vec![
        "build",
        "--root",
        std.as_str(),
        "--root",
        examples.as_str(),
        "-o",
        out_arg.as_str(),
    ];
    if !attributes {
        args.push("--no-attributes");
    }
    let c_file = cases_dir().join(format!("{name}.c"));
    let with_c = c_file.is_file();
    // The command links what it builds, and the symbols of the C file are
    // not there yet: the IR it writes is built again with the file.
    if with_c {
        args.push("--emit-ir");
        let _ = fs::remove_file(ir_path(&out));
    }
    args.push(file.as_str());
    let (status, _, err) = call(&args);
    let linked = status == 0 || (with_c && status == 2 && ir_path(&out).is_file());
    if !linked {
        return Err(BuildFailed {
            code: first_code(&err),
            said: format!("{name} ({variant}) did not build, status {status}:\n{err}"),
        });
    }
    if with_c {
        let ir = fs::read_to_string(ir_path(&out)).map_err(|error| BuildFailed {
            code: "no code".to_string(),
            said: format!("{name} ({variant}) wrote no IR: {error}"),
        })?;
        let clang = Clang::find().unwrap_or_else(|error| panic!("{error}"));
        let target = Target::host().unwrap_or_else(|| panic!("this machine is no target"));
        let job = BuildJob {
            ir: &ir,
            extra_c: std::slice::from_ref(&c_file),
            out: out.clone(),
            target,
            opt: OptLevel::O2,
            object_only: false,
        };
        clang.build(&job).map_err(|error| BuildFailed {
            code: "no code".to_string(),
            said: format!("{name} ({variant}) did not link with {name}.c: {error}"),
        })?;
    }
    let ran = run(&out, LIMIT).map_err(|error| BuildFailed {
        code: "no code".to_string(),
        said: format!("{name} ({variant}) did not run: {error}"),
    })?;
    Ok(transcript(&ran))
}

/// A program the command did not build: the code of its first error and all
/// that it said.
struct BuildFailed {
    code: String,
    said: String,
}

#[test]
fn every_program_builds_and_runs_as_expected_with_and_without_facts() {
    require_clang();
    let dir = scratch("programs");
    let mut waiting: Vec<(String, String)> = Vec::new();
    let mut failures: Vec<String> = Vec::new();
    for name in cases() {
        let expected = fs::read_to_string(cases_dir().join(format!("{name}.expected")))
            .unwrap_or_else(|error| panic!("{name}.expected: {error}"));
        for attributes in [true, false] {
            match build_and_run(&dir, &name, attributes) {
                Ok(got) if got == expected => {}
                Ok(got) => failures.push(format!(
                    "{name} (attributes: {attributes}) printed\n{got}and not\n{expected}"
                )),
                Err(failed) => {
                    let waits = WAITS
                        .iter()
                        .any(|(wait, code)| *wait == name && *code == failed.code);
                    if !waits {
                        failures.push(failed.said);
                    }
                    if attributes {
                        waiting.push((name.clone(), failed.code));
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    let wanted: Vec<(String, String)> = WAITS
        .iter()
        .map(|(name, code)| (name.to_string(), code.to_string()))
        .collect();
    assert_eq!(
        waiting, wanted,
        "the list of programs that wait is not exact"
    );
}

/// The LLVM IR the command writes for one program, with or without the
/// facts.
fn ir_of(dir: &Path, name: &str, attributes: bool) -> String {
    let variant = if attributes { "facts" } else { "no-facts" };
    let out = dir.join(format!("{name}-{variant}"));
    let out_arg = out.to_string_lossy().into_owned();
    let std = std_arg();
    let file = main_of(name);
    let mut args = vec!["build", "--root", std.as_str(), "--emit-ir", "-o", &out_arg];
    if !attributes {
        args.push("--no-attributes");
    }
    args.push(file.as_str());
    let (status, _, err) = call(&args);
    assert_eq!(status, 0, "{name} ({variant}) did not build:\n{err}");
    let ir = ir_path(&out);
    fs::read_to_string(&ir).unwrap_or_else(|error| panic!("cannot read {}: {error}", ir.display()))
}

/// The line that defines the function of that name in the IR.
fn define_of<'a>(ir: &'a str, function: &str) -> &'a str {
    let wanted = format!("@f.main_d{function}(");
    ir.lines()
        .find(|line| line.starts_with("define ") && line.contains(&wanted))
        .unwrap_or_else(|| panic!("no function {function} in\n{ir}"))
}

#[test]
fn an_address_is_noalias_only_where_the_body_reaches_its_cell_through_it() {
    require_clang();
    let dir = scratch("alias-ir");
    let ir = ir_of(&dir, "alias", true);
    // `both` gives the access to the cell of `p` to `poke`, which uses it at
    // a copy of the address: nothing is said of `p` but that it is no null.
    // The record at `b` is only read, through `b`.
    assert_eq!(
        define_of(&ir, "both"),
        "define internal fastcc noundef i64 @f.main_dboth(ptr noundef nonnull %v0, \
         ptr noundef noalias readonly nonnull dereferenceable(8) %v1) \
         mustprogress willreturn nounwind {"
    );
    // The `p` of `poke` is erased, and so is no parameter.
    assert_eq!(
        define_of(&ir, "poke"),
        "define internal fastcc void @f.main_dpoke(\
         ptr noundef noalias readonly nonnull dereferenceable(8) %v0) \
         mustprogress willreturn nounwind {"
    );
    // `put` writes through `p` with the access it is given, and `twice`
    // gives both to `put`.
    assert_eq!(
        define_of(&ir, "put"),
        "define internal fastcc void @f.main_dput(\
         ptr noundef noalias nonnull dereferenceable(8) %v0, i64 noundef %v1) \
         mustprogress willreturn nounwind {"
    );
    assert_eq!(
        define_of(&ir, "twice"),
        "define internal fastcc void @f.main_dtwice(\
         ptr noundef noalias nonnull dereferenceable(8) %v0) \
         mustprogress willreturn nounwind {"
    );
    // Without the facts nothing is said of any address.
    let plain = ir_of(&dir, "alias", false);
    for function in ["both", "poke", "put", "twice"] {
        let line = define_of(&plain, function);
        for word in ["noalias", "readonly", "nonnull", "dereferenceable"] {
            assert!(!line.contains(word), "{line}");
        }
    }
}

#[test]
fn a_returned_ref_is_never_null_and_a_re_export_is_an_alias_or_no_symbol() {
    require_clang();
    let dir = scratch("exports-ir");
    let ir = ir_of(&dir, "exports", true);
    assert_eq!(
        define_of(&ir, "same"),
        "define internal fastcc noundef nonnull ptr @f.main_dsame(ptr noundef nonnull %v0) \
         mustprogress willreturn nounwind {"
    );
    // A re-export of a function of the program is the same symbol under
    // another name, and a re-export of `puts` is no symbol (`lang.md` 5).
    assert!(
        ir.lines()
            .any(|line| line == "@again = alias ptr (ptr), ptr @same"),
        "{ir}"
    );
    assert!(!ir.contains("@say"), "{ir}");
    let plain = ir_of(&dir, "exports", false);
    assert!(!define_of(&plain, "same").contains("nonnull"), "{plain}");
}

/// The lines of the IR that hold this instruction.
fn lines_with<'a>(ir: &'a str, instruction: &str) -> Vec<&'a str> {
    ir.lines()
        .filter(|line| line.trim_start().starts_with(instruction) || line.contains(instruction))
        .collect()
}

#[test]
fn a_load_and_a_store_of_a_packed_field_are_at_alignment_one() {
    require_clang();
    let dir = scratch("packed-ir");
    let ir = ir_of(&dir, "packed", true);
    // The two fields of `stamp` are stored through the address of the
    // record, and `main` loads them back: none of the four may be told
    // aligned for its type (`lang.md` section 5).
    for (instruction, ty) in [("store i32", "i32"), ("store i64", "i64")] {
        let found = lines_with(&ir, instruction);
        assert!(!found.is_empty(), "no {ty} is stored in\n{ir}");
        for line in found {
            assert!(line.ends_with(", align 1"), "{line}");
        }
    }
    for instruction in ["= load i32", "= load i64"] {
        let found = lines_with(&ir, instruction);
        assert!(!found.is_empty(), "no `{instruction}` in\n{ir}");
        for line in found {
            assert!(line.ends_with(", align 1"), "{line}");
        }
    }
    // The byte before them needs no mark: every address is aligned for it.
    assert!(ir.contains("alloca [13 x i8], align 1"), "{ir}");
}

#[test]
fn copy_bytes_is_memcpy_and_freeze_bytes_a_load_a_freeze_and_a_store() {
    require_clang();
    let dir = scratch("bytes-ir");
    let ir = ir_of(&dir, "copy_padding", true);
    // The whole record, padding included, in one call.
    let copies = lines_with(&ir, "call ptr @memcpy(");
    assert_eq!(copies.len(), 1, "{ir}");
    assert!(copies[0].ends_with("i64 noundef 24)"), "{}", copies[0]);
    let ir = ir_of(&dir, "frozen", true);
    let at = |text: &str| {
        ir.lines()
            .position(|line| line.contains(text))
            .unwrap_or_else(|| panic!("no `{text}` in\n{ir}"))
    };
    let (load, freeze, store) = (at("= load i8"), at("= freeze i8"), at("store i8"));
    assert!(load < freeze && freeze < store, "{ir}");
}

#[test]
fn a_cell_written_through_a_copy_of_its_address_is_read_again_at_every_level() {
    require_clang();
    let clang = Clang::find().unwrap_or_else(|error| panic!("{error}"));
    let target = Target::host().unwrap_or_else(|| panic!("this machine is no target"));
    let dir = scratch("alias-levels");
    let expected = fs::read_to_string(cases_dir().join("alias.expected"))
        .unwrap_or_else(|error| panic!("alias.expected: {error}"));
    for attributes in [true, false] {
        let ir = ir_of(&dir, "alias", attributes);
        for opt in [OptLevel::O0, OptLevel::O2] {
            let out = dir.join(format!("alias-{attributes}-{}", opt.name()));
            let job = BuildJob {
                ir: &ir,
                extra_c: &[],
                out: out.clone(),
                target,
                opt,
                object_only: false,
            };
            clang
                .build(&job)
                .unwrap_or_else(|error| panic!("{}: {error}", opt.name()));
            let ran = run(&out, LIMIT).unwrap_or_else(|error| panic!("{}: {error}", opt.name()));
            assert_eq!(
                transcript(&ran),
                expected,
                "attributes: {attributes}, at {}",
                opt.name()
            );
        }
    }
}

#[test]
fn dump_rir_of_every_program_is_its_snapshot() {
    let std = std_arg();
    let examples = examples_arg();
    let mut failures: Vec<String> = Vec::new();
    for name in cases() {
        let file = main_of(&name);
        let (status, out, err) = call(&["dump", "rir", "--root", &std, "--root", &examples, &file]);
        if status != 0 {
            if !WAITS.iter().any(|(wait, _)| *wait == name) {
                failures.push(format!("{name}: status {status}\n{err}"));
            }
            continue;
        }
        assert!(err.is_empty(), "{name}: {err}");
        let path = cases_dir().join(format!("{name}.rir"));
        // A program that has no snapshot yet gets one only when it is
        // blessed; the others are compared.
        if path.is_file() || std::env::var_os("LUS_BLESS").is_some() {
            snapshot(&path, &out);
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// The programs that spawn a thread and have a path of their own where no
/// thread can be made: `halves` sums both halves in `main`,
/// `held_thread_state` reads the state it is given back, and the others go
/// through `threads.start`, which runs the work in the thread that asked.
const WITHOUT_THREADS: &[&str] = &[
    "halves",
    "flag",
    "mutex_counter",
    "arc_shared",
    "held_thread_state",
];

#[test]
fn a_program_where_no_thread_can_be_made_ends_as_it_does_with_threads() {
    // The interpreter makes no thread when its bound is 0, and gives what
    // `pthread_create` gives when the system has no room: the `.Error` of
    // `spawn` is taken where a built program would take it (`lang.md` 4.2).
    let target = Target::host().unwrap_or_else(|| panic!("this machine is no target"));
    for name in WITHOUT_THREADS {
        let read = |file: String| {
            let path = cases_dir().join(file);
            fs::read_to_string(&path)
                .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()))
        };
        let program = parse_program(&read(format!("{name}.rir")))
            .unwrap_or_else(|errors| panic!("{name}.rir does not read: {errors:?}"));
        let outcome = run_with_threads(&program, target, Steps::DEFAULT, Strict::Yes, 0)
            .unwrap_or_else(|error| panic!("{name} stopped with no thread: {error}"));
        let mut said = String::from_utf8_lossy(&outcome.output).into_owned();
        said.push_str(&format!("exit {}\n", outcome.exit));
        assert_eq!(
            said,
            read(format!("{name}.expected")),
            "{name}, with no thread"
        );
    }
}

/// The programs that hold an array of more leaves than a value lists in a
/// slot of the frame and move it by `memcpy` (`lang.md` 5).
const HELD: &[&str] = &[
    "held_argument",
    "held_copy",
    "held_cycle",
    "held_repeat",
    "held_result",
    "held_state",
    "held_constant",
    "held_thread",
    "held_thread_state",
    "held_variant",
];

#[test]
fn a_held_array_runs_in_the_interpreter_as_it_runs_built() {
    // The interpreter refuses a `memcpy` between two ranges that overlap, a
    // load from a slot whose frame is gone, and a fact that does not hold,
    // which a block shared by two values would break.
    let target = Target::host().unwrap_or_else(|| panic!("this machine is no target"));
    for name in HELD {
        let read = |file: String| {
            let path = cases_dir().join(file);
            fs::read_to_string(&path)
                .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()))
        };
        let program = parse_program(&read(format!("{name}.rir")))
            .unwrap_or_else(|errors| panic!("{name}.rir does not read: {errors:?}"));
        let outcome = run_with(&program, target, Steps::DEFAULT, Strict::Yes)
            .unwrap_or_else(|error| panic!("{name} stopped in the interpreter: {error}"));
        let mut said = String::from_utf8_lossy(&outcome.output).into_owned();
        said.push_str(&format!("exit {}\n", outcome.exit));
        assert_eq!(said, read(format!("{name}.expected")), "{name}");
    }
}

/// Where the programs the build refuses are.
fn fail_dir() -> PathBuf {
    cases_dir().join("fail")
}

/// The name of every program of `fail/`, in order, and none when the folder
/// is not there.
fn fail_cases() -> Vec<String> {
    let dir = fail_dir();
    let Ok(listing) = fs::read_dir(&dir) else {
        return Vec::new();
    };
    let mut found: Vec<String> = listing
        .filter_map(Result::ok)
        .filter(|entry| entry.path().join("main.lus").is_file())
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect();
    found.sort();
    found
}

/// The text with every path of this machine written from the repository
/// root, so that a snapshot holds what a run from there prints.
fn from_the_repository(text: &str) -> String {
    let root = repo_root().to_string_lossy().into_owned();
    text.replace(&format!("{root}/"), "")
}

/// One error as the harness compares it: the file as the repository writes
/// it, the 1-based line it points at, and its code.
type Found = (String, u32, String);

/// The file, the line and the code of every error in the text a build wrote.
/// An error writes `error[CODE]: ...` and the place it points at on the next
/// line.
fn errors_of_text(text: &str) -> BTreeSet<Found> {
    let mut found = BTreeSet::new();
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        let Some(rest) = line.strip_prefix("error[") else {
            continue;
        };
        let Some((code, _)) = rest.split_once(']') else {
            continue;
        };
        let place = lines
            .next()
            .and_then(|next| next.split_once("--> "))
            .map(|(_, place)| place.to_string())
            .unwrap_or_default();
        let mut parts = place.rsplitn(3, ':');
        let _column = parts.next();
        let number = parts
            .next()
            .and_then(|number| number.parse::<u32>().ok())
            .unwrap_or(0);
        let file = parts.next().unwrap_or_default().to_string();
        found.insert((file, number, code.to_string()));
    }
    found
}

/// What the markers of a program of `fail/` expect. A marker that could not
/// be read is a typo, so the count of `//~` has to be the number read.
fn markers_of(name: &str) -> BTreeSet<Found> {
    let path = fail_dir().join(name).join("main.lus");
    let text = fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
    let expected = expectations(&text);
    assert_eq!(
        text.matches("//~").count(),
        expected.len(),
        "{name} has a marker that cannot be read"
    );
    let file = from_the_repository(&path.to_string_lossy());
    expected
        .into_iter()
        .map(|(line, code)| (file.clone(), line, code))
        .collect()
}

#[test]
fn every_program_of_fail_is_refused_with_what_its_markers_say() {
    let dir = scratch("refused");
    let std = std_arg();
    let examples = examples_arg();
    let names = fail_cases();
    let mut failures: Vec<String> = Vec::new();
    for name in names {
        let expected = markers_of(&name);
        if expected.is_empty() {
            failures.push(format!("{name} has no marker"));
            continue;
        }
        let file = fail_dir()
            .join(&name)
            .join("main.lus")
            .to_string_lossy()
            .into_owned();
        let out = dir.join(&name);
        let out_arg = out.to_string_lossy().into_owned();
        let (status, stdout, err) = call(&[
            "build", "--root", &std, "--root", &examples, "-o", &out_arg, &file,
        ]);
        let err = from_the_repository(&err);
        if status != 1 || !stdout.is_empty() || out.exists() {
            failures.push(format!(
                "{name}: a refused build exits with 1 and writes nothing, and this one \
                 exited with {status}\n{err}"
            ));
            continue;
        }
        let found = errors_of_text(&err);
        if found != expected {
            failures.push(format!(
                "{name}: the markers expect {expected:?} and the build reported {found:?}\n{err}"
            ));
            continue;
        }
        snapshot(&fail_dir().join(format!("{name}.expected")), &err);
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// The modules a root holds: the stem of every `.lus` file at its top.
fn modules_of(root: &str) -> BTreeSet<String> {
    let listing = fs::read_dir(root).unwrap_or_else(|error| panic!("cannot read {root}: {error}"));
    listing
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "lus"))
        .filter_map(|path| {
            path.file_stem()
                .map(|stem| stem.to_string_lossy().into_owned())
        })
        .collect()
}

#[test]
fn the_two_roots_name_no_module_twice_and_no_module_main() {
    // A module is found in the first root that has it, so a name in both
    // would make the examples root answer for nothing, and a `main` there
    // would be what every program's own file is called.
    let std = modules_of(&std_root());
    let examples = modules_of(&examples_root());
    assert!(examples.contains("binary_search"), "{examples:?}");
    let both: Vec<&String> = std.intersection(&examples).collect();
    assert!(both.is_empty(), "{both:?}");
    assert!(!std.contains("main") && !examples.contains("main"));
}

/// A value outside a cell holds at most 4096 leaves. An array past it is
/// held in a slot of the frame (`lang.md` 5), but a record of two arrays of
/// 3000 words is not: each array is a value, and the record lists 6000
/// leaves. That is a limit of the compiler, LUS9002 of `lang.md` 8, and the
/// error names the limit; it is not LUS9001, which says that something is
/// not built yet.
#[test]
fn a_value_of_more_leaves_than_the_compiler_lowers_is_a_limit() {
    let dir = scratch("too_many_leaves");
    let main = dir.join("main.lus");
    fs::write(
        &main,
        "(Host) = std.effects;\n\
         first = function (xs: (a: Array(u64, 3000), b: Array(u64, 3000))) -> u64 {\n    \
             7\n\
         };\n\
         pub main = function (host: Host) -> (host) {\n    \
             y = first(xs = (a = [0; 3000], b = [1; 3000]));\n\
         };\n",
    )
    .unwrap_or_else(|error| panic!("cannot write main.lus: {error}"));
    let std = std_arg();
    let out = dir.join("too_many_leaves").to_string_lossy().into_owned();
    let main = main.to_string_lossy().into_owned();
    let (status, _, err) = call(&["build", "--root", &std, "-o", &out, &main]);
    assert_eq!(status, 1, "{err}");
    assert_eq!(first_code(&err), "LUS9002", "{err}");
    assert!(err.contains("more than 4096 leaves"), "{err}");
    assert!(!err.contains("LUS9001"), "{err}");
}

#[test]
fn an_extern_of_a_file_of_the_program_named_like_one_of_the_library_is_its_own() {
    // The names the compiler knows are those of the files under the root
    // `std` (`lang.md` 2.9): `free` of the program's own `memory.lus` is a
    // C symbol of its type, and no row of the backend's table.
    require_clang();
    let dir = scratch("own_memory");
    let app = dir.join("app");
    fs::create_dir_all(&app).unwrap_or_else(|error| panic!("cannot make the root: {error}"));
    let files = [
        ("memory.lus", "pub extern free: function (x: u64) -> u64;\n"),
        (
            "main.lus",
            "(Host, exit) = std.effects;\n\
             (free) = app.memory;\n\
             \n\
             main = function (host: Host) -> (host) {\n    \
                 exit(status = free(x = 3));\n\
             };\n",
        ),
    ];
    for (name, text) in files {
        fs::write(app.join(name), text)
            .unwrap_or_else(|error| panic!("cannot write {name}: {error}"));
    }
    let std = std_arg();
    let root = format!("app={}", app.to_string_lossy());
    let out = dir.join("own_memory").to_string_lossy().into_owned();
    let main = app.join("main.lus").to_string_lossy().into_owned();
    let (status, _, err) = call(&["build", "--root", &std, "--root", &root, "-o", &out, &main]);
    assert_eq!(status, 0, "{err}");
    assert_ne!(first_code(&err), "LUS9003", "{err}");
}
