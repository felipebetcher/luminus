//! The programs of `compiler/tests/build/`, through the command: each
//! `NAME/main.lus` is built with `lus build`, with the facts of its proofs
//! and without them (`--no-attributes`), on this machine's target, and run.
//! Every program is given `std/` and `examples/` as roots, so it may import
//! the library and the whole programs of the repository.
//! A case may be one of those whole programs: `NAME.example` holds its path
//! from the repository root, and the program is built from where it is.
//! A program runs in the directory of this test it is built in, so a file it
//! makes by a relative path is made there.
//! What it prints and the status it ends with are its `NAME.expected`. A
//! program that runs on one machine only, as one over io_uring, has
//! `NAME.TARGET.expected` instead, with `TARGET` the name `--target` takes:
//! the other machine builds it and does not run it. What
//! `lus dump rir` prints of it is its `NAME.rir`. A case with a `NAME.c`
//! beside it declares symbols that file defines, and the command links the
//! file with the program. A case of more than one file is given its own
//! directory as the root `case` too, so `main.lus` reaches `NAME/other.lus`
//! as `case.other`.
//!
//! `clang` is never skipped. A machine with no `clang` fails these tests with
//! the driver's message, which says where to put one.
//!
//! `fail/` holds programs that `lus check` accepts and `lus build` refuses,
//! each with `//~ ERROR` markers on the lines that owe an error. The build
//! has to report exactly the codes and lines the markers expect. What it
//! writes is the snapshot `NAME.expected` beside a case whose text is what
//! it tests, as the doc of `lus_testkit` says, and every code the cases mark
//! has such a case. A snapshot of `fail/` with no case beside it fails.
//!
//! Write `LUS_BLESS=1` in the environment to record the `.rir` and the
//! `fail/` snapshots again, and read each one against its program before it
//! is kept. What a program prints is never written so: it is what the
//! program owes, and the build with the facts and the build without them
//! are both held to it.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use lus_backend::driver::{BuildJob, Clang, OptLevel, RunResult, ir_path, run, run_in};
use lus_backend::layout::Target;
use lus_backend::rir::interp::{Steps, Strict, run_with, run_with_threads};
use lus_backend::rir::parse::parse_program;
use lus_testkit::{expectations, repo_root, snapshot};
use support::{Found, from_the_repository};

mod support;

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
/// `case=DIR`, the root a case of more than one file names its other files
/// by: `case.other` is `DIR/other.lus`. A case of one file gets none, so its
/// `main` keeps the name it has.
fn case_root(name: &str) -> Option<String> {
    let dir = cases_dir().join(name);
    let files = std::fs::read_dir(&dir).ok()?;
    let sources = files
        .filter_map(Result::ok)
        .filter(|entry| entry.path().extension().is_some_and(|ext| ext == "lus"))
        .count();
    (sources > 1).then(|| format!("case={}", dir.to_string_lossy()))
}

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

/// The names `--target` takes, as a `NAME.TARGET.expected` is named.
const TARGETS: [(Target, &str); 2] = [
    (Target::Arm64Apple, "arm64-apple"),
    (Target::X8664Linux, "x86_64-linux"),
];

/// What a program prints on this machine: its `NAME.expected`, or its
/// `NAME.TARGET.expected` for this machine's target, or `None` where it has
/// that file for another target only, and so runs only there.
fn expected_here(name: &str) -> Option<String> {
    let read = |path: PathBuf| {
        fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
    };
    let every = cases_dir().join(format!("{name}.expected"));
    if every.is_file() {
        return Some(read(every));
    }
    let host = Target::host().unwrap_or_else(|| panic!("this machine is no target"));
    let mut elsewhere = false;
    for (target, target_name) in TARGETS {
        let only = cases_dir().join(format!("{name}.{target_name}.expected"));
        if only.is_file() {
            if target == host {
                return Some(read(only));
            }
            elsewhere = true;
        }
    }
    assert!(elsewhere, "{name}.expected: no such file");
    None
}

/// Builds one program with the command, with or without the facts, runs it,
/// and says what went wrong, if anything.
fn build_and_run(dir: &Path, name: &str, attributes: bool) -> Result<String, String> {
    let out = build_one(dir, name, attributes)?;
    let variant = if attributes { "facts" } else { "no-facts" };
    let ran = run_in(&out, Some(dir), LIMIT)
        .map_err(|error| format!("{name} ({variant}) did not run: {error}"))?;
    Ok(transcript(&ran))
}

/// Builds one program with the command, with or without the facts, and gives
/// where it is.
fn build_one(dir: &Path, name: &str, attributes: bool) -> Result<PathBuf, String> {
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
    let case = case_root(name);
    if let Some(case) = &case {
        args.extend(["--root", case.as_str()]);
    }
    args.push(file.as_str());
    let c_file = cases_dir().join(format!("{name}.c"));
    let c_arg = c_file.to_string_lossy().into_owned();
    if c_file.is_file() {
        args.push(c_arg.as_str());
    }
    let (status, _, err) = call(&args);
    if status != 0 {
        return Err(format!(
            "{name} ({variant}) did not build, status {status}:\n{err}"
        ));
    }
    Ok(out)
}

/// One program is built with and without facts and prints what its
/// expected file holds. One that runs on another machine only is built.
fn builds_and_runs_as_expected_with_and_without_facts(name: String) {
    require_clang();
    let dir = scratch(&format!("programs/{name}"));
    let mut failures: Vec<String> = Vec::new();
    let expected = expected_here(&name);
    for attributes in [true, false] {
        let Some(expected) = &expected else {
            if let Err(said) = build_one(&dir, &name, attributes) {
                failures.push(said);
            }
            continue;
        };
        match build_and_run(&dir, &name, attributes) {
            Ok(got) if &got == expected => {}
            Ok(got) => failures.push(format!(
                "{name} (attributes: {attributes}) printed\n{got}and not\n{expected}"
            )),
            Err(said) => failures.push(said),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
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
                link: &[],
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

/// What `lus dump rir` prints of one program is its snapshot. The snapshots
/// are of `arm64-apple`, whatever machine the test runs on: the system
/// library names what each target has (`lang.md` 6), and a snapshot of this
/// machine's target would differ between two machines.
fn dump_rir_is_its_snapshot(name: String) {
    let std = std_arg();
    let examples = examples_arg();
    let file = main_of(&name);
    let mut args = vec![
        "dump",
        "rir",
        "--target",
        "arm64-apple",
        "--root",
        &std,
        "--root",
        &examples,
    ];
    let case = case_root(&name);
    if let Some(case) = &case {
        args.extend(["--root", case.as_str()]);
    }
    args.push(&file);
    let (status, out, err) = call(&args);
    assert_eq!(status, 0, "{name}: status {status}\n{err}");
    assert!(err.is_empty(), "{name}: {err}");
    // A program with no snapshot fails, as one whose snapshot differs does.
    snapshot(&cases_dir().join(format!("{name}.rir")), &out);
}

/// The programs that spawn a thread and have a path of their own where no
/// thread can be made: `two_halves_sum_to_whole` sums both halves in `main`,
/// `held_thread_state` reads the state it is given back, and the others go
/// through `threads.start`, which runs the work in the thread that asked.
const WITHOUT_THREADS: &[&str] = &[
    "dekker",
    "two_halves_sum_to_whole",
    "flag",
    "mutex_counter",
    "arc_shared",
    "held_thread_state",
];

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

/// The programs that hold a value of more leaves than a value lists in a
/// slot of the frame and move it by `memcpy` (`lang.md` 5).
const HELD: &[&str] = &[
    "held_argument",
    "held_copy",
    "held_cycle",
    "held_elided",
    "held_generic_cycle",
    "held_record",
    "held_repeat",
    "held_repeat_field",
    "held_result",
    "held_state",
    "held_constant",
    "held_thread",
    "held_thread_state",
    "held_tagless",
    "held_variant",
    "held_variant_of_scalars",
    "padded_variant",
];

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

/// One program of `fail/` is refused with what its markers say, and what
/// the build writes is its snapshot where it keeps one.
fn is_refused_with_what_its_markers_say(name: String) {
    let dir = scratch(&format!("refused/{name}"));
    let std = std_arg();
    let examples = examples_arg();
    let expected = markers_of(&name);
    assert!(!expected.is_empty(), "{name} has no marker");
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
    assert!(
        status == 1 && stdout.is_empty() && !out.exists(),
        "{name}: a refused build exits with 1 and writes nothing, and this one \
         exited with {status}\n{err}"
    );
    let found = errors_of_text(&err);
    assert!(
        found == expected,
        "{name}: the markers expect {expected:?} and the build reported {found:?}\n{err}"
    );
    let text = fail_dir().join(format!("{name}.expected"));
    if text.is_file() {
        snapshot(&text, &err);
    }
}

/// Every code the programs of `fail/` mark has a program that keeps its
/// text.
fn every_code_of_fail_has_a_program_that_keeps_its_text() {
    let each: Vec<support::CaseText> = fail_cases()
        .into_iter()
        .map(|name| {
            let codes = markers_of(&name)
                .into_iter()
                .map(|(_, _, code)| code)
                .collect();
            let kept = fail_dir().join(format!("{name}.expected")).is_file();
            (name, codes, kept)
        })
        .collect();
    if let Err(message) = support::every_code_keeps_its_text(&each) {
        panic!("\n{message}");
    }
}

/// Every snapshot of `fail/` has its program beside it.
fn every_snapshot_of_fail_has_its_program() {
    if let Err(message) = support::every_snapshot_has_its_case(&fail_dir(), &["expected"]) {
        panic!("{message}");
    }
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

fn a_program_on_workers_is_its_text_on_inline_but_for_the_driver_s_name() {
    // A body names no driver, so a program goes from one to another by the
    // driver's name alone, and prints the same (`lang.md` 4.11). The two
    // programs are built and run as every other one is.
    let read = |name: &str| {
        fs::read_to_string(cases_dir().join(name)).unwrap_or_else(|error| panic!("{name}: {error}"))
    };
    let inline = read("the_same_program_on_inline/main.lus");
    let workers = read("the_same_program_on_workers/main.lus");
    assert_ne!(inline, workers);
    assert_eq!(workers.replace("workers", "inline"), inline);
    assert_eq!(
        read("the_same_program_on_inline.expected"),
        read("the_same_program_on_workers.expected"),
    );
}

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

fn an_extern_of_a_file_of_the_program_named_like_one_of_the_library_is_its_own() {
    // The names the compiler knows are those of the files under the root
    // `std` (`lang.md` 2.9): `deallocate` of the program's own `memory.lus`
    // is the C symbol it names, of its type, and no row of the backend's
    // table.
    require_clang();
    let dir = scratch("own_memory");
    let app = dir.join("app");
    fs::create_dir_all(&app).unwrap_or_else(|error| panic!("cannot make the root: {error}"));
    lus_testkit::copy_program!(
        "an_extern_of_a_file_of_the_program_named_like_one_of_the_library_is_its_own",
        &app
    );
    let std = std_arg();
    let root = format!("app={}", app.to_string_lossy());
    let out = dir.join("own_memory").to_string_lossy().into_owned();
    let main = app.join("main.lus").to_string_lossy().into_owned();
    let (status, _, err) = call(&["build", "--root", &std, "--root", &root, "-o", &out, &main]);
    assert_eq!(status, 0, "{err}");
    assert_ne!(first_code(&err), "LUS9003", "{err}");
}

/// The lines of the body of the function of that name in the IR.
fn body_of<'a>(ir: &'a str, function: &str) -> Vec<&'a str> {
    let wanted = format!("@f.main_d{function}(");
    ir.lines()
        .skip_while(|line| !(line.starts_with("define ") && line.contains(&wanted)))
        .skip(1)
        .take_while(|line| *line != "}")
        .collect()
}

fn a_call_in_tail_position_after_the_cells_of_its_frame_is_a_jump() {
    require_clang();
    let dir = scratch("held-cycle-ir");
    let ir = ir_of(&dir, "held_cycle", true);
    // The cell of `values` in `pong` ends before the call to `ping`, which
    // passes a new array: the call comes after every cell of the frame has
    // ended, so it is a jump (`lang.md` 2.10, 2.14).
    for (function, callee) in [("pong", "ping"), ("ping", "pong")] {
        let callee = format!("@f.main_d{callee}(");
        let calls: Vec<&str> = body_of(&ir, function)
            .into_iter()
            .filter(|line| line.contains(" call ") && line.contains(&callee))
            .collect();
        assert!(!calls.is_empty(), "{function} calls no {callee} in\n{ir}");
        for call in calls {
            assert!(call.contains("musttail call"), "{function}: {call}");
        }
    }
}

/// Runs a tool of the system on these arguments, and fails the test with
/// what it wrote when it does not end with status 0.
fn tool(program: &str, args: &[&str]) {
    let ran = std::process::Command::new(program)
        .args(args)
        .output()
        .unwrap_or_else(|error| panic!("cannot run {program}: {error}"));
    assert!(
        ran.status.success(),
        "{program} {args:?}: {}",
        String::from_utf8_lossy(&ran.stderr)
    );
}

fn a_c_file_an_object_and_a_library_are_linked_in_the_order_given() {
    require_clang();
    let dir = scratch("linked");
    let clang = Clang::find().unwrap_or_else(|error| panic!("{error}"));
    let clang = clang.program().to_string_lossy().into_owned();
    let path = |name: &str| dir.join(name).to_string_lossy().into_owned();
    let sources = [
        ("source.c", "from_source", "source"),
        ("object.c", "from_object", "object"),
        ("archived.c", "from_library", "library"),
    ];
    for (file, symbol, says) in sources {
        let text = format!(
            "integer puts(constant char *);\nvoid {symbol}(void) {{ puts(\"{says}\"); }}\n"
        );
        fs::write(dir.join(file), text).unwrap_or_else(|error| panic!("{file}: {error}"));
    }
    tool(&clang, &["-c", "-o", &path("object.o"), &path("object.c")]);
    tool(
        &clang,
        &["-c", "-o", &path("archived.o"), &path("archived.c")],
    );
    let lib = dir.join("lib");
    fs::create_dir_all(&lib).unwrap_or_else(|error| panic!("lib: {error}"));
    let archive = lib.join("archived.a").to_string_lossy().into_owned();
    let library = lib.join("libarchived.a").to_string_lossy().into_owned();
    tool("ar", &["rcs", &library, &path("archived.o")]);
    tool("ar", &["rcs", &archive, &path("archived.o")]);
    lus_testkit::copy_program!(
        "a_c_file_an_object_and_a_library_are_linked_in_the_order_given",
        &dir
    );
    let std = std_arg();
    let main = path("main.lus");
    let (source, object) = (path("source.c"), path("object.o"));
    let lib_dir = lib.to_string_lossy().into_owned();
    // A static library is searched for what the files before it left
    // unresolved, so it comes after them, by `-L` and `-l` or by its path.
    for (name, last) in [
        ("flags", vec!["-L", lib_dir.as_str(), "-l", "archived"]),
        ("path", vec![archive.as_str()]),
    ] {
        let out = path(name);
        let mut args = vec!["build", "--root", &std, "-o", &out, &main];
        args.extend([source.as_str(), object.as_str()]);
        args.extend(last);
        let (status, _, err) = call(&args);
        assert_eq!(status, 0, "{name}: {err}");
        let ran = run(Path::new(&out), LIMIT).unwrap_or_else(|error| panic!("{error}"));
        assert_eq!(
            transcript(&ran),
            "source\nobject\nlibrary\nexit 0\n",
            "{name}"
        );
    }
    let (status, out, err) = call(&[
        "run",
        "--root",
        &std,
        &main,
        &source,
        &object,
        "-L",
        &lib_dir,
        "-larchived",
    ]);
    assert_eq!(
        (status, out.as_str()),
        (0, "source\nobject\nlibrary\n"),
        "{err}"
    );
    // Without the library the symbol is not there, and `clang` says so.
    let out = path("missing");
    let (status, _, err) = call(&["build", "--root", &std, "-o", &out, &main, &source]);
    assert_eq!(status, 2, "{err}");
}

/// The LLVM IR the command writes for one program for a target, which is an
/// object file when the target is not this machine.
fn ir_for(dir: &Path, name: &str, target: &str) -> String {
    let out = dir.join(format!("{name}-{target}"));
    let out_arg = out.to_string_lossy().into_owned();
    let std = std_arg();
    let file = main_of(name);
    let args = [
        "build",
        "--root",
        &std,
        "--target",
        target,
        "--emit-ir",
        "-o",
        &out_arg,
        &file,
    ];
    let (status, _, err) = call(&args);
    let ir = ir_path(&out);
    assert!(
        status == 0 || ir.is_file(),
        "{name} for {target} did not build:\n{err}"
    );
    fs::read_to_string(&ir).unwrap_or_else(|error| panic!("cannot read {}: {error}", ir.display()))
}

/// The assembly `clang` makes of the IR for a target triple.
fn assembly_of(dir: &Path, ir: &str, triple: &str) -> String {
    let clang = Clang::find().unwrap_or_else(|error| panic!("{error}"));
    let input = dir.join(format!("{triple}.ll"));
    fs::write(&input, ir).unwrap_or_else(|error| panic!("{}: {error}", input.display()));
    let made = std::process::Command::new(clang.program())
        .args([
            "-O2",
            "-S",
            "-Wno-override-module",
            "-target",
            triple,
            "-o",
            "-",
        ])
        .arg(&input)
        .output()
        .unwrap_or_else(|error| panic!("cannot run clang: {error}"));
    assert!(
        made.status.success(),
        "{}",
        String::from_utf8_lossy(&made.stderr)
    );
    String::from_utf8_lossy(&made.stdout).into_owned()
}

/// The lines of the assembly before the first call of a function, back to
/// the call before it.
fn before_call<'a>(assembly: &'a str, call: &str) -> Vec<&'a str> {
    let lines: Vec<&str> = assembly.lines().collect();
    let Some(at) = lines.iter().position(|line| line.trim() == call) else {
        panic!("no `{call}` in\n{assembly}");
    };
    let from = lines
        .get(..at)
        .and_then(|before| {
            before
                .iter()
                .rposition(|line| line.contains("call") || line.contains("\tbl\t"))
        })
        .map_or(0, |found| found + 1);
    lines
        .get(from..at)
        .map(<[&str]>::to_vec)
        .unwrap_or_default()
}

fn a_call_after_the_ellipsis_is_written_with_its_shape_and_its_tail_goes_where_the_target_puts_it()
{
    require_clang();
    let dir = scratch("variadic-ir");
    // `open` with a mode and `fcntl` in three shapes, each with the fixed
    // parameters in the type of the call and its own arguments after them
    // (`lang.md` 5): LLVM puts what follows them where the target passes
    // the arguments of `...`.
    for (target, flags) in [("arm64-apple", 513), ("x86_64-linux", 65)] {
        let ir = ir_for(&dir, "c_shapes", target);
        let has = |text: &str| assert!(ir.contains(text), "{target}: no `{text}` in\n{ir}");
        has("declare i32 @open(ptr noundef, i32 noundef, ...)");
        has("declare i32 @fcntl(i32 noundef, i32 noundef, ...)");
        has(&format!(
            "call i32 (ptr, i32, ...) @open(ptr noundef @s.0, i32 noundef {flags}, i32 noundef 420)"
        ));
        has("call i32 (ptr, i32, ...) @open(ptr noundef @s.10, i32 noundef 0)");
        has("call i32 (i32, i32, ...) @fcntl(i32 noundef %v3, i32 noundef 1)");
        has("call i32 (i32, i32, ...) @fcntl(i32 noundef %v3, i32 noundef 2, i32 noundef 1)");
        has("call i32 (i32, i32, ...) @fcntl(i32 noundef %v3, i32 noundef 1, ptr noundef @s.");
    }
    // Apple arm64 passes what follows `...` on the stack, though registers
    // are left: the mode is stored at the stack pointer, and the flags are
    // in `w1`.
    let apple = assembly_of(
        &dir,
        &ir_for(&dir, "c_shapes", "arm64-apple"),
        "arm64-apple-macos",
    );
    let before = before_call(&apple, "bl\t_open");
    assert!(
        before.iter().any(|line| line.contains("#420")),
        "{before:#?}"
    );
    assert!(
        before
            .iter()
            .any(|line| line.contains("str") && line.contains("[sp]")),
        "{before:#?}"
    );
    assert!(
        before.iter().any(|line| line.contains("w1, #513")),
        "{before:#?}"
    );
    // x86-64 passes it in the next register, and `%al` says how many vector
    // registers the call uses: none.
    let linux = assembly_of(
        &dir,
        &ir_for(&dir, "c_shapes", "x86_64-linux"),
        "x86_64-linux-gnu",
    );
    let before = before_call(&linux, "callq\topen@PLT");
    assert!(
        before.iter().any(|line| line.contains("$420, %edx")),
        "{before:#?}"
    );
    assert!(
        before
            .iter()
            .any(|line| line.contains("xorl\t%eax, %eax") || line.contains("%al")),
        "{before:#?}"
    );
}

fn errno_is_the_location_call_of_the_target_and_a_load_after_the_failing_call() {
    require_clang();
    let dir = scratch("errno-ir");
    for (target, own, other) in [
        ("arm64-apple", "__error", "__errno_location"),
        ("x86_64-linux", "__errno_location", "__error"),
    ] {
        let ir = ir_for(&dir, "error_number", target);
        // A `match` on `target` is the branch of the machine: the other
        // machine's symbol is no part of the program (`lang.md` 6).
        assert!(
            ir.contains(&format!("declare ptr @{own}()")),
            "{target}:\n{ir}"
        );
        assert!(!ir.contains(&format!("@{other}(")), "{target}:\n{ir}");
        let lines: Vec<&str> = ir.lines().collect();
        let Some(at) = lines
            .iter()
            .position(|line| line.contains(&format!("call ptr @{own}()")))
        else {
            panic!("{target}: no call of {own} in\n{ir}");
        };
        // What C gives back is frozen, then read: nothing is called in
        // between.
        let after: Vec<&str> = lines.iter().skip(at + 1).take(2).copied().collect();
        let [frozen, read] = after.as_slice() else {
            panic!("{target}: the IR ends after the call");
        };
        assert!(frozen.contains("= freeze ptr %t."), "{target}: {frozen}");
        let value = frozen.split(" = ").next().unwrap_or("").trim();
        assert!(
            read.contains(&format!("load i32, ptr {value}")),
            "{target}: {read}"
        );
    }
}

fn the_system_library_passes_each_machine_its_own_constants_and_shapes() {
    require_clang();
    let dir = scratch("system-ir");
    // `nfds_t`, `SOL_SOCKET` and `MSG_NOSIGNAL` differ between the machines,
    // and so do the cell of `errno` and the size of `struct stat` (`lang.md`
    // 6). A send on macOS passes no flag: its sockets are set SO_NOSIGPIPE.
    for (target, count, level, flags, own, other) in [
        (
            "arm64-apple",
            "i32",
            "65535",
            "0",
            "__error",
            "__errno_location",
        ),
        (
            "x86_64-linux",
            "i64",
            "1",
            "16384",
            "__errno_location",
            "__error",
        ),
    ] {
        let ir = ir_for(&dir, "system_sockets", target);
        let has = |text: &str| assert!(ir.contains(text), "{target}: no `{text}` in\n{ir}");
        has("@poll(ptr noundef %");
        has(&format!("{count} noundef 1, i32 noundef %"));
        has(&format!(
            "@setsockopt(i32 noundef %v0, i32 noundef {level}, "
        ));
        has(&format!(
            "@send(i32 noundef %v0, ptr noundef %v1, i64 noundef %v2, i32 noundef {flags})"
        ));
        has(&format!("declare ptr @{own}()"));
        assert!(!ir.contains(&format!("@{other}(")), "{target}:\n{ir}");
        let ir = ir_for(&dir, "system_files", target);
        assert!(ir.contains("alloca [144 x i8], align 8"), "{target}:\n{ir}");
        assert!(
            ir.contains("call i32 (ptr, i32, ...) @open("),
            "{target}:\n{ir}"
        );
    }
}

/// One test for each program of the folder and each of `fail/`, named
/// `<check>::<program>`, beside the tests of their own.
fn main() {
    let mut trials = vec![
        support::plain(
            "an_address_is_noalias_only_where_the_body_reaches_its_cell_through_it",
            an_address_is_noalias_only_where_the_body_reaches_its_cell_through_it,
        ),
        support::plain(
            "a_returned_ref_is_never_null_and_a_re_export_is_an_alias_or_no_symbol",
            a_returned_ref_is_never_null_and_a_re_export_is_an_alias_or_no_symbol,
        ),
        support::plain(
            "a_load_and_a_store_of_a_packed_field_are_at_alignment_one",
            a_load_and_a_store_of_a_packed_field_are_at_alignment_one,
        ),
        support::plain(
            "copy_bytes_is_memcpy_and_freeze_bytes_a_load_a_freeze_and_a_store",
            copy_bytes_is_memcpy_and_freeze_bytes_a_load_a_freeze_and_a_store,
        ),
        support::plain(
            "a_cell_written_through_a_copy_of_its_address_is_read_again_at_every_level",
            a_cell_written_through_a_copy_of_its_address_is_read_again_at_every_level,
        ),
        support::plain(
            "a_program_where_no_thread_can_be_made_ends_as_it_does_with_threads",
            a_program_where_no_thread_can_be_made_ends_as_it_does_with_threads,
        ),
        support::plain(
            "a_held_array_runs_in_the_interpreter_as_it_runs_built",
            a_held_array_runs_in_the_interpreter_as_it_runs_built,
        ),
        support::plain(
            "a_program_on_workers_is_its_text_on_inline_but_for_the_driver_s_name",
            a_program_on_workers_is_its_text_on_inline_but_for_the_driver_s_name,
        ),
        support::plain(
            "the_two_roots_name_no_module_twice_and_no_module_main",
            the_two_roots_name_no_module_twice_and_no_module_main,
        ),
        support::plain(
            "an_extern_of_a_file_of_the_program_named_like_one_of_the_library_is_its_own",
            an_extern_of_a_file_of_the_program_named_like_one_of_the_library_is_its_own,
        ),
        support::plain(
            "a_call_in_tail_position_after_the_cells_of_its_frame_is_a_jump",
            a_call_in_tail_position_after_the_cells_of_its_frame_is_a_jump,
        ),
        support::plain(
            "a_c_file_an_object_and_a_library_are_linked_in_the_order_given",
            a_c_file_an_object_and_a_library_are_linked_in_the_order_given,
        ),
        support::plain(
            "a_call_after_the_ellipsis_is_written_with_its_shape_and_its_tail_goes_where_the_target_puts_it",
            a_call_after_the_ellipsis_is_written_with_its_shape_and_its_tail_goes_where_the_target_puts_it,
        ),
        support::plain(
            "errno_is_the_location_call_of_the_target_and_a_load_after_the_failing_call",
            errno_is_the_location_call_of_the_target_and_a_load_after_the_failing_call,
        ),
        support::plain(
            "the_system_library_passes_each_machine_its_own_constants_and_shapes",
            the_system_library_passes_each_machine_its_own_constants_and_shapes,
        ),
        support::plain(
            "every_code_of_fail_has_a_program_that_keeps_its_text",
            every_code_of_fail_has_a_program_that_keeps_its_text,
        ),
        support::plain(
            "every_snapshot_of_fail_has_its_program",
            every_snapshot_of_fail_has_its_program,
        ),
    ];
    let named = |names: Vec<String>| names.into_iter().map(|name| (name.clone(), name)).collect();
    trials.extend(support::each(
        "every_program_builds_and_runs_as_expected_with_and_without_facts",
        named(cases()),
        builds_and_runs_as_expected_with_and_without_facts,
    ));
    trials.extend(support::each(
        "dump_rir_of_every_program_is_its_snapshot",
        named(cases()),
        dump_rir_is_its_snapshot,
    ));
    trials.extend(support::each(
        "every_program_of_fail_is_refused_with_what_its_markers_say",
        named(fail_cases()),
        is_refused_with_what_its_markers_say,
    ));
    support::run(trials)
}
