//! The programs of `compiler/tests/build/`, through the command: each
//! `NAME/main.lus` is built with `lus build`, with the facts of its proofs
//! and without them (`--no-attributes`), on this machine's target, and run.
//! Every program is given `std/` and `examples/` as roots, so it may import
//! the library and the whole programs of the repository.
//! What it prints and the status it ends with are its `NAME.expected`. What
//! `lus dump rir` prints of it is its `NAME.rir`.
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
//! is kept. This is the one test that records the `.rir` files; the test of
//! the lowering in `lus_backend` only reads them.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use lus_backend::driver::{Clang, RunResult, run};
use lus_testkit::{expectations, repo_root, snapshot};

/// The programs the command cannot build yet, each with the code of the
/// first error it gives. The test asserts this list is exact.
const WAITS: &[(&str, &str)] = &[];

/// The programs of this folder and of `fail/` skipped until they are written
/// in the grammar of `lang.md` 2.1, by the name of their folder.
const LATER: &[&str] = &[
    "a_block_named_after_it_was_freed",                  // F3
    "a_cast_over_an_index",                              // F3
    "a_cycle_of_two_functions",                          // F3
    "a_function_of_no_parameter",                        // F3
    "a_function_value_that_never_returns",               // F3
    "a_function_with_only_erased_parameters",            // F3
    "a_generic_at_two_types",                            // F3
    "a_hole_at_runtime_solved_by_unification",           // F3
    "a_lambda_over_a_function_field",                    // F3
    "a_lambda_with_a_capture",                           // F3
    "a_lambda_with_no_capture_in_a_field",               // F3
    "a_local_function_bound_as_a_value",                 // F3
    "a_match_on_a_field_of_an_erased_proof",             // F3
    "a_match_on_an_erased_value",                        // F3
    "a_match_on_dec",                                    // F3
    "a_match_with_no_branch_after_abort",                // F3
    "a_permission_moved_to_another_name_of_its_address", // F3
    "a_record_passed_and_returned",                      // F3
    "a_value_read_only_before_an_abort",                 // F3
    "a_vec_filled_and_summed",                           // F3
    "a_write_next_to_a_frozen_cell",                     // F3
    "a_write_through_a_part_made_whole",                 // F3
    "an_option_made_and_taken_apart",                    // F3
    "an_option_payload_compared_twice",                  // F3
    "an_overflow_that_is_checked",                       // F3
    "binary_search",                                     // F3
    "hello",                                             // F3
    "rc_main",                                           // F3
    "sum_to_hundred",                                    // F3
    "a_lambda_with_a_capture_as_a_result",               // F3
    "a_lambda_with_a_capture_as_the_value_of_a_match",   // F3
    "a_lambda_with_a_capture_in_a_record_field",         // F3
    "a_lambda_with_a_capture_in_a_tuple_field",          // F3
];

#[test]
fn every_later_entry_names_a_case() {
    let mut names = all_cases();
    names.extend(all_fail_cases());
    for entry in LATER {
        assert!(
            names.iter().any(|name| name == entry),
            "{entry} is in LATER and is no program"
        );
    }
}

/// The time a program gets before it is killed. Every program of the folder
/// takes a fraction of a second; the limit only keeps a loop from hanging the
/// suite.
const LIMIT: Duration = Duration::from_secs(20);

/// Where the programs are.
fn cases_dir() -> PathBuf {
    repo_root().join("compiler").join("tests").join("build")
}

/// The name of every program that is not [`LATER`], in order.
fn cases() -> Vec<String> {
    all_cases()
        .into_iter()
        .filter(|name| !LATER.contains(&name.as_str()))
        .collect()
}

/// The name of every program, in order.
fn all_cases() -> Vec<String> {
    let dir = cases_dir();
    let listing =
        fs::read_dir(&dir).unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()));
    let mut found: Vec<String> = listing
        .filter_map(Result::ok)
        .filter(|entry| entry.path().join("main.lus").is_file())
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect();
    found.sort();
    found
}

/// The file of a program, as the command is given it.
fn main_of(name: &str) -> String {
    cases_dir()
        .join(name)
        .join("main.lus")
        .to_string_lossy()
        .into_owned()
}

/// The directory the programs import the library from.
fn std_root() -> String {
    repo_root().join("std").to_string_lossy().into_owned()
}

/// The directory of the whole programs of the repository, so that a program
/// here may import one of them, as `binary_search` imports the search.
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
    args.push(file.as_str());
    let (status, _, err) = call(&args);
    if status != 0 {
        return Err(BuildFailed {
            code: first_code(&err),
            said: format!("{name} ({variant}) did not build, status {status}:\n{err}"),
        });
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

/// Where the programs the build refuses are.
fn fail_dir() -> PathBuf {
    cases_dir().join("fail")
}

/// The name of every program of `fail/` that is not [`LATER`], in order.
fn fail_cases() -> Vec<String> {
    all_fail_cases()
        .into_iter()
        .filter(|name| !LATER.contains(&name.as_str()))
        .collect()
}

/// The name of every program of `fail/`, in order.
fn all_fail_cases() -> Vec<String> {
    let dir = fail_dir();
    let listing =
        fs::read_dir(&dir).unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()));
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
    assert!(
        !all_fail_cases().is_empty(),
        "no program under {}",
        fail_dir().display()
    );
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

#[test]
fn hello_rc_main_and_binary_search_are_among_the_programs() {
    let found = all_cases();
    for name in ["hello", "rc_main", "binary_search"] {
        assert!(found.iter().any(|case| case == name), "{name}");
    }
    assert!(found.len() >= 15, "{found:?}");
}

#[test]
#[ignore = "LATER: F3"]
fn run_passes_the_output_and_the_status_of_the_program_on() {
    require_clang();
    let std = std_arg();
    let examples = examples_arg();
    let hello = main_of("hello");
    let (status, out, err) = call(&["run", "--root", &std, "--root", &examples, &hello]);
    assert_eq!(status, 0, "{err}");
    assert_eq!(out, "hello\nworld\n");
    // A program that aborts ends with its own status, and `run` with it.
    let aborts = main_of("a_match_with_no_branch_after_abort");
    let (status, out, err) = call(&["run", "--root", &std, "--root", &examples, &aborts]);
    assert_eq!(status, 1, "{err}");
    assert_eq!(out, "before\n");
    // The search imported from `examples/` finds 2 at index 2 of the nine
    // numbers, and the program ends with that index.
    let search = main_of("binary_search");
    let (status, out, err) = call(&["run", "--root", &std, "--root", &examples, &search]);
    assert_eq!(status, 2, "{err}");
    assert_eq!(out, "2 is found\n5 is not found\n");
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

#[test]
#[ignore = "LATER: F3"]
fn the_examples_that_define_main_run() {
    require_clang();
    let repo = repo_root();
    let root = std_arg();
    let hello = repo
        .join("examples/hello.lus")
        .to_string_lossy()
        .into_owned();
    let (status, out, err) = call(&["run", "--root", &root, &hello]);
    assert_eq!((status, out.as_str()), (0, "hello\nworld\n"), "{err}");
    let rc_main = repo
        .join("examples/rc_main.lus")
        .to_string_lossy()
        .into_owned();
    let (status, out, err) = call(&["run", "--root", &root, &rc_main]);
    assert_eq!((status, out.as_str()), (0, ""), "{err}");
}
