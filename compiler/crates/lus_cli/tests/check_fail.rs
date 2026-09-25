//! The failing files of the passes over the core: every case of
//! `compiler/tests/check/fail/`, run as
//! `lus check --root case=CASE --root std=std CASE/main.lus`.
//!
//! A case is a folder with a `main.lus` and what else it needs. The real
//! `std/` is the second root, so a case writes `Nat` and `Heap` and gets
//! the library every program gets.
//!
//! There are two checks, as in the other suites of this crate. The JSON form
//! gives the file, the line and the code of every error, and that set has to
//! be exactly the set the `//~` markers of the files of the case expect: an
//! error nobody expects fails the test as much as one that is missing. The
//! text form of the same run is the snapshot `NAME.expected` beside the case,
//! the whole output in order with duplicates kept, so that a change of wording
//! shows up as a diff to this file.
//!
//! The library is read by every case and reports errors of its own, which
//! `support::LIBRARY_STILL_REPORTS` names one by one with the reason. They are
//! left out of the comparison of a case and checked against that list
//! instead: they belong to the library and not to the case, and a case that
//! had to list them would say nothing about itself.

mod support;

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use lus_testkit::{expectations, repo_root, snapshot};

/// One error as the harness compares it: the file as the repository writes it,
/// the 1-based line of its `span.start`, and its code.
type Found = (String, u32, String);

/// The cases whose errors are not the ones their markers expect, each with
/// what they wait on. The test asserts that this is exactly the set that
/// disagrees, so a case that starts passing, or one that breaks, is seen here.
/// Every case agrees with its markers today, so the list is empty.
const WAITS: &[(&str, &str)] = &[];

/// The cases skipped until they are written in the grammar of `lang.md` 2.1,
/// by the name of their folder.
const LATER: &[&str] = &[
    "a_binding_that_is_needed_many_times",                 // F2
    "a_binding_that_may_not_end_and_is_never_used",        // F2
    "a_call_on_a_binding_that_is_not_a_piece",             // F2
    "a_call_on_a_piece_rebuilt_with_a_constructor",        // F2
    "a_call_on_a_piece_that_went_through_a_call",          // F2
    "a_call_on_a_piece_that_went_through_a_tuple",         // F2
    "a_call_on_the_parameter_itself",                      // F2
    "a_caller_of_a_function_whose_body_failed",            // F2
    "a_catch_all_name_used_twice",                         // F2
    "a_chain_of_erased_definitions",                       // F2
    "a_cycle_whose_call_does_not_go_down",                 // F2
    "a_definition_that_may_not_end_in_an_erased_position", // F2
    "a_field_of_a_permission_read_twice",                  // F2
    "a_field_with_a_cell_beside_one_with_none",            // F2
    "a_forgotten_mark",                                    // F2
    "a_heap_closed_before_a_branch_that_never_returns_and_in_it", // F2
    "a_lemma_called_at_runtime",                           // F2
    "a_local_function_that_calls_itself_on_its_parameter", // F2
    "a_loop_call_before_a_later_statement",                // F2
    "a_loop_call_in_a_lambda",                             // F2
    "a_loop_call_in_an_inner_loop",                        // F2
    "a_loop_call_under_an_argument",                       // F2
    "a_loop_that_drops_an_owned_state_on_an_exit",         // F2
    "a_permission_joined_after_a_field_moved",             // F2
    "a_runtime_match_on_a_record_with_a_runtime_field",    // F2
    "a_runtime_match_on_an_erased_nat",                    // F2
    "a_type_whose_bad_occurrence_needs_a_second_unfolding", // F2
    "a_value_consumed_before_a_branch_that_never_returns_and_in_it", // F2
    "an_axiom_with_a_size_used_at_runtime",                // F2
    "an_erased_axiom_used_at_runtime",                     // F2
    "an_erased_definition_used_at_runtime",                // F2
    "an_erased_field_read_at_runtime",                     // F2
    "an_owned_capture_in_a_copyable_lambda",               // F2
    "an_owned_capture_in_a_local_function",                // F2
    "an_owned_field_dropped_by_a_pattern_binding",         // F2
    "an_owned_field_that_no_path_reaches",                 // F2
    "an_owned_lambda_that_is_never_called",                // F2
    "an_owned_name_only_used_in_a_binding_that_is_erased", // F2
    "an_owned_name_passed_to_a_copyable_parameter",        // F2
    "an_owned_name_that_is_not_used",                      // F2
    "an_owned_name_used_in_one_branch_only",               // F2
    "an_owned_name_used_twice",                            // F2
    "an_owned_path_read_twice",                            // F2
    "an_owned_path_that_is_not_put_back",                  // F2
    "an_owned_tuple_field_that_no_path_reaches",           // F2
    "an_owned_value_passed_to_an_erased_parameter",        // F2
    "an_unbounded_loop_as_an_erased_argument",             // F2
    "an_unbounded_loop_in_a_type",                         // F2
    "an_underscore_catch_all_on_an_owned_scrutinee",       // F2
    "an_underscore_on_an_owned_field",                     // F2
    "no_parameter_that_every_call_goes_down_on",           // F2
    "self_in_a_parameter_of_itself",                       // F2
    "self_in_a_parameter_that_is_not_positive",            // F2
    "self_in_an_argument_that_is_not_a_type",              // F2
    "self_in_an_index",                                    // F2
    "self_through_a_former_that_unfolds",                  // F2
    "self_to_the_left_of_an_arrow",                        // F2
    "self_under_a_variable_that_is_applied",               // F2
    "the_self_name_as_a_value",                            // F2
    "two_types_in_a_cycle_one_negative",                   // F2
];

#[test]
fn every_later_entry_names_a_case() {
    let names: Vec<String> = all_cases().iter().map(|case| leaf(case)).collect();
    for entry in LATER {
        assert!(
            names.iter().any(|name| name == entry),
            "{entry} is in LATER and is no case"
        );
    }
}

#[test]
fn every_failing_case_reports_what_its_markers_say() {
    let mut disagreed = Vec::new();
    let mut failures = Vec::new();
    for case in cases() {
        let name = leaf(&case);
        let expected = match markers_of(&case) {
            Ok(expected) => expected,
            Err(message) => {
                failures.push(format!("{name}:\n{message}"));
                continue;
            }
        };
        let (status, out, err) = check(&case, &["--format", "json"]);
        if status != 1 {
            failures.push(format!(
                "{name}: a case with errors exits with 1, and this run exited with {status}\n{err}"
            ));
            continue;
        }
        let found = match errors_of_json(&out) {
            Ok(found) => found,
            Err(message) => {
                failures.push(format!("{name}: {message}"));
                continue;
            }
        };
        let (library, own): (Vec<Found>, Vec<Found>) = found
            .into_iter()
            .partition(|(file, _, _)| file.starts_with("std/"));
        let mut differs = String::new();
        if let Err(message) = compare(&support::library_still_reports(), &library) {
            let _ = write!(
                differs,
                "  the library reports more or less than it did:\n{message}"
            );
        }
        if let Err(message) = compare(&expected, &own) {
            differs.push_str(&message);
        }
        if !differs.is_empty() {
            disagreed.push(name.clone());
            if !waits(&name) {
                failures.push(format!("{name}:\n{differs}"));
            }
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
    let waiting: Vec<String> = WAITS.iter().map(|(name, _)| (*name).to_string()).collect();
    assert_eq!(
        disagreed, waiting,
        "the cases that disagree with their markers are not the ones this test lists"
    );
}

#[test]
fn the_text_output_of_every_failing_case_is_the_snapshot_beside_it() {
    for case in cases() {
        // What comes out of a case that disagrees is not the text to keep, so
        // no snapshot stands beside it.
        if waits(&leaf(&case)) {
            continue;
        }
        let (_, out, err) = check(&case, &[]);
        snapshot(&case.with_extension("expected"), &format!("{out}{err}"));
    }
}

#[test]
fn every_case_has_a_marker_and_a_main_file() {
    for case in cases() {
        let name = leaf(&case);
        assert!(
            case.join("main.lus").is_file(),
            "{name} has no main.lus, and the run reads one"
        );
        match markers_of(&case) {
            Ok(markers) => assert!(!markers.is_empty(), "{name} has no marker"),
            Err(message) => panic!("{name}:\n{message}"),
        }
    }
}

/// Every code of usage and of recursion (`lang.md` section 8, phases 4
/// and 5). Each one has a case here.
const CODES: &[&str] = &[
    "LUS4001", "LUS4002", "LUS4003", "LUS5001", "LUS5002", "LUS5003", "LUS5004",
];

#[test]
#[ignore = "LATER: F2"]
fn every_error_code_has_a_failing_case() {
    let mut found = BTreeSet::new();
    for case in cases() {
        for (_, _, code) in markers_of(&case).unwrap_or_default() {
            found.insert(code);
        }
    }
    for code in CODES {
        assert!(
            found.contains(*code),
            "no case expects {code}, only {found:?}"
        );
    }
}

#[test]
fn a_case_is_run_the_same_way_twice() {
    let case = fail_dir().join("an_owned_name_that_is_not_used");
    assert_eq!(check(&case, &[]), check(&case, &[]));
}

/// True when the case is one the list above says is waiting.
fn waits(name: &str) -> bool {
    WAITS.iter().any(|(case, _)| *case == name)
}

/// Where the failing files live.
fn fail_dir() -> PathBuf {
    repo_root().join("compiler/tests/check/fail")
}

/// The folders of `compiler/tests/check/fail/` that are not [`LATER`], in the
/// order of their names.
fn cases() -> Vec<PathBuf> {
    all_cases()
        .into_iter()
        .filter(|case| !LATER.contains(&leaf(case).as_str()))
        .collect()
}

/// The folders of `compiler/tests/check/fail/`, in the order of their names.
fn all_cases() -> Vec<PathBuf> {
    let dir = fail_dir();
    let entries = std::fs::read_dir(&dir)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()));
    let mut found: Vec<PathBuf> = entries
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .filter(|path| path.is_dir())
        .collect();
    found.sort();
    assert!(!found.is_empty(), "no case under {}", dir.display());
    found
}

/// The name a case is reported by: the last part of its path.
fn leaf(case: &Path) -> String {
    case.file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_else(|| case.to_string_lossy().into_owned())
}

/// Runs one case with the arguments in front of the roots, and gives the exit
/// status, standard output and standard error, all written the way the
/// repository writes its paths.
fn check(case: &Path, before: &[&str]) -> (u8, String, String) {
    let library = repo_root().join("std");
    let mut args = vec!["check".to_string()];
    args.extend(before.iter().map(|arg| (*arg).to_string()));
    args.push("--root".to_string());
    args.push(format!("case={}", case.to_string_lossy()));
    args.push("--root".to_string());
    args.push(format!("std={}", library.to_string_lossy()));
    args.push(case.join("main.lus").to_string_lossy().into_owned());
    let borrowed: Vec<&str> = args.iter().map(String::as_str).collect();
    call(&borrowed)
}

/// Runs the command and gives what came out, with the paths of this machine
/// put back the way the repository writes them.
///
/// The environment is passed and never read: a case that leaves a proof hole
/// open reports it as an error here, whatever `LUS_OPEN_HOLES` says on the
/// machine the tests run on.
fn call(args: &[&str]) -> (u8, String, String) {
    let args: Vec<String> = args.iter().map(|arg| (*arg).to_string()).collect();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run_with(&args, lus_cli::Settings::default(), &mut out, &mut err);
    (
        status,
        from_the_repository(&String::from_utf8_lossy(&out)),
        from_the_repository(&String::from_utf8_lossy(&err)),
    )
}

/// The text with every path of this machine written from the repository root,
/// so that what a snapshot holds is what a run from there prints.
fn from_the_repository(text: &str) -> String {
    let root = repo_root().to_string_lossy().into_owned();
    text.replace(&format!("{root}/"), "")
}

/// What the `//~` markers of every `.lus` file of a case expect. A marker that
/// could not be read is a typo, so the count of `//~` has to be the number of
/// expectations.
fn markers_of(case: &Path) -> Result<Vec<Found>, String> {
    let mut found = Vec::new();
    for path in support::lus_files(case) {
        let text = support::read_text(&path);
        let expected = expectations(&text);
        let markers = text.matches("//~").count();
        if markers != expected.len() {
            return Err(format!(
                "  {} has {markers} markers and {} of them could be read",
                support::relative(&path),
                expected.len()
            ));
        }
        for (line, code) in expected {
            found.push((support::relative(&path), line, code));
        }
    }
    found.sort();
    Ok(found)
}

/// The file, the line and the code of each error of a run in JSON form,
/// sorted. Each line of standard output is one object.
fn errors_of_json(out: &str) -> Result<Vec<Found>, String> {
    let mut found = Vec::new();
    for line in out.lines() {
        if line.trim().is_empty() {
            continue;
        }
        let value: serde_json::Value = serde_json::from_str(line).map_err(|error| {
            format!("this line of standard output is no JSON object: {error}\n{line}")
        })?;
        // What was not checked is an object of its own, after the errors, and
        // carries no code.
        if value.get("not_checked").is_some() {
            continue;
        }
        let code = value.get("code").and_then(serde_json::Value::as_str);
        let file = value.get("file").and_then(serde_json::Value::as_str);
        let number = value
            .get("start")
            .and_then(|start| start.get("line"))
            .and_then(serde_json::Value::as_u64);
        let (Some(code), Some(file), Some(number)) = (code, file, number) else {
            return Err(format!("a JSON object without a code and a place: {line}"));
        };
        found.push((
            file.to_string(),
            u32::try_from(number).unwrap_or(u32::MAX),
            code.to_string(),
        ));
    }
    found.sort();
    Ok(found)
}

/// Compares the set the markers expect with the set the run reported. They
/// have to be equal, so each side lists what the other does not have.
fn compare(expected: &[Found], found: &[Found]) -> Result<(), String> {
    let expected: BTreeSet<Found> = expected.iter().cloned().collect();
    let found: BTreeSet<Found> = found.iter().cloned().collect();
    if expected == found {
        return Ok(());
    }
    let mut message = String::new();
    for (file, line, code) in expected.difference(&found) {
        let _ = writeln!(
            message,
            "  {file}:{line}: {code} is expected and did not come"
        );
    }
    for (file, line, code) in found.difference(&expected) {
        let _ = writeln!(
            message,
            "  {file}:{line}: {code} came and no marker expects it"
        );
    }
    Err(message)
}
