//! The failing files: every case of `compiler/tests/elab/fail/`, run as
//! `lus check --root case=CASE --root std=std CASE/main.lus`.
//!
//! A case is a folder with a `main.lus` and what else it needs. The real
//! `std/` is the second root, so a case writes `Nat` and `Unit` and gets
//! the prelude every program gets.
//!
//! There are two checks, as in the other suites of this crate. The JSON form
//! gives the file, the line and the code of every error, and that set has to
//! be exactly the set the `//~` markers of the files of the case expect: an
//! error nobody expects fails the test as much as one that is missing. The
//! text form of the same run is the snapshot `NAME.expected` beside the case,
//! the whole output in order with duplicates kept, so that a change of wording
//! shows up as a diff to this file.
//!
//! The library is read by every case and the passes over the core report
//! errors in it, which `support::LIBRARY_STILL_REPORTS` names one by one with
//! the reason. They are left out of the comparison of a case and checked
//! against that list instead: they belong to the library and not to the case.

mod support;

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use lus_testkit::{expectations, repo_root, snapshot};

/// One error as the harness compares it: the file as the repository writes it,
/// the 1-based line of its `span.start`, and its code.
type Found = (String, u32, String);

/// The cases that cannot pass until certain forms are elaborated (LUS9001:
/// something the compiler does not build yet), each with the form it needs.
/// The test asserts that this is exactly the set of cases that disagree with
/// their markers, so a case that starts passing, or one that breaks, is seen
/// here.
const NEEDS_PART_C: &[(&str, &str)] = &[];

/// The cases skipped until they are written in the grammar of `lang.md` 2.1,
/// by the name of their folder.
const LATER: &[&str] = &[
    "a_bare_tuple_self_name",                              // F2
    "a_binding_that_is_not_the_only_case",                 // F2
    "a_binding_whose_index_is_a_stuck_call",               // F2
    "a_block_that_ends_with_a_binding",                    // F2
    "a_branch_after_a_misspelled_constructor",             // F2
    "a_branch_that_indices_rule_out",                      // F2
    "a_catch_all_with_nothing_left",                       // F2
    "a_comparison_where_a_number_is_expected",             // F2
    "a_constructor_against_an_unknown",                    // F2
    "a_constructor_applied_with_no_expected_type",         // F2
    "a_constructor_before_a_local",                        // F2
    "a_constructor_of_another_type",                       // F2
    "a_constructor_with_no_branch",                        // F2
    "a_constructor_with_no_expected_type",                 // F2
    "a_decrease_given_to_an_unbounded_loop",               // F2
    "a_definition_that_loops_when_it_is_forced",           // F2
    "a_division_by_a_number_that_is_not_two",              // F2
    "a_division_by_a_variable",                            // F2
    "a_field_of_a_cell_that_no_longer_fits",               // F2
    "a_field_on_a_type_that_refines_an_index",             // F2
    "a_field_on_a_type_with_two_constructors",             // F2
    "a_hole_that_nothing_fixes",                           // F2
    "a_lambda_where_another_type_is_expected",             // F2
    "a_lambda_with_no_expected_type",                      // F2
    "a_local_before_a_definition",                         // F2
    "a_local_type_that_captures",                          // F2
    "a_loop_call_with_a_name_it_does_not_know",            // F2
    "a_loop_call_with_a_state_of_another_type",            // F2
    "a_loop_whose_type_nothing_says",                      // F2
    "a_match_on_a_function",                               // F2
    "a_match_on_an_axiom_type",                            // F2
    "a_match_on_an_extern_type",                           // F2
    "a_measure_left_to_the_checker",                       // F2
    "a_measure_that_is_not_a_nat",                         // F2
    "a_module_used_as_a_value",                            // F2
    "a_name_of_a_module_that_is_not_pub",                  // F2
    "a_named_argument_before_a_positional_one",            // F2
    "a_number_against_an_unknown",                         // F2
    "a_number_where_another_type_is_expected",             // F2
    "a_number_with_no_expected_type",                      // F2
    "a_path_on_a_field_that_depends_on_another",           // F2
    "a_path_on_a_field_with_no_size",                      // F2
    "a_path_on_a_stored_permission",                       // F2
    "a_path_on_an_array_permission",                       // F2
    "a_path_on_an_erased_field_of_a_pointer",              // F2
    "a_permission_whose_fields_disagree",                  // F2
    "a_rebind_in_a_pattern_whose_value_does_not_fit",      // F2
    "a_rebind_of_a_field_of_a_definition",                 // F2
    "a_rebind_of_a_field_of_a_number",                     // F2
    "a_rebind_of_a_field_of_a_pointer",                    // F2
    "a_rebind_of_a_field_of_a_type_with_two_constructors", // F2
    "a_rebind_of_a_field_that_does_not_exist",             // F2
    "a_second_branch_for_one_constructor",                 // F2
    "a_self_call_with_an_argument_of_another_type",        // F2
    "a_state_type_that_mentions_a_later_state",            // F2
    "a_state_variable_that_is_a_bare_literal",             // F2
    "a_string_where_a_number_is_expected",                 // F2
    "a_string_with_no_effects_module",                     // F2
    "a_sum_where_a_nat_is_expected",                       // F2
    "a_tuple_where_another_type_is_expected",              // F2
    "a_tuple_with_no_expected_type",                       // F2
    "a_type_that_is_its_own_type",                         // F2
    "a_type_with_no_parameters_called",                    // F2
    "a_u64_literal_that_does_not_fit",                     // F2
    "a_value_that_is_not_a_function",                      // F2
    "a_whole_record_after_a_rebind_that_others_depend_on", // F2
    "a_whole_tuple_after_a_rebind_with_no_expected_type",  // F2
    "an_argument_after_a_result_type_with_an_unknown",     // F2
    "an_equation_that_only_waits",                         // F2
    "an_implicit_name_given_twice",                        // F2
    "an_implicit_name_that_does_not_exist",                // F2
    "an_index_that_is_a_stuck_call",                       // F2
    "an_operand_that_is_a_nat",                            // F2
    "an_operator_in_a_measure",                            // F2
    "an_operator_in_a_type",                               // F2
    "an_operator_in_an_erased_argument",                   // F2
    "an_operator_in_the_type_of_a_binding",                // F2
    "an_unknown_name_in_an_expression",                    // F2
    "an_unknown_name_of_a_module",                         // F2
    "implicit_that_nothing_fixes",                         // F2
    "mismatch_in_a_branch_body",                           // F2
    "mismatch_in_a_declared_binding",                      // F2
    "mismatch_in_a_result",                                // F2
    "mismatch_in_an_argument",                             // F2
    "mismatch_in_an_index",                                // F2
    "mismatch_of_a_constructor_index",                     // F2
    "mismatch_of_a_mark",                                  // F2
    "mismatch_of_an_implicit_flag",                        // F2
    "no_such_field_on_a_record",                           // F2
    "no_such_field_on_a_tuple",                            // F2
    "one_error_for_each_definition",                       // F2
    "the_first_error_of_a_definition",                     // F2
    "the_name_of_an_explicit_parameter",                   // F2
    "the_result_type_before_the_arguments",                // F2
    "too_few_arguments_for_a_function",                    // F2
    "too_few_fields_for_a_constructor",                    // F2
    "too_few_parameters_for_a_lambda",                     // F2
    "too_few_state_arguments_for_a_loop",                  // F2
    "too_many_arguments_for_a_function",                   // F2
    "too_many_fields_for_a_constructor",                   // F2
    "too_many_fields_for_a_tuple",                         // F2
    "too_many_parameters_for_a_lambda",                    // F2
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
            if !waits_for_part_c(&name) {
                failures.push(format!("{name}:\n{differs}"));
            }
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
    let mut waiting: Vec<String> = NEEDS_PART_C
        .iter()
        .map(|(name, _)| (*name).to_string())
        .collect();
    waiting.sort();
    assert_eq!(
        disagreed, waiting,
        "the cases that do not report what their markers say are not the ones \
         this test lists"
    );
}

#[test]
fn the_text_output_of_every_failing_case_is_the_snapshot_beside_it() {
    for case in cases() {
        // The forms these cases are written for are refused as not built yet,
        // so what comes out is that refusal and not the text the case shows.
        // It is not the output to keep, so no snapshot stands beside them.
        if waits_for_part_c(&leaf(&case)) {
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

/// Every code the checker can raise has a case, except LUS9003, a defect of
/// the compiler, which no program can ask for. LUS3001, LUS3002 and LUS3003,
/// the codes of a hole the checker decides (`lang.md` section 3), are covered
/// by `compiler/tests/holes/fail/`, where each of them has a case with its
/// counterexample.
const CODES: &[&str] = &[
    "LUS1004", "LUS1005", "LUS1008", "LUS2001", "LUS2002", "LUS2003", "LUS2004", "LUS2005",
    "LUS2006", "LUS2007", "LUS2008", "LUS2009", "LUS2010", "LUS2011", "LUS2012", "LUS2013",
    "LUS2014", "LUS2015", "LUS2016", "LUS3004", "LUS9001", "LUS9002",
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
    let case = fail_dir().join("a_hole_that_nothing_fixes");
    assert_eq!(check(&case, &[]), check(&case, &[]));
}

/// True when the case is one the list above says needs its forms elaborated first.
fn waits_for_part_c(name: &str) -> bool {
    NEEDS_PART_C.iter().any(|(case, _)| *case == name)
}

/// Where the failing files live.
fn fail_dir() -> PathBuf {
    repo_root().join("compiler/tests/elab/fail")
}

/// The folders of `compiler/tests/elab/fail/` that are not [`LATER`], in the
/// order of their names.
fn cases() -> Vec<PathBuf> {
    all_cases()
        .into_iter()
        .filter(|case| !LATER.contains(&leaf(case).as_str()))
        .collect()
}

/// The folders of `compiler/tests/elab/fail/`, in the order of their names.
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
