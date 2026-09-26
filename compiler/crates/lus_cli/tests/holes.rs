//! The programs that exercise the holes the checker decides (`lang.md`
//! section 3): every case of `compiler/tests/holes/`, run as
//! `lus check --root case=CASE --root std=std CASE/main.lus`.
//!
//! A case is a folder with a `main.lus` and what else it needs. The real
//! `std/` is the second root, so a case writes `Nat` and `Le` and gets the
//! prelude and `machine` that every program gets.
//!
//! `ok/` holds programs that are right. Each one has to check, and what
//! `lus dump holes` writes for it - every hole with its goal, its hypotheses
//! and the word `decided` - is the snapshot `NAME.holes` beside the case.
//!
//! `fail/` holds programs that are wrong, each with `//~ ERROR` markers on the
//! lines that owe an error. The JSON form gives the file, the line and the code
//! of every error, and that set has to be exactly the set the markers expect.
//! The text form of the same run is the snapshot `NAME.expected` beside the
//! case, so that a change of wording shows up as a diff.
//!
//! Write `LUS_BLESS=1` in the environment to record the snapshots again, and
//! read each one against the source it came from before it is kept.

mod support;

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use lus_testkit::{expectations, repo_root, snapshot};

/// One error as the harness compares it: the file as the repository writes it,
/// the 1-based line of its `span.start`, and its code.
type Found = (String, u32, String);

/// The cases of `ok/` that do not check yet, each with the code that still
/// stands in the way. They are right programs, and what they wait for is a
/// rule of the language that fills their hole. None waits now. The test
/// asserts that this is exactly the set of cases that do not check, so a case
/// that starts or stops checking is seen here.
const WAITS_OK: &[(&str, &str)] = &[];

/// The cases of `fail/` whose markers no build meets yet, each with the code it
/// waits on. None waits now. The test asserts that this is exactly the set of
/// cases that disagree with their markers, so a case that stops meeting them
/// is seen here.
const WAITS: &[(&str, &str)] = &[];

/// The cases of `ok/` and of `fail/` skipped until they are written in the
/// grammar of `lang.md` 2.1, by the name of their folder.
const LATER: &[&str] = &[
    "a_forward_declared_pair",                                // E3a
    "a_hole_over_a_call_with_no_argument",                    // E3a
    "a_hole_that_needs_a_truncated_sub",                      // E3a
    "a_hole_that_needs_half",                                 // E3a
    "a_hole_that_uses_the_equation_of_an_operator",           // E3a
    "a_hole_under_a_motive_that_names_a_call",                // E3a
    "a_hole_under_a_motive_that_names_the_scrutinee",         // E3a
    "a_hole_under_an_erased_field_of_a_record",               // E3a
    "a_lex_whose_cases_read_different_facts",                 // E3a
    "a_loop_that_ends_because_two_numbers_differ",            // E4
    "a_measure_after_a_test_that_does_not_go_down",           // E4
    "a_measure_from_a_list_state",                            // E4
    "a_measure_from_a_nat_state",                             // E4
    "a_measure_from_a_test_that_leaves",                      // E4
    "a_measure_from_a_u64_state",                             // E4
    "a_measure_from_the_second_of_two_tests",                 // E4
    "a_measure_of_a_function_from_a_test",                    // E4
    "a_permission_bound_with_no_type",                        // ME1b
    "a_record_nested_in_itself_of_no_size",                   // E3a
    "a_sum_over_a_binding_of_a_million",                      // E5
    "an_equality_that_computes_beside_a_hypothesis_too_deep", // E3a
    "an_equality_that_identifies_two_atoms",                  // E3a
    "an_equality_whose_sides_compute_too_deep",               // E3a
    "an_unknown_function_of_no_parameter_from_its_call",      // E5
    "no_size_of_a_member_of_a_family",                        // E3a
    "no_size_of_a_record_with_only_erased_fields",            // E3a
    "no_size_of_an_axiom_type",                               // E3a
    "two_indices_that_need_equal_types",                      // E3a
    "two_measures_under_wf_lex",                              // E4
    "a_cast_at_a_position_a_later_argument_needs",            // E3a
    "a_goal_a_branch_makes_false",                            // E3a
    "a_goal_outside_the_fragment",                            // E3a
    "a_measure_that_does_not_go_down",                        // E4
    "a_measure_that_no_candidate_finds",                      // E4
    "a_measure_that_the_loop_gives_no_candidate",             // E4
    "a_measure_that_two_candidates_miss",                     // E4
    "a_no_size_of_a_type_stuck_on_an_axiom_value",            // E3a
    "a_record_nested_in_itself_has_a_size",                   // E3a
    "an_axiom_whose_parameter_has_a_size",                    // ME1a, ME1b
    "an_axiom_whose_result_has_a_size",                       // ME1a, ME1b
    "an_equality_at_a_dependent_position",                    // E3a
    "an_equality_that_needs_a_lemma",                         // E3a
    "an_equation_a_cast_cannot_prove",                        // E3a
    "no_size_of_a_family_with_an_open_index_equation",        // E3a
    "no_size_of_a_type_with_two_constructors",                // E3a
    "no_size_of_an_extern_type",                              // E3a
];

#[test]
fn every_later_entry_names_a_case() {
    let names: Vec<String> = [ok_dir(), fail_dir()]
        .iter()
        .flat_map(|dir| all_cases(dir))
        .map(|case| leaf(&case))
        .collect();
    for entry in LATER {
        assert!(
            names.iter().any(|name| name == entry),
            "{entry} is in LATER and is no case"
        );
    }
}

#[test]
fn every_case_of_ok_checks() {
    let mut did_not = Vec::new();
    let mut failures = Vec::new();
    for case in cases(&ok_dir()) {
        let name = leaf(&case);
        let (status, out, err) = check(&case, &[]);
        // The library is read by every case, and what it still reports
        // belongs to it and not to the case: `support::LIBRARY_STILL_REPORTS`
        // names it, and a case checks when nothing of its own is reported.
        let (library, own) = split(codes_of_text(&format!("{out}{err}")));
        if let Err(message) = compare(&support::library_still_reports(), &library) {
            failures.push(format!(
                "{name}: the library reports more or less than it did:\n{message}"
            ));
        }
        if !own.is_empty() {
            did_not.push(name.clone());
            if !waits(WAITS_OK, &name) {
                failures.push(format!(
                    "{name}: a case of ok/ checks, and this run exited with \
                     {status}\n{out}{err}"
                ));
            }
            continue;
        }
        if !waits(WAITS_OK, &name) && !dump_holes(&case).contains("hole ") {
            failures.push(format!("{name}: it has no hole, so it exercises nothing"));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
    let waiting: Vec<String> = WAITS_OK
        .iter()
        .map(|(name, _)| (*name).to_string())
        .collect();
    assert_eq!(
        did_not, waiting,
        "the cases of ok/ that do not check are not the ones this test lists"
    );
}

#[test]
fn the_holes_of_every_case_of_ok_are_the_snapshot_beside_it() {
    for case in cases(&ok_dir()) {
        // A case that does not check reports an error and not the holes it was
        // written for, so there is no list worth keeping beside it.
        if waits(WAITS_OK, &leaf(&case)) {
            continue;
        }
        snapshot(&case.with_extension("holes"), &dump_holes(&case));
    }
}

#[test]
fn every_hole_of_a_case_of_ok_is_decided() {
    for case in cases(&ok_dir()) {
        let name = leaf(&case);
        if waits(WAITS_OK, &name) {
            continue;
        }
        let text = dump_holes(&case);
        for line in text.lines() {
            let Some(rest) = line.strip_prefix("  ") else {
                continue;
            };
            assert!(
                !rest.starts_with("LUS"),
                "{name} leaves a hole undecided:\n{text}"
            );
        }
    }
}

#[test]
fn every_failing_case_reports_what_its_markers_say() {
    let mut disagreed = Vec::new();
    let mut failures = Vec::new();
    for case in cases(&fail_dir()) {
        let name = leaf(&case);
        let expected = match markers_of(&case) {
            Ok(expected) => expected,
            Err(message) => {
                failures.push(format!("{name}:\n{message}"));
                continue;
            }
        };
        let (status, out, err) = check(&case, &["--format", "json"]);
        let found = match errors_of_json(&out) {
            Ok(found) => found,
            Err(message) => {
                failures.push(format!("{name}: {message}"));
                continue;
            }
        };
        let (library, own) = split(found);
        if let Err(message) = compare(&support::library_still_reports(), &library) {
            failures.push(format!(
                "{name}: the library reports more or less than it did:\n{message}"
            ));
        }
        let agrees = compare(&expected, &own);
        if status != 1 || agrees.is_err() {
            disagreed.push(name.clone());
            if waits(WAITS, &name) {
                continue;
            }
            if status != 1 {
                failures.push(format!(
                    "{name}: a case with errors exits with 1, and this run exited with \
                     {status}\n{err}"
                ));
            }
            if let Err(message) = agrees {
                failures.push(format!("{name}:\n{message}"));
            }
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
    let waiting: Vec<String> = WAITS.iter().map(|(name, _)| (*name).to_string()).collect();
    assert_eq!(
        disagreed, waiting,
        "the cases of fail/ that disagree with their markers are not the ones this test lists"
    );
}

#[test]
fn the_text_output_of_every_failing_case_is_the_snapshot_beside_it() {
    for case in cases(&fail_dir()) {
        // What comes out of a case that waits is not the text the case was
        // written for, so no snapshot stands beside it.
        if waits(WAITS, &leaf(&case)) {
            continue;
        }
        let (_, out, err) = check(&case, &[]);
        snapshot(&case.with_extension("expected"), &format!("{out}{err}"));
    }
}

#[test]
fn every_failing_case_reaches_its_hole() {
    for case in cases(&fail_dir()) {
        let name = leaf(&case);
        // A case that waits may report the very thing it waits on.
        if waits(WAITS, &name) {
            continue;
        }
        // The program around the hole is right, so a code that is not about a
        // hole is a typo in the case: the error the case is written for would
        // never be reached. LUS2001 is about a hole too: the equation a cast
        // of `lang.md` 3.4 owes is reported as the type mismatch the value
        // stands at, with the equation under it. LUS6001 is the judgment of
        // 3.3 asked of an axiom, as a `NoSize` hole asks it of a type.
        let (_, out, err) = check(&case, &[]);
        let (_, own) = split(codes_of_text(&format!("{out}{err}")));
        for (_, _, code) in own {
            assert!(
                code.starts_with("LUS3") || code == "LUS2001" || code == "LUS6001",
                "{name} reports {code}, which is not about a hole:\n{out}{err}"
            );
        }
    }
}

#[test]
fn every_case_has_a_main_file_and_says_what_it_is_for() {
    for dir in [ok_dir(), fail_dir()] {
        for case in cases(&dir) {
            let name = leaf(&case);
            let main = case.join("main.lus");
            assert!(
                main.is_file(),
                "{name} has no main.lus, and the run reads one"
            );
            let text = support::read_text(&main);
            assert!(
                text.starts_with("//"),
                "{name} starts with no header comment, so nothing says what its holes need"
            );
        }
    }
}

#[test]
fn a_case_of_ok_has_no_marker_and_a_case_of_fail_has_one() {
    for case in cases(&ok_dir()) {
        let name = leaf(&case);
        match markers_of(&case) {
            Ok(markers) => assert!(
                markers.is_empty(),
                "{name} is a case of ok/ and expects an error"
            ),
            Err(message) => panic!("{name}:\n{message}"),
        }
    }
    for case in cases(&fail_dir()) {
        let name = leaf(&case);
        match markers_of(&case) {
            Ok(markers) => assert!(!markers.is_empty(), "{name} has no marker"),
            Err(message) => panic!("{name}:\n{message}"),
        }
    }
}

/// The codes of the holes and of the layout of an axiom, which `lang.md`
/// section 8 lists and which this suite owes a failing case each.
const CODES: &[&str] = &["LUS3001", "LUS3002", "LUS3003", "LUS3004", "LUS6001"];

#[test]
#[ignore = "LATER: E4"]
fn every_code_of_a_hole_has_a_failing_case() {
    let mut found = BTreeSet::new();
    for case in cases(&fail_dir()) {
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
    let case = ok_dir().join("two_measures_under_wf_lex");
    assert_eq!(check(&case, &[]), check(&case, &[]));
}

/// True when the table names the case, which is how a case that is waiting for
/// a rule of the language is told from one that is not.
fn waits(table: &[(&str, &str)], name: &str) -> bool {
    table.iter().any(|(case, _)| *case == name)
}

/// Where the cases that check live.
fn ok_dir() -> PathBuf {
    repo_root().join("compiler/tests/holes/ok")
}

/// Where the cases that do not check live.
fn fail_dir() -> PathBuf {
    repo_root().join("compiler/tests/holes/fail")
}

/// The folders of one of those directories that are not [`LATER`], in the
/// order of their names.
fn cases(dir: &Path) -> Vec<PathBuf> {
    all_cases(dir)
        .into_iter()
        .filter(|case| !LATER.contains(&leaf(case).as_str()))
        .collect()
}

/// The folders of one of those directories, in the order of their names.
fn all_cases(dir: &Path) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(dir)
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
    run(case, "check", before)
}

/// The holes of a case as `lus dump holes` writes them.
fn dump_holes(case: &Path) -> String {
    let (_, out, _) = run(case, "dump", &["holes"]);
    out
}

/// One command over one case, with the case and the real `std/` as the
/// roots.
fn run(case: &Path, command: &str, before: &[&str]) -> (u8, String, String) {
    let library = repo_root().join("std");
    let mut args = vec![command.to_string()];
    args.extend(before.iter().map(|arg| (*arg).to_string()));
    args.push("--root".to_string());
    args.push(format!("case={}", case.to_string_lossy()));
    args.push("--root".to_string());
    args.push(format!("std={}", library.to_string_lossy()));
    args.push(case.join("main.lus").to_string_lossy().into_owned());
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

/// The code and the place of every error in the text of a run, in order. An
/// error writes `error[CODE]: ...` and the place it points at on the next line.
/// The errors of the library apart from the case's own: every case reads the
/// real `std/`, so what the library still reports comes with every run.
fn split(found: Vec<Found>) -> (Vec<Found>, Vec<Found>) {
    found
        .into_iter()
        .partition(|(file, _, _)| file.starts_with("std/"))
}

fn codes_of_text(text: &str) -> Vec<Found> {
    let mut found = Vec::new();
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
        found.push((file, number, code.to_string()));
    }
    found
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
