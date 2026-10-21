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

/// The cases whose errors are not the ones their markers expect, each with
/// what it waits for. The test asserts that this is exactly the set of cases
/// that disagree with their markers, so a case that starts passing, or one
/// that breaks, is seen here. None is left.
const WAITS_FOR_A_FORM: &[(&str, &str)] = &[];

/// The cases skipped until the checker builds the rules they need, by the
/// name of their folder. None is left.
const LATER: &[&str] = &[];

fn every_later_entry_names_a_case() {
    let names: Vec<String> = all_cases().iter().map(|case| leaf(case)).collect();
    for entry in LATER {
        assert!(
            names.iter().any(|name| name == entry),
            "{entry} is in LATER and is no case"
        );
    }
}

/// The cases that disagree with their markers are the ones [`WAITS_FOR_A_FORM`]
/// lists: the test of each case holds it to its entry.
fn every_failing_case_reports_what_its_markers_say() {
    let names: Vec<String> = cases().iter().map(|case| leaf(case)).collect();
    assert!(
        WAITS_FOR_A_FORM
            .iter()
            .all(|(case, _)| names.iter().any(|name| name == case)),
        "the cases that do not report what their markers say are not the ones \
         this test lists"
    );
}

/// One case exits with 1 and reports what its markers say, and what the
/// library reports is as it was; or it waits, and disagrees.
fn reports_what_its_markers_say(case: PathBuf) {
    let name = leaf(&case);
    let expected = match markers_of(&case) {
        Ok(expected) => expected,
        Err(message) => panic!("{name}:\n{message}"),
    };
    let (status, out, err) = check(&case, &["--format", "json"]);
    assert!(
        status == 1,
        "{name}: a case with errors exits with 1, and this run exited with {status}\n{err}"
    );
    let found = match errors_of_json(&out) {
        Ok(found) => found,
        Err(message) => panic!("{name}: {message}"),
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
    if differs.is_empty() {
        assert!(
            !waits_for_a_form(&name),
            "the cases that do not report what their markers say are not the ones \
         this test lists"
        );
    } else {
        assert!(waits_for_a_form(&name), "{name}:\n{differs}");
    }
}

/// The text one case writes is its snapshot.
fn the_text_output_is_the_snapshot_beside_it(case: PathBuf) {
    // The forms these cases are written for are refused as not built yet,
    // so what comes out is that refusal and not the text the case shows.
    // It is not the output to keep, so no snapshot stands beside them.
    if waits_for_a_form(&leaf(&case)) {
        return;
    }
    let (_, out, err) = check(&case, &[]);
    snapshot(&case.with_extension("expected"), &format!("{out}{err}"));
}

/// One case has a `main.lus` and a marker.
fn has_a_marker_and_a_main_file(case: PathBuf) {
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

/// Every code the checker can raise has a case, except LUS9003, a defect of
/// the compiler, which no program can ask for. LUS3001, LUS3002 and LUS3003,
/// the codes of a hole the checker decides (`lang.md` section 3), are covered
/// by `compiler/tests/holes/fail/`, where each of them has a case with its
/// counterexample.
const CODES: &[&str] = &[
    "LUS1004", "LUS1005", "LUS2001", "LUS2002", "LUS2003", "LUS2006", "LUS2008", "LUS2009",
    "LUS2010", "LUS2011", "LUS2012", "LUS2013", "LUS2014", "LUS2015", "LUS2016", "LUS2020",
    "LUS2024", "LUS2025", "LUS5005", "LUS9001", "LUS9002",
];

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

fn a_case_is_run_the_same_way_twice() {
    let case = fail_dir().join("a_hole_that_nothing_fixes");
    assert_eq!(check(&case, &[]), check(&case, &[]));
}

/// True when the case is one the list above says needs its forms elaborated first.
fn waits_for_a_form(name: &str) -> bool {
    WAITS_FOR_A_FORM.iter().any(|(case, _)| *case == name)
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

/// One test for each case, named `<check>::<case>`, beside the tests of
/// their own.
fn main() {
    let mut trials = vec![
        support::plain(
            "every_failing_case_reports_what_its_markers_say",
            every_failing_case_reports_what_its_markers_say,
        ),
        support::plain(
            "every_later_entry_names_a_case",
            every_later_entry_names_a_case,
        ),
        support::plain(
            "every_error_code_has_a_failing_case",
            every_error_code_has_a_failing_case,
        ),
        support::plain(
            "a_case_is_run_the_same_way_twice",
            a_case_is_run_the_same_way_twice,
        ),
    ];
    let named = || {
        cases()
            .into_iter()
            .map(|case| (leaf(&case), case))
            .collect()
    };
    trials.extend(support::each(
        "every_failing_case_reports_what_its_markers_say",
        named(),
        reports_what_its_markers_say,
    ));
    trials.extend(support::each(
        "the_text_output_of_every_failing_case_is_the_snapshot_beside_it",
        named(),
        the_text_output_is_the_snapshot_beside_it,
    ));
    trials.extend(support::each(
        "every_case_has_a_marker_and_a_main_file",
        named(),
        has_a_marker_and_a_main_file,
    ));
    support::run(trials)
}
