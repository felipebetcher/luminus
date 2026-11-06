//! The harness that reads the `//~` markers, for the failing files of
//! `compiler/tests/syntax/fail/`.
//!
//! Each file is run through `lus check`. The JSON form gives the code and the
//! line of every error, and that set has to be exactly the set the markers of
//! the file expect: an error that no marker expects fails the test as much as
//! one that is missing. The text form of the same run is the snapshot
//! `NAME.expected` beside a file whose text is what it tests, as the doc of
//! `lus_testkit` says, and every code the files mark has such a file. A
//! marker that writes a message after its code is compared with the message
//! of the parser by `lus_syntax`'s own suite of these files.
//!
//! `check` finds the modules of a run, so every file needs a
//! `prelude` and a `fixed_integers` and gets the modules it imports. These files are
//! about the parser, so the run is given the root `std=tests/syntax_lib/`,
//! which answers those imports with empty modules and leaves each file with
//! the errors its own markers name.

use crate::support;
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use lus_testkit::{expectations, repo_root, snapshot};

/// One error as the harness compares it: the 1-based line of its `span.start`
/// and its code.
type Found = (u32, String);

#[test]
fn every_failing_file_reports_what_its_markers_say() {
    let mut failures = Vec::new();
    for path in failing_files() {
        let name = support::relative(&path);
        let text = support::read_text(&path);
        let expected = expectations(&text);
        if let Err(message) = markers_are_all_readable(&text, &expected) {
            failures.push(format!("{name}:\n{message}"));
            continue;
        }
        let (status, out, err) = check(&["--format", "json"], &path);
        if status != 1 {
            failures.push(format!(
                "{name}: a file with errors exits with 1, and this run exited with {status}\n{err}"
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
        if let Err(message) = compare(&expected, &found) {
            failures.push(format!("{name}:\n{message}"));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

#[test]
fn the_text_output_of_every_failing_file_is_the_snapshot_beside_it() {
    for path in failing_files() {
        let snapshot_path = support::text_of(&path);
        if !snapshot_path.is_file() {
            continue;
        }
        let (_, out, err) = check(&[], &path);
        snapshot(&snapshot_path, &printed(&path, &out, &err));
    }
}

#[test]
fn every_code_has_a_failing_file_that_keeps_its_text() {
    let mut each = Vec::new();
    for path in failing_files() {
        let codes = expectations(&support::read_text(&path))
            .into_iter()
            .map(|(_, code)| code)
            .collect();
        each.push((
            support::stem(&path),
            codes,
            support::text_of(&path).is_file(),
        ));
    }
    if let Err(message) = support::every_code_keeps_its_text(&each) {
        panic!("\n{message}");
    }
}

#[test]
fn every_snapshot_has_its_failing_file() {
    let dir = repo_root().join("compiler/tests/syntax/fail");
    if let Err(message) = support::every_snapshot_has_its_case(&dir, &["expected"]) {
        panic!("{message}");
    }
}

/// The root that holds the modules the files of the suite import: `prelude`
/// and `fixed_integers`, which every module imports, and the two an `import` of one
/// file names.
fn syntax_lib() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/syntax_lib")
}

/// The files of `compiler/tests/syntax/fail/`. There has to be one for each
/// code, so an empty folder is a failure and not a suite that passes.
fn failing_files() -> Vec<PathBuf> {
    let dir = repo_root().join("compiler/tests/syntax/fail");
    let files = support::lus_files(&dir);
    assert!(!files.is_empty(), "no .lus file under {}", dir.display());
    files
}

/// Runs `lus check` on one file with the arguments in front of the path, and
/// gives the exit status, standard output and standard error.
fn check(before: &[&str], path: &Path) -> (u8, String, String) {
    let mut args: Vec<String> = vec!["check".to_string()];
    args.extend(before.iter().map(|arg| (*arg).to_string()));
    args.push("--root".to_string());
    args.push(format!("std={}", syntax_lib().to_string_lossy()));
    args.push(path.to_string_lossy().into_owned());
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run(&args, &mut out, &mut err);
    (
        status,
        String::from_utf8_lossy(&out).into_owned(),
        String::from_utf8_lossy(&err).into_owned(),
    )
}

/// What goes into a `.expected` snapshot: the diagnostics, which `check` writes
/// to standard output, and then the count, which it writes to standard error.
/// The path of the machine the test ran on is put back the way the repository
/// writes it, so the snapshot is the same everywhere.
fn printed(path: &Path, out: &str, err: &str) -> String {
    let absolute = path.to_string_lossy().into_owned();
    let short = support::relative(path);
    format!("{out}{err}").replace(&absolute, &short)
}

/// `expectations` skips a marker it cannot read, so a file whose count of
/// `//~` is not the number of expectations has one with a typo in it. A file
/// with no marker fails as well: it would otherwise expect nothing and pass.
fn markers_are_all_readable(source: &str, expected: &[Found]) -> Result<(), String> {
    let markers = marker_count(source);
    if markers != expected.len() {
        return Err(format!(
            "  the file has {markers} markers and {} of them could be read",
            expected.len()
        ));
    }
    if expected.is_empty() {
        return Err("  a failing file with no marker".to_string());
    }
    Ok(())
}

/// How many markers a file has, read or not.
fn marker_count(source: &str) -> usize {
    source.matches("//~").count()
}

/// The code and the line of each error of a run in JSON form, sorted. Each
/// line of standard output is one object.
fn errors_of_json(out: &str) -> Result<Vec<Found>, String> {
    let mut found = Vec::new();
    for line in out.lines() {
        if line.trim().is_empty() {
            continue;
        }
        let value: serde_json::Value = serde_json::from_str(line).map_err(|error| {
            format!("this line of standard output is no JSON object: {error}\n{line}")
        })?;
        // A module that was not checked is reported as an object of its own,
        // after the errors, and carries no code.
        if value.get("not_checked").is_some() {
            continue;
        }
        let Some(code) = value.get("code").and_then(serde_json::Value::as_str) else {
            return Err(format!("a JSON object with no `code`: {line}"));
        };
        let number = value
            .get("start")
            .and_then(|start| start.get("line"))
            .and_then(serde_json::Value::as_u64);
        let Some(number) = number else {
            return Err(format!("a JSON object with no `start.line`: {line}"));
        };
        found.push((u32::try_from(number).unwrap_or(u32::MAX), code.to_string()));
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
    for (line, code) in expected.difference(&found) {
        let _ = writeln!(
            message,
            "  line {line}: {code} is expected and did not come"
        );
    }
    for (line, code) in found.difference(&expected) {
        let _ = writeln!(
            message,
            "  line {line}: {code} came and no marker expects it"
        );
    }
    Err(message)
}

// ---- The logic above, on texts made by hand -------------------------------
// These pin the harness itself: they touch neither the parser nor the command,
// so a failure here is a harness that reads its own markers wrongly.

#[test]
fn two_sets_that_agree_compare_equal() {
    let expected = vec![(3, "LUS0001".to_string()), (7, "LUS0005".to_string())];
    let found = vec![(7, "LUS0005".to_string()), (3, "LUS0001".to_string())];
    assert_eq!(compare(&expected, &found), Ok(()));
}

#[test]
fn an_error_that_did_not_come_is_named_with_its_line() {
    let expected = vec![(3, "LUS0001".to_string()), (7, "LUS0005".to_string())];
    let found = vec![(3, "LUS0001".to_string())];
    let message = compare(&expected, &found).err().unwrap_or_default();
    assert!(message.contains("line 7: LUS0005 is expected"), "{message}");
    assert!(!message.contains("LUS0001"), "{message}");
}

#[test]
fn an_error_that_no_marker_expects_fails_as_well() {
    let expected = vec![(3, "LUS0001".to_string())];
    let found = vec![(3, "LUS0001".to_string()), (4, "LUS0002".to_string())];
    let message = compare(&expected, &found).err().unwrap_or_default();
    assert!(message.contains("line 4: LUS0002 came"), "{message}");
}

#[test]
fn the_same_code_on_another_line_is_two_differences() {
    let expected = vec![(3, "LUS0001".to_string())];
    let found = vec![(4, "LUS0001".to_string())];
    let message = compare(&expected, &found).err().unwrap_or_default();
    assert!(message.contains("line 3: LUS0001 is expected"), "{message}");
    assert!(message.contains("line 4: LUS0001 came"), "{message}");
}

#[test]
fn an_empty_run_against_an_empty_expectation_compares_equal() {
    assert_eq!(compare(&[], &[]), Ok(()));
}

#[test]
fn every_marker_is_counted_read_or_not() {
    let source = "a //~ ERROR LUS0001\nb //~ EROR LUS0002\nc // a comment\n";
    assert_eq!(marker_count(source), 2);
    assert_eq!(expectations(source).len(), 1);
    let message = markers_are_all_readable(source, &expectations(source))
        .err()
        .unwrap_or_default();
    assert!(message.contains("2 markers and 1"), "{message}");
}

#[test]
fn a_file_whose_markers_all_read_passes_the_count() {
    let source = "a //~ ERROR LUS0001\n//~^ ERROR LUS0002\n";
    assert_eq!(marker_count(source), 2);
    assert_eq!(
        markers_are_all_readable(source, &expectations(source)),
        Ok(())
    );
}

#[test]
fn a_failing_file_with_no_marker_is_a_failure() {
    let source = "x = 1;\n";
    let message = markers_are_all_readable(source, &expectations(source))
        .err()
        .unwrap_or_default();
    assert!(message.contains("no marker"), "{message}");
}

#[test]
fn the_json_form_gives_the_code_and_the_line_of_each_error() {
    let out = concat!(
        r#"{"code": "LUS0005", "error": "e", "file": "a.lus", "#,
        r#""start": {"line": 7, "column": 1, "offset": 60}, "#,
        r#""end": {"line": 7, "column": 9, "offset": 68}, "#,
        "\"message\": \"\", \"data\": {}, \"notes\": []}\n",
        r#"{"code": "LUS0001", "error": "e", "file": "a.lus", "#,
        r#""start": {"line": 3, "column": 5, "offset": 20}, "#,
        r#""end": {"line": 3, "column": 6, "offset": 21}, "#,
        "\"message\": \"\", \"data\": {}, \"notes\": []}\n",
    );
    assert_eq!(
        errors_of_json(out),
        Ok(vec![(3, "LUS0001".to_string()), (7, "LUS0005".to_string())])
    );
}

#[test]
fn a_module_that_was_not_checked_is_no_error_of_its_own() {
    let out = "{\"not_checked\": \"vec\", \"because\": \"memory\"}\n";
    assert_eq!(errors_of_json(out), Ok(Vec::new()));
}

#[test]
fn standard_output_that_is_no_json_is_reported() {
    let message = errors_of_json("error[LUS0001]: syntax error\n")
        .err()
        .unwrap_or_default();
    assert!(message.contains("no JSON object"), "{message}");
}

#[test]
fn a_json_object_without_a_place_is_reported() {
    let message = errors_of_json("{\"code\": \"LUS0001\"}\n")
        .err()
        .unwrap_or_default();
    assert!(message.contains("`start.line`"), "{message}");
}

#[test]
fn a_path_of_this_machine_never_reaches_a_snapshot() {
    let path = repo_root().join("compiler/tests/syntax/fail/missing_semi.lus");
    let absolute = path.to_string_lossy().into_owned();
    let out = format!("error[LUS0001]: syntax error\n  --> {absolute}:6:1\n");
    let text = printed(&path, &out, "1 errors\n");
    assert!(!text.contains(&absolute), "{text}");
    assert!(
        text.contains("compiler/tests/syntax/fail/missing_semi.lus:6:1"),
        "{text}"
    );
    assert!(text.ends_with("1 errors\n"), "{text}");
}
