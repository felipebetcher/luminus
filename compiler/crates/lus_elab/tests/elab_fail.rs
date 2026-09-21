//! The failing files of M2: every case of `compiler/tests/elab/fail/`, run as
//! `lus check --root CASE --root examples CASE/main.lus` would run it.
//!
//! The run goes through the library and not a process, as the suite of M1
//! does. Each case is a folder with a `main.lus` and what else it needs, and
//! the real `examples/` is the second root, so a case writes `Nat` and `Unit`
//! and gets the prelude every program gets. The set of (file, line, code) that
//! came out has to be exactly the set the `//~` markers of the files of the
//! case expect: an error nobody expects fails the test as much as one that is
//! missing.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::DiskFiles;
use lus_elab::{collect, load, top};
use lus_testkit::{expectations, repo_root, with_big_stack};

/// One error as the harness compares it: the file as the repository writes it,
/// the 1-based line of its `span.start`, and its code.
type Found = (String, u32, String);

/// The cases that cannot pass until part C is built (m2.md part C), each with
/// the form it needs. The test asserts that this is exactly the set of cases
/// that disagree with their markers, so a case that starts passing, or one
/// that breaks, is seen here.
const NEEDS_PART_C: &[(&str, &str)] = &[];

#[test]
fn every_failing_case_reports_what_its_markers_say() {
    with_big_stack(|| {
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
            let found = errors_of(&case);
            if let Err(message) = compare(&expected, &found) {
                disagreed.push(name.clone());
                if !waits_for_part_c(&name) {
                    failures.push(format!("{name}:\n{message}"));
                }
            }
        }
        assert!(failures.is_empty(), "\n{}", failures.join("\n"));
        let waiting: Vec<String> = NEEDS_PART_C
            .iter()
            .map(|(name, _)| (*name).to_string())
            .collect();
        assert_eq!(
            disagreed, waiting,
            "the cases that wait for part C are not the ones this test lists"
        );
    });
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

#[test]
fn a_case_is_run_the_same_way_twice() {
    with_big_stack(|| {
        let case = fail_dir().join("a_hole_that_nothing_fixes");
        assert_eq!(errors_of(&case), errors_of(&case));
    });
}

/// True when the case is one the list above says part C has to come first for.
fn waits_for_part_c(name: &str) -> bool {
    NEEDS_PART_C.iter().any(|(case, _)| *case == name)
}

/// Where the failing files of M2 live.
fn fail_dir() -> PathBuf {
    repo_root().join("compiler/tests/elab/fail")
}

/// The folders of `compiler/tests/elab/fail/`, in the order of their names.
fn cases() -> Vec<PathBuf> {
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

/// The errors of one case, as `lus check --root CASE --root examples
/// CASE/main.lus` reports them: phase 1 and phase 2 together, sorted.
fn errors_of(case: &Path) -> Vec<Found> {
    let examples = repo_root().join("examples").to_string_lossy().into_owned();
    let roots = vec![case.to_string_lossy().into_owned(), examples];
    let inputs = vec![case.join("main.lus").to_string_lossy().into_owned()];
    let mut session = load(&DiskFiles, &roots, &inputs);
    collect(&mut session);
    let mut diagnostics: Vec<Diagnostic> = session.diagnostics().to_vec();
    let run = top::elaborate(&session);
    diagnostics.extend(run.diagnostics().iter().cloned());
    let mut found: Vec<Found> = diagnostics
        .iter()
        .map(|diag| {
            let path = session.sources.path(diag.loc.file);
            let at = session.sources.position(diag.loc.file, diag.loc.span.start);
            (from_the_repository(path), at.line, diag.code.to_string())
        })
        .collect();
    found.sort();
    found
}

/// A path of this machine written the way the repository writes it, so that a
/// failure reads the same wherever it ran.
fn from_the_repository(path: &str) -> String {
    let root = format!("{}/", repo_root().to_string_lossy());
    path.replace(&root, "")
}

/// What the `//~` markers of every `.lus` file of a case expect. A marker that
/// could not be read is a typo, so the count of `//~` has to be the number of
/// expectations.
fn markers_of(case: &Path) -> Result<Vec<Found>, String> {
    let mut found = Vec::new();
    for path in lus_files(case) {
        let text = std::fs::read_to_string(&path)
            .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
        let expected = expectations(&text);
        let markers = text.matches("//~").count();
        if markers != expected.len() {
            return Err(format!(
                "  {} has {markers} markers and {} of them could be read",
                from_the_repository(&path.to_string_lossy()),
                expected.len()
            ));
        }
        for (line, code) in expected {
            found.push((from_the_repository(&path.to_string_lossy()), line, code));
        }
    }
    found.sort();
    Ok(found)
}

/// Every `.lus` file of a case, at any depth, in the order of their paths.
fn lus_files(dir: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    walk(dir, &mut found);
    found.sort();
    found
}

fn walk(dir: &Path, into: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            walk(&path, into);
        } else if path.extension().is_some_and(|kind| kind == "lus") {
            into.push(path);
        }
    }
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
