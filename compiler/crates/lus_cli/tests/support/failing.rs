//! A suite of failing cases: each folder of one directory is a case, with a
//! `main.lus` and what else it needs, run as
//! `lus check --root case=CASE --root std=std CASE/main.lus`.
//!
//! The JSON form gives the file, the line and the code of every error, and
//! that set has to be exactly the set the `//~` markers of the files of the
//! case expect: an error nobody expects fails the test as much as one that
//! is missing. That is the check of every case. The text form of the same
//! run, the whole output in order with duplicates kept, is the snapshot
//! `NAME.expected` beside a case whose text is what it tests, as the doc of
//! `lus_testkit` says, and every code the suite marks has such a case. A
//! snapshot with no case beside it fails.
//!
//! The library is read by every case and reports nothing of its own, so an
//! error in it is one no marker expects and fails the case.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use libtest_mimic::Trial;
use lus_testkit::snapshot;

use super::{cases, compare, errors_of_json, leaf, markers_of, on_case, text_of};

/// A check of one case.
type OnCase = fn(&Path);

/// One test for each case of `dir` and each check, named `<check>::<case>`;
/// one that every code of `codes` has a case; one that every code the cases
/// mark has a case that keeps its text; one that every snapshot has its
/// case; and one that the case `twice` is run the same way twice.
pub fn main(dir: PathBuf, codes: &'static [&'static str], twice: &str) -> ! {
    let mut trials = Vec::new();
    let all = dir.clone();
    trials.push(Trial::test(
        "every_error_code_has_a_failing_case",
        move || {
            every_error_code_has_a_failing_case(&all, codes);
            Ok(())
        },
    ));
    let all = dir.clone();
    trials.push(Trial::test(
        "every_code_has_a_case_that_keeps_its_text",
        move || {
            every_code_has_a_case_that_keeps_its_text(&all);
            Ok(())
        },
    ));
    let all = dir.clone();
    trials.push(Trial::test("every_snapshot_has_its_case", move || {
        if let Err(message) = super::every_snapshot_has_its_case(&all, &["expected"]) {
            panic!("{message}");
        }
        Ok(())
    }));
    let case = dir.join(twice);
    trials.push(Trial::test("a_case_is_run_the_same_way_twice", move || {
        assert_eq!(check(&case, &[]), check(&case, &[]));
        Ok(())
    }));
    let each: [(&str, OnCase); 2] = [
        (
            "every_failing_case_reports_what_its_markers_say",
            reports_what_its_markers_say,
        ),
        (
            "every_case_has_a_marker_and_a_main_file",
            has_a_marker_and_a_main_file,
        ),
    ];
    for (test, check) in each {
        for case in cases(&dir) {
            trials.push(Trial::test(format!("{test}::{}", leaf(&case)), move || {
                check(&case);
                Ok(())
            }));
        }
    }
    for case in cases(&dir) {
        if !text_of(&case).is_file() {
            continue;
        }
        let test = "the_text_output_of_every_failing_case_is_the_snapshot_beside_it";
        trials.push(Trial::test(format!("{test}::{}", leaf(&case)), move || {
            the_text_output_is_the_snapshot_beside_it(&case);
            Ok(())
        }));
    }
    super::run(trials)
}

/// One case reports what its markers say, and exits with 1 when one of
/// them is an error and with 0 when all are warnings.
fn reports_what_its_markers_say(case: &Path) {
    let name = leaf(case);
    let expected = match markers_of(case) {
        Ok(expected) => expected,
        Err(message) => panic!("{name}:\n{message}"),
    };
    let (status, out, err) = check(case, &["--format", "json"]);
    let errors = expected
        .iter()
        .any(|(_, _, code)| lus_testkit::code_of(code) == code);
    let owed = u8::from(errors);
    assert!(
        status == owed,
        "{name}: a case whose markers expect an error exits with 1, one of warnings alone with 0, and this run exited with {status}\n{err}"
    );
    let found = match errors_of_json(&out) {
        Ok(found) => found,
        Err(message) => panic!("{name}: {message}"),
    };
    if let Err(message) = compare(&expected, &found) {
        panic!("{name}:\n{message}");
    }
}

/// The text one case writes is its snapshot.
fn the_text_output_is_the_snapshot_beside_it(case: &Path) {
    let (_, out, err) = check(case, &[]);
    snapshot(&text_of(case), &format!("{out}{err}"));
}

/// One case has a `main.lus` and a marker.
fn has_a_marker_and_a_main_file(case: &Path) {
    let name = leaf(case);
    assert!(
        case.join("main.lus").is_file(),
        "{name} has no main.lus, and the run reads one"
    );
    match markers_of(case) {
        Ok(markers) => assert!(!markers.is_empty(), "{name} has no marker"),
        Err(message) => panic!("{name}:\n{message}"),
    }
}

/// Every code of the suite has a case that expects it.
fn every_error_code_has_a_failing_case(dir: &Path, codes: &[&str]) {
    let mut found = BTreeSet::new();
    for case in cases(dir) {
        for (_, _, code) in markers_of(&case).unwrap_or_default() {
            found.insert(lus_testkit::code_of(&code).to_string());
        }
    }
    for code in codes {
        assert!(
            found.contains(*code),
            "no case expects {code}, only {found:?}"
        );
    }
}

/// Every code the cases of `dir` mark has a case that keeps its text.
fn every_code_has_a_case_that_keeps_its_text(dir: &Path) {
    let mut each = Vec::new();
    for case in cases(dir) {
        let codes = markers_of(&case)
            .unwrap_or_default()
            .into_iter()
            .map(|(_, _, code)| lus_testkit::code_of(&code).to_string())
            .collect();
        each.push((leaf(&case), codes, text_of(&case).is_file()));
    }
    if let Err(message) = super::every_code_keeps_its_text(&each) {
        panic!("\n{message}");
    }
}

/// `lus check` over one case.
fn check(case: &Path, before: &[&str]) -> (u8, String, String) {
    on_case(case, "check", before)
}
