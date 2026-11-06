//! The programs that exercise the holes the checker decides (`lang.md`
//! section 3): every case of `compiler/tests/holes/`, run as
//! `lus check --root case=CASE --root std=std CASE/main.lus`.
//!
//! A case is a folder with a `main.lus` and what else it needs. The real
//! `std/` is the second root, so a case writes `Natural` and `NaturalLessOrEqual` and gets the
//! prelude and `fixed_integers` that every program gets.
//!
//! `ok/` holds programs that are right. Each one has to check, and what
//! `lus dump holes` writes for it - every hole with its goal, its hypotheses
//! and the word `decided` - is the snapshot `NAME.holes` beside the case.
//!
//! `fail/` holds programs that are wrong, each with `//~ ERROR` markers on the
//! lines that owe an error. The JSON form gives the file, the line and the code
//! of every error, and that set has to be exactly the set the markers expect.
//! The text form of the same run is the snapshot `NAME.expected` beside a
//! case whose text is what it tests: the goal, the hypotheses and the
//! counterexample a failing hole shows, as the doc of `lus_testkit` says.
//! Every code of `fail/` has a case that keeps its text.
//!
//! A snapshot of either directory with no case beside it fails. Write
//! `LUS_BLESS=1` in the environment to record the snapshots again, and read
//! each one against the source it came from before it is kept.

mod support;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use lus_testkit::{repo_root, snapshot};
use support::{Found, cases, compare, errors_of_json, leaf, markers_of, on_case, text_of};

/// One case of `ok/`, checked once and its holes dumped once, and every
/// check of the two.
fn ok_case(case: PathBuf) {
    let name = leaf(&case);
    let run = check(&case, &[]);
    let holes = dump_holes(&case);
    support::parts(&[
        ("every_case_of_ok_checks", &|| checks(&name, &run, &holes)),
        (
            "the_holes_of_every_case_of_ok_are_the_snapshot_beside_it",
            &|| snapshot(&case.with_extension("holes"), &holes),
        ),
        ("every_hole_of_a_case_of_ok_is_decided", &|| {
            every_hole_is_decided(&name, &holes);
        }),
    ]);
}

/// One case of `ok/` checks and has a hole. The library is read by every
/// case and reports nothing of its own, so any error fails the case.
fn checks(name: &str, (status, out, err): &(u8, String, String), holes: &str) {
    assert!(
        codes_of_text(&format!("{out}{err}")).is_empty(),
        "{name}: a case of ok/ checks, and this run exited with {status}\n{out}{err}"
    );
    assert!(
        holes.contains("hole "),
        "{name}: it has no hole, so it exercises nothing"
    );
}

/// Every hole of one case of `ok/` is decided.
fn every_hole_is_decided(name: &str, text: &str) {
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

/// One case of `fail/`, checked once in each form, and every check of the
/// two.
fn fail_case(case: PathBuf) {
    let name = leaf(&case);
    let (_, out, err) = check(&case, &[]);
    let text = format!("{out}{err}");
    support::parts(&[
        ("every_failing_case_reports_what_its_markers_say", &|| {
            reports_what_its_markers_say(&case);
        }),
        (
            "the_text_output_of_every_failing_case_is_the_snapshot_beside_it",
            &|| {
                let path = text_of(&case);
                if path.is_file() {
                    snapshot(&path, &text);
                }
            },
        ),
        ("every_failing_case_reaches_its_hole", &|| {
            reaches_its_hole(&name, &text);
        }),
    ]);
}

/// One case of `fail/` exits with 1 and reports what its markers say. The
/// library reports nothing of its own, so an error in it is one no marker
/// expects.
fn reports_what_its_markers_say(case: &Path) {
    let name = leaf(case);
    let mut failures = Vec::new();
    let expected = match markers_of(case) {
        Ok(expected) => expected,
        Err(message) => panic!("{name}:\n{message}"),
    };
    let (status, out, err) = check(case, &["--format", "json"]);
    let found = match errors_of_json(&out) {
        Ok(found) => found,
        Err(message) => panic!("{name}: {message}"),
    };
    if status != 1 {
        failures.push(format!(
            "{name}: a case with errors exits with 1, and this run exited with \
             {status}\n{err}"
        ));
    }
    if let Err(message) = compare(&expected, &found) {
        failures.push(format!("{name}:\n{message}"));
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// One case of `fail/` reports only codes about a hole.
fn reaches_its_hole(name: &str, text: &str) {
    // The program around the hole is right, so a code that is not about a
    // hole is a typo in the case: the error the case is written for would
    // never be reached. LUS2001 is about a hole too: the equation a cast
    // of `lang.md` 3.4 owes is reported as the type mismatch the value
    // stands at, with the equation under it. LUS6001 is the judgment of
    // 3.3 asked of an axiom, as a `NoSize` hole asks it of a type. LUS5005
    // is the measure of a loop or a function the checker did not find
    // (lang.md 2.14), which a hole of `decreases _` used to ask. LUS9002
    // is a hole that a limit of its reading kept from being decided
    // (lang.md 3.1).
    for (_, _, code) in codes_of_text(text) {
        assert!(
            code.starts_with("LUS3")
                || code == "LUS2001"
                || code == "LUS5005"
                || code == "LUS6001"
                || code == "LUS9002",
            "{name} reports {code}, which is not about a hole:\n{text}"
        );
    }
}

/// One case has a `main.lus`, which starts with a comment that says what
/// its holes need.
fn has_a_main_file_and_says_what_it_is_for(case: PathBuf) {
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

/// A case of `ok/` has no marker.
fn has_no_marker(case: PathBuf) {
    let name = leaf(&case);
    match markers_of(&case) {
        Ok(markers) => assert!(
            markers.is_empty(),
            "{name} is a case of ok/ and expects an error"
        ),
        Err(message) => panic!("{name}:\n{message}"),
    }
}

/// A case of `fail/` has a marker.
fn has_a_marker(case: PathBuf) {
    let name = leaf(&case);
    match markers_of(&case) {
        Ok(markers) => assert!(!markers.is_empty(), "{name} has no marker"),
        Err(message) => panic!("{name}:\n{message}"),
    }
}

/// The codes of the holes and of the layout of an axiom, which `lang.md`
/// section 8 lists and which this suite owes a failing case each.
const CODES: &[&str] = &["LUS3001", "LUS3002", "LUS3003", "LUS5005", "LUS6001"];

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

/// Every code the cases of `fail/` mark has a case that keeps its text.
fn every_code_of_fail_has_a_case_that_keeps_its_text() {
    let mut each = Vec::new();
    for case in cases(&fail_dir()) {
        let codes = markers_of(&case)
            .unwrap_or_default()
            .into_iter()
            .map(|(_, _, code)| code)
            .collect();
        each.push((leaf(&case), codes, text_of(&case).is_file()));
    }
    if let Err(message) = support::every_code_keeps_its_text(&each) {
        panic!("\n{message}");
    }
}

/// Every `.holes` of `ok/` and every `.expected` of `fail/` has its case.
fn every_snapshot_has_its_case() {
    let ok = support::every_snapshot_has_its_case(&ok_dir(), &["holes", "expected"]);
    let fail = support::every_snapshot_has_its_case(&fail_dir(), &["holes", "expected"]);
    let failures: Vec<String> = [ok, fail].into_iter().filter_map(Result::err).collect();
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

fn a_case_is_run_the_same_way_twice() {
    let case = ok_dir().join("two_measures_under_wf_lex");
    assert_eq!(check(&case, &[]), check(&case, &[]));
}

/// Where the cases that check live.
fn ok_dir() -> PathBuf {
    repo_root().join("compiler/tests/holes/ok")
}

/// Where the cases that do not check live.
fn fail_dir() -> PathBuf {
    repo_root().join("compiler/tests/holes/fail")
}

/// Runs one case with the arguments in front of the roots, and gives the exit
/// status, standard output and standard error, all written the way the
/// repository writes its paths.
fn check(case: &Path, before: &[&str]) -> (u8, String, String) {
    on_case(case, "check", before)
}

/// The holes of a case as `lus dump holes` writes them.
fn dump_holes(case: &Path) -> String {
    let (_, out, _) = on_case(case, "dump", &["holes"]);
    out
}

/// The code and the place of every error in the text of a run, in order. An
/// error writes `error[CODE]: ...` and the place it points at on the next line.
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

/// The cases of a directory, each under the name of its folder, after the
/// directory it is in.
fn named(dir: &Path) -> Vec<(String, PathBuf)> {
    let side = leaf(dir);
    cases(dir)
        .into_iter()
        .map(|case| (format!("{side}/{}", leaf(&case)), case))
        .collect()
}

/// One test for each case, named `<check>::<ok or fail>/<case>`, beside the
/// tests of their own.
fn main() {
    let mut trials = vec![
        support::plain(
            "every_code_of_a_hole_has_a_failing_case",
            every_code_of_a_hole_has_a_failing_case,
        ),
        support::plain(
            "a_case_is_run_the_same_way_twice",
            a_case_is_run_the_same_way_twice,
        ),
        support::plain(
            "every_code_of_fail_has_a_case_that_keeps_its_text",
            every_code_of_fail_has_a_case_that_keeps_its_text,
        ),
        support::plain("every_snapshot_has_its_case", every_snapshot_has_its_case),
    ];
    let (ok, fail) = (|| named(&ok_dir()), || named(&fail_dir()));
    trials.extend(support::each(
        "every_case_of_ok_checks_with_every_hole_decided_as_its_snapshot_says",
        ok(),
        ok_case,
    ));
    trials.extend(support::each(
        "every_failing_case_reports_what_its_markers_and_its_snapshot_say",
        fail(),
        fail_case,
    ));
    let mut both = ok();
    both.extend(fail());
    trials.extend(support::each(
        "every_case_has_a_main_file_and_says_what_it_is_for",
        both,
        has_a_main_file_and_says_what_it_is_for,
    ));
    trials.extend(support::each(
        "a_case_of_ok_has_no_marker_and_a_case_of_fail_has_one",
        ok(),
        has_no_marker,
    ));
    trials.extend(support::each(
        "a_case_of_ok_has_no_marker_and_a_case_of_fail_has_one",
        fail(),
        has_a_marker,
    ));
    support::run(trials)
}
