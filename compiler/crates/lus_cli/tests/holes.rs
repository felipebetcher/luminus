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

/// The cases of `ok/` that do not check yet, each with what still stands in
/// the way. They are right programs, and what they wait for is a
/// rule of the language that fills their hole, or of the kernel. The test
/// asserts that this is exactly the set of cases that do not check, so a case
/// that starts or stops checking is seen here.
const WAITS_OK: &[(&str, &str)] = &[];

/// The cases of `fail/` whose markers no build meets yet, each with what it
/// waits for. The test asserts that this is exactly the set of cases that
/// disagree with their markers, so a case that stops meeting them is seen
/// here. None is left.
const WAITS: &[(&str, &str)] = &[];

/// The cases of `ok/` and of `fail/` skipped until the compiler builds what
/// they need, by the name of their folder, under what they wait for. None is
/// left.
const LATER: &[&str] = &[];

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

/// The cases of `ok/` that do not check are the ones [`WAITS_OK`] lists,
/// in the order of the cases: the test of each case holds it to its entry.
fn every_case_of_ok_checks() {
    assert!(
        listed_in_order(WAITS_OK, &cases(&ok_dir())),
        "the cases of ok/ that do not check are not the ones this test lists"
    );
}

/// One case of `ok/` checks, has a hole, and leaves what the library
/// reports as it was; or it waits, and does not check.
fn checks(case: PathBuf) {
    let name = leaf(&case);
    let mut failures = Vec::new();
    let (status, out, err) = check(&case, &[]);
    // The library is read by every case, and what it still reports belongs
    // to it and not to the case: `support::LIBRARY_STILL_REPORTS` names it,
    // and a case checks when nothing of its own is reported.
    let (library, own) = split(codes_of_text(&format!("{out}{err}")));
    // A case that waits may wait for the library too.
    if !waits(WAITS_OK, &name)
        && let Err(message) = compare(&support::library_still_reports(), &library)
    {
        failures.push(format!(
            "{name}: the library reports more or less than it did:\n{message}"
        ));
    }
    if !own.is_empty() {
        if !waits(WAITS_OK, &name) {
            failures.push(format!(
                "{name}: a case of ok/ checks, and this run exited with \
                 {status}\n{out}{err}"
            ));
        }
    } else if waits(WAITS_OK, &name) {
        failures.push(format!(
            "{name}: the cases of ok/ that do not check are not the ones this test lists"
        ));
    } else if !dump_holes(&case).contains("hole ") {
        failures.push(format!("{name}: it has no hole, so it exercises nothing"));
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// True when every case `table` names is one of `cases`, in their order.
fn listed_in_order(table: &[(&str, &str)], cases: &[PathBuf]) -> bool {
    let names: Vec<String> = cases.iter().map(|case| leaf(case)).collect();
    let places: Vec<Option<usize>> = table
        .iter()
        .map(|(case, _)| names.iter().position(|name| name == case))
        .collect();
    places.iter().all(Option::is_some) && places.is_sorted()
}

/// What `dump holes` writes of one case of `ok/` is its snapshot. A case
/// that does not check reports an error and not the holes it was written
/// for, so there is no list worth keeping beside it.
fn the_holes_are_the_snapshot_beside_it(case: PathBuf) {
    if waits(WAITS_OK, &leaf(&case)) {
        return;
    }
    snapshot(&case.with_extension("holes"), &dump_holes(&case));
}

/// Every hole of one case of `ok/` is decided.
fn every_hole_is_decided(case: PathBuf) {
    let name = leaf(&case);
    if waits(WAITS_OK, &name) {
        return;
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

/// The cases of `fail/` that disagree with their markers are the ones
/// [`WAITS`] lists, in the order of the cases: the test of each case holds
/// it to its entry.
fn every_failing_case_reports_what_its_markers_say() {
    assert!(
        listed_in_order(WAITS, &cases(&fail_dir())),
        "the cases of fail/ that disagree with their markers are not the ones this test lists"
    );
}

/// One case of `fail/` exits with 1 and reports what its markers say, and
/// what the library reports is as it was; or it waits, and disagrees.
fn reports_what_its_markers_say(case: PathBuf) {
    let name = leaf(&case);
    let mut failures = Vec::new();
    let expected = match markers_of(&case) {
        Ok(expected) => expected,
        Err(message) => panic!("{name}:\n{message}"),
    };
    let (status, out, err) = check(&case, &["--format", "json"]);
    let found = match errors_of_json(&out) {
        Ok(found) => found,
        Err(message) => panic!("{name}: {message}"),
    };
    let (library, own) = split(found);
    if let Err(message) = compare(&support::library_still_reports(), &library) {
        failures.push(format!(
            "{name}: the library reports more or less than it did:\n{message}"
        ));
    }
    let agrees = compare(&expected, &own);
    if status != 1 || agrees.is_err() {
        if !waits(WAITS, &name) {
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
    } else if waits(WAITS, &name) {
        failures.push(format!(
            "{name}: the cases of fail/ that disagree with their markers are not the ones \
             this test lists"
        ));
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// The text one case of `fail/` writes is its snapshot. What comes out of
/// a case that waits is not the text the case was written for, so no
/// snapshot stands beside it.
fn the_text_output_is_the_snapshot_beside_it(case: PathBuf) {
    if waits(WAITS, &leaf(&case)) {
        return;
    }
    let (_, out, err) = check(&case, &[]);
    snapshot(&case.with_extension("expected"), &format!("{out}{err}"));
}

/// One case of `fail/` reports only codes about a hole.
fn reaches_its_hole(case: PathBuf) {
    let name = leaf(&case);
    // A case that waits may report the very thing it waits on.
    if waits(WAITS, &name) {
        return;
    }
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
    let (_, out, err) = check(&case, &[]);
    let (_, own) = split(codes_of_text(&format!("{out}{err}")));
    for (_, _, code) in own {
        assert!(
            code.starts_with("LUS3")
                || code == "LUS2001"
                || code == "LUS5005"
                || code == "LUS6001"
                || code == "LUS9002",
            "{name} reports {code}, which is not about a hole:\n{out}{err}"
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
        support::plain("every_case_of_ok_checks", every_case_of_ok_checks),
        support::plain(
            "every_failing_case_reports_what_its_markers_say",
            every_failing_case_reports_what_its_markers_say,
        ),
        support::plain(
            "every_later_entry_names_a_case",
            every_later_entry_names_a_case,
        ),
        support::plain(
            "every_code_of_a_hole_has_a_failing_case",
            every_code_of_a_hole_has_a_failing_case,
        ),
        support::plain(
            "a_case_is_run_the_same_way_twice",
            a_case_is_run_the_same_way_twice,
        ),
    ];
    let (ok, fail) = (|| named(&ok_dir()), || named(&fail_dir()));
    trials.extend(support::each("every_case_of_ok_checks", ok(), checks));
    trials.extend(support::each(
        "the_holes_of_every_case_of_ok_are_the_snapshot_beside_it",
        ok(),
        the_holes_are_the_snapshot_beside_it,
    ));
    trials.extend(support::each(
        "every_hole_of_a_case_of_ok_is_decided",
        ok(),
        every_hole_is_decided,
    ));
    trials.extend(support::each(
        "every_failing_case_reports_what_its_markers_say",
        fail(),
        reports_what_its_markers_say,
    ));
    trials.extend(support::each(
        "the_text_output_of_every_failing_case_is_the_snapshot_beside_it",
        fail(),
        the_text_output_is_the_snapshot_beside_it,
    ));
    trials.extend(support::each(
        "every_failing_case_reaches_its_hole",
        fail(),
        reaches_its_hole,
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
