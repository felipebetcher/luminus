//! The cases of `compiler/tests/modules/`, the snapshot of
//! `lus dump modules` over the library, and `lus check` over the library.
//!
//! A case is a folder with a `main.lus` and what else it needs. It is run as
//! `lus check --root case=CASE --root std=compiler/tests/modules/lib CASE/main.lus`.
//! The JSON form gives the file, the line and the code of every error, and
//! that set has to be exactly the set the `//~` markers of the files of the
//! case expect. The text form of the same run is the snapshot
//! `CASE/expected.txt`, so that a change of wording shows up as a diff to it.
//!
//! The command is given the paths of this machine and what came out is written
//! back the way the repository writes it, so a snapshot holds no absolute path
//! and the run is the one over the whole standard library, from the repository
//! root.

mod support;

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use lus_testkit::{expectations, repo_root, snapshot};

/// One error as the harness compares it: the file as the repository writes it,
/// the 1-based line of its `span.start`, and its code.
type Found = (String, u32, String);

/// The shared root every case gets, which holds an empty `prelude.lus` and an
/// empty `machine.lus`.
const LIB: &str = "compiler/tests/modules/lib";

/// The cases skipped until they are written in the grammar of `lang.md` 2.1,
/// by their folder under `compiler/tests/modules/`.
const LATER: &[&str] = &[
    "fail/alias_taken_by_a_bare_import",   // F1
    "fail/alias_taken_by_an_item",         // F1
    "fail/bare_import_and_an_item",        // F1
    "fail/bare_name_imported_twice",       // F1
    "fail/cycle_of_one",                   // F1
    "fail/cycle_of_three",                 // F1
    "fail/cycle_of_two",                   // F1
    "fail/file_missing_in_a_folder",       // F1
    "fail/forward_for_an_axiom",           // F1
    "fail/item_named_machine",             // F1
    "fail/item_named_prelude",             // F1
    "fail/module_imported_twice",          // F1
    "fail/module_not_found",               // F1
    "fail/name_is_not_pub",                // F1
    "fail/prelude_imported_by_hand",       // F1
    "fail/syntax_error_two_imports_away",  // F1
    "fail/two_cycles",                     // F1
    "fail/two_modules_one_alias",          // F1
    "fail/unknown_name_with_a_close_one",  // F1
    "fail/unknown_name_with_no_close_one", // F1
    "ok/alias_over_a_prelude_name",        // F1
    "ok/bare_import_used",                 // F1
    "ok/diamond",                          // F1
    "ok/module_path",                      // F1
];

#[test]
fn every_later_entry_names_a_case() {
    let names: Vec<String> = ["fail", "ok"]
        .iter()
        .flat_map(|kind| all_cases(kind))
        .map(|case| name_of(&case))
        .collect();
    for entry in LATER {
        assert!(
            names.iter().any(|name| name == entry),
            "{entry} is in LATER and is no case"
        );
    }
}

/// Every module and name error code (`lang.md` section 8) except LUS1008: a
/// module used as a value needs the type checker, which this suite does not
/// run.
const CODES: &[&str] = &[
    "LUS1001", "LUS1002", "LUS1003", "LUS1004", "LUS1005", "LUS1006", "LUS1007", "LUS1009",
];

#[test]
fn every_failing_case_reports_what_its_markers_say() {
    let mut failures = Vec::new();
    for case in cases("fail") {
        let name = support::relative(&case);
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
        if let Err(message) = compare(&expected, &found) {
            failures.push(format!("{name}:\n{message}"));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

#[test]
fn the_text_output_of_every_failing_case_is_the_snapshot_in_it() {
    for case in cases("fail") {
        let (_, out, err) = check(&case, &[]);
        snapshot(&case.join("expected.txt"), &format!("{out}{err}"));
    }
}

#[test]
fn every_ok_case_prints_nothing_and_exits_with_zero() {
    for case in cases("ok") {
        let name = support::relative(&case);
        match markers_of(&case) {
            Ok(markers) => assert!(markers.is_empty(), "{name}: an ok case has a marker"),
            Err(message) => panic!("{name}:\n{message}"),
        }
        for format in [&[][..], &["--format", "json"][..]] {
            let (status, out, err) = check(&case, format);
            assert_eq!(status, 0, "{name}: {err}");
            assert!(out.is_empty(), "{name}: {out}");
            assert!(err.is_empty(), "{name}: {err}");
        }
    }
}

#[test]
#[ignore = "LATER: F1"]
fn every_module_and_name_error_code_has_a_failing_case() {
    let mut found = BTreeSet::new();
    for case in cases("fail") {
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
    // The case of a module that is not checked because of a syntax error two
    // imports away is the one that brings a code of the parser in.
    assert!(found.contains("LUS0001"), "{found:?}");
}

#[test]
#[ignore = "LATER: F1"]
fn a_module_that_was_not_checked_is_reported_in_both_forms() {
    let case = repo_root().join("compiler/tests/modules/fail/syntax_error_two_imports_away");

    let (status, out, err) = check(&case, &[]);
    assert_eq!(status, 1, "{err}");
    // The lines go to standard output, after the errors, and only the count
    // is left on standard error.
    let lines: Vec<&str> = out
        .lines()
        .filter(|line| line.starts_with("not checked:"))
        .collect();
    assert_eq!(
        lines,
        vec![
            "not checked: middle (imports broken)",
            "not checked: main (imports middle)",
        ],
        "{out}"
    );
    assert_eq!(err, "1 error\n", "{err}");

    // The JSON form puts the same two on standard output, after the errors.
    let (status, out, _) = check(&case, &["--format", "json"]);
    assert_eq!(status, 1);
    let mut objects = Vec::new();
    for line in out.lines() {
        let value: serde_json::Value =
            serde_json::from_str(line).unwrap_or_else(|error| panic!("{line}: {error}"));
        let Some(module) = value.get("not_checked") else {
            // The errors come first, so nothing follows an object of this kind.
            assert!(objects.is_empty(), "{out}");
            continue;
        };
        objects.push(format!(
            "{} {}",
            module.as_str().unwrap_or_default(),
            value["because"].as_str().unwrap_or_default()
        ));
    }
    assert_eq!(objects, vec!["middle broken", "main middle"], "{out}");
}

#[test]
#[ignore = "LATER: F1"]
fn a_file_that_imports_itself_says_so_in_the_text_form_only() {
    let case = repo_root().join("compiler/tests/modules/fail/cycle_of_one");

    let (_, out, _) = check(&case, &[]);
    assert!(
        out.contains("not checked: main (imports itself)\n"),
        "{out}"
    );

    // The object keeps the name, so a program reads one field the same way
    // whatever the cycle is.
    let (_, out, _) = check(&case, &["--format", "json"]);
    let object = out
        .lines()
        .find(|line| line.contains("not_checked"))
        .unwrap_or_default();
    let value: serde_json::Value =
        serde_json::from_str(object).unwrap_or_else(|error| panic!("{object}: {error}"));
    assert_eq!(value["not_checked"].as_str(), Some("main"), "{object}");
    assert_eq!(value["because"].as_str(), Some("main"), "{object}");
}

#[test]
fn an_input_that_cannot_be_read_gives_one_line_and_status_two() {
    let missing = repo_root().join("compiler/tests/modules/ok/diamond/no_such_file.lus");
    let (status, out, err) = call(&["check", &missing.to_string_lossy()]);
    assert_eq!(status, 2);
    assert!(out.is_empty(), "{out}");
    assert_eq!(
        from_the_repository(&err),
        "lus: compiler/tests/modules/ok/diamond/no_such_file.lus: not found\n",
        "{err}"
    );
}

#[test]
#[ignore = "LATER: F1"]
fn the_modules_of_the_library_are_the_corpus_snapshot() {
    let (status, out, err) = library(&["dump", "modules"]);
    assert_eq!(status, 0, "{err}");
    assert!(err.is_empty(), "{err}");

    let heads: Vec<&str> = out
        .lines()
        .filter_map(|line| line.strip_prefix("module "))
        .collect();
    assert_eq!(heads.len(), 11, "{heads:?}");
    assert_eq!(heads.first().copied(), Some("prelude"), "{heads:?}");
    assert_eq!(heads.get(1).copied(), Some("machine"), "{heads:?}");

    snapshot(&repo_root().join("compiler/tests/corpus/modules.txt"), &out);
}

#[test]
#[ignore = "LATER: F1"]
fn check_on_the_prelude_and_machine_reports_only_the_counts_of_its_lemmas() {
    // `check` also checks the types, and the prelude and `machine.lus` pass
    // every pass: `lus check --root std=std std/prelude.lus
    // std/machine.lus` reports nothing, in either format.
    // `support::LIBRARY_STILL_REPORTS` is what it would say if that stopped
    // holding.
    let root = repo_root();
    for format in [&[][..], &["--format", "json"][..]] {
        let mut args: Vec<String> = vec!["check".to_string()];
        args.extend(format.iter().map(|arg| (*arg).to_string()));
        args.push("--root".to_string());
        args.push(format!("std={}", root.join("std").to_string_lossy()));
        for file in ["std/prelude.lus", "std/machine.lus"] {
            args.push(root.join(file).to_string_lossy().into_owned());
        }
        let borrowed: Vec<&str> = args.iter().map(String::as_str).collect();
        let (status, out, err) = call(&borrowed);
        let expected = u8::from(!support::LIBRARY_STILL_REPORTS.is_empty());
        assert_eq!(status, expected, "{err}{out}");
        for (file, line, code) in support::LIBRARY_STILL_REPORTS {
            let seen = match format.is_empty() {
                true => out.contains(&format!("{file}:{line}:")),
                false => out.contains(&format!("\"line\": {line},")),
            };
            assert!(seen, "{code} at {file}:{line} did not come\n{out}");
        }
    }
}

/// The folders of `compiler/tests/modules/fail/` or of `.../ok/` that are not
/// [`LATER`], in the order of their names.
fn cases(kind: &str) -> Vec<PathBuf> {
    all_cases(kind)
        .into_iter()
        .filter(|case| !LATER.contains(&name_of(case).as_str()))
        .collect()
}

/// The name [`LATER`] gives a case: its folder under
/// `compiler/tests/modules/`, as `fail/cycle_of_one`.
fn name_of(case: &Path) -> String {
    let dir = repo_root().join("compiler/tests/modules");
    let short = case.strip_prefix(&dir).unwrap_or(case);
    short.to_string_lossy().replace('\\', "/")
}

/// The folders of `compiler/tests/modules/fail/` or of `.../ok/`, in the order
/// of their names. There has to be one for each code, so an empty folder is a
/// failure and not a suite that passes.
fn all_cases(kind: &str) -> Vec<PathBuf> {
    let dir = repo_root().join("compiler/tests/modules").join(kind);
    let entries = std::fs::read_dir(&dir)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()));
    let mut found: Vec<PathBuf> = entries
        .filter_map(|entry| entry.ok().map(|entry| entry.path()))
        .filter(|path| path.is_dir())
        .collect();
    found.sort();
    assert!(!found.is_empty(), "no case under {}", dir.display());
    for case in &found {
        assert!(
            case.join("main.lus").is_file(),
            "{} has no main.lus",
            case.display()
        );
    }
    found
}

/// Runs one case with the arguments in front of the roots, and gives the exit
/// status, standard output and standard error, all written the way the
/// repository writes its paths.
fn check(case: &Path, before: &[&str]) -> (u8, String, String) {
    let lib = repo_root().join(LIB);
    let mut args = vec!["check".to_string()];
    args.extend(before.iter().map(|arg| (*arg).to_string()));
    args.push("--root".to_string());
    args.push(format!("case={}", case.to_string_lossy()));
    args.push("--root".to_string());
    args.push(format!("std={}", lib.to_string_lossy()));
    args.push(case.join("main.lus").to_string_lossy().into_owned());
    let borrowed: Vec<&str> = args.iter().map(String::as_str).collect();
    call(&borrowed)
}

/// Runs a command over the library: `--root std=std std examples`,
/// the run whose `dump modules` output the corpus snapshot holds, from the
/// repository root.
fn library(before: &[&str]) -> (u8, String, String) {
    let root = repo_root();
    let mut args: Vec<String> = before.iter().map(|arg| (*arg).to_string()).collect();
    args.push("--root".to_string());
    args.push(format!("std={}", root.join("std").to_string_lossy()));
    args.push(root.join("std").to_string_lossy().into_owned());
    args.push(root.join("examples").to_string_lossy().into_owned());
    let borrowed: Vec<&str> = args.iter().map(String::as_str).collect();
    call(&borrowed)
}

/// Runs the command and gives what came out, with the path of this machine put
/// back the way the repository writes it.
fn call(args: &[&str]) -> (u8, String, String) {
    let args: Vec<String> = args.iter().map(|arg| (*arg).to_string()).collect();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run(&args, &mut out, &mut err);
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
        // A module that was not checked is an object of its own, after the
        // errors, and carries no code.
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

// ---- The logic above, on texts made by hand -------------------------------

#[test]
fn two_sets_that_agree_compare_equal() {
    let one = ("a.lus".to_string(), 3, "LUS1007".to_string());
    let two = ("b.lus".to_string(), 7, "LUS1002".to_string());
    assert_eq!(
        compare(&[one.clone(), two.clone()], &[two, one]),
        Ok(()),
        "the order of the two sides says nothing"
    );
}

#[test]
fn the_same_code_in_another_file_is_two_differences() {
    let expected = vec![("a.lus".to_string(), 3, "LUS1007".to_string())];
    let found = vec![("b.lus".to_string(), 3, "LUS1007".to_string())];
    let message = compare(&expected, &found).err().unwrap_or_default();
    assert!(
        message.contains("a.lus:3: LUS1007 is expected"),
        "{message}"
    );
    assert!(message.contains("b.lus:3: LUS1007 came"), "{message}");
}

#[test]
fn the_json_form_gives_the_file_the_line_and_the_code() {
    let out = concat!(
        r#"{"code": "LUS1002", "error": "e", "file": "a/main.lus", "#,
        r#""start": {"line": 7, "column": 1, "offset": 60}, "#,
        r#""end": {"line": 7, "column": 9, "offset": 68}, "#,
        "\"message\": \"\", \"data\": {}, \"notes\": []}\n",
        "{\"not_checked\": \"main\", \"because\": \"missing\"}\n",
    );
    assert_eq!(
        errors_of_json(out),
        Ok(vec![("a/main.lus".to_string(), 7, "LUS1002".to_string())])
    );
}

#[test]
fn a_json_object_without_a_place_is_reported() {
    let message = errors_of_json("{\"code\": \"LUS1002\"}\n")
        .err()
        .unwrap_or_default();
    assert!(message.contains("without a code and a place"), "{message}");
}

#[test]
fn a_path_of_this_machine_never_reaches_a_snapshot() {
    let absolute = repo_root()
        .join("std/vec.lus")
        .to_string_lossy()
        .into_owned();
    let text = from_the_repository(&format!("  --> {absolute}:6:1\n"));
    assert_eq!(text, "  --> std/vec.lus:6:1\n");
}
