//! The cases of `compiler/tests/modules/`, the modules of
//! `lus dump modules` over the library, and `lus check` over the library.
//!
//! A case is a folder with a `main.lus` and what else it needs. It is run as
//! `lus check --root case=CASE --root std=compiler/tests/modules/lib CASE/main.lus`.
//! The JSON form gives the file, the line and the code of every error, and
//! that set has to be exactly the set the `//~` markers of the files of the
//! case expect. The text form of the same run is the snapshot `CASE.expected`
//! beside a case whose text is what it tests, as the doc of `lus_testkit`
//! says: here most often where a note points, and the name in the data.
//! Every code the cases mark has such a case, and a snapshot with no case
//! beside it fails.
//!
//! The command is given the paths of this machine and what came out is written
//! back the way the repository writes it, so a snapshot holds no absolute path
//! and the run is the one over the whole standard library, from the repository
//! root.

use crate::support;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use lus_testkit::{repo_root, snapshot};
use support::{compare, errors_of_json, from_the_repository, markers_of};

/// The shared root every case gets, which holds an empty `prelude.lus` and an
/// empty `fixed_integers.lus`.
const LIB: &str = "compiler/tests/modules/lib";

/// Every module and name error code of `lang.md` section 8 that a file can
/// raise. LUS1012 is a label's, which `compiler/tests/elab/` covers. LUS1013
/// is a file's for a name that is a file and a folder; its errors of the
/// command line are `cli.rs`'s.
const CODES: &[&str] = &[
    "LUS1002", "LUS1003", "LUS1004", "LUS1005", "LUS1006", "LUS1007", "LUS1009", "LUS1010",
    "LUS1011", "LUS1013", "LUS1014", "LUS1015",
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
        // A case of warnings alone exits with 0 (`lang.md` 8).
        let owed = u8::from(
            expected
                .iter()
                .any(|(_, _, code)| lus_testkit::code_of(code) == code),
        );
        if status != owed {
            failures.push(format!(
                "{name}: a case whose markers expect an error exits with 1, one of warnings alone with 0, and this run exited with {status}\n{err}"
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
fn the_text_output_of_every_failing_case_is_the_snapshot_beside_it() {
    for case in cases("fail") {
        let text = support::text_of(&case);
        if !text.is_file() {
            continue;
        }
        let (_, out, err) = check(&case, &[]);
        snapshot(&text, &format!("{out}{err}"));
    }
}

#[test]
fn every_code_has_a_failing_case_that_keeps_its_text() {
    let mut each = Vec::new();
    for case in cases("fail") {
        let codes = markers_of(&case)
            .unwrap_or_default()
            .into_iter()
            .map(|(_, _, code)| code)
            .collect();
        each.push((
            support::relative(&case),
            codes,
            support::text_of(&case).is_file(),
        ));
    }
    if let Err(message) = support::every_code_keeps_its_text(&each) {
        panic!("\n{message}");
    }
}

#[test]
fn every_snapshot_has_its_case() {
    let dir = repo_root().join("compiler/tests/modules/fail");
    if let Err(message) = support::every_snapshot_has_its_case(&dir, &["expected"]) {
        panic!("{message}");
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
            "not checked: case.middle (imports case.broken)",
            "not checked: case.main (imports case.middle)",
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
    assert_eq!(
        objects,
        vec!["case.middle case.broken", "case.main case.middle"],
        "{out}"
    );
}

#[test]
fn a_file_that_imports_itself_says_so_in_the_text_form_only() {
    let case = repo_root().join("compiler/tests/modules/fail/cycle_of_one");

    let (_, out, _) = check(&case, &[]);
    assert!(
        out.contains("not checked: case.main (imports itself)\n"),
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
    assert_eq!(value["not_checked"].as_str(), Some("case.main"), "{object}");
    assert_eq!(value["because"].as_str(), Some("case.main"), "{object}");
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
fn the_modules_of_the_library_come_with_the_prelude_first() {
    let (status, out, err) = library(&["dump", "modules"]);
    assert_eq!(status, 0, "{err}");
    assert!(err.is_empty(), "{err}");

    let heads: Vec<&str> = out
        .lines()
        .filter_map(|line| line.strip_prefix("module "))
        .collect();
    assert_eq!(heads.len(), 60, "{heads:?}");
    assert_eq!(heads.first().copied(), Some("std.prelude"), "{heads:?}");
    assert_eq!(
        heads.get(1).copied(),
        Some("std.fixed_integers"),
        "{heads:?}"
    );
    // The roots come first, by name.
    let roots = out.lines().filter(|line| line.starts_with("root ")).count();
    assert_eq!(roots, 2, "{out}");
}

#[test]
fn check_on_the_prelude_and_machine_reports_only_the_counts_of_its_lemmas() {
    // `check` also checks the types, and the prelude and `fixed_integers.lus` pass
    // every pass: `lus check --root std=std std/prelude.lus
    // std/fixed_integers.lus` reports nothing, in either format.
    let root = repo_root();
    for format in [&[][..], &["--format", "json"][..]] {
        let mut args: Vec<String> = vec!["check".to_string()];
        args.extend(format.iter().map(|arg| (*arg).to_string()));
        args.push("--root".to_string());
        args.push(format!("std={}", root.join("std").to_string_lossy()));
        for file in ["std/prelude.lus", "std/fixed_integers.lus"] {
            args.push(root.join(file).to_string_lossy().into_owned());
        }
        let borrowed: Vec<&str> = args.iter().map(String::as_str).collect();
        let (status, out, err) = call(&borrowed);
        assert_eq!(status, 0, "{err}{out}");
    }
}

/// The folders of `compiler/tests/modules/fail/` or of `.../ok/`, in the order
/// of their names. There has to be one for each code, so an empty folder is a
/// failure and not a suite that passes.
fn cases(kind: &str) -> Vec<PathBuf> {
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

/// Runs a command over the library: `--root std=std --root
/// examples=examples std examples`, the run whose `dump modules` output the
/// corpus snapshot holds, from the repository root.
fn library(before: &[&str]) -> (u8, String, String) {
    let root = repo_root();
    let mut args: Vec<String> = before.iter().map(|arg| (*arg).to_string()).collect();
    args.push("--root".to_string());
    args.push(format!("std={}", root.join("std").to_string_lossy()));
    args.push("--root".to_string());
    args.push(format!(
        "examples={}",
        root.join("examples").to_string_lossy()
    ));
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
        .join("std/array_list.lus")
        .to_string_lossy()
        .into_owned();
    let text = from_the_repository(&format!("  --> {absolute}:6:1\n"));
    assert_eq!(text, "  --> std/array_list.lus:6:1\n");
}
