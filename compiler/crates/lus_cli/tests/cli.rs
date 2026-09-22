//! Tests of `lus_cli::run`: the arguments, the files it reads, what it prints
//! and the status it returns.
//!
//! The last two tests run the whole command on a real file with two errors,
//! in both output forms. The forms themselves are also tested on diagnostics
//! made by hand, in `src/output.rs`.

use std::fs;
use std::path::{Path, PathBuf};

use lus_diag::span::FileId;
use lus_syntax::intern::Interner;
use lus_syntax::parser::parse;
use lus_syntax::print::print_ast;

/// Runs the command on these arguments and gives the status, the standard
/// output and the standard error.
fn call(args: &[&str]) -> (u8, String, String) {
    let args: Vec<String> = args.iter().map(|arg| (*arg).to_string()).collect();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run(&args, &mut out, &mut err);
    (
        status,
        String::from_utf8(out).unwrap_or_default(),
        String::from_utf8(err).unwrap_or_default(),
    )
}

/// An empty directory of this test, under the directory Cargo gives the test
/// binary. Each test uses its own name, so they do not meet.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)
        .unwrap_or_else(|error| panic!("cannot make {}: {error}", dir.display()));
    dir
}

/// Writes the two modules every module imports without saying so. A run that
/// has no `prelude` and no `machine` reports LUS1002 twice, so a
/// directory a test gives to `check` holds them both.
fn write_lib(dir: &Path) {
    write(&dir.join("prelude.lus"), b"");
    write(&dir.join("machine.lus"), b"");
}

/// Writes a file and the directories above it.
fn write(path: &Path, bytes: &[u8]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .unwrap_or_else(|error| panic!("cannot make {}: {error}", parent.display()));
    }
    fs::write(path, bytes)
        .unwrap_or_else(|error| panic!("cannot write {}: {error}", path.display()));
}

/// The path as it is written from the directory the test binary runs in, so
/// that a test can give the command a relative path. It gives nothing when the
/// two have no common directory.
fn relative_to_cwd(path: &Path) -> Option<String> {
    let cwd = std::env::current_dir().ok()?;
    let mut base = cwd.as_path();
    let mut ups = 0;
    loop {
        if let Ok(rest) = path.strip_prefix(base) {
            let mut out = "../".repeat(ups);
            out.push_str(&rest.to_string_lossy());
            return fs::metadata(&out).is_ok().then_some(out);
        }
        base = base.parent()?;
        ups += 1;
    }
}

/// Where the snapshots of the command live.
fn snapshot_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/snapshots/cli")
        .join(name)
}

/// A file with one character that starts no token, which the lexer reports.
const ONE_LEXER_ERROR: &str = "x = @;\n";

/// The text the token snapshot is taken from. It parses with no error. It
/// does not check: `+` is an operator, which this compiler does not build
/// yet, and the empty `machine` that `write_lib` writes has no `u64`. Only
/// the dumps read it.
const SMALL: &str = "pub double = function (* x: u64) -> u64 {\n    x + x;\n};\n";

/// A file that parses and checks with the empty `prelude` and `machine` that
/// `write_lib` writes: it brings its own type and uses nothing else.
///
/// `b` is marked `*`, so the `match` looks at a value that is there at
/// runtime: an unmarked parameter is erased and a runtime `match` on it is an
/// error of its own (`lang.md` 1.1 and rule 5 of 1.3).
const CHECKS: &str = "\
pub Bit = type { pub off; pub on; };
pub flip = function (* b: Bit) -> Bit {
    match b {
        off => on,
        on => off,
    };
};
";

/// A file with two errors of the parser, one on each of its last two lines:
/// LUS0006 for the late import, with a note, and LUS0001 for the tuple of one.
const TWO_ERRORS: &str = "\
// two errors, one of each kind the command has to print.
import memory;
value = 1;
import vec;
other = (b,);
";

#[test]
fn a_wrong_use_prints_the_usage_and_returns_two() {
    let uses: &[&[&str]] = &[
        &[],
        &["build", "examples"],
        &["check"],
        &["check", "--root"],
        &["check", "--root", "lib"],
        &["check", "--format", "xml", "examples"],
        &["check", "--quiet", "examples"],
        &["check", "--version"],
        &["dump"],
        &["dump", "ast"],
        &["dump", "types", "a.lus"],
        &["dump", "ast", "a.lus", "b.lus"],
        &["--version", "examples"],
    ];
    for wrong in uses {
        let (status, out, err) = call(wrong);
        assert_eq!(status, 2, "{wrong:?}");
        assert!(out.is_empty(), "{wrong:?}: {out}");
        assert_eq!(err.lines().count(), 7, "{wrong:?}: {err}");
        assert!(err.starts_with("lus check "), "{wrong:?}: {err}");
        assert!(err.ends_with("lus --version\n"), "{wrong:?}: {err}");
    }
}

#[test]
fn version_prints_the_name_and_the_number() {
    let (status, out, err) = call(&["--version"]);
    assert_eq!(status, 0);
    assert_eq!(out, "lus 0.0.0\n");
    assert_eq!(out, format!("lus {}\n", env!("CARGO_PKG_VERSION")));
    assert!(err.is_empty(), "{err}");
}

#[test]
fn a_file_that_is_not_there_gives_one_line_and_status_two() {
    let dir = scratch("missing");
    let missing = dir.join("no_such_file.lus");
    let path = missing.to_string_lossy().into_owned();

    let (status, out, err) = call(&["check", &path]);
    assert_eq!(status, 2);
    assert!(out.is_empty(), "{out}");
    assert_eq!(err.lines().count(), 1, "{err}");
    assert!(err.starts_with(&format!("lus: {path}: ")), "{err}");

    let (status, out, err) = call(&["dump", "tokens", &path]);
    assert_eq!(status, 2);
    assert!(out.is_empty(), "{out}");
    assert!(err.starts_with(&format!("lus: {path}: ")), "{err}");
}

#[test]
fn a_file_that_is_not_utf8_gives_one_line_and_status_two() {
    let dir = scratch("not_utf8");
    write_lib(&dir);
    // A lone 0xff byte is no UTF-8 text.
    write(&dir.join("bad.lus"), &[b'x', b' ', 0xff, b'\n']);
    write(&dir.join("good.lus"), CHECKS.as_bytes());
    let path = dir.to_string_lossy().into_owned();

    let (status, out, err) = call(&["check", &path]);
    assert_eq!(status, 2);
    assert!(out.is_empty(), "{out}");
    assert_eq!(err, format!("lus: {path}/bad.lus: not UTF-8\n"), "{err}");
}

#[test]
fn a_file_argument_is_taken_whatever_its_name_is() {
    let dir = scratch("any_name");
    // The `.lus` end is what a directory looks for. A file that is named
    // stands for itself.
    write(&dir.join("notes.txt"), &[0xff]);
    write(&dir.join("other.txt"), &[0xff]);
    let path = dir.join("notes.txt").to_string_lossy().into_owned();

    let (status, _, err) = call(&["check", &path]);
    assert_eq!(status, 2);
    assert_eq!(err, format!("lus: {path}: not UTF-8\n"), "{err}");

    // The directory holds no `*.lus` file, so it stands for nothing.
    let (status, out, err) = call(&["check", &dir.to_string_lossy()]);
    assert_eq!(status, 0);
    assert!(out.is_empty(), "{out}");
    assert!(err.is_empty(), "{err}");
}

#[test]
fn a_directory_is_walked_at_any_depth_and_the_files_come_in_order() {
    let dir = scratch("walk");
    // Every file is refused by the reader, which is how the test sees the
    // order and the names: the stub parser reports nothing.
    for name in [
        "b.lus",
        "a.lus",
        "one/m.lus",
        "one/two/three/deep.lus",
        "one/two/n.lus",
    ] {
        write(&dir.join(name), &[0xff]);
    }
    // Neither is taken: the first is no `*.lus` file, the second is under a
    // name that only looks like one.
    write(&dir.join("one/notes.txt"), &[0xff]);
    write(&dir.join("one/lus"), &[0xff]);
    let path = dir.to_string_lossy().into_owned();

    let (status, out, err) = call(&["check", &path]);
    assert_eq!(status, 2);
    assert!(out.is_empty(), "{out}");
    let lines: Vec<String> = err
        .lines()
        .map(|line| line.trim_end_matches(": not UTF-8").to_string())
        .collect();
    assert_eq!(
        lines,
        vec![
            format!("lus: {path}/a.lus"),
            format!("lus: {path}/b.lus"),
            format!("lus: {path}/one/m.lus"),
            format!("lus: {path}/one/two/n.lus"),
            format!("lus: {path}/one/two/three/deep.lus"),
        ],
        "{err}"
    );
}

#[test]
fn a_file_that_two_arguments_reach_is_read_once() {
    let dir = scratch("unique");
    write(&dir.join("a.lus"), &[0xff]);
    write(&dir.join("b.lus"), &[0xff]);
    let path = dir.to_string_lossy().into_owned();
    let with_slash = format!("{path}/");
    let one_file = format!("{path}/a.lus");

    let (status, _, err) = call(&["check", &path, &with_slash, &path, &one_file]);
    assert_eq!(status, 2);
    assert_eq!(
        err,
        format!("lus: {path}/a.lus: not UTF-8\nlus: {path}/b.lus: not UTF-8\n"),
        "{err}"
    );
}

#[test]
fn a_path_is_printed_the_way_it_was_reached() {
    let dir = scratch("printed");
    write(&dir.join("one/two/bad.lus"), ONE_LEXER_ERROR.as_bytes());
    let Some(relative) = relative_to_cwd(&dir) else {
        // The test binary and its scratch directory share no directory.
        return;
    };

    // The argument as it was given, and the part below it, with `/` between.
    let (status, _, err) = call(&["dump", "tokens", &format!("{relative}/one/two/bad.lus")]);
    assert_eq!(status, 1);
    assert!(
        err.contains(&format!("--> {relative}/one/two/bad.lus:1:5")),
        "{err}"
    );

    // A `./` in front of the argument is not printed, and a trailing `/` on a
    // directory is not printed twice.
    let (status, _, err) = call(&["check", &format!("./{relative}/one/")]);
    assert_ne!(status, 2, "{err}");
    let (status, _, err) = call(&["dump", "tokens", &format!("./{relative}/one/two/bad.lus")]);
    assert_eq!(status, 1);
    assert!(
        err.contains(&format!("--> {relative}/one/two/bad.lus:1:5")),
        "{err}"
    );
    // The `./` of the argument is gone from what was printed.
    assert!(!err.contains("--> ./"), "{err}");
}

#[test]
fn check_on_files_that_read_prints_nothing_and_returns_zero() {
    let dir = scratch("clean");
    write_lib(&dir);
    write(&dir.join("a.lus"), CHECKS.as_bytes());
    write(&dir.join("deep/b.lus"), CHECKS.as_bytes());
    let path = dir.to_string_lossy().into_owned();

    // Both files parse, so a clean run prints nothing at all: no count, no
    // empty line, no object.
    for format in ["text", "json"] {
        let (status, out, err) = call(&["check", "--format", format, &path]);
        assert_eq!(status, 0, "{format}: {err}");
        assert!(out.is_empty(), "{format}: {out}");
        assert!(err.is_empty(), "{format}: {err}");
    }
}

#[test]
fn timings_prints_the_time_of_each_phase_to_standard_error() {
    let dir = scratch("timings");
    write_lib(&dir);
    write(&dir.join("a.lus"), CHECKS.as_bytes());
    let path = dir.to_string_lossy().into_owned();
    let (status, out, err) = call(&["check", "--timings", &path]);
    assert_eq!(status, 0, "{err}");
    // What the command makes is the same with or without the times.
    assert!(out.is_empty(), "{out}");
    let phases: Vec<&str> = err
        .lines()
        .filter_map(|line| line.strip_prefix("time "))
        .filter_map(|rest| rest.split_once(':'))
        .map(|(phase, _)| phase)
        .collect();
    assert_eq!(
        phases,
        [
            "modules and names",
            "types and holes",
            "passes over the core",
            "output",
            "total"
        ],
        "{err}"
    );
    assert_eq!(err.lines().count(), phases.len(), "{err}");
}

#[test]
fn the_json_form_is_one_object_on_each_line_and_the_text_form_is_not() {
    let dir = scratch("formats");
    write_lib(&dir);
    write(&dir.join("a.lus"), CHECKS.as_bytes());
    let path = dir.to_string_lossy().into_owned();

    let (status, json, _) = call(&["check", "--format", "json", &path]);
    assert_eq!(status, 0);
    for line in json.lines() {
        let value: serde_json::Value =
            serde_json::from_str(line).unwrap_or_else(|error| panic!("{line}: {error}"));
        assert!(value.get("code").is_some(), "{line}");
    }
    let (status, text, _) = call(&["check", "--format", "text", &path]);
    assert_eq!(status, 0);
    for line in text.lines() {
        assert!(!line.starts_with('{'), "{line}");
    }
    // A root that holds nothing changes nothing: the directory of the file is
    // a root of its own and answers `prelude` and `machine`.
    let (status, with_roots, _) = call(&[
        "check", "--root", "lib", "--root", "vendor", "--format", "text", &path,
    ]);
    assert_eq!(status, 0);
    assert_eq!(with_roots, text);
}

#[test]
fn the_count_of_errors_is_the_last_line_of_a_text_run() {
    let dir = scratch("count");
    write_lib(&dir);
    write(&dir.join("a.lus"), CHECKS.as_bytes());
    let path = dir.to_string_lossy().into_owned();

    // A clean run says nothing at all.
    let (status, out, err) = call(&["check", &path]);
    assert_eq!(status, 0);
    assert!(out.is_empty(), "{out}");
    assert!(!err.contains("errors"), "{err}");

    // One error is `1 error`, and the count is the last line of standard
    // error while the errors themselves go to standard output.
    write(&dir.join("one.lus"), "x = (a,);\n".as_bytes());
    let one = dir.join("one.lus").to_string_lossy().into_owned();
    let (status, out, err) = call(&["check", &one]);
    assert_eq!(status, 1);
    assert!(out.contains("there is no tuple of one"), "{out}");
    assert_eq!(err, "1 error\n", "{err}");
}

#[test]
fn dump_tokens_prints_one_token_on_each_line() {
    let dir = scratch("tokens");
    let file = dir.join("small.lus");
    write(&file, SMALL.as_bytes());

    let (status, out, err) = call(&["dump", "tokens", &file.to_string_lossy()]);
    assert_eq!(status, 0, "{err}");
    assert!(err.is_empty(), "{err}");
    lus_testkit::snapshot(&snapshot_path("dump_tokens.txt"), &out);
    // The last token is always the end of the text.
    assert!(out.ends_with("Eof 56..56 ``\n"), "{out}");
}

#[test]
fn dump_tokens_reports_the_errors_of_the_lexer_and_returns_one() {
    let dir = scratch("tokens_error");
    let file = dir.join("bad.lus");
    write(&file, ONE_LEXER_ERROR.as_bytes());
    let path = file.to_string_lossy().into_owned();

    let (status, out, err) = call(&["dump", "tokens", &path]);
    assert_eq!(status, 1);
    // The tokens still come out: the lexer never gives up.
    assert!(out.contains("Error 4..5 `@`"), "{out}");
    assert!(
        err.starts_with("error[LUS0002]: a character that starts no token"),
        "{err}"
    );
    assert!(err.contains(&format!("--> {path}:1:5")), "{err}");
    assert!(err.contains("x = @;"), "{err}");
    assert!(err.ends_with('\n'), "{err}");
}

#[test]
fn dump_ast_prints_the_tree() {
    let dir = scratch("ast");
    let file = dir.join("small.lus");
    write(&file, SMALL.as_bytes());

    // What `dump ast` prints is what the printer makes of what the parser
    // gives, and nothing else.
    let mut interner = Interner::new();
    let (ast, diags) = parse(FileId::new(0), SMALL, &mut interner);
    let tree = print_ast(&ast, SMALL, &interner);
    assert!(diags.is_empty(), "{diags:?}");
    assert!(tree.starts_with("(def (pub) double"), "{tree}");

    let (status, out, err) = call(&["dump", "ast", &file.to_string_lossy()]);
    assert_eq!(status, 0, "{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(out, tree, "{out}");
}

/// Writes the two modules `TWO_ERRORS` imports, so that the run reports the
/// two errors of the parser and no LUS1002 on top.
fn write_imports_of_two_errors(dir: &Path) {
    write(&dir.join("memory.lus"), b"");
    write(&dir.join("vec.lus"), b"");
}

/// The output of a run with the path of this machine put back the way the
/// snapshot writes it, so that the file is the same everywhere.
fn without_the_machine(path: &Path, text: &str) -> String {
    let absolute = path.to_string_lossy().into_owned();
    text.replace(&absolute, "two_errors.lus")
}

#[test]
fn check_prints_the_errors_of_a_real_file_in_text_form() {
    let dir = scratch("end_to_end_text");
    write_lib(&dir);
    write_imports_of_two_errors(&dir);
    let file = dir.join("two_errors.lus");
    write(&file, TWO_ERRORS.as_bytes());
    let path = file.to_string_lossy().into_owned();

    let (status, out, err) = call(&["check", &path]);
    assert_eq!(status, 1, "{err}");
    // The errors go to standard output and the count to standard error.
    assert_eq!(without_the_machine(&file, &err), "2 errors\n");
    lus_testkit::snapshot(
        &snapshot_path("check_two_errors.txt"),
        &without_the_machine(&file, &out),
    );
}

#[test]
fn check_prints_the_errors_of_a_real_file_in_json_form() {
    let dir = scratch("end_to_end_json");
    write_lib(&dir);
    write_imports_of_two_errors(&dir);
    let file = dir.join("two_errors.lus");
    write(&file, TWO_ERRORS.as_bytes());
    let path = file.to_string_lossy().into_owned();

    let (status, out, err) = call(&["check", "--format", "json", &path]);
    assert_eq!(status, 1, "{err}");
    // The JSON form prints no count: the objects are all there is.
    assert!(err.is_empty(), "{err}");
    let out = without_the_machine(&file, &out);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.len(), 2, "{out}");
    let codes: Vec<String> = lines
        .iter()
        .map(|line| {
            let value: serde_json::Value =
                serde_json::from_str(line).unwrap_or_else(|error| panic!("{line}: {error}"));
            value["code"].as_str().unwrap_or_default().to_string()
        })
        .collect();
    assert_eq!(codes, vec!["LUS0006", "LUS0001"], "{out}");
    lus_testkit::snapshot(&snapshot_path("check_two_errors.json"), &out);
}

#[test]
fn the_run_has_three_exit_statuses() {
    let dir = scratch("statuses");
    write_lib(&dir);
    let clean = dir.join("clean.lus");
    write(&clean, CHECKS.as_bytes());
    let bad = dir.join("bad.lus");
    write(&bad, ONE_LEXER_ERROR.as_bytes());

    // 0: nothing went wrong.
    assert_eq!(call(&["check", &clean.to_string_lossy()]).0, 0);
    // 1: the files gave errors.
    assert_eq!(call(&["dump", "tokens", &bad.to_string_lossy()]).0, 1);
    // 2: a wrong use, and a file that cannot be read.
    assert_eq!(call(&["check"]).0, 2);
    assert_eq!(
        call(&["check", &dir.join("gone.lus").to_string_lossy()]).0,
        2
    );
    // A file that cannot be read weighs more than an error.
    assert_eq!(
        call(&[
            "check",
            &bad.to_string_lossy(),
            &dir.join("gone.lus").to_string_lossy()
        ])
        .0,
        2
    );
}
