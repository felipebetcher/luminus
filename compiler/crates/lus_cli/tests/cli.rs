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

/// Writes the two modules every module has without saying so. A run with the
/// root `std` and no `prelude` or `machine` in it reports LUS1002 twice, so a
/// directory a test gives as that root holds them both.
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
/// `write_lib` writes, or with no root at all: it brings its own type and
/// uses nothing else.
///
/// `Bit` is a `* type`, so `b` has class `*` and the `match` looks at a value
/// that is there at runtime (`lang.md` 1.2 and 2.4).
const CHECKS: &str = "\
pub Bit = * type { pub off, pub on };
pub flip = function (b: Bit) -> Bit {
    match b {
        .off { .on }
        .on { .off }
    }
};
";

/// The text `dump ast` prints the tree of. It parses with no error.
const TREE: &str = "pub double = function (x: u64) -> u64 {\n    x + x\n};\n";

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
        &["build", "std"],
        &["check"],
        &["check", "--root"],
        &["check", "--root", "lib"],
        &["check", "--format", "xml", "std"],
        &["check", "--quiet", "std"],
        &["check", "--version"],
        &["dump"],
        &["dump", "ast"],
        &["dump", "types", "a.lus"],
        &["dump", "ast", "a.lus", "b.lus"],
        &["--version", "std"],
        &["build", "-o", "out"],
        &["build", "-o", "out", "a.lus", "b.lus"],
        &["build", "--target", "riscv", "-o", "out", "a.lus"],
        &["run"],
        &["run", "a.lus", "b.lus"],
        &["dump", "rir"],
    ];
    for wrong in uses {
        let (status, out, err) = call(wrong);
        assert_eq!(status, 2, "{wrong:?}");
        assert!(out.is_empty(), "{wrong:?}: {out}");
        assert_eq!(err.lines().count(), 10, "{wrong:?}: {err}");
        assert!(err.starts_with("lus check "), "{wrong:?}: {err}");
        assert!(err.ends_with("lus --version\n"), "{wrong:?}: {err}");
    }
}

/// Runs the `lus` executable itself in a directory, and gives the status and
/// the standard error.
fn binary(dir: &Path, args: &[&str]) -> (Option<i32>, String) {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_lus"))
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap_or_else(|error| panic!("cannot run lus: {error}"));
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

#[test]
fn the_binary_refuses_a_root_with_no_name_or_a_name_that_is_no_identifier() {
    let dir = scratch("root_names");
    write_lib(&dir.join("lib"));
    // A root is `name=dir` and its name is the head of a path in the source,
    // so `lib` alone and `a.b=lib` are wrong uses.
    for root in ["lib", "a.b=lib", "=lib", "type=lib"] {
        let (status, err) = binary(&dir, &["check", "--root", root, "lib"]);
        assert_eq!(status, Some(2), "{root}: {err}");
        assert!(err.starts_with("lus check "), "{root}: {err}");
    }
}

#[test]
fn a_relative_input_under_an_absolute_root_is_named_by_that_root() {
    // `--root std=/abs/std std` run in `/abs`: the argument and the root name
    // one directory, so `std/machine.lus` is `std.machine`, which does not
    // import itself.
    let dir = scratch("absolute_root");
    write_lib(&dir.join("std"));
    write(&dir.join("std/vec.lus"), b"");
    let root = format!("std={}", dir.join("std").display());
    let (status, err) = binary(&dir, &["check", "--root", &root, "std"]);
    assert!(!err.contains("LUS1003"), "{err}");
    assert_eq!(status, Some(0), "{err}");
}

#[test]
fn two_roots_of_one_name_are_refused_at_the_command_line() {
    let dir = scratch("roots_of_one_name");
    write_lib(&dir.join("one"));
    write_lib(&dir.join("two"));
    write(&dir.join("main.lus"), b"x = Type;\n");
    let one = format!("std={}", dir.join("one").display());
    let two = format!("std={}", dir.join("two").display());
    let main = dir.join("main.lus").to_string_lossy().into_owned();
    for command in [
        &["check"][..],
        &["dump", "modules"][..],
        &["dump", "core"][..],
    ] {
        let mut args: Vec<&str> = command.to_vec();
        args.extend(["--root", &one, "--root", &two, &main]);
        let (status, out, err) = call(&args);
        assert_eq!(status, 2, "{command:?}: {err}");
        assert!(out.is_empty(), "{command:?}: {out}");
        assert_eq!(
            err,
            format!(
                "error[LUS1013]: a root that is not a directory, two roots with one name, one directory under two names, or a name that is a file and a folder: \
                 `--root {one}` and `--root {two}`\n"
            ),
            "{command:?}"
        );
    }
}

#[test]
fn one_directory_under_two_names_is_refused_at_the_command_line() {
    let dir = scratch("one_directory_two_names");
    write_lib(&dir.join("lib"));
    let std = format!("std={}", dir.join("lib").display());
    // The same directory, spelled with a trailing separator.
    let other = format!("other={}/", dir.join("lib").display());
    let (status, _, err) = call(&[
        "check",
        "--root",
        &std,
        "--root",
        &other,
        &dir.to_string_lossy(),
    ]);
    assert_eq!(status, 2, "{err}");
    assert!(err.starts_with("error[LUS1013]: "), "{err}");
    // A root inside another is no clash: the deepest names its files.
    let inner = format!("inner={}", dir.join("lib").display());
    let outer = format!("outer={}", dir.display());
    let (status, _, err) = call(&[
        "check",
        "--root",
        &inner,
        "--root",
        &outer,
        &dir.join("lib").to_string_lossy(),
    ]);
    assert_eq!(status, 0, "{err}");
}

#[test]
fn a_root_that_is_no_directory_is_refused_at_the_command_line() {
    let dir = scratch("root_is_no_directory");
    write_lib(&dir.join("lib"));
    write(&dir.join("main.lus"), b"x = Type;\n");
    let std = format!("std={}", dir.join("lib").display());
    let main = dir.join("main.lus").to_string_lossy().into_owned();
    let gone = dir.join("gone").to_string_lossy().into_owned();
    // A root that is not there, and a root that is a file.
    for (dir_of_root, what) in [(gone.as_str(), "missing"), (main.as_str(), "a file")] {
        let root = format!("app={dir_of_root}");
        let (status, out, err) = call(&["check", "--root", &std, "--root", &root, &main]);
        assert_eq!(status, 2, "{what}: {err}");
        assert!(out.is_empty(), "{what}: {out}");
        assert_eq!(
            err,
            format!(
                "error[LUS1013]: a root that is not a directory, two roots with one name, one directory under two names, or a name that is a file and a folder: \
                 a root is a directory: `--root {root}` is not one\n"
            ),
            "{what}"
        );
    }
}

#[test]
fn the_errors_of_the_roots_are_one_json_object_each() {
    let dir = scratch("roots_in_json");
    write_lib(&dir.join("lib"));
    write(&dir.join("main.lus"), b"x = Type;\n");
    let std = format!("std={}", dir.join("lib").display());
    let again = format!("std={}", dir.join("lib").display());
    let gone = format!("app={}", dir.join("gone").display());
    let main = dir.join("main.lus").to_string_lossy().into_owned();
    let (status, out, err) = call(&[
        "check", "--format", "json", "--root", &std, "--root", &gone, "--root", &again, &main,
    ]);
    assert_eq!(status, 2, "{err}");
    assert!(err.is_empty(), "{err}");
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.len(), 2, "{out}");
    for line in &lines {
        assert!(
            line.starts_with("{\"code\": \"LUS1013\", \"error\": "),
            "{line}"
        );
        assert!(line.ends_with(", \"notes\": []}"), "{line}");
    }
    let first = lines.first().copied().unwrap_or_default();
    assert!(first.contains("a root is a directory"), "{first}");
    assert!(
        first.contains(&format!(
            "\"directory\": \"{}\"",
            dir.join("gone").display()
        )),
        "{first}"
    );
    let second = lines.get(1).copied().unwrap_or_default();
    assert!(
        second.contains(&format!(
            "\"message\": \"`--root {std}` and `--root {again}`\""
        )),
        "{second}"
    );
}

#[test]
fn check_of_a_file_with_no_root_checks_the_file() {
    // With no root there is no `std`, so no prelude either: the file is
    // checked with its own names, and nothing can reach it.
    let dir = scratch("no_root");
    write(&dir.join("alone.lus"), b"size = Type;\nother = size;\n");
    let (status, out, err) = call(&["check", &dir.join("alone.lus").to_string_lossy()]);
    assert_eq!(status, 0, "{err}{out}");
    assert!(out.is_empty(), "{out}");
    assert!(err.is_empty(), "{err}");
}

#[test]
fn dump_modules_prints_the_roots_by_name_and_the_deepest_names_a_file() {
    let dir = scratch("dump_roots");
    write_lib(&dir.join("lib"));
    write(&dir.join("app/deep/vec.lus"), b"pub new = Type;\n");
    write(&dir.join("app/main.lus"), b"vec = app.deep.vec;\n");
    let std = format!("std={}", dir.join("lib").display());
    let app = format!("app={}", dir.join("app").display());
    let deep = format!("deep={}", dir.join("app/deep").display());
    let (_, out, err) = call(&[
        "dump",
        "modules",
        "--root",
        &std,
        "--root",
        &app,
        "--root",
        &deep,
        &dir.join("app/main.lus").to_string_lossy(),
    ]);
    let roots: Vec<&str> = out
        .lines()
        .filter(|line| line.starts_with("root "))
        .collect();
    assert_eq!(
        roots,
        vec![
            format!("root std {}", dir.join("lib").display()),
            format!("root app {}", dir.join("app").display()),
            format!("root deep {}", dir.join("app/deep").display()),
        ],
        "{out}"
    );
    // `app/deep/vec.lus` is under `app` and under `deep`: the deepest root
    // names it, whatever path reached it.
    assert!(out.contains("module deep.vec\n"), "{out}");
    assert!(out.contains("  reaches app.deep.vec\n"), "{out}");
    assert!(out.contains("  bound vec = deep.vec\n"), "{out}{err}");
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
            "kernel",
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
    // Roots that hold nothing change nothing: the file is under none of
    // them, and neither is `std` (`lang.md` 2.9).
    let lib = format!("lib={}", dir.join("lib").display());
    let vendor = format!("vendor={}", dir.join("vendor").display());
    for empty in ["lib", "vendor"] {
        fs::create_dir_all(dir.join(empty))
            .unwrap_or_else(|error| panic!("cannot make {empty}: {error}"));
    }
    let (status, with_roots, _) = call(&[
        "check", "--root", &lib, "--root", &vendor, "--format", "text", &path,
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
    assert!(out.contains("a list of one entry is not a value"), "{out}");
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
    write(&file, TREE.as_bytes());

    // What `dump ast` prints is what the printer makes of what the parser
    // gives, and nothing else.
    let mut interner = Interner::new();
    let (ast, diags) = parse(FileId::new(0), TREE, &mut interner);
    let tree = print_ast(&ast, TREE, &interner);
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
#[ignore = "asserts LUS0006, which lang.md 8 retires: there is no `import` (lang.md 2.9)"]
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
#[ignore = "asserts LUS0006, which lang.md 8 retires: there is no `import` (lang.md 2.9)"]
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

/// A file that checks with the empty library `write_lib` writes and has a
/// `main` of the wrong type: it takes a `Bit` and not the `Host`.
const WRONG_MAIN: &str = "\
pub Bit = * type { pub off, pub on };
main = function (b: Bit) -> Bit {
    match b {
        .off { .on }
        .on { .off }
    }
};
";

/// The root of the real library, named `std`, and the path of one example, as
/// the command is given them.
fn example(name: &str) -> (String, String) {
    let repo = lus_testkit::repo_root();
    (
        format!("std={}", repo.join("std").display()),
        repo.join("examples")
            .join(name)
            .to_string_lossy()
            .into_owned(),
    )
}

/// The C compiler, or the test fails with the message the driver wrote. A
/// missing `clang` is a failure, never a skip.
fn require_clang() {
    if let Err(error) = lus_backend::driver::Clang::find() {
        panic!("{error}");
    }
}

#[test]
fn build_of_a_file_with_no_main_is_lus6005_and_writes_nothing() {
    let dir = scratch("build_no_main");
    write_lib(&dir);
    let file = dir.join("a.lus");
    write(&file, CHECKS.as_bytes());
    let out = dir.join("a");
    let (status, stdout, err) = call(&[
        "build",
        "--root",
        &format!("std={}", dir.display()),
        "-o",
        &out.to_string_lossy(),
        &file.to_string_lossy(),
    ]);
    assert_eq!(status, 1, "{err}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(
        err.starts_with("error[LUS6005]: `main` has the wrong type: the file has no `main`\n"),
        "{err}"
    );
    assert!(err.contains("a.lus:1:1"), "{err}");
    assert!(
        err.contains("= expected: function (host: ref Host)"),
        "{err}"
    );
    assert!(err.ends_with("1 error\n"), "{err}");
    assert!(!out.exists());
}

#[test]
fn build_of_a_main_of_the_wrong_type_shows_its_type() {
    let dir = scratch("build_wrong_main");
    write_lib(&dir);
    let file = dir.join("a.lus");
    write(&file, WRONG_MAIN.as_bytes());
    let out = dir.join("a");
    let (status, stdout, err) = call(&[
        "build",
        "--root",
        &format!("std={}", dir.display()),
        "-o",
        &out.to_string_lossy(),
        &file.to_string_lossy(),
    ]);
    assert_eq!(status, 1, "{err}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(err.starts_with("error[LUS6005]: "), "{err}");
    assert!(err.contains("= type: "), "{err}");
    assert!(err.contains("Bit"), "{err}");
    assert!(
        err.contains("= expected: function (host: ref Host)"),
        "{err}"
    );
    assert!(!out.exists());
}

#[test]
fn build_of_a_file_with_a_check_error_prints_it_and_writes_nothing() {
    let dir = scratch("build_check_error");
    write_lib(&dir);
    let file = dir.join("bad.lus");
    write(&file, ONE_LEXER_ERROR.as_bytes());
    let out = dir.join("bad");
    let (status, stdout, err) = call(&[
        "build",
        "--root",
        &format!("std={}", dir.display()),
        "-o",
        &out.to_string_lossy(),
        &file.to_string_lossy(),
    ]);
    assert_eq!(status, 1, "{err}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(err.starts_with("error[LUS0002]"), "{err}");
    assert!(err.ends_with("1 error\n"), "{err}");
    assert!(!out.exists());
    assert!(!dir.join("bad.ll").exists());
    // `run` and `dump rir` stop at the same error.
    for command in [&["run"][..], &["dump", "rir"][..]] {
        let mut args = command.to_vec();
        let root = format!("std={}", dir.display());
        let path = file.to_string_lossy();
        args.extend(["--root", &root, &path]);
        let (status, stdout, err) = call(&args);
        assert_eq!(status, 1, "{command:?}: {err}");
        assert!(stdout.is_empty(), "{command:?}: {stdout}");
        assert!(err.starts_with("error[LUS0002]"), "{command:?}: {err}");
    }
}

#[test]
fn build_of_a_file_that_is_not_there_gives_status_two() {
    let dir = scratch("build_missing");
    let (status, stdout, err) = call(&[
        "build",
        "-o",
        &dir.join("out").to_string_lossy(),
        &dir.join("gone.lus").to_string_lossy(),
    ]);
    assert_eq!(status, 2, "{err}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(err.starts_with("lus: "), "{err}");
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn dump_rir_prints_the_runtime_ir_of_hello() {
    let (std, hello) = example("hello.lus");
    let (status, out, err) = call(&["dump", "rir", "--root", &std, &hello]);
    assert_eq!(status, 0, "{err}");
    assert!(err.is_empty(), "{err}");
    assert!(out.contains("symbol puts"), "{out}");
    assert!(out.contains("\nmain = "), "{out}");
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn build_for_x86_64_linux_on_another_machine_compiles_to_an_object() {
    require_clang();
    let dir = scratch("build_x86_64_linux");
    let (std, hello) = example("hello.lus");
    let out = dir.join("hello.o");
    let (status, _, err) = call(&[
        "build",
        "--root",
        &std,
        "--target",
        "x86_64-linux",
        "-o",
        &out.to_string_lossy(),
        &hello,
    ]);
    assert_eq!(status, 0, "{err}");
    let bytes = fs::read(&out).unwrap_or_else(|error| panic!("{}: {error}", out.display()));
    // An object or a program for Linux is an ELF file, whatever this machine is.
    assert!(bytes.starts_with(b"\x7fELF"), "{err}");
    assert!(!dir.join("hello.o.ll").exists());
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn emit_ir_writes_the_llvm_ir_beside_the_output_and_nothing_else_does() {
    require_clang();
    let dir = scratch("build_emit_ir");
    let (std, hello) = example("hello.lus");
    let kept = dir.join("kept");
    let (status, _, err) = call(&[
        "build",
        "--root",
        &std,
        "--emit-ir",
        "-o",
        &kept.to_string_lossy(),
        &hello,
    ]);
    assert_eq!(status, 0, "{err}");
    assert!(kept.is_file());
    let ir = fs::read_to_string(dir.join("kept.ll")).unwrap_or_default();
    assert!(ir.contains("define "), "{ir}");
    assert!(ir.contains("@puts"), "{ir}");

    let plain = dir.join("plain");
    let (status, _, err) = call(&[
        "build",
        "--root",
        &std,
        "-o",
        &plain.to_string_lossy(),
        &hello,
    ]);
    assert_eq!(status, 0, "{err}");
    assert!(plain.is_file());
    assert!(!dir.join("plain.ll").exists());
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn timings_on_build_prints_the_phases_of_check_and_then_the_back_end() {
    require_clang();
    let dir = scratch("build_timings");
    let (std, hello) = example("hello.lus");
    let out = dir.join("hello");
    let (status, stdout, err) = call(&[
        "build",
        "--timings",
        "--root",
        &std,
        "-o",
        &out.to_string_lossy(),
        &hello,
    ]);
    assert_eq!(status, 0, "{err}");
    assert!(stdout.is_empty(), "{stdout}");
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
            "kernel",
            "lower",
            "emit",
            "clang",
            "total"
        ],
        "{err}"
    );
}

/// Builds `main.lus` among `files`, written to a directory of this test,
/// with that directory as the root `case` and the real library as the root
/// `std`. The build has to
/// be refused by the lowering, and what it wrote to standard error is given
/// back.
fn refused_by_the_lowering(name: &str, files: &[(&str, &str)]) -> String {
    let dir = scratch(name);
    for (path, text) in files {
        write(&dir.join(path), text.as_bytes());
    }
    let (std, _) = example("hello.lus");
    let out = dir.join("out");
    let (status, stdout, err) = call(&[
        "build",
        "--root",
        &format!("case={}", dir.display()),
        "--root",
        &std,
        "-o",
        &out.to_string_lossy(),
        &dir.join("main.lus").to_string_lossy(),
    ]);
    assert_eq!(status, 1, "{err}");
    assert!(stdout.is_empty(), "{stdout}");
    assert!(!out.exists());
    err
}

/// An error of the lowering names what it shows: never the number of a type
/// key, a struct or a variant written `?N`, or a variable by its index.
fn names_everything(err: &str) {
    assert!(!err.contains("type #"), "{err}");
    assert!(!err.contains('?'), "{err}");
    let numbered = err
        .split('#')
        .skip(1)
        .any(|rest| rest.starts_with(|c: char| c.is_ascii_digit()));
    assert!(!numbered, "{err}");
}

#[test]
#[ignore = "asserts a runtime `List`, and lang.md 2.4 makes `List` a `0 type`: a runtime match on it is LUS4003"]
fn build_of_a_runtime_list_shows_its_type_by_name() {
    let err = refused_by_the_lowering(
        "build_runtime_list",
        &[(
            "main.lus",
            "(Host, puts) = std.effects;

count = function (items: List(u64)) -> u64 {
    match items {
        .Nil { 0 }
        .Cons(_, _) { 1 }
    }
};

main = function (host: ref Host) {
    items: List(u64) = .Cons(7, .Nil);
    match count(items = items) == 1 {
        .Yes { puts(ref host, text = \"one\"); }
        .No { puts(ref host, text = \"not one\"); }
    }
};
",
        )],
    );
    assert!(err.starts_with("error[LUS6002]: "), "{err}");
    assert!(err.contains("`List`"), "{err}");
    assert!(err.contains("= type: List(u64)\n"), "{err}");
    names_everything(&err);
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn build_of_a_definition_that_calls_itself_at_a_larger_type_shows_both_instances() {
    let err = refused_by_the_lowering(
        "build_larger_type",
        &[(
            "main.lus",
            "(Host, puts) = std.effects;

grow = function (T: Type, n: u64, fuel: Acc(Lt, nat(n))) -> u64 {
    .Yes = 0 < n else {
        .No { 0 }
    };
    self(n = n - 1, T = List(T), fuel = fuel.below(_))
};

main = function (host: ref Host) {
    match grow(n = 3, T = u64, fuel = wf_nat()) == 0 {
        .Yes { puts(ref host, text = \"zero\"); }
        .No { puts(ref host, text = \"not zero\"); }
    }
};
",
        )],
    );
    assert!(err.starts_with("error[LUS6004]: "), "{err}");
    assert!(
        err.contains("= building: case.main.grow(u64, _, _)\n"),
        "{err}"
    );
    assert!(
        err.contains("= asked: case.main.grow(List(u64), _, _)\n"),
        "{err}"
    );
    names_everything(&err);
}

#[test]
fn build_of_a_main_that_takes_no_world_shows_its_type() {
    let err = refused_by_the_lowering(
        "build_main_of_no_world",
        &[("main.lus", "main = function () -> u64 {\n    7\n};\n")],
    );
    assert!(err.starts_with("error[LUS6005]: "), "{err}");
    assert!(err.contains("= type: function () -> u64\n"), "{err}");
    assert!(
        err.contains("= expected: function (host: ref Host)\n"),
        "{err}"
    );
    names_everything(&err);
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn build_of_two_externs_of_one_c_name_shows_both_c_types() {
    let err = refused_by_the_lowering(
        "build_one_c_name",
        &[
            (
                "own.lus",
                "Str = std.effects.Str;\n\npub extern puts: function (text: ref Str) -> u64;\n",
            ),
            (
                "main.lus",
                "(Host, puts) = std.effects;
own = case.own;

main = function (host: ref Host) {
    n: u64 = own.puts(text = \"a\");
    match n == 0 {
        .Yes { puts(ref host, text = \"b\"); }
        .No { puts(ref host, text = \"c\"); }
    }
};
",
            ),
        ],
    );
    assert!(err.starts_with("error[LUS6006]: "), "{err}");
    assert!(err.contains("= symbol: puts\n"), "{err}");
    assert!(err.contains("= declared: effects.puts\n"), "{err}");
    assert!(err.contains("= first: (ptr) -> i64\n"), "{err}");
    assert!(err.contains("= second: (ptr) -> int\n"), "{err}");
    names_everything(&err);
}
