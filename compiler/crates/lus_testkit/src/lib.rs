//! Helpers for the tests of the compiler: snapshot files, the `//~` markers of
//! a failing file, the path of the repository, the Luminus programs of the
//! tests and the test programs of the runtime IR.
//!
//! # Snapshots
//!
//! A snapshot is a file that holds what the compiler gave, and that a test
//! compares what it gives now with ([`snapshot`]): the text of a failing case
//! (`.expected`), the holes of a case (`.holes`), a dump of the core
//! (`.core`, `.check`), the runtime IR (`.rir`), a parse tree (`.ast`), the
//! LLVM IR (`.ll`), an assembly (`.s`). `LUS_BLESS=1` in the environment is
//! the one switch for all of them: each test that compares a snapshot writes
//! what came out instead, and passes. One run over every test,
//!
//! ```text
//! LUS_BLESS=1 cargo nextest run --workspace --cargo-profile checked --no-fail-fast
//! ```
//!
//! writes every snapshot again, so that a change that moves many messages
//! costs that run and a reading of `git diff`, each change against the source
//! it came from. `--no-fail-fast` keeps a test that fails for another reason
//! from stopping the run before the rest is written, and `-E` narrows it to
//! the suites a change reaches. A file is written only when its text changes,
//! so the files `git status` lists are the files the run changed.
//!
//! The switch writes what the compiler says, never what a test states:
//!
//! - the `//~` marks of a failing case, which are what the case claims;
//! - what a program of `build/` or `rir/` prints when it runs, its
//!   `.expected`, which is the answer both the interpreter and the built
//!   program are held to, so that writing it from one run would accept a
//!   miscompile;
//! - an expectation written in Rust.
//!
//! The suite that owns a directory of cases fails on a snapshot with no case
//! beside it, so that a case renamed or removed leaves no file the run never
//! reads again.
//!
//! # Failing cases
//!
//! A failing case marks each error it owes on its line: `//~ ERROR LUS4001`
//! at the end of the line, or `//~^ ERROR LUS4001` on a line below it, one
//! `^` for each line up ([`expectations`]). A warning is marked `//~ WARNING
//! LUS2046`. The errors and warnings a run reports, by file, line and code,
//! are exactly the ones the marks expect: one more or one fewer fails the
//! case. That is what a case checks: which rule refuses the program, or says
//! it writes a second spelling, and where.
//!
//! The text of the run is a snapshot, `NAME.expected` beside the case, only
//! where that text is itself what the case tests: the wording of the
//! message, its data, its notes, the fix it gives, which `lang.md` section 8
//! makes part of the reference for each code. A case keeps one when its
//! comment says what its error shows. Each suite keeps one for a case of
//! each code it marks, so that the text of every code is read once, and the
//! suite fails on a code with none.
//!
//! No case keeps one for its positions. A column, the line of source a
//! message quotes and the caret under it move with every edit of the
//! program, and the mark already says where the error is: a snapshot of
//! every case would be one more file to read at each such edit, which
//! checks nothing the mark does not. To give a case its text, write an empty
//! `NAME.expected` beside it and run the case with `LUS_BLESS=1`.

pub mod generate;
pub mod memory_files;
pub mod programs;
pub mod rir;

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

/// What a failing snapshot says at its end.
const BLESS_HINT: &str = "run the test again with LUS_BLESS=1 to write the file";

/// Compares `actual` with the file at `path` and panics when they differ.
/// With `LUS_BLESS=1` in the environment it writes the file instead, when
/// its text is not already `actual`, and passes.
pub fn snapshot(path: &Path, actual: &str) {
    let expected = fs::read_to_string(path).ok();
    let done = if blessing() {
        bless(path, expected.as_deref(), actual)
    } else {
        compare(path, expected.as_deref(), actual)
    };
    if let Err(message) = done {
        panic!("{message}");
    }
}

/// Reads the `//~ ERROR LUSnnnn` and `//~ WARNING LUSnnnn` markers of a
/// source file. Each one gives the 1-based line it points at and the code,
/// written [`warning`] for a warning, sorted by line and then by code.
pub fn expectations(source: &str) -> Vec<(u32, String)> {
    let mut found = Vec::new();
    for (index, line) in source.lines().enumerate() {
        let Some(at) = line.find("//~") else {
            continue;
        };
        let rest = &line[at + "//~".len()..];
        // Each `^` moves the expectation one line up.
        let ups = rest.chars().take_while(|c| *c == '^').count();
        let rest = rest[ups..].trim_start();
        let (rest, warns) = match (rest.strip_prefix("ERROR"), rest.strip_prefix("WARNING")) {
            (Some(rest), _) => (rest, false),
            (None, Some(rest)) => (rest, true),
            (None, None) => continue,
        };
        if !rest.starts_with(char::is_whitespace) {
            continue;
        }
        let Some(code) = rest.split_whitespace().next() else {
            continue;
        };
        let marker_line = as_line(index + 1);
        let target = marker_line.saturating_sub(as_line(ups)).max(1);
        let code = match warns {
            true => warning(code),
            false => code.to_string(),
        };
        found.push((target, code));
    }
    found.sort();
    found
}

/// How a code is written where a warning is expected or found: `LUS2046
/// warning`, apart from the error of the same code.
pub fn warning(code: &str) -> String {
    format!("{code} warning")
}

/// The code alone of what [`expectations`] gives, a warning's included.
pub fn code_of(expected: &str) -> &str {
    expected.strip_suffix(" warning").unwrap_or(expected)
}

/// The root of the repository: the directory two levels above
/// `compiler/crates`, found from the manifest of this crate.
pub fn repo_root() -> PathBuf {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    // `.../compiler/crates/lus_testkit`, so three steps up.
    manifest
        .ancestors()
        .nth(3)
        .unwrap_or(manifest)
        .to_path_buf()
}

/// The text of a file, or the test fails.
pub fn read_text(path: &Path) -> String {
    match fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) => panic!("cannot read {}: {error}", path.display()),
    }
}

/// The bytes of a file, or the test fails.
pub fn read_bytes(path: &Path) -> Vec<u8> {
    match fs::read(path) {
        Ok(bytes) => bytes,
        Err(error) => panic!("cannot read {}: {error}", path.display()),
    }
}

/// True when the run is asked to write the snapshot files.
fn blessing() -> bool {
    std::env::var("LUS_BLESS").is_ok_and(|value| value == "1")
}

/// Writes a snapshot whose text is not `actual`, and leaves one that is.
fn bless(path: &Path, expected: Option<&str>, actual: &str) -> Result<(), String> {
    if expected == Some(actual) {
        return Ok(());
    }
    write_snapshot(path, actual)
}

/// Writes a snapshot file, and the directories above it if they are missing.
fn write_snapshot(path: &Path, actual: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .map_err(|error| format!("cannot make {}: {error}", parent.display()))?;
    }
    fs::write(path, actual).map_err(|error| format!("cannot write {}: {error}", path.display()))
}

/// Compares a snapshot with what came out. A missing file is a difference.
fn compare(path: &Path, expected: Option<&str>, actual: &str) -> Result<(), String> {
    let Some(expected) = expected else {
        let mut message = format!("snapshot missing: {}\n", path.display());
        let _ = writeln!(message, "what came out:");
        message.push_str(&window(actual, 1));
        message.push_str(BLESS_HINT);
        return Err(message);
    };
    if expected == actual {
        return Ok(());
    }
    let line = first_difference(expected, actual);
    let mut message = format!("snapshot differs: {}\n", path.display());
    let _ = writeln!(message, "first difference at line {line}");
    let _ = writeln!(message, "the file:");
    message.push_str(&window(expected, line));
    let _ = writeln!(message, "what came out:");
    message.push_str(&window(actual, line));
    message.push_str(BLESS_HINT);
    Err(message)
}

/// The 1-based line where two texts first differ. Texts that differ only in the
/// line end of the last line differ on that line.
fn first_difference(expected: &str, actual: &str) -> u32 {
    let left: Vec<&str> = expected.lines().collect();
    let right: Vec<&str> = actual.lines().collect();
    let count = left.len().max(right.len());
    for index in 0..count {
        if left.get(index) != right.get(index) {
            return as_line(index + 1);
        }
    }
    as_line(count.max(1))
}

/// The line and the three lines on each side of it, each with its number.
fn window(text: &str, line: u32) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let first = line.saturating_sub(3).max(1);
    let last = line.saturating_add(3);
    let mut out = String::new();
    for number in first..=last {
        let Some(content) = lines.get(number as usize - 1) else {
            continue;
        };
        let mark = if number == line { ">" } else { " " };
        let _ = writeln!(out, "  {mark} {number:>4} | {content}");
    }
    out
}

/// A line number as a `u32`. A file with more lines than that cannot be read.
fn as_line(number: usize) -> u32 {
    u32::try_from(number).unwrap_or(u32::MAX)
}

/// Runs `work` on a thread with a stack of 1 GiB and gives back its result.
/// A test that goes near the depth limit of the core needs it: the default
/// stack of a test thread is 2 MiB. The pages cost nothing until touched.
pub fn with_big_stack<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        let handle = std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(scope, work);
        match handle.map(|handle| handle.join()) {
            Ok(Ok(value)) => value,
            Ok(Err(panic)) => std::panic::resume_unwind(panic),
            Err(error) => panic!("cannot start a thread with a big stack: {error}"),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_path(name: &str) -> PathBuf {
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|since| since.as_nanos())
            .unwrap_or(0);
        std::env::temp_dir().join(format!("lus_testkit_{name}_{}_{stamp}", std::process::id()))
    }

    #[test]
    fn snapshot_writes_the_directories_above_it() {
        let base = temp_path("deep");
        let path = base.join("one").join("two.ast");
        assert!(write_snapshot(&path, "tree\n").is_ok());
        assert_eq!(fs::read_to_string(&path).ok().as_deref(), Some("tree\n"));
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn a_blessed_snapshot_is_written_only_when_its_text_changes() {
        // The parent of `path` is a file, so a write there fails: a bless
        // that passes did not write.
        let base = temp_path("parent");
        assert!(write_snapshot(&base, "a file\n").is_ok());
        let path = base.join("x.ast");
        assert_eq!(bless(&path, Some("same\n"), "same\n"), Ok(()));
        assert!(bless(&path, Some("old\n"), "new\n").is_err());
        assert!(bless(&path, None, "new\n").is_err());
        let _ = fs::remove_file(&base);
    }

    #[test]
    fn a_missing_file_is_a_difference() {
        let path = Path::new("/nowhere/lus_testkit/missing.ast");
        let message = compare(path, None, "one\n").err().unwrap_or_default();
        assert!(message.contains("snapshot missing"), "{message}");
        assert!(message.contains("missing.ast"), "{message}");
        assert!(message.contains("one"), "{message}");
        assert!(message.contains(BLESS_HINT), "{message}");
    }

    #[test]
    fn a_difference_names_the_line_and_shows_both_sides() {
        let path = Path::new("x.ast");
        let expected = "1\n2\n3\n4\n5\n6\n7\n8\n9\n";
        let actual = "1\n2\n3\n4\nfive\n6\n7\n8\n9\n";
        let message = compare(path, Some(expected), actual)
            .err()
            .unwrap_or_default();
        assert!(message.contains("first difference at line 5"), "{message}");
        assert!(message.contains(">    5 | 5"), "{message}");
        assert!(message.contains(">    5 | five"), "{message}");
        // Three lines on each side, so line 2 is in and line 1 is out.
        assert!(message.contains("     2 | 2"), "{message}");
        assert!(!message.contains(" | 1\n"), "{message}");
        assert!(message.contains("     8 | 8"), "{message}");
        assert!(!message.contains(" | 9\n"), "{message}");
    }

    #[test]
    fn a_missing_line_end_at_the_end_is_a_difference() {
        let path = Path::new("x.ast");
        let message = compare(path, Some("a\nb\n"), "a\nb")
            .err()
            .unwrap_or_default();
        assert!(message.contains("first difference at line 2"), "{message}");
    }

    #[test]
    fn a_marker_expects_a_code_on_its_own_line() {
        let source = "let x = 1;\nfoo(; //~ ERROR LUS0001\n";
        assert_eq!(expectations(source), vec![(2, "LUS0001".to_string())]);
    }

    #[test]
    fn a_caret_moves_the_expectation_up() {
        let source = "a\nb\n//~^ ERROR LUS0002\n//~^^^ ERROR LUS0003\n";
        assert_eq!(
            expectations(source),
            vec![(1, "LUS0003".to_string()), (2, "LUS0002".to_string())]
        );
    }

    #[test]
    fn markers_come_out_sorted() {
        let source = "a //~ ERROR LUS0007\nb //~ ERROR LUS0002\nc //~ ERROR LUS0001\n";
        assert_eq!(
            expectations(source),
            vec![
                (1, "LUS0007".to_string()),
                (2, "LUS0002".to_string()),
                (3, "LUS0001".to_string()),
            ]
        );
    }

    #[test]
    fn two_codes_on_one_line_sort_by_code() {
        let source = "a\n//~^ ERROR LUS0005\n//~^^ ERROR LUS0001\n";
        assert_eq!(
            expectations(source),
            vec![(1, "LUS0001".to_string()), (1, "LUS0005".to_string())]
        );
    }

    #[test]
    fn a_source_with_no_marker_has_no_expectation() {
        assert!(expectations("a\n// a plain comment\nb\n").is_empty());
    }

    #[test]
    fn a_warning_is_marked_apart_from_an_error() {
        let source = "a //~ WARNING LUS2046\nb //~ ERROR LUS2046\n";
        assert_eq!(
            expectations(source),
            vec![(1, warning("LUS2046")), (2, "LUS2046".to_string())]
        );
        assert_eq!(code_of(&warning("LUS2046")), "LUS2046");
    }

    #[test]
    fn a_marker_that_is_not_an_error_is_skipped() {
        assert!(expectations("a //~ LUS0001\nb //~ ERRORS LUS0002\n").is_empty());
    }

    #[test]
    fn more_carets_than_lines_stop_at_the_first_line() {
        assert_eq!(
            expectations("//~^^^ ERROR LUS0001\n"),
            vec![(1, "LUS0001".to_string())]
        );
    }
}
