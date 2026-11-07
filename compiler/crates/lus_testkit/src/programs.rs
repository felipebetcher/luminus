//! The Luminus programs of the tests of a crate, as files on disk.
//!
//! A program a test checks lives in `compiler/tests/`, never in a Rust string,
//! so that a tool that edits `.lus` files reaches it as it reaches `std/`.
//! The programs of the test module `suite` of the crate `package` sit in
//! `compiler/tests/PACKAGE/SUITE/`: a module `a::b` of the test binary
//! `lus_elab` of `lus_elab` is `compiler/tests/lus_elab/a/b/`, and the test
//! binary `kernel` of `lus_cli` is `compiler/tests/lus_cli/kernel/`.
//!
//! In that directory:
//!
//! - `NAME.lus` is one program, the one file the test reads. A test with
//!   several programs names the second `NAME_2.lus`, and so on; one that
//!   runs a program for each pass of a loop names each by the word of its
//!   pass, `NAME_u8.lus`, or by its number, `NAME_case_1.lus`.
//! - `NAME/` that holds `main.lus` is one program of several files: `main.lus`
//!   and the files beside it at the paths the test gives the checker.
//! - Any other directory groups programs by the same rules. A directory a
//!   line of a `roots` names, `lib` most often, is a library and never a
//!   program.
//! - `roots` names the library a program is checked over: the one in the
//!   program's own directory, else the nearest one above it. Each line is
//!   `NAME=DIR`, `DIR` relative to the directory of that `roots`, as
//!   `lus check --root NAME=DIR` takes it; `NAME=*` is the program's own
//!   directory, as the fixtures of `compiler/tests/check/fail` name it
//!   `case`. A line that starts with `#` is a comment; one that starts with
//!   `# harness:` says what the test does that `lus check` with these roots
//!   does not.
//!
//! Each file holds exactly the text the checker reads at that path, so a
//! line or a column a test asserts is a line or a column of the file. The
//! snapshots of a test sit beside its programs.
//!
//! What stays in a Rust string is no program: a fragment the parser alone
//! reads beside the tree the test writes for it, a text a test builds to a
//! size it is given, or a value a test builds by hand.

use std::fs;
use std::path::{Path, PathBuf};

use crate::{read_text, repo_root};

/// The directory of the programs of the test module `module`, as
/// `module_path!` writes it, of the crate `package`.
pub fn suite_dir(package: &str, module: &str) -> PathBuf {
    let mut dir = repo_root().join("compiler").join("tests").join(package);
    let mut segments = module.split("::").peekable();
    // A test binary named after its crate is that crate's own directory.
    if segments.peek() == Some(&package) {
        segments.next();
    }
    for segment in segments {
        dir.push(segment);
    }
    dir
}

/// The program `name` of a test module: the text of `SUITE/NAME.lus`.
pub fn program(package: &str, module: &str, name: &str) -> String {
    read_text(&suite_dir(package, module).join(format!("{name}.lus")))
}

/// The program `name` of several files: each `.lus` file below `SUITE/NAME/`,
/// with its path below that directory, in the order of their paths.
pub fn program_files(package: &str, module: &str, name: &str) -> Vec<(String, String)> {
    let dir = suite_dir(package, module).join(name);
    let found = lus_files(&dir);
    assert!(
        found.iter().any(|(path, _)| path == "main.lus"),
        "{} holds no main.lus",
        dir.display()
    );
    found
}

/// Every `.lus` file below `dir`, with its path below it, in the order of
/// their paths. A directory that cannot be read fails the test.
pub fn lus_files(dir: &Path) -> Vec<(String, String)> {
    let mut found = Vec::new();
    walk(dir, "", &mut found);
    found.sort();
    found
}

fn walk(dir: &Path, below: &str, found: &mut Vec<(String, String)>) {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(error) => panic!("cannot read {}: {error}", dir.display()),
    };
    for entry in entries {
        let path = match entry {
            Ok(entry) => entry.path(),
            Err(error) => panic!("cannot read {}: {error}", dir.display()),
        };
        let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        let inner = if below.is_empty() {
            name.to_string()
        } else {
            format!("{below}/{name}")
        };
        if path.is_dir() {
            walk(&path, &inner, found);
        } else if name.ends_with(".lus") {
            found.push((inner, read_text(&path)));
        }
    }
}

/// The roots a program in `dir` is checked over: those of the `roots` file
/// in `dir`, else in the nearest directory above it, each with its directory.
/// No `roots` up to `compiler/tests` fails the test.
pub fn roots(dir: &Path) -> Vec<(String, PathBuf)> {
    let top = repo_root().join("compiler").join("tests");
    let mut at = dir;
    loop {
        let file = at.join("roots");
        if file.is_file() {
            return parse_roots(at, dir, &read_text(&file));
        }
        match at.parent() {
            Some(parent) if at != top => at = parent,
            _ => panic!("no roots file at or above {}", dir.display()),
        }
    }
}

/// The lines of a `roots` file in `dir`, for a program in `program`.
fn parse_roots(dir: &Path, program: &Path, text: &str) -> Vec<(String, PathBuf)> {
    let mut found = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let Some((name, path)) = line.split_once('=') else {
            panic!("a line of {}/roots is not NAME=DIR: {line}", dir.display());
        };
        let path = match path.trim() {
            "*" => program.to_path_buf(),
            path => plain(&dir.join(path)),
        };
        found.push((name.trim().to_string(), path));
    }
    found
}

/// A path with each `dir/..` and each `.` taken out by its text alone, so
/// that a root prints as the path it names.
fn plain(path: &Path) -> PathBuf {
    let mut made = PathBuf::new();
    for part in path.components() {
        match part {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir if made.file_name().is_some() => {
                made.pop();
            }
            other => made.push(other),
        }
    }
    made
}

/// The files of the root `name` of a program in `dir`, each at the path
/// `under/PATH` where `PATH` is its path below the root: the library as a
/// test puts it in memory.
pub fn root_files(dir: &Path, name: &str, under: &str) -> Vec<(String, String)> {
    let Some((_, root)) = roots(dir).into_iter().find(|(found, _)| found == name) else {
        panic!("the roots of {} name no {name}", dir.display());
    };
    lus_files(&root)
        .into_iter()
        .map(|(path, text)| (format!("{under}/{path}"), text))
        .collect()
}

/// The files of a program `main` of `dir` as a test puts them in memory:
/// those of the root `std` of its roots under `lib/` ([`root_files`]), those
/// of the root `fixture` under `fixture/` when its roots name one, and
/// `main.lus` holding `main`.
pub fn over(dir: &Path, main: &str) -> Vec<(String, String)> {
    let mut found = root_files(dir, "std", "lib");
    if roots(dir).iter().any(|(name, _)| name == FIXTURE) {
        found.extend(root_files(dir, FIXTURE, FIXTURE));
    }
    found.push(("main.lus".to_string(), main.to_string()));
    found
}

/// The root of the modules that tests share and the library does not hold,
/// beside `std`.
pub const FIXTURE: &str = "fixture";

/// The roots of the files at `paths` as [`over`] lays them out: `std` at
/// `lib/`, and `fixture` at `fixture/` when a file stands there.
pub fn memory_roots<'a>(paths: impl IntoIterator<Item = &'a str>) -> Vec<(String, String)> {
    let mut found = vec![("std".to_string(), "lib".to_string())];
    let prefix = format!("{FIXTURE}/");
    if paths.into_iter().any(|path| path.starts_with(&prefix)) {
        found.push((FIXTURE.to_string(), FIXTURE.to_string()));
    }
    found
}

/// Copies every file below the program directory `name` of a test module
/// into `to`, at the same paths: the files a test of the command writes
/// before it runs it. The `roots` file is not copied.
pub fn copy_program(package: &str, module: &str, name: &str, to: &Path) {
    let from = suite_dir(package, module).join(name);
    copy_dir(&from, to);
}

fn copy_dir(from: &Path, to: &Path) {
    let entries = match fs::read_dir(from) {
        Ok(entries) => entries,
        Err(error) => panic!("cannot read {}: {error}", from.display()),
    };
    if let Err(error) = fs::create_dir_all(to) {
        panic!("cannot make {}: {error}", to.display());
    }
    for entry in entries {
        let path = match entry {
            Ok(entry) => entry.path(),
            Err(error) => panic!("cannot read {}: {error}", from.display()),
        };
        let Some(name) = path.file_name() else {
            continue;
        };
        if path.is_dir() {
            copy_dir(&path, &to.join(name));
        } else if name != "roots"
            && let Err(error) = fs::copy(&path, to.join(name))
        {
            panic!("cannot copy {}: {error}", path.display());
        }
    }
}

/// The program `NAME` of the test module this is written in: the text of
/// `NAME.lus` in its directory ([`suite_dir`]).
#[macro_export]
macro_rules! program {
    ($name:expr) => {
        $crate::programs::program(env!("CARGO_PKG_NAME"), module_path!(), $name)
    };
}

/// The program `NAME` of several files of the test module this is written
/// in ([`program_files`]).
#[macro_export]
macro_rules! program_files {
    ($name:expr) => {
        $crate::programs::program_files(env!("CARGO_PKG_NAME"), module_path!(), $name)
    };
}

/// Copies the program directory `NAME` of the test module this is written
/// in into `TO` ([`copy_program`]).
#[macro_export]
macro_rules! copy_program {
    ($name:expr, $to:expr) => {
        $crate::programs::copy_program(env!("CARGO_PKG_NAME"), module_path!(), $name, $to)
    };
}

/// The directory of the programs of the test module this is written in.
#[macro_export]
macro_rules! suite_dir {
    () => {
        $crate::programs::suite_dir(env!("CARGO_PKG_NAME"), module_path!())
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_binary_named_after_its_crate_is_the_directory_of_the_crate() {
        let dir = suite_dir("lus_elab", "lus_elab::elab_holes");
        assert!(
            dir.ends_with("compiler/tests/lus_elab/elab_holes"),
            "{}",
            dir.display()
        );
    }

    #[test]
    fn a_binary_of_its_own_name_is_a_directory_below_the_crate() {
        let dir = suite_dir("lus_cli", "kernel");
        assert!(
            dir.ends_with("compiler/tests/lus_cli/kernel"),
            "{}",
            dir.display()
        );
    }

    #[test]
    fn a_roots_line_is_relative_to_its_file_and_comments_are_skipped() {
        let dir = Path::new("/a/b");
        let found = parse_roots(dir, dir, "# harness: by hand\n\nstd = ../lib\n");
        assert_eq!(found, vec![("std".to_string(), PathBuf::from("/a/lib"))]);
    }

    #[test]
    fn a_root_written_as_a_star_is_the_directory_of_the_program() {
        let found = parse_roots(Path::new("/a"), Path::new("/a/case"), "case=*\n");
        assert_eq!(found, vec![("case".to_string(), PathBuf::from("/a/case"))]);
    }
}
