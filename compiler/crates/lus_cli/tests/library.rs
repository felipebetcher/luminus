//! The library: every `.lus` file of `std/` and of `examples/`, run
//! twice against the real `std/` as its root.
//!
//! `dump core` gives the core terms the file elaborates to, and its snapshot is
//! `compiler/tests/elab/dump/NAME.core`. `check` gives what the checker still
//! reports about the file, and its snapshot is `NAME.check`: the exit status,
//! the errors, the definitions that were not checked, and the proof holes that
//! stay open (`lang.md` section 3). The errors are in the `.check` snapshot
//! alone, so that one of them shows up as one diff and not as two.
//!
//! Both runs leave the proof holes open, because that is what the library
//! elaborates to until the checker decides them: a run with them closed would
//! pin an error for every `_` of the source and hide everything else.
//!
//! Write `LUS_BLESS=1` in the environment to record the snapshots again, and
//! read each one against the source it came from before it is kept.

mod support;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use lus_testkit::{repo_root, snapshot};

/// The files of the library skipped until they are written in the grammar of
/// `lang.md` 2.1, by their name without `.lus`.
const LATER: &[&str] = &[
    "binary_search", // L1a
    "hello",         // L1a
    "chain",         // L1a
    "effects",       // L1a
    "machine",       // L1a
    "memory",        // L1a
    "ord",           // L1a
    "prelude",       // L1a
    "vec",           // L1a
];

#[test]
fn every_later_entry_names_a_case() {
    let names: Vec<String> = all_library_files()
        .iter()
        .map(|path| support::stem(path))
        .collect();
    for entry in LATER {
        assert!(
            names.iter().any(|name| name == entry),
            "{entry} is in LATER and is no file of the library"
        );
    }
}

#[test]
fn every_file_of_the_library_dumps_to_its_snapshot() {
    for path in library_files() {
        let (_, out, _) = run(&["dump", "core"], &path);
        snapshot(&into(&path, "core"), &out);
    }
}

#[test]
fn every_file_of_the_library_checks_to_its_snapshot() {
    for path in library_files() {
        let (status, out, err) = run(&["check"], &path);
        let text = format!("exit {status}\n{out}{err}");
        snapshot(&into(&path, "check"), &text);
    }
}

/// What `prelude.lus` still reports, which every file of the library reads:
/// nothing. `support::LIBRARY_STILL_REPORTS` says what it would be.
const PRELUDE_LEMMAS: &[(&str, &str)] = &[];

/// What `vec.lus` owes: nothing. `fill` writes the type of the permission
/// its `join` gives, so the cast of `lang.md` 3.4 at 248 owes only that
/// `sub(nat(cap), succ(nat(len)))` is `sub(nat(cap), nat(len1))`, which is
/// arithmetic, and `snoc` closes the cells by congruence. `grow_push`
/// counts its empty cells in `length(contents(items))`, the count its
/// `move_array` asks for. `free` at the end checks: its cast owes that
/// `shape(items, cap - len)` is `replicate(cap, uninit)`, which `emptied`
/// and the arithmetic of the hypotheses give.
const VEC_OWES: &[(&str, &str)] = &[];

/// What `chain.lus` owes: nothing. `pop` takes the cell apart through its
/// paths and puts the permission together again, and the chain that comes
/// back is cast to the address that was read (`lang.md` 2.10 and 3.4).
const CHAIN_OWES: &[(&str, &str)] = &[];

/// What `rc.lus` owes: nothing. `pool.new`, `pool.open` and `pool.close`
/// run and produce no code: their content has no size by the hypothesis
/// `flat`, which speaks of every `R(shares)` at once and is read by
/// first-order matching, whatever its place in the list (`lang.md` 3.3 and
/// 2.2).
const RC_OWES: &[(&str, &str)] = &[];

/// What `binary_search.lus` owes on top of `vec.lus`: nothing of its own.
const BINARY_SEARCH_OWES: &[(&str, &str)] = &[];

/// One error a file still gives: its code and the file and line it stands at.
type Owed = (&'static str, &'static str);

/// Every error each file still gives besides the ones of the prelude, with
/// the code and the line, so that an error that moves from one line to
/// another, or one that goes away, is seen at this list and not only in a
/// snapshot. A file that reads another reports what that one owes, at the
/// lines of that one, and the order is the order of the modules.
const STILL_REPORTS: &[(&str, &[&[Owed]])] = &[
    ("chain", &[CHAIN_OWES]),
    ("vec", &[VEC_OWES]),
    ("hello", &[VEC_OWES]),
    ("rc", &[RC_OWES]),
    ("rc_main", &[RC_OWES, VEC_OWES]),
    ("binary_search", &[VEC_OWES, BINARY_SEARCH_OWES]),
];

#[test]
fn every_file_reports_the_codes_and_the_lines_this_suite_names() {
    for path in library_files() {
        let name = support::stem(&path);
        let (status, out, err) = run(&["check"], &path);
        let found = reported(&format!("{out}{err}"));
        let mut expected: Vec<(String, String)> = PRELUDE_LEMMAS
            .iter()
            .map(|(code, place)| ((*code).to_string(), (*place).to_string()))
            .collect();
        for owed in STILL_REPORTS
            .iter()
            .find(|(named, _)| *named == name)
            .map(|(_, errors)| *errors)
            .unwrap_or(&[])
        {
            expected.extend(
                owed.iter()
                    .map(|(code, place)| ((*code).to_string(), (*place).to_string())),
            );
        }
        assert_eq!(
            found, expected,
            "{name}.lus does not report what this suite names"
        );
        assert_eq!(
            status != 0,
            !expected.is_empty(),
            "{name}.lus exits with {status} and reports {} errors",
            found.len()
        );
    }
}

/// The code and the place of every error in the text of a run, in order. An
/// error writes its code on one line and the place it points at on the next.
fn reported(text: &str) -> Vec<(String, String)> {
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
        // The column is where the error points inside the line, which a
        // change of the source moves without moving the error.
        let place = match place.rsplit_once(':') {
            Some((head, _)) => head.to_string(),
            None => place,
        };
        found.push((code.to_string(), place));
    }
    found
}

/// Every `.lus` file of the library that is not [`LATER`], in the order of
/// their paths.
fn library_files() -> Vec<PathBuf> {
    all_library_files()
        .into_iter()
        .filter(|path| !LATER.contains(&support::stem(path).as_str()))
        .collect()
}

/// Every `.lus` file of the library, in the order of their paths. Two files of
/// one name anywhere in it would share a snapshot and hide each other.
fn all_library_files() -> Vec<PathBuf> {
    let root = repo_root();
    let mut files = support::lus_files(&root.join("std"));
    files.extend(support::lus_files(&root.join("examples")));
    assert!(!files.is_empty(), "no .lus file under std/ or examples/");
    let mut names = BTreeSet::new();
    for path in &files {
        let name = support::stem(path);
        assert!(
            names.insert(name.clone()),
            "two files are called {name}.lus, and one snapshot cannot hold both"
        );
    }
    files
}

/// Where a file's snapshot of that kind lives.
fn into(path: &Path, kind: &str) -> PathBuf {
    repo_root()
        .join("compiler/tests/elab/dump")
        .join(format!("{}.{kind}", support::stem(path)))
}

/// Runs one command on one file of the library, with `std/` as the root `std`,
/// and gives the exit status, standard output and standard error, all written
/// the way the repository writes its paths.
fn run(command: &[&str], file: &Path) -> (u8, String, String) {
    let mut args: Vec<String> = command.iter().map(|part| (*part).to_string()).collect();
    args.push("--root".to_string());
    args.push(format!("std={}", repo_root().join("std").to_string_lossy()));
    args.push(file.to_string_lossy().into_owned());
    let settings = lus_cli::Settings::default();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run_with(&args, settings, &mut out, &mut err);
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
