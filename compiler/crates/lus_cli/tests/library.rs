//! The library: every `.lus` file of `examples/` and of `comparison/`, run
//! twice against the real `examples/` as its root.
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
/// `support::LIBRARY_STILL_REPORTS` says which two and why.
const PRELUDE_LEMMAS: &[(&str, &str)] = &[
    ("LUS5001", "examples/prelude.lus:300"),
    ("LUS4003", "examples/prelude.lus:443"),
];

/// What `vec.lus` owes: three mismatches that equal types under arithmetic owe
/// (`lang.md` 3.4) at lines 248, 295 and 338; the positivity of `Vec` at 129,
/// whose field types the checker walks past its depth; one binding at 161
/// whose owned path does not fit; and a runtime call at 189 of an axiom of
/// `memory` that the checker takes for erased, because a parameter of it has
/// a size it cannot yet see through (`lang.md` 3.3, a hypothesis `NoSize`).
/// `push` is not checked, because it mentions `fill`.
const VEC_OWES: &[(&str, &str)] = &[
    ("LUS9002", "examples/vec.lus:129"),
    ("LUS4001", "examples/vec.lus:161"),
    ("LUS4002", "examples/vec.lus:189"),
    ("LUS2001", "examples/vec.lus:248"),
    ("LUS2001", "examples/vec.lus:295"),
    ("LUS2001", "examples/vec.lus:338"),
];

/// What `chain.lus` owes: the one path on a pointer (`lang.md` 2.10). `free`
/// is not checked, because it mentions `pop`.
const CHAIN_OWES: &[(&str, &str)] = &[("LUS9001", "examples/chain.lus:128")];

/// What `rc.lus` owes: three runtime calls of `pool.new`, `pool.open` and
/// `pool.close`, axioms the checker takes for erased because their content
/// parameter has a size it cannot yet see through (`lang.md` 3.3, the
/// hypothesis `flat`), and one binding at 162 whose value is needed any
/// number of times, so the owned path inside it does not fit (`lang.md` 1.2).
const RC_OWES: &[(&str, &str)] = &[
    ("LUS4002", "examples/rc.lus:84"),
    ("LUS4002", "examples/rc.lus:110"),
    ("LUS4002", "examples/rc.lus:133"),
    ("LUS4001", "examples/rc.lus:162"),
];

/// What `binary_search.lus` owes on top of `vec.lus`: the positivity of
/// `Holds` at line 29, walked past the depth of the checker, and a call of
/// its `loop` under the bindings an operator makes, at 59, which the
/// recursion pass does not read as a tail position yet.
const BINARY_SEARCH_OWES: &[(&str, &str)] = &[
    ("LUS9002", "comparison/binary_search.lus:29"),
    ("LUS5002", "comparison/binary_search.lus:59"),
];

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

/// Every `.lus` file of the library, in the order of their paths. Two files of
/// one name anywhere in it would share a snapshot and hide each other.
fn library_files() -> Vec<PathBuf> {
    let root = repo_root();
    let mut files = support::lus_files(&root.join("examples"));
    files.extend(support::lus_files(&root.join("comparison")));
    assert!(
        !files.is_empty(),
        "no .lus file under examples/ or comparison/"
    );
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

/// Runs one command on one file of the library, with `examples/` as the root,
/// and gives the exit status, standard output and standard error, all written
/// the way the repository writes its paths.
fn run(command: &[&str], file: &Path) -> (u8, String, String) {
    let mut args: Vec<String> = command.iter().map(|part| (*part).to_string()).collect();
    args.push("--root".to_string());
    args.push(repo_root().join("examples").to_string_lossy().into_owned());
    args.push(file.to_string_lossy().into_owned());
    let settings = lus_cli::Settings { open_holes: true };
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
