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
//! Both runs decide the proof holes. The dump writes a decided hole as `_`,
//! so the core of a file does not change with the certificate that closed a
//! hole, and a hole that fails is an error of `check`. No file of the
//! library gives one: every `.check` snapshot is `exit 0`.
//!
//! Write `LUS_BLESS=1` in the environment to record the snapshots again, and
//! read each one against the source it came from before it is kept.

mod support;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use lus_testkit::{repo_root, snapshot};

/// What `dump core` gives of one file is its snapshot.
fn dumps_to_its_snapshot(path: PathBuf) {
    let (_, out, _) = run(&["dump", "core"], &path);
    snapshot(&into(&path, "core"), &out);
}

/// What `check` gives of one file is its snapshot.
fn checks_to_its_snapshot(path: PathBuf) {
    let (status, out, err) = run(&["check"], &path);
    let text = format!("exit {status}\n{out}{err}");
    snapshot(&into(&path, "check"), &text);
}

/// One file reports no error and exits with 0.
fn reports_no_error(path: PathBuf) {
    let name = support::stem(&path);
    let (status, out, err) = run(&["check"], &path);
    assert!(
        status == 0 && !out.lines().any(|line| line.starts_with("error[")),
        "{name}.lus exits with {status}:\n{out}{err}"
    );
}

/// Every `.lus` file of the library, in the order of their paths. Two files of
/// one name anywhere in it would share a snapshot and hide each other.
fn library_files() -> Vec<PathBuf> {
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

/// One test for each file of the library, named `<check>::<file>`.
fn main() {
    let mut trials = Vec::new();
    let files = || {
        library_files()
            .into_iter()
            .map(|path| (support::stem(&path), path))
            .collect()
    };
    trials.extend(support::each(
        "every_file_of_the_library_dumps_to_its_snapshot",
        files(),
        dumps_to_its_snapshot,
    ));
    trials.extend(support::each(
        "every_file_of_the_library_checks_to_its_snapshot",
        files(),
        checks_to_its_snapshot,
    ));
    trials.extend(support::each(
        "every_file_of_the_library_reports_no_error",
        files(),
        reports_no_error,
    ));
    support::run(trials)
}
