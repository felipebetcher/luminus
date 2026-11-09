//! The library: every `.lus` file of `std/` and of `examples/`, checked
//! against the real `std/` as its root, reports no error and no warning and
//! exits with 0: the corpus is in one spelling (`lang.md` 8).
//! The check decides the proof holes, so a hole that fails is an error here
//! (`lang.md` section 3).

mod support;

use std::path::{Path, PathBuf};

use lus_testkit::repo_root;
use support::from_the_repository;

/// One file, checked once.
fn one_file(path: PathBuf) {
    reports_no_error(&path, &run(&["check", "--deny-warnings"], &path));
}

/// One file reports no error and no warning, and exits with 0.
fn reports_no_error(path: &Path, (status, out, err): &(u8, String, String)) {
    let name = support::stem(path);
    assert!(
        *status == 0
            && !out
                .lines()
                .any(|line| line.starts_with("error[") || line.starts_with("warning[")),
        "{name}.lus exits with {status}:\n{out}{err}"
    );
}

/// Every `.lus` file of the library, in the order of their paths.
fn library_files() -> Vec<PathBuf> {
    let root = repo_root();
    let mut files = support::lus_files(&root.join("std"));
    files.extend(support::lus_files(&root.join("examples")));
    assert!(!files.is_empty(), "no .lus file under std/ or examples/");
    files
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

/// One test for each file of the library, named `<test>::<file>`.
fn main() {
    let files = library_files()
        .into_iter()
        .map(|path| (support::stem(&path), path))
        .collect();
    support::run(support::each(
        "every_file_of_the_library_checks_with_no_error",
        files,
        one_file,
    ))
}
