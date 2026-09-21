//! The two snapshot suites of 6.3: every `.lus` file of the repository, and
//! the small files of `compiler/tests/syntax/ok/`.
//!
//! A snapshot holds what `print_ast` gives and nothing else, so it does not
//! move when a comment does. Write `LUS_BLESS=1` in the environment to record
//! the files again, and read each one before it is blessed.

mod support;

use std::collections::BTreeSet;

use lus_testkit::{repo_root, snapshot};

#[test]
#[ignore = "needs the parser of M0.4"]
fn every_file_of_the_repository_parses_to_its_snapshot() {
    let root = repo_root();
    let mut files = support::lus_files(&root.join("examples"));
    files.extend(support::lus_files(&root.join("comparison")));
    assert!(
        !files.is_empty(),
        "no .lus file under examples/ or comparison/"
    );

    // One snapshot is filed under the name of its file, so two files of that
    // name anywhere in the corpus would share one and hide each other.
    let mut names = BTreeSet::new();
    for path in &files {
        let name = support::stem(path);
        assert!(
            names.insert(name.clone()),
            "two files are called {name}.lus, and one snapshot cannot hold both"
        );
        let text = support::read_text(path);
        let parsed = support::parse_file(path, &text);
        assert!(
            parsed.diagnostics.is_empty(),
            "{} does not parse:\n{}",
            support::relative(path),
            parsed.diagnostics.join("\n")
        );
        let into = root
            .join("compiler/tests/corpus")
            .join(format!("{name}.ast"));
        snapshot(&into, &parsed.printed);
    }
}

#[test]
#[ignore = "needs the parser of M0.4"]
fn every_ok_file_parses_to_the_snapshot_beside_it() {
    let dir = repo_root().join("compiler/tests/syntax/ok");
    let files = support::lus_files(&dir);
    assert!(!files.is_empty(), "no .lus file under {}", dir.display());
    for path in &files {
        let text = support::read_text(path);
        let parsed = support::parse_file(path, &text);
        assert!(
            parsed.diagnostics.is_empty(),
            "{} is an ok file and does not parse:\n{}",
            support::relative(path),
            parsed.diagnostics.join("\n")
        );
        snapshot(&path.with_extension("ast"), &parsed.printed);
    }
}

#[test]
fn the_folders_the_suites_walk_are_all_there() {
    let root = repo_root();
    for folder in [
        "examples",
        "comparison",
        "compiler/tests/syntax/ok",
        "compiler/tests/syntax/fail",
    ] {
        let path = root.join(folder);
        assert!(path.is_dir(), "{} is missing", path.display());
        assert!(
            !support::lus_files(&path).is_empty(),
            "{} holds no .lus file",
            path.display()
        );
    }
}
