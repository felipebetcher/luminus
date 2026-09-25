//! The two snapshot suites of 6.3: every `.lus` file of the repository, and
//! the small files of `compiler/tests/syntax/ok/`.
//!
//! A snapshot holds what `print_ast` gives and nothing else, so it does not
//! move when a comment does. Write `LUS_BLESS=1` in the environment to record
//! the files again, and read each one before it is blessed.

mod support;

use std::collections::BTreeSet;

use lus_testkit::{repo_root, snapshot};

/// The files of `compiler/tests/syntax/ok/` skipped until they are written in
/// the grammar of `lang.md` 2.1, by the name of their file without `.lus`.
const LATER: &[&str] = &[
    "block",                   // F1
    "function",                // F1
    "function_type",           // F1
    "import",                  // F1
    "lambda",                  // F1
    "loop",                    // F1
    "loop_unbounded",          // F1
    "match",                   // F1
    "match_motive",            // F1
    "p10_lists",               // F1
    "p1_block_statements",     // F1
    "p1_top_statements",       // F1
    "p3_nested_function_body", // F1
    "p4_marks",                // F1
    "p5_by_name",              // F1
    "p6_parentheses",          // F1
    "p9_patterns",             // F1
    "primary",                 // F1
    "tuple_type",              // F1
    "type_def",                // F1
    "type_def_no_params",      // F1
];

#[test]
fn every_file_of_the_repository_parses_to_its_snapshot() {
    let root = repo_root();
    let mut files = support::lus_files(&root.join("std"));
    files.extend(support::lus_files(&root.join("examples")));
    assert!(!files.is_empty(), "no .lus file under std/ or examples/");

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
fn every_ok_file_parses_to_the_snapshot_beside_it() {
    let dir = repo_root().join("compiler/tests/syntax/ok");
    let files = support::lus_files(&dir);
    assert!(!files.is_empty(), "no .lus file under {}", dir.display());
    for path in &files {
        if LATER.contains(&support::stem(path).as_str()) {
            continue;
        }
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
fn every_later_entry_names_an_ok_file() {
    let dir = repo_root().join("compiler/tests/syntax/ok");
    let names: Vec<String> = support::lus_files(&dir)
        .iter()
        .map(|path| support::stem(path))
        .collect();
    for entry in LATER {
        assert!(
            names.iter().any(|name| name == entry),
            "{entry} is in LATER and is no ok file"
        );
    }
}

#[test]
fn the_folders_the_suites_walk_are_all_there() {
    let root = repo_root();
    for folder in [
        "std",
        "examples",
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
