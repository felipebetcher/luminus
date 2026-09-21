//! The parser on the files of the repository, and on every cut of two of them.
//!
//! The first test is what says whether the decisions P1 to P13 hold on real
//! programs. The second is the rule that no input may make the parser panic or
//! loop for ever, on the inputs a truncated file gives.

use std::fs;
use std::path::{Path, PathBuf};

use lus_diag::span::FileId;
use lus_syntax::intern::Interner;
use lus_syntax::lexer::lex;
use lus_syntax::parser::parse;
use lus_testkit::repo_root;

/// Every `.lus` file of `examples/` and `comparison/`, sorted by path.
fn corpus() -> Vec<PathBuf> {
    let root = repo_root();
    let mut files = Vec::new();
    for folder in ["examples", "comparison"] {
        let entries = fs::read_dir(root.join(folder)).expect("the folder is in the repository");
        for entry in entries.flatten() {
            let path = entry.path();
            if path.extension().is_some_and(|kind| kind == "lus") {
                files.push(path);
            }
        }
    }
    files.sort();
    assert!(files.len() >= 11, "found {} files", files.len());
    files
}

/// The text of a file of the corpus.
fn read(path: &Path) -> String {
    fs::read_to_string(path).expect("a file of the repository is readable")
}

#[test]
fn every_library_file_parses_with_no_diagnostic() {
    let mut interner = Interner::new();
    for path in corpus() {
        let text = read(&path);
        let (ast, diags) = parse(FileId::new(0), &text, &mut interner);
        let mut report = String::new();
        for diag in &diags {
            let line = text
                .get(..diag.loc.span.start as usize)
                .map_or(0, |before| before.lines().count());
            report.push_str(&format!(
                "\n  {}:{line}: {} {}",
                path.display(),
                diag.code,
                diag.message
            ));
        }
        assert!(report.is_empty(), "{}", report);
        assert!(
            !ast.stmt_list(ast.top).is_empty(),
            "{} has no statement",
            path.display()
        );
    }
}

#[test]
fn every_cut_of_a_library_file_returns() {
    let mut interner = Interner::new();
    // Three files: a library of declarations and lemmas, a program with blocks,
    // loops and bindings, and the longest file of the repository.
    for name in [
        "examples/vec.lus",
        "comparison/binary_search.lus",
        "examples/prelude.lus",
    ] {
        let path = repo_root().join(name);
        let text = read(&path);
        let (tokens, _) = lex(FileId::new(0), &text);
        for token in tokens {
            let cut = token.span.start as usize;
            let Some(prefix) = text.get(..cut) else {
                continue;
            };
            // It has to return, and it may say anything it likes about a file
            // that stops in the middle.
            let (ast, _) = parse(FileId::new(0), prefix, &mut interner);
            let _ = ast.stmt_list(ast.top).len();
        }
    }
}

/// The spellings a made-up text is built from: every token of the language, a
/// name, two numbers, a string, a character that starts no token and a marker.
const SPELLINGS: [&str; 41] = [
    "(",
    ")",
    "{",
    "}",
    ",",
    ":",
    ";",
    ".",
    "=",
    "==",
    "->",
    "=>",
    "*",
    "<",
    "+",
    "-",
    "/",
    "Type",
    "type",
    "function",
    "tuple",
    "match",
    "as",
    "return",
    "else",
    "loop",
    "decreases",
    "unbounded",
    "import",
    "pub",
    "extern",
    "axiom",
    "_",
    "a",
    "vector",
    "1",
    "2",
    "18446744073709551616",
    "\"text\"",
    "\u{00a7}",
    "//~",
];

#[test]
fn made_up_texts_never_stop_the_parser() {
    let mut interner = Interner::new();
    // A linear congruential generator, so that the texts are the same on every
    // run and on every machine.
    let mut state: u64 = 0x2545_f491_4f6c_dd1d;
    let mut next = move || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) as usize
    };
    for _ in 0..2_000 {
        let length = next() % 40;
        let mut source = String::new();
        for _ in 0..length {
            let spelling = SPELLINGS[next() % SPELLINGS.len()];
            source.push_str(spelling);
            source.push(' ');
        }
        // It has to return, whatever it makes of the text.
        let (ast, _) = parse(FileId::new(0), &source, &mut interner);
        let _ = ast.stmt_list(ast.top).len();
    }
}
