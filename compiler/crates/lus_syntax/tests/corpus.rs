//! The parser of `lang.md` 2.1 on whole programs, on cuts of them, and
//! on made-up texts.
//!
//! The library is every `.lus` file under `std/` and `examples/`, and every
//! file of it has to parse with no diagnostic. The syntax fixtures that parse
//! are cut as well. No input may make the parser panic or loop for ever.

use std::fs;
use std::path::{Path, PathBuf};

use libtest_mimic::{Arguments, Trial};
use lus_diag::span::FileId;
use lus_syntax::intern::Interner;
use lus_syntax::lexer::lex;
use lus_syntax::parser::parse;
use lus_syntax::token::TokenKind;
use lus_testkit::repo_root;

/// Every `.lus` file of the library and of the examples, sorted by path.
fn library() -> Vec<PathBuf> {
    let root = repo_root();
    let mut files = lus_files(&root.join("std"));
    files.extend(lus_files(&root.join("examples")));
    files
}

/// Every `.lus` file under `folder`, at any depth, sorted by path. A folder
/// that is not there gives none.
fn lus_files(folder: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut folders = vec![folder.to_path_buf()];
    while let Some(folder) = folders.pop() {
        let Ok(entries) = fs::read_dir(&folder) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                folders.push(path);
            } else if path.extension().is_some_and(|kind| kind == "lus") {
                files.push(path);
            }
        }
    }
    files.sort();
    files
}

/// The name of a case: the path of its file from the root of the repository.
fn case_name(path: &Path) -> String {
    let root = repo_root();
    path.strip_prefix(&root)
        .unwrap_or(path)
        .to_string_lossy()
        .into_owned()
}

/// The text of a file.
fn read(path: &Path) -> String {
    fs::read_to_string(path).expect("a file of the repository is readable")
}

/// The library holds a file to parse.
fn the_library_is_not_empty() {
    assert!(
        !library().is_empty(),
        "no .lus file under std/ or examples/"
    );
}

/// One file of the library parses with no diagnostic, and has a statement.
fn parses_with_no_diagnostic(path: &Path) {
    let mut interner = Interner::new();
    let mut report = String::new();
    let text = read(path);
    let (ast, diags) = parse(FileId::new(0), &text, &mut interner);
    for diag in &diags {
        let before = text.get(..diag.loc.span.start as usize).unwrap_or("");
        let line = before.matches('\n').count() + 1;
        report.push_str(&format!(
            "\n  {}:{line}: {} {}",
            path.display(),
            diag.code,
            diag.message
        ));
    }
    if diags.is_empty() && ast.stmt_list(ast.top).is_empty() {
        report.push_str(&format!("\n  {} has no statement", path.display()));
    }
    assert!(report.is_empty(), "{report}");
}

/// The files whose every cut is parsed: the library and the syntax fixtures.
fn cut_files() -> Vec<PathBuf> {
    let mut files = library();
    files.extend(lus_files(&repo_root().join("compiler/tests/syntax")));
    files
}

/// There is a file to cut.
fn there_is_a_file_to_cut() {
    assert!(!cut_files().is_empty());
}

/// How many cuts of one file are parsed at most. Each parse reads the prefix
/// whole, so a cut at every token of a long file costs the square of its
/// length; an even spread of a fixed number reaches every part of it.
const CUTS: usize = 400;

/// Cuts of one file at the starts of its tokens, at most [`CUTS`] of them
/// spread evenly, each return.
fn every_cut_returns(path: &Path) {
    let mut interner = Interner::new();
    let text = read(path);
    let (tokens, _) = lex(FileId::new(0), &text);
    let step = tokens.len().div_ceil(CUTS).max(1);
    for token in tokens.iter().step_by(step) {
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

/// What a made-up text is built from besides the fixed spellings of
/// [`TokenKind::ALL`]: the words that used to be reserved, names, the marks
/// and other numbers, strings, a character that starts no token, a `>`, a
/// marker, and a few pairs that the grammar reads together.
const EXTRA: [&str; 26] = [
    ">",
    "tuple",
    "return",
    "decreases",
    "import",
    "axiom",
    "a",
    "vector",
    "T",
    "0",
    "1",
    "2",
    "1ab",
    "18446744073709551616",
    "\"text\"",
    "\"\\q\"",
    "\u{00a7}",
    "//~",
    ".Some",
    "x =",
    "std.array_list",
    "-1",
    ".pointer",
    "Pointer(",
    "-> (",
    "\n",
];

/// Every spelling a made-up text is built from.
fn spellings() -> Vec<&'static str> {
    let mut words: Vec<&'static str> = TokenKind::ALL
        .iter()
        .filter_map(|kind| kind.spelling())
        .collect();
    words.extend(EXTRA);
    words
}

fn made_up_texts_never_stop_the_parser() {
    let spellings = spellings();
    let mut interner = Interner::new();
    // A linear congruential generator from a fixed seed, so that the texts are
    // the same on every run and on every machine.
    let mut state: u64 = 0x4c55_5300;
    let mut next = move || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) as usize
    };
    for _ in 0..2_000 {
        let length = next() % 48;
        let mut source = String::new();
        for _ in 0..length {
            let spelling = spellings
                .get(next() % spellings.len())
                .copied()
                .unwrap_or("x");
            source.push_str(spelling);
            source.push(' ');
        }
        // It has to return, whatever it makes of the text.
        let (ast, _) = parse(FileId::new(0), &source, &mut interner);
        let _ = ast.stmt_list(ast.top).len();
    }
}

/// One test for each file of a corpus, named after the check and the file,
/// beside the checks over the whole corpus.
fn main() {
    let arguments = Arguments::from_args();
    let mut trials = vec![
        Trial::test("every_library_file_parses_with_no_diagnostic", || {
            the_library_is_not_empty();
            Ok(())
        }),
        Trial::test("every_cut_of_a_program_returns", || {
            there_is_a_file_to_cut();
            Ok(())
        }),
        Trial::test("made_up_texts_never_stop_the_parser", || {
            made_up_texts_never_stop_the_parser();
            Ok(())
        }),
    ];
    for path in library() {
        let name = format!(
            "every_library_file_parses_with_no_diagnostic::{}",
            case_name(&path)
        );
        trials.push(Trial::test(name, move || {
            parses_with_no_diagnostic(&path);
            Ok(())
        }));
    }
    for path in cut_files() {
        let name = format!("every_cut_of_a_program_returns::{}", case_name(&path));
        trials.push(Trial::test(name, move || {
            every_cut_returns(&path);
            Ok(())
        }));
    }
    libtest_mimic::run(&arguments, trials).exit();
}
