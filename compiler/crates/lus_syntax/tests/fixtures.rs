//! The parser on the syntax fixtures of the grammar of `lang.md` 2.1: every
//! file under `ok/` parses with no diagnostic, and every file under `fail/`
//! gives exactly the errors its `//~ ERROR` markers name, on their lines,
//! with the message a marker writes after its code.

use std::fs;
use std::path::{Path, PathBuf};

use lus_diag::diagnostic::Diagnostic;
use lus_diag::span::FileId;
use lus_syntax::intern::Interner;
use lus_syntax::parser::parse;
use lus_testkit::repo_root;

/// The fixtures skipped until they are written in the grammar of `lang.md`
/// 2.1, by the name of their file without `.lus`. Each is still spelled
/// the old way.
const LATER: &[&str] = &[
    "block",                     // F1
    "function",                  // F1
    "function_type",             // F1
    "import",                    // F1
    "import_after_a_definition", // F1
    "lambda",                    // F1
    "loop",                      // F1
    "loop_unbounded",            // F1
    "loop_without_ends",         // F1
    "match",                     // F1
    "match_motive",              // F1
    "p10_lists",                 // F1
    "p1_block_statements",       // F1
    "p1_top_statements",         // F1
    "p3_nested_function_body",   // F1
    "p4_marks",                  // F1
    "p5_by_name",                // F1
    "p6_parentheses",            // F1
    "p9_patterns",               // F1
    "path_in_a_match_pattern",   // F1
    "primary",                   // F1
    "tuple_type",                // F1
    "type_def",                  // F1
    "type_def_no_params",        // F1
];

/// The folder the fixtures are in.
fn fixtures() -> PathBuf {
    repo_root().join("compiler/tests/syntax")
}

/// Every `.lus` file of one folder of the fixtures that is not [`LATER`],
/// sorted by path.
fn files(folder: &str) -> Vec<PathBuf> {
    every_file(folder)
        .into_iter()
        .filter(|path| !LATER.contains(&stem(path)))
        .collect()
}

/// The name of a fixture: its file name without `.lus`.
fn stem(path: &Path) -> &str {
    path.file_stem()
        .and_then(|name| name.to_str())
        .unwrap_or("")
}

/// Every `.lus` file of one folder of the fixtures, sorted by path.
fn every_file(folder: &str) -> Vec<PathBuf> {
    let Ok(entries) = fs::read_dir(fixtures().join(folder)) else {
        return Vec::new();
    };
    let mut files: Vec<PathBuf> = entries
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|kind| kind == "lus"))
        .collect();
    files.sort();
    files
}

/// The text of a fixture.
fn read(path: &Path) -> String {
    fs::read_to_string(path).expect("a fixture is readable")
}

/// Parses a text and gives its diagnostics.
fn diagnostics(text: &str) -> Vec<Diagnostic> {
    let mut interner = Interner::new();
    parse(FileId::new(0), text, &mut interner).1
}

/// The 1-based line a diagnostic starts on.
fn line_of(text: &str, diag: &Diagnostic) -> u32 {
    let before = text.get(..diag.loc.span.start as usize).unwrap_or("");
    let lines = before.matches('\n').count() + 1;
    u32::try_from(lines).unwrap_or(u32::MAX)
}

/// One `//~ ERROR` marker: the line it points at, the code, and the message
/// written after the code, when there is one.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Marker {
    line: u32,
    code: String,
    message: Option<String>,
}

/// The markers of a fixture. Each `^` after `//~` moves a marker one line up.
fn markers(text: &str) -> Vec<Marker> {
    let mut found = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let Some(at) = line.find("//~") else {
            continue;
        };
        let rest = &line[at + 3..];
        let ups = rest.chars().take_while(|c| *c == '^').count();
        let Some(rest) = rest[ups..].trim_start().strip_prefix("ERROR ") else {
            continue;
        };
        let rest = rest.trim();
        let (code, message) = match rest.split_once(' ') {
            Some((code, message)) => (code, Some(message.trim().to_string())),
            None => (rest, None),
        };
        let number = u32::try_from(index + 1).unwrap_or(u32::MAX);
        let ups = u32::try_from(ups).unwrap_or(u32::MAX);
        found.push(Marker {
            line: number.saturating_sub(ups).max(1),
            code: code.to_string(),
            message,
        });
    }
    found.sort();
    found
}

#[test]
fn every_ok_fixture_parses_with_no_diagnostic() {
    let files = files("ok");
    let mut report = String::new();
    for path in &files {
        let text = read(path);
        for diag in diagnostics(&text) {
            let line = line_of(&text, &diag);
            report.push_str(&format!(
                "\n  {}:{line}: {} {}",
                path.display(),
                diag.code,
                diag.message
            ));
        }
    }
    assert!(report.is_empty(), "{report}");
}

#[test]
fn every_fail_fixture_gives_the_errors_of_its_markers() {
    let files = files("fail");
    let mut report = String::new();
    for path in &files {
        let text = read(path);
        let expected = markers(&text);
        assert!(!expected.is_empty(), "{} has no marker", path.display());
        let diags = diagnostics(&text);
        let mut got: Vec<(u32, String)> = diags
            .iter()
            .map(|diag| (line_of(&text, diag), diag.code.to_string()))
            .collect();
        got.sort();
        let want: Vec<(u32, String)> = expected
            .iter()
            .map(|marker| (marker.line, marker.code.clone()))
            .collect();
        if got != want {
            report.push_str(&format!(
                "\n  {}: expected {want:?}, got {:?}",
                path.display(),
                diags
                    .iter()
                    .map(|diag| (line_of(&text, diag), diag.code.to_string(), &diag.message))
                    .collect::<Vec<_>>()
            ));
            continue;
        }
        for marker in &expected {
            let Some(message) = &marker.message else {
                continue;
            };
            let matched = diags.iter().any(|diag| {
                line_of(&text, diag) == marker.line
                    && diag.code.to_string() == marker.code
                    && diag.message == *message
            });
            if !matched {
                report.push_str(&format!(
                    "\n  {}:{}: no {} says {message:?}",
                    path.display(),
                    marker.line,
                    marker.code
                ));
            }
        }
    }
    assert!(report.is_empty(), "{report}");
}

#[test]
fn the_fixtures_are_there() {
    // The two tests above pass on an empty folder, so this one says that they
    // read something.
    assert!(files("ok").len() >= 16, "{}", fixtures().display());
    assert!(files("fail").len() >= 14, "{}", fixtures().display());
}

#[test]
fn every_later_entry_names_a_fixture() {
    let mut names: Vec<String> = every_file("ok")
        .into_iter()
        .chain(every_file("fail"))
        .map(|path| stem(&path).to_string())
        .collect();
    names.sort();
    for entry in LATER {
        assert!(
            names.iter().any(|name| name == entry),
            "{entry} is in LATER and is no fixture"
        );
    }
}

#[test]
fn a_marker_gives_its_line_its_code_and_its_message() {
    let text = "a;\nb; //~ ERROR LUS0001 found `b`\n//~^^ ERROR LUS0005\n";
    assert_eq!(
        markers(text),
        vec![
            Marker {
                line: 1,
                code: "LUS0005".to_string(),
                message: None,
            },
            Marker {
                line: 2,
                code: "LUS0001".to_string(),
                message: Some("found `b`".to_string()),
            },
        ]
    );
}
