//! The text and JSON output of a diagnostic, against snapshot files.
//!
//! Write the files again with `LUS_BLESS=1` in the environment
//! (`lus_testkit`).

use std::path::PathBuf;

use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::source::SourceMap;
use lus_diag::span::{FileId, Loc, Span};
use lus_diag::{json::render_json, text::render_text};

/// The file a snapshot of this test lives in.
fn snapshot_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("snapshots")
        .join(name)
}

/// A source map with one file, under the path a run would print.
fn source(path: &str, text: &str) -> (SourceMap, FileId) {
    let mut sources = SourceMap::new();
    let file = sources.add(path.to_string(), text.to_string());
    (sources, file)
}

/// A file with an unclosed call, `foo(;` on line 12, inside a block that
/// opens on line 10.
fn vec_lus() -> (SourceMap, FileId) {
    let mut text = String::new();
    for line in 1..=9 {
        text.push_str(&format!("// line {line}\n"));
    }
    text.push_str("push = function (v: ArrayList) -> ArrayList {\n");
    text.push_str("    let x = 0;\n");
    text.push_str("    foo(;\n");
    text.push_str("}\n");
    source("std/array_list.lus", &text)
}

/// The offset of the first byte of a 1-based line.
fn line_start(text: &str, line: u32) -> u32 {
    let mut at = 0u32;
    for (number, content) in text.lines().enumerate() {
        if number as u32 + 1 == line {
            return at;
        }
        at += content.len() as u32 + 1;
    }
    at
}

#[test]
fn the_text_output_matches_the_example() {
    let (sources, file) = vec_lus();
    let text = sources.text(file).to_string();
    // The `;` sits at column 9 of line 12.
    let semi = line_start(&text, 12) + 8;
    let diag = Diagnostic::new(
        codes::SYNTAX_ERROR,
        Loc::new(file, Span::new(semi, semi + 1)),
        "found `;`, expected an expression",
    )
    .with_data("found", Data::str("`;`"))
    .with_data("expected", Data::str("an expression"))
    .with_note(
        Loc::new(file, Span::empty(line_start(&text, 10))),
        "the block starts here",
    );
    let expected = concat!(
        "error[LUS0001]: syntax error: found `;`, expected an expression\n",
        "  --> std/array_list.lus:12:9\n",
        "   |\n",
        "12 |     foo(;\n",
        "   |         ^\n",
        "   = found: `;`\n",
        "   = expected: an expression\n",
        "note: the block starts here\n",
        "  --> std/array_list.lus:10:1\n",
    );
    assert_eq!(render_text(&diag, &sources), expected);
    lus_testkit::snapshot(&snapshot_path("text_example.txt"), expected);
}

#[test]
fn a_span_of_one_column() {
    let (sources, file) = source("std/one.lus", "let x = 1;\nlet y = 2;\n");
    let diag = Diagnostic::new(
        codes::CHARACTER_STARTS_NO_TOKEN,
        Loc::new(file, Span::new(4, 5)),
        "found `x`",
    );
    lus_testkit::snapshot(
        &snapshot_path("text_one_column_span.txt"),
        &render_text(&diag, &sources),
    );
}

#[test]
fn a_span_that_goes_on_to_later_lines() {
    let (sources, file) = source(
        "std/many.lus",
        "first = function () -> Natural {\n    body;\n}\n",
    );
    // From `function` on line 1 to the closing brace on line 3.
    let diag = Diagnostic::new(
        codes::SYNTAX_ERROR,
        Loc::new(file, Span::new(8, 41)),
        "found end of file, expected `;`",
    );
    lus_testkit::snapshot(
        &snapshot_path("text_multi_line_span.txt"),
        &render_text(&diag, &sources),
    );
}

#[test]
fn a_span_that_covers_nothing() {
    let (sources, file) = source("std/empty.lus", "let x = 1\n");
    // The `;` that is missing, at the end of the line.
    let diag = Diagnostic::new(
        codes::SYNTAX_ERROR,
        Loc::new(file, Span::empty(9)),
        "found end of file, expected `;`",
    );
    lus_testkit::snapshot(
        &snapshot_path("text_empty_span.txt"),
        &render_text(&diag, &sources),
    );
}

#[test]
fn a_tab_before_the_span() {
    let (sources, file) = source("std/tab.lus", "fn = {\n\t\tfoo(;\n}\n");
    // The `;` after two tabs, so the caret line carries the same two tabs.
    let diag = Diagnostic::new(
        codes::SYNTAX_ERROR,
        Loc::new(file, Span::new(13, 14)),
        "found `;`, expected an expression",
    );
    lus_testkit::snapshot(
        &snapshot_path("text_tab_before_span.txt"),
        &render_text(&diag, &sources),
    );
}

#[test]
fn two_data_fields_of_every_shape() {
    let (sources, file) = source("std/data.lus", "loop go (i = 0) unbounded {\n}\n");
    let diag = Diagnostic::new(
        codes::ARITHMETIC_HOLE_FAILS,
        Loc::new(file, Span::new(5, 7)),
        "the measure does not go down",
    )
    .with_data(
        "hypotheses",
        Data::List(vec![Data::str("nonempty"), Data::str("upper_ok")]),
    )
    .with_data(
        "counterexample",
        Data::Map(vec![
            ("natural(lower)".to_string(), Data::str("0")),
            ("natural(upper)".to_string(), Data::str("1")),
        ]),
    );
    lus_testkit::snapshot(
        &snapshot_path("text_two_data_fields.txt"),
        &render_text(&diag, &sources),
    );
}

#[test]
fn a_diagnostic_with_notes() {
    let (sources, file) = source("std/note.lus", "x = 1;\ny = 2;\nx = 3;\n");
    let diag = Diagnostic::new(
        codes::NAME_DEFINED_TWICE,
        Loc::new(file, Span::new(14, 20)),
        String::new(),
    )
    .with_note(Loc::new(file, Span::new(0, 6)), "the first definition")
    .with_note(
        Loc::new(file, Span::new(7, 13)),
        "another name between the two",
    );
    lus_testkit::snapshot(
        &snapshot_path("text_note.txt"),
        &render_text(&diag, &sources),
    );
}

#[test]
fn the_json_output_holds_every_field() {
    let (sources, file) = vec_lus();
    let text = sources.text(file).to_string();
    let semi = line_start(&text, 12) + 8;
    let diag = Diagnostic::new(
        codes::SYNTAX_ERROR,
        Loc::new(file, Span::new(semi, semi + 1)),
        "found `;`, expected an expression",
    )
    .with_data("found", Data::str("`;`"))
    .with_data(
        "expected",
        Data::List(vec![Data::str("an expression"), Data::str("`)`")]),
    )
    .with_data(
        "counterexample",
        Data::Map(vec![("natural(mid)".to_string(), Data::str("0"))]),
    )
    .with_note(
        Loc::new(file, Span::empty(line_start(&text, 10))),
        "the block starts here",
    );
    let out = render_json(&diag, &sources);
    lus_testkit::snapshot(&snapshot_path("json_all_fields.json"), &out);

    let value: serde_json::Value = serde_json::from_str(&out).expect("the output is JSON");
    assert_eq!(value["code"], "LUS0001");
    assert_eq!(value["error"], "syntax error");
    assert_eq!(value["file"], "std/array_list.lus");
    assert_eq!(value["start"]["line"], 12);
    assert_eq!(value["start"]["column"], 9);
    assert_eq!(value["start"]["offset"], semi);
    assert_eq!(value["end"]["line"], 12);
    assert_eq!(value["end"]["column"], 10);
    assert_eq!(value["end"]["offset"], semi + 1);
    assert_eq!(value["message"], "found `;`, expected an expression");
    assert_eq!(value["data"]["found"], "`;`");
    assert_eq!(value["data"]["expected"][0], "an expression");
    assert_eq!(value["data"]["expected"][1], "`)`");
    assert_eq!(value["data"]["counterexample"]["natural(mid)"], "0");
    assert_eq!(value["notes"][0]["file"], "std/array_list.lus");
    assert_eq!(value["notes"][0]["start"]["line"], 10);
    assert_eq!(value["notes"][0]["start"]["column"], 1);
    assert_eq!(value["notes"][0]["end"]["line"], 10);
    assert_eq!(value["notes"][0]["message"], "the block starts here");
}

#[test]
fn the_json_output_escapes_what_a_message_may_hold() {
    let (sources, file) = source("std/escape.lus", "x = \"a\";\n");
    let message = "a \" and a \\ and a \n and é and ✓";
    let diag = Diagnostic::new(
        codes::UNKNOWN_ESCAPE,
        Loc::new(file, Span::new(4, 7)),
        message,
    )
    .with_data("found", Data::str("`\\q`"))
    .with_data("note", Data::str("tab\there"));
    let out = render_json(&diag, &sources);
    lus_testkit::snapshot(&snapshot_path("json_escapes.json"), &out);

    assert!(!out.contains('\n'), "{out}");
    let value: serde_json::Value = serde_json::from_str(&out).expect("the output is JSON");
    assert_eq!(value["message"], message);
    assert_eq!(value["error"], "an unknown escape in a string");
    assert_eq!(value["data"]["found"], "`\\q`");
    assert_eq!(value["data"]["note"], "tab\there");
}

#[test]
fn the_json_of_a_bare_diagnostic_has_the_empty_shapes() {
    let (sources, file) = source("std/bare.lus", "x\n");
    let diag = Diagnostic::new(
        codes::NESTING_TOO_DEEP,
        Loc::new(file, Span::new(0, 1)),
        String::new(),
    );
    let out = render_json(&diag, &sources);
    lus_testkit::snapshot(&snapshot_path("json_bare.json"), &out);

    let value: serde_json::Value = serde_json::from_str(&out).expect("the output is JSON");
    assert_eq!(value["message"], "");
    assert!(
        value["data"]
            .as_object()
            .is_some_and(|data| data.is_empty())
    );
    assert!(
        value["notes"]
            .as_array()
            .is_some_and(|notes| notes.is_empty())
    );
}
