//! The text form of a diagnostic, with the source line and the carets.

use std::fmt::Write as _;

use crate::codes::{self, Code};
use crate::diagnostic::{Data, Diagnostic, Note};
use crate::source::{Position, SourceMap};
use crate::span::Loc;

/// The error as a reader sees it: the head line, the place, the source line
/// with carets under the span, one line for each data field, and the notes.
/// It ends with one newline and carries no colour.
pub fn render_text(diag: &Diagnostic, sources: &SourceMap) -> String {
    let start = sources.position(diag.loc.file, diag.loc.span.start);
    // The gutter is as wide as the line number of the place the error points at.
    let width = digits(start.line);
    let mut out = String::new();

    head(&mut out, diag.code, &diag.message);
    place(&mut out, sources, diag.loc, width);

    let line = sources.line_text(diag.loc.file, start.line);
    let bar = " ".repeat(width + 1);
    let _ = writeln!(out, "{bar}|");
    let _ = writeln!(out, "{:>width$} | {}", start.line, line);
    let (pad, carets) = caret_art(line, start, diag.loc.span.end);
    let _ = writeln!(out, "{bar}| {pad}{}", "^".repeat(carets));

    for (key, value) in &diag.data {
        let _ = writeln!(out, "{bar}= {key}: {}", render_data(value));
    }
    for note in &diag.notes {
        note_lines(&mut out, sources, note, width);
    }
    out
}

/// `error[LUS0001]: syntax error: found `;`, expected an expression`. With no
/// message the title ends the line.
fn head(out: &mut String, code: Code, message: &str) {
    let title = codes::title(code);
    if message.is_empty() {
        let _ = writeln!(out, "error[{code}]: {title}");
    } else {
        let _ = writeln!(out, "error[{code}]: {title}: {message}");
    }
}

/// `  --> examples/vec.lus:12:9`, indented so that the arrow sits under the
/// gutter.
fn place(out: &mut String, sources: &SourceMap, loc: Loc, width: usize) {
    let start = sources.position(loc.file, loc.span.start);
    let path = sources.path(loc.file);
    let _ = writeln!(
        out,
        "{}--> {path}:{}:{}",
        " ".repeat(width),
        start.line,
        start.column
    );
}

/// A note is one `note:` line and one `-->` line, with no source line.
fn note_lines(out: &mut String, sources: &SourceMap, note: &Note, width: usize) {
    let _ = writeln!(out, "note: {}", note.message);
    place(out, sources, note.loc, width);
}

/// What goes under the source line: the spaces that bring the carets to the
/// column, and how many carets to write. A tab in the source line is copied so
/// that the columns agree. A span that runs past this line stops at its end,
/// and a span that covers nothing gets one caret.
fn caret_art(line: &str, start: Position, end: u32) -> (String, usize) {
    // The column is 1-based and counts bytes, so this is the offset of the line.
    let line_start = start.offset.saturating_sub(start.column.saturating_sub(1));
    let begin = start.offset.saturating_sub(line_start) as usize;
    let end = end.saturating_sub(line_start) as usize;
    let mut pad = String::new();
    let mut carets = 0;
    for (at, letter) in line.char_indices() {
        if at < begin {
            pad.push(if letter == '\t' { '\t' } else { ' ' });
        } else if at < end {
            carets += 1;
        }
    }
    // The span may start past the text of the line, at a line end or at the
    // end of the file.
    let short = begin.saturating_sub(line.len());
    for _ in 0..short {
        pad.push(' ');
    }
    (pad, carets.max(1))
}

/// A data value on one line: a list is joined with `, `, and a map is
/// `key = value` pairs joined the same way.
fn render_data(value: &Data) -> String {
    match value {
        Data::Str(text) => text.clone(),
        Data::List(items) => items
            .iter()
            .map(render_data)
            .collect::<Vec<String>>()
            .join(", "),
        Data::Map(pairs) => pairs
            .iter()
            .map(|(key, value)| format!("{key} = {}", render_data(value)))
            .collect::<Vec<String>>()
            .join(", "),
    }
}

/// How many digits a line number takes.
fn digits(line: u32) -> usize {
    line.to_string().len()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::{FileId, Span};

    fn map(text: &str) -> (SourceMap, FileId) {
        let mut sources = SourceMap::new();
        let file = sources.add("a.lus".to_string(), text.to_string());
        (sources, file)
    }

    fn one(text: &str, span: Span) -> String {
        let (sources, file) = map(text);
        let diag = Diagnostic::new(codes::SYNTAX_ERROR, Loc::new(file, span), "here");
        render_text(&diag, &sources)
    }

    #[test]
    fn the_head_line_holds_the_code_the_title_and_the_message() {
        let out = one("ab\n", Span::new(0, 1));
        assert!(
            out.starts_with("error[LUS0001]: syntax error: here\n"),
            "{out}"
        );
    }

    #[test]
    fn an_empty_message_ends_the_head_line_at_the_title() {
        let (sources, file) = map("ab\n");
        let diag = Diagnostic::new(
            codes::NESTING_TOO_DEEP,
            Loc::new(file, Span::new(0, 1)),
            String::new(),
        );
        let out = render_text(&diag, &sources);
        assert!(
            out.starts_with("error[LUS0007]: nesting is too deep\n"),
            "{out}"
        );
    }

    #[test]
    fn the_output_ends_with_one_newline() {
        let out = one("ab\n", Span::new(0, 1));
        assert!(out.ends_with('\n'), "{out}");
        assert!(!out.ends_with("\n\n"), "{out}");
    }

    #[test]
    fn the_gutter_grows_with_the_line_number() {
        let text = "\n".repeat(120) + "abc\n";
        let out = one(&text, Span::new(121, 122));
        assert!(out.contains("\n   --> a.lus:121:2\n"), "{out}");
        assert!(out.contains("\n121 | abc\n    |  ^\n"), "{out}");
    }

    #[test]
    fn a_span_of_one_column_gets_one_caret() {
        let out = one("foo(;\n", Span::new(4, 5));
        assert!(out.contains("\n1 | foo(;\n  |     ^\n"), "{out}");
    }

    #[test]
    fn an_empty_span_gets_one_caret() {
        let out = one("foo(;\n", Span::empty(4));
        assert!(out.contains("\n1 | foo(;\n  |     ^\n"), "{out}");
    }

    #[test]
    fn a_span_over_several_lines_stops_at_the_end_of_its_first_line() {
        let out = one("ab\ncd\n", Span::new(1, 5));
        assert!(out.contains("\n1 | ab\n  |  ^\n"), "{out}");
    }

    #[test]
    fn a_tab_before_the_span_is_copied_into_the_caret_line() {
        let out = one("\t\tfoo\n", Span::new(2, 5));
        assert!(out.contains("\n1 | \t\tfoo\n  | \t\t^^^\n"), "{out}");
    }

    #[test]
    fn a_span_at_the_end_of_the_file_still_gets_a_caret() {
        let out = one("ab", Span::empty(2));
        assert!(out.contains("\n1 | ab\n  |   ^\n"), "{out}");
    }

    #[test]
    fn a_data_field_is_one_line_under_the_source() {
        let (sources, file) = map("foo(;\n");
        let diag = Diagnostic::new(codes::SYNTAX_ERROR, Loc::new(file, Span::new(4, 5)), "here")
            .with_data("found", Data::str("`;`"))
            .with_data(
                "expected",
                Data::List(vec![Data::str("an expression"), Data::str("`)`")]),
            );
        let out = render_text(&diag, &sources);
        assert!(out.contains("\n  = found: `;`\n"), "{out}");
        assert!(
            out.contains("\n  = expected: an expression, `)`\n"),
            "{out}"
        );
    }

    #[test]
    fn a_map_prints_its_pairs_with_an_equals_sign() {
        assert_eq!(
            render_data(&Data::Map(vec![
                ("x".to_string(), Data::str("0")),
                ("y".to_string(), Data::str("1")),
            ])),
            "x = 0, y = 1"
        );
    }

    #[test]
    fn a_note_is_a_message_line_and_a_place_line() {
        let (sources, file) = map("ab\ncd\n");
        let diag = Diagnostic::new(codes::SYNTAX_ERROR, Loc::new(file, Span::new(4, 5)), "here")
            .with_note(Loc::new(file, Span::new(0, 1)), "the block starts here");
        let out = render_text(&diag, &sources);
        assert!(
            out.ends_with("note: the block starts here\n --> a.lus:1:1\n"),
            "{out}"
        );
    }

    #[test]
    fn a_line_with_a_carriage_return_is_printed_without_it() {
        let out = one("ab\r\ncd\r\n", Span::new(0, 2));
        assert!(out.contains("\n1 | ab\n  | ^^\n"), "{out}");
    }
}
