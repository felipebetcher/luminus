//! The text form of a diagnostic, with the source line and the carets.

use std::fmt::Write as _;

use crate::codes::{self, Code};
use crate::diagnostic::{Data, Diagnostic, Edit, Note, Severity};
use crate::source::{Position, SourceMap};
use crate::span::Loc;

/// The error as a reader sees it: the head line, the place, the source line
/// with carets under the span, one line for each data field, one for each
/// edit of its fix, and the notes. It ends with one newline and carries no
/// colour.
pub fn render_text(diag: &Diagnostic, sources: &SourceMap) -> String {
    let start = sources.position(diag.loc.file, diag.loc.span.start);
    // The gutter is as wide as the line number of the place the error points at.
    let width = digits(start.line);
    let mut out = String::new();

    head(&mut out, diag.severity, diag.code, &diag.message);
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
    for edit in &diag.edits {
        let _ = writeln!(out, "{bar}= edit: {}", edit_line(sources, edit));
    }
    for note in &diag.notes {
        note_lines(&mut out, sources, note, width);
    }
    out
}

/// `error[LUS0001]: syntax error: found `;`, expected an expression`, or
/// `warning[LUS2046]: ...`. With no message the title ends the line.
fn head(out: &mut String, severity: Severity, code: Code, message: &str) {
    let title = codes::title(code);
    let kind = match severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
    };
    if message.is_empty() {
        let _ = writeln!(out, "{kind}[{code}]: {title}");
    } else {
        let _ = writeln!(out, "{kind}[{code}]: {title}: {message}");
    }
}

/// `  --> std/array_list.lus:12:9`, indented so that the arrow sits under the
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

/// `std/memory.lus:12:30: insert ` = _``: where the edit stands, and
/// whether it inserts, deletes or replaces, with the text it takes and the
/// text it gives. A line break in either is written `\n`, so the edit stays
/// on one line.
fn edit_line(sources: &SourceMap, edit: &Edit) -> String {
    let start = sources.position(edit.loc.file, edit.loc.span.start);
    let place = format!(
        "{}:{}:{}",
        sources.path(edit.loc.file),
        start.line,
        start.column
    );
    let old = sources
        .text(edit.loc.file)
        .get(edit.loc.span.range())
        .unwrap_or_default()
        .replace('\n', "\\n");
    let new = edit.replacement.replace('\n', "\\n");
    match (old.is_empty(), new.is_empty()) {
        (true, _) => format!("{place}: insert `{new}`"),
        (false, true) => format!("{place}: delete `{old}`"),
        (false, false) => format!("{place}: replace `{old}` with `{new}`"),
    }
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
    fn a_span_at_the_end_of_the_file_still_gets_a_caret() {
        let out = one("ab", Span::empty(2));
        assert!(out.contains("\n1 | ab\n  |   ^\n"), "{out}");
    }

    #[test]
    fn an_edit_says_what_it_inserts_deletes_or_replaces() {
        let (sources, file) = map("f(a, n = 0)\n");
        let at = |start, end| Loc::new(file, Span::new(start, end));
        let diag = Diagnostic::new(codes::SYNTAX_ERROR, at(5, 10), "here")
            .with_edit(at(3, 10), "")
            .with_edit(at(1, 1), "x")
            .with_edit(at(2, 3), "b");
        let out = render_text(&diag, &sources);
        assert!(
            out.contains("= edit: a.lus:1:4: delete `, n = 0`\n"),
            "{out}"
        );
        assert!(out.contains("= edit: a.lus:1:2: insert `x`\n"), "{out}");
        assert!(
            out.contains("= edit: a.lus:1:3: replace `a` with `b`\n"),
            "{out}"
        );
    }

    #[test]
    fn a_line_with_a_carriage_return_is_printed_without_it() {
        let out = one("ab\r\ncd\r\n", Span::new(0, 2));
        assert!(out.contains("\n1 | ab\n  | ^^\n"), "{out}");
    }
}
