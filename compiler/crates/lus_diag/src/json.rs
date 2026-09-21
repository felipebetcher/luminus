//! The JSON form of a diagnostic, one object on one line.

use std::fmt::Write as _;

use crate::codes;
use crate::diagnostic::{Data, Diagnostic, Note};
use crate::source::{Position, SourceMap};
use crate::span::Loc;

/// The error as one JSON object on one line, with the fields of `lang.md`
/// section 10 in their order. The writer is by hand, so the compiler takes no
/// dependency to report an error.
pub fn render_json(diag: &Diagnostic, sources: &SourceMap) -> String {
    let mut out = String::new();
    out.push('{');
    field(&mut out, "code", &quoted(&diag.code.to_string()), true);
    field(&mut out, "error", &quoted(codes::title(diag.code)), false);
    place(&mut out, sources, diag.loc, false);
    field(&mut out, "message", &quoted(&diag.message), false);
    field(&mut out, "data", &data_object(&diag.data), false);
    field(&mut out, "notes", &notes(sources, &diag.notes), false);
    out.push('}');
    out
}

/// `"file"`, `"start"` and `"end"`: where the error is.
fn place(out: &mut String, sources: &SourceMap, loc: Loc, first: bool) {
    let start = sources.position(loc.file, loc.span.start);
    let end = sources.position(loc.file, loc.span.end);
    field(out, "file", &quoted(sources.path(loc.file)), first);
    field(out, "start", &position(start), false);
    field(out, "end", &position(end), false);
}

/// One `"key": value` pair, with the comma that comes before it.
fn field(out: &mut String, key: &str, value: &str, first: bool) {
    if !first {
        out.push_str(", ");
    }
    let _ = write!(out, "{}: {value}", quoted(key));
}

/// A position as `{"line": 1, "column": 1, "offset": 0}`.
fn position(at: Position) -> String {
    format!(
        "{{\"line\": {}, \"column\": {}, \"offset\": {}}}",
        at.line, at.column, at.offset
    )
}

/// The data fields as an object, in the order they were added.
fn data_object(data: &[(&'static str, Data)]) -> String {
    let mut out = String::new();
    out.push('{');
    for (at, (key, value)) in data.iter().enumerate() {
        field(&mut out, key, &data_value(value), at == 0);
    }
    out.push('}');
    out
}

/// A data value: text as a string, a list as an array, a map as an object.
fn data_value(value: &Data) -> String {
    match value {
        Data::Str(text) => quoted(text),
        Data::List(items) => {
            let mut out = String::new();
            out.push('[');
            for (at, item) in items.iter().enumerate() {
                if at > 0 {
                    out.push_str(", ");
                }
                out.push_str(&data_value(item));
            }
            out.push(']');
            out
        }
        Data::Map(pairs) => {
            let mut out = String::new();
            out.push('{');
            for (at, (key, item)) in pairs.iter().enumerate() {
                field(&mut out, key, &data_value(item), at == 0);
            }
            out.push('}');
            out
        }
    }
}

/// The notes as an array, each with its own place and message.
fn notes(sources: &SourceMap, notes: &[Note]) -> String {
    let mut out = String::new();
    out.push('[');
    for (at, note) in notes.iter().enumerate() {
        if at > 0 {
            out.push_str(", ");
        }
        out.push('{');
        place(&mut out, sources, note.loc, true);
        field(&mut out, "message", &quoted(&note.message), false);
        out.push('}');
    }
    out.push(']');
    out
}

/// A JSON string. It escapes `"`, `\` and the control characters, and leaves
/// every other UTF-8 character as it is. It is public so that what a command
/// writes beside the errors, such as the object of a module that was not
/// checked, is escaped the same way.
pub fn quoted(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for letter in text.chars() {
        match letter {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            control if control < ' ' => {
                let _ = write!(out, "\\u{:04x}", control as u32);
            }
            other => out.push(other),
        }
    }
    out.push('"');
    out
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

    #[test]
    fn a_string_escapes_what_json_asks_for() {
        assert_eq!(quoted("a\"b"), "\"a\\\"b\"");
        assert_eq!(quoted("a\\b"), "\"a\\\\b\"");
        assert_eq!(quoted("a\nb"), "\"a\\u000ab\"");
        assert_eq!(quoted("a\tb"), "\"a\\u0009b\"");
        assert_eq!(quoted("héllo ✓"), "\"héllo ✓\"");
    }

    #[test]
    fn the_object_is_one_line() {
        let (sources, file) = map("foo(;\n");
        let diag = Diagnostic::new(codes::SYNTAX_ERROR, Loc::new(file, Span::new(4, 5)), "a\nb")
            .with_note(Loc::new(file, Span::new(0, 3)), "here");
        let out = render_json(&diag, &sources);
        assert!(!out.contains('\n'), "{out}");
    }

    #[test]
    fn the_fields_come_in_the_order_of_lang_md() {
        let (sources, file) = map("foo(;\n");
        let diag = Diagnostic::new(codes::SYNTAX_ERROR, Loc::new(file, Span::new(4, 5)), "x");
        let out = render_json(&diag, &sources);
        let order = [
            "\"code\"",
            "\"error\"",
            "\"file\"",
            "\"start\"",
            "\"end\"",
            "\"message\"",
            "\"data\"",
            "\"notes\"",
        ];
        let mut at = 0;
        for key in order {
            let found = out[at..]
                .find(key)
                .unwrap_or_else(|| panic!("{key} is missing or out of order in {out}"));
            at += found + key.len();
        }
    }

    #[test]
    fn a_position_holds_line_column_and_offset_in_that_order() {
        assert_eq!(
            position(Position {
                line: 12,
                column: 9,
                offset: 40
            }),
            "{\"line\": 12, \"column\": 9, \"offset\": 40}"
        );
    }

    #[test]
    fn no_data_and_no_note_are_still_written() {
        let (sources, file) = map("ab\n");
        let diag = Diagnostic::new(codes::SYNTAX_ERROR, Loc::new(file, Span::new(0, 1)), "x");
        let out = render_json(&diag, &sources);
        assert!(out.contains("\"data\": {}"), "{out}");
        assert!(out.ends_with("\"notes\": []}"), "{out}");
    }

    #[test]
    fn a_list_is_an_array_and_a_map_is_an_object() {
        assert_eq!(
            data_value(&Data::List(vec![Data::str("a"), Data::str("b")])),
            "[\"a\", \"b\"]"
        );
        assert_eq!(
            data_value(&Data::Map(vec![
                ("x".to_string(), Data::str("0")),
                ("y".to_string(), Data::str("1")),
            ])),
            "{\"x\": \"0\", \"y\": \"1\"}"
        );
    }
}
