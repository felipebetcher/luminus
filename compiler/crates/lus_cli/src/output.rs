//! What the command prints: the diagnostics in one of the two forms, the
//! what was not checked, the count at the end of a text run, and the
//! one line a file that cannot be read gives.

use std::io::Write;

use lus_diag::diagnostic::Diagnostic;
use lus_diag::json::{quoted, render_json};
use lus_diag::source::SourceMap;
use lus_diag::text::render_text;
use lus_elab::ReportedHole;

use crate::args::Format;

/// Writes the diagnostics in order. The text form puts one empty line between
/// two errors; the JSON form puts one object on each line. A stream that
/// cannot be written to does not stop the run.
pub(crate) fn write_diagnostics(
    out: &mut dyn Write,
    diags: &[Diagnostic],
    sources: &SourceMap,
    format: Format,
) {
    for (at, diag) in diags.iter().enumerate() {
        match format {
            Format::Text => {
                if at > 0 {
                    let _ = writeln!(out);
                }
                // The text form already ends with one newline.
                let _ = write!(out, "{}", render_text(diag, sources));
            }
            // The JSON form is one line without its end, so the command adds it.
            Format::Json => {
                let _ = writeln!(out, "{}", render_json(diag, sources));
            }
        }
    }
}

/// One thing a run did not check: a module, or one definition of a module
/// that was checked (`lang.md` section 10).
pub(crate) struct NotChecked {
    /// The module, or `MODULE.NAME` for a definition.
    pub(crate) what: String,
    /// The module it imports, or the name it mentions, that is the reason.
    pub(crate) because: String,
    /// True for a definition, which mentions a name; a module imports one.
    pub(crate) mentions: bool,
}

/// Writes one line for each thing that was not checked, in module order,
/// after the errors and on standard output, where what a command makes goes
/// (m2.md B6). What was not checked is no error of its own: the error that
/// stopped it was reported already.
pub(crate) fn write_not_checked(out: &mut dyn Write, what: &[NotChecked]) {
    for entry in what {
        if entry.mentions {
            let _ = writeln!(
                out,
                "not checked: {} (mentions {})",
                entry.what, entry.because
            );
        } else if entry.what == entry.because {
            // A file that imports itself names itself as the reason, and
            // `imports main` for `main` reads as if there were two of them.
            let _ = writeln!(out, "not checked: {} (imports itself)", entry.what);
        } else {
            let _ = writeln!(
                out,
                "not checked: {} (imports {})",
                entry.what, entry.because
            );
        }
    }
}

/// Writes one JSON object for each thing that was not checked, after the
/// errors and on a line of its own.
pub(crate) fn write_not_checked_json(out: &mut dyn Write, what: &[NotChecked]) {
    for entry in what {
        let _ = writeln!(
            out,
            "{{\"not_checked\": {}, \"because\": {}}}",
            quoted(&entry.what),
            quoted(&entry.because)
        );
    }
}

/// Writes one `open hole: FILE:LINE:COL GOAL` line for each hole the run left
/// open, after the diagnostics and before the count (m2c.md C1). It goes to
/// standard error and the status is not affected: with `LUS_OPEN_HOLES=1` an
/// open hole is a note and no error.
pub(crate) fn write_open_holes(err: &mut dyn Write, holes: &[ReportedHole], sources: &SourceMap) {
    for hole in holes {
        let at = sources.position(hole.loc.file, hole.loc.span.start);
        let path = sources.path(hole.loc.file);
        let _ = writeln!(
            err,
            "open hole: {path}:{}:{} {}",
            at.line, at.column, hole.goal
        );
    }
}

/// Writes `1 error` or `N errors`, the last line of a text run that found
/// any. A run with no error writes nothing.
pub(crate) fn write_count(err: &mut dyn Write, count: usize) {
    match count {
        0 => {}
        1 => {
            let _ = writeln!(err, "1 error");
        }
        _ => {
            let _ = writeln!(err, "{count} errors");
        }
    }
}

/// Writes `lus: PATH: REASON`, the one line a file that cannot be read, that
/// is not UTF-8, or that is too large gives.
pub(crate) fn io_error(err: &mut dyn Write, path: &str, reason: &str) {
    let _ = writeln!(err, "lus: {path}: {reason}");
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use lus_diag::codes;
    use lus_diag::diagnostic::Data;
    use lus_diag::span::{Loc, Span};

    use super::*;

    /// A source map with one file, and the two errors the tests print.
    fn made_by_hand() -> (SourceMap, Vec<Diagnostic>) {
        let mut sources = SourceMap::new();
        let text = "pub double = function (* x: u64) -> u64 {\n    foo(;\n};\n";
        let file = sources.add("examples/vec.lus".to_string(), text.to_string());
        let block = Loc::new(file, Span::new(40, 41));
        let diags = vec![
            Diagnostic::new(
                codes::SYNTAX_ERROR,
                Loc::new(file, Span::new(50, 51)),
                "found `;`, expected an expression",
            )
            .with_data("found", Data::str("`;`"))
            .with_data(
                "expected",
                Data::List(vec![Data::str("an expression"), Data::str("`)`")]),
            )
            .with_note(block, "the block starts here"),
            Diagnostic::new(
                codes::STRING_NOT_CLOSED,
                Loc::new(file, Span::new(46, 49)),
                String::new(),
            ),
        ];
        (sources, diags)
    }

    /// Where the snapshots of this crate live.
    fn snapshot_path(name: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("tests/snapshots/cli")
            .join(name)
    }

    fn written(format: Format) -> String {
        let (sources, diags) = made_by_hand();
        let mut out = Vec::new();
        write_diagnostics(&mut out, &diags, &sources, format);
        String::from_utf8(out).unwrap_or_default()
    }

    #[test]
    fn the_text_form_puts_one_empty_line_between_two_errors() {
        let out = written(Format::Text);
        lus_testkit::snapshot(&snapshot_path("two_errors.txt"), &out);
        assert!(out.contains("\n\nerror[LUS0003]"), "{out}");
        assert!(out.ends_with('\n'), "{out}");
    }

    #[test]
    fn the_json_form_puts_one_object_on_each_line() {
        let out = written(Format::Json);
        lus_testkit::snapshot(&snapshot_path("two_errors.json"), &out);
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines.len(), 2, "{out}");
        for line in lines {
            let value: serde_json::Value =
                serde_json::from_str(line).unwrap_or_else(|error| panic!("{line}: {error}"));
            assert!(value.get("code").is_some(), "{line}");
            assert!(value.get("file").is_some(), "{line}");
        }
    }

    #[test]
    fn the_two_forms_hold_the_same_errors() {
        let text = written(Format::Text);
        let json = written(Format::Json);
        for code in ["LUS0001", "LUS0003"] {
            assert!(text.contains(code), "{text}");
            assert!(json.contains(code), "{json}");
        }
    }

    #[test]
    fn no_diagnostic_prints_nothing() {
        let sources = SourceMap::new();
        for format in [Format::Text, Format::Json] {
            let mut out = Vec::new();
            write_diagnostics(&mut out, &[], &sources, format);
            assert!(out.is_empty(), "{format:?}");
        }
    }

    #[test]
    fn the_count_is_the_last_line_and_only_when_there_is_one() {
        let mut none = Vec::new();
        write_count(&mut none, 0);
        assert!(none.is_empty());
        let mut some = Vec::new();
        write_count(&mut some, 2);
        assert_eq!(String::from_utf8(some).unwrap_or_default(), "2 errors\n");
        let mut one = Vec::new();
        write_count(&mut one, 1);
        assert_eq!(String::from_utf8(one).unwrap_or_default(), "1 error\n");
    }

    #[test]
    fn a_file_that_cannot_be_read_gives_one_line() {
        let mut err = Vec::new();
        io_error(&mut err, "examples/vec.lus", "not UTF-8");
        assert_eq!(
            String::from_utf8(err).unwrap_or_default(),
            "lus: examples/vec.lus: not UTF-8\n"
        );
    }

    #[test]
    fn an_error_of_the_stream_does_not_stop_the_run() {
        /// A stream that refuses everything, like a closed pipe.
        struct Closed;
        impl Write for Closed {
            fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("closed"))
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Err(std::io::Error::other("closed"))
            }
        }
        let (sources, diags) = made_by_hand();
        write_diagnostics(&mut Closed, &diags, &sources, Format::Text);
        write_count(&mut Closed, 2);
        io_error(&mut Closed, "a.lus", "not UTF-8");
    }
}
