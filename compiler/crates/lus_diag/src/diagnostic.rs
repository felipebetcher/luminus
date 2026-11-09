//! The diagnostic: a code, a place, a message, its data and its notes.

use std::collections::BTreeMap;

use crate::codes::Code;
use crate::span::{FileId, Loc};

/// What an error or a warning carries. The `data` fields are what the row
/// of the code in `lang.md` section 8 says it shows, in the order they are
/// printed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Diagnostic {
    /// The number of the error.
    pub code: Code,
    /// Whether it refuses the program, or says that the program writes a
    /// meaning in a second spelling (`lang.md` 8).
    pub severity: Severity,
    /// The place the error points at.
    pub loc: Loc,
    /// One line that says what went wrong. It may be empty.
    pub message: String,
    /// The named fields of the error, in the order they are printed.
    pub data: Vec<(&'static str, Data)>,
    /// Further places the reader has to see.
    pub notes: Vec<Note>,
    /// The fix: edits applied together or not at all, each in any file of
    /// the run. A warning always has one, which writes the first spelling.
    pub edits: Vec<Edit>,
}

/// Whether a diagnostic refuses the program (`lang.md` 8).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Severity {
    /// The program is refused.
    Error,
    /// The program is checked, built and run as written. It fails the run
    /// only under `--deny-warnings`.
    Warning,
}

/// One edit of a fix: the bytes of `loc` give way to `replacement`. An
/// empty span inserts, and an empty replacement deletes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Edit {
    /// The bytes that are replaced.
    pub loc: Loc,
    /// What stands there instead.
    pub replacement: String,
}

/// A further place an error points at, such as the earlier branch or the
/// binding that made a name a module.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Note {
    /// The place the note points at.
    pub loc: Loc,
    /// One line that says what is there.
    pub message: String,
}

/// The value of a data field: a word, a list of values, or named values.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Data {
    /// One piece of text, already written the way it is to be read.
    Str(String),
    /// Values in order, such as the tokens that could come there.
    List(Vec<Data>),
    /// Named values in order, such as a counterexample.
    Map(Vec<(String, Data)>),
}

impl Diagnostic {
    /// Whether two diagnostics say one thing: the same code and severity,
    /// at the same place, with the same message.
    pub fn same_error(&self, other: &Diagnostic) -> bool {
        self.code == other.code
            && self.severity == other.severity
            && self.loc == other.loc
            && self.message == other.message
    }

    /// Whether it refuses the program.
    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }

    /// The same diagnostic as a warning.
    #[must_use]
    pub fn as_warning(mut self) -> Self {
        self.severity = Severity::Warning;
        self
    }

    /// An error at `loc` with no data and no note.
    pub fn new(code: Code, loc: Loc, message: impl Into<String>) -> Self {
        Diagnostic {
            code,
            severity: Severity::Error,
            loc,
            message: message.into(),
            data: Vec::new(),
            notes: Vec::new(),
            edits: Vec::new(),
        }
    }

    /// Adds one data field at the end of the ones already there.
    #[must_use]
    pub fn with_data(mut self, key: &'static str, value: Data) -> Self {
        self.data.push((key, value));
        self
    }

    /// Adds one edit to the fix of the error.
    #[must_use]
    pub fn with_edit(mut self, loc: Loc, replacement: impl Into<String>) -> Self {
        self.edits.push(Edit {
            loc,
            replacement: replacement.into(),
        });
        self
    }

    /// Adds one note at the end of the ones already there.
    #[must_use]
    pub fn with_note(mut self, loc: Loc, message: impl Into<String>) -> Self {
        self.notes.push(Note {
            loc,
            message: message.into(),
        });
        self
    }
}

impl Data {
    /// A data field that holds one piece of text.
    pub fn str(text: impl Into<String>) -> Self {
        Data::Str(text.into())
    }
}

/// Puts the errors in the order a run reports them: the place of the file in
/// `file_order`, then the start of the span, then its end, then the code. It
/// is stable, so two errors that agree on all four keep the order they came in.
/// A file that `file_order` does not name comes after the ones it names.
pub fn sort(diags: &mut [Diagnostic], file_order: &[FileId]) {
    let mut rank = BTreeMap::new();
    for (at, file) in file_order.iter().enumerate() {
        // The first mention of a file is the one that counts.
        rank.entry(*file).or_insert(at);
    }
    diags.sort_by_key(|diag| {
        (
            rank.get(&diag.loc.file).copied().unwrap_or(usize::MAX),
            diag.loc.span.start,
            diag.loc.span.end,
            diag.code,
        )
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codes;
    use crate::span::Span;

    fn at(file: u32, start: u32, end: u32, code: Code) -> Diagnostic {
        Diagnostic::new(
            code,
            Loc::new(FileId::new(file), Span::new(start, end)),
            String::new(),
        )
    }

    fn keys(diags: &[Diagnostic]) -> Vec<(u32, u32, u32, u16)> {
        diags
            .iter()
            .map(|diag| {
                (
                    diag.loc.file.index(),
                    diag.loc.span.start,
                    diag.loc.span.end,
                    diag.code.0,
                )
            })
            .collect()
    }

    #[test]
    fn sort_follows_the_file_order_and_not_the_file_id() {
        let mut diags = vec![
            at(0, 5, 6, codes::SYNTAX_ERROR),
            at(1, 1, 2, codes::SYNTAX_ERROR),
        ];
        sort(&mut diags, &[FileId::new(1), FileId::new(0)]);
        assert_eq!(keys(&diags), vec![(1, 1, 2, 1), (0, 5, 6, 1)]);
    }

    #[test]
    fn sort_orders_by_start_then_end_then_code() {
        let mut diags = vec![
            at(0, 4, 9, codes::CHARACTER_STARTS_NO_TOKEN),
            at(0, 4, 5, codes::NESTING_TOO_DEEP),
            at(0, 4, 9, codes::SYNTAX_ERROR),
            at(0, 1, 2, codes::NESTING_TOO_DEEP),
        ];
        sort(&mut diags, &[FileId::new(0)]);
        assert_eq!(
            keys(&diags),
            vec![(0, 1, 2, 7), (0, 4, 5, 7), (0, 4, 9, 1), (0, 4, 9, 2)]
        );
    }

    #[test]
    fn sort_is_stable() {
        let mut diags = vec![
            Diagnostic::new(
                codes::SYNTAX_ERROR,
                Loc::new(FileId::new(0), Span::new(3, 4)),
                "first",
            ),
            Diagnostic::new(
                codes::SYNTAX_ERROR,
                Loc::new(FileId::new(0), Span::new(3, 4)),
                "second",
            ),
        ];
        sort(&mut diags, &[FileId::new(0)]);
        let messages: Vec<&str> = diags.iter().map(|diag| diag.message.as_str()).collect();
        assert_eq!(messages, vec!["first", "second"]);
    }

    #[test]
    fn a_file_the_order_does_not_name_comes_last() {
        let mut diags = vec![
            at(2, 0, 1, codes::SYNTAX_ERROR),
            at(0, 9, 9, codes::SYNTAX_ERROR),
        ];
        sort(&mut diags, &[FileId::new(0)]);
        assert_eq!(keys(&diags), vec![(0, 9, 9, 1), (2, 0, 1, 1)]);
    }
}
