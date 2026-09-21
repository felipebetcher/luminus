//! The diagnostic: a code, a place, a message, its data and its notes.

use std::collections::BTreeMap;

use crate::codes::Code;
use crate::span::{FileId, Loc};

/// What an error carries. The `data` fields are what the row of the code in
/// `lang.md` section 10 says it shows, in the order they are printed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Diagnostic {
    /// The number of the error.
    pub code: Code,
    /// The place the error points at.
    pub loc: Loc,
    /// One line that says what went wrong. It may be empty.
    pub message: String,
    /// The named fields of the error, in the order they are printed.
    pub data: Vec<(&'static str, Data)>,
    /// Further places the reader has to see.
    pub notes: Vec<Note>,
}

/// A further place an error points at, such as the earlier branch or the
/// `import` that made a name a module.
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
    /// An error at `loc` with no data and no note.
    pub fn new(code: Code, loc: Loc, message: impl Into<String>) -> Self {
        Diagnostic {
            code,
            loc,
            message: message.into(),
            data: Vec::new(),
            notes: Vec::new(),
        }
    }

    /// Adds one data field at the end of the ones already there.
    #[must_use]
    pub fn with_data(mut self, key: &'static str, value: Data) -> Self {
        self.data.push((key, value));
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

impl Note {
    /// A note at `loc`.
    pub fn new(loc: Loc, message: impl Into<String>) -> Self {
        Note {
            loc,
            message: message.into(),
        }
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
    fn a_diagnostic_is_built_with_its_data_and_notes() {
        let loc = Loc::new(FileId::new(0), Span::new(1, 2));
        let diag = Diagnostic::new(codes::SYNTAX_ERROR, loc, "found `;`")
            .with_data("found", Data::str("`;`"))
            .with_note(loc, "the block starts here");
        assert_eq!(diag.code, codes::SYNTAX_ERROR);
        assert_eq!(diag.message, "found `;`");
        assert_eq!(diag.data, vec![("found", Data::Str("`;`".to_string()))]);
        assert_eq!(diag.notes, vec![Note::new(loc, "the block starts here")]);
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

    #[test]
    fn sort_of_nothing_is_nothing() {
        let mut diags: Vec<Diagnostic> = Vec::new();
        sort(&mut diags, &[FileId::new(0)]);
        assert!(diags.is_empty());
    }
}
