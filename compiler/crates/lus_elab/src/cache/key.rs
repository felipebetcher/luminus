//! The key of a statement, read off its tokens, and its places, counted in
//! tokens.
//!
//! A statement is keyed by what it says, not by where it stands in its file
//! or how it is laid out: its tokens, each by its kind and its text, without
//! comments or whitespace, with the name of its item and with the name of
//! its module. The names it makes come from the name of its item, as the
//! symbol of an `extern` does, so an entry of one name holds nothing another
//! name can take, and each part of an async function, which the parser
//! writes at the span of the function, has a key of its own. What it makes
//! of the table of builtins comes from its module (a name of `std.*` is
//! one, by its path), and is no read an entry checks, so a statement of one
//! module takes no entry of another. A place of the statement is the token
//! it starts at and the token it ends at, so whitespace or a comment added
//! inside it moves no place an entry keeps.

use lus_diag::span::FileId;
use lus_image::hash::{Hash, Hasher};
use lus_syntax::lexer::lex;
use lus_syntax::token::TokenKind;

/// The tokens of one statement, by the bytes they cover from its start.
#[derive(Clone, Debug, Default)]
pub(crate) struct Tokens {
    starts: Vec<u32>,
    ends: Vec<u32>,
}

impl Tokens {
    /// The tokens as numbers: how many, where each starts, where each ends.
    pub(crate) fn words(&self) -> Vec<u32> {
        let mut words = Vec::with_capacity(1 + 2 * self.starts.len());
        words.push(u32::try_from(self.starts.len()).unwrap_or(u32::MAX));
        words.extend_from_slice(&self.starts);
        words.extend_from_slice(&self.ends);
        words
    }

    /// The tokens read back from [`Tokens::words`].
    pub(crate) fn of_words(words: &[u32]) -> Option<Tokens> {
        let (&count, rest) = words.split_first()?;
        let count = count as usize;
        (rest.len() == 2 * count).then(|| Tokens {
            starts: rest[..count].to_vec(),
            ends: rest[count..].to_vec(),
        })
    }

    /// The place of the bytes `start..end` of the statement, as its first
    /// and last token, when it starts and ends at tokens.
    pub(crate) fn place(&self, start: u32, end: u32) -> Option<(u32, u32)> {
        let first = self.starts.binary_search(&start).ok()?;
        if end == start {
            return Some((u32::try_from(first).ok()?, u32::MAX));
        }
        let last = self.ends.binary_search(&end).ok()?;
        (last >= first).then_some((u32::try_from(first).ok()?, u32::try_from(last).ok()?))
    }

    /// The bytes of a place, from the start of the statement.
    pub(crate) fn span(&self, (first, last): (u32, u32)) -> Option<(u32, u32)> {
        let start = *self.starts.get(first as usize)?;
        if last == u32::MAX {
            return Some((start, start));
        }
        Some((start, *self.ends.get(last as usize)?))
    }
}

/// The key of a statement whose text is `text`, of the module named
/// `module` and the item named `name`, and the part of its item it is
/// (`"def"`, `"decl"`).
///
/// # Cost
///
/// One lexing of the text, and one hash of its tokens, laid out in one run
/// of bytes: each token is its kind, the length of its text and the text.
pub(crate) fn statement_key(text: &str, module: &str, name: &str, part: &str) -> (Hash, Tokens) {
    let (tokens, _) = lex(FileId::new(0), text);
    let mut hasher = Hasher::new("luminus cache 1 statement");
    hasher.text(module).text(part).text(name);
    let mut found = Tokens::default();
    let mut laid = Vec::with_capacity(text.len() + 8 * tokens.len());
    for token in &tokens {
        if token.kind == TokenKind::Eof {
            break;
        }
        let (start, end) = (token.span.start, token.span.end);
        found.starts.push(start);
        found.ends.push(end);
        let bytes = text.get(start as usize..end as usize).unwrap_or("");
        laid.extend_from_slice(&(token.kind as u16).to_le_bytes());
        laid.extend_from_slice(&u32::try_from(bytes.len()).unwrap_or(u32::MAX).to_le_bytes());
        laid.extend_from_slice(bytes.as_bytes());
    }
    hasher.sized(&laid);
    (hasher.finish_hash(), found)
}

/// The distinct texts of the names a statement whose text is `text`
/// writes, sorted: what the key of its block looks up (`super::block`).
///
/// # Cost
///
/// One lexing of the text, and a sort of its names.
pub(crate) fn names_of(text: &str) -> Vec<String> {
    let (tokens, _) = lex(FileId::new(0), text);
    let mut names: Vec<String> = tokens
        .iter()
        .filter(|token| token.kind == TokenKind::Name)
        .filter_map(|token| text.get(token.span.start as usize..token.span.end as usize))
        .map(str::to_owned)
        .collect();
    names.sort_unstable();
    names.dedup();
    names
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_and_comments_keep_the_key() {
        let one = statement_key("def f(x: Nat) -> Nat = x", "m", "f", "def").0;
        let two = statement_key(
            "def f(x: Nat)   // a note\n    -> Nat\n  = x",
            "m",
            "f",
            "def",
        )
        .0;
        assert_eq!(one, two);
    }

    #[test]
    fn every_name_is_in_the_key() {
        let one = statement_key("def f(x: Nat) -> Nat = x", "m", "f", "def").0;
        let two = statement_key("def gg(x: Nat) -> Nat = x", "m", "gg", "def").0;
        assert_ne!(one, two);
        let three = statement_key("def f(y: Nat) -> Nat = y", "m", "f", "def").0;
        assert_ne!(one, three);
        // Two parts of one async function have one text.
        let four = statement_key("def f(x: Nat) -> Nat = x", "m", "f#step", "def").0;
        assert_ne!(one, four);
        // A statement of `std` names the table of builtins by its module.
        let five = statement_key("def f(x: Nat) -> Nat = x", "std.m", "f", "def").0;
        assert_ne!(one, five);
    }

    #[test]
    fn a_place_is_kept_in_tokens() {
        let (_, tokens) = statement_key("def f = add(1, 2)", "m", "f", "def");
        let place = tokens.place(8, 17);
        assert_eq!(place, Some((3, 8)));
        let (_, moved) = statement_key("def f =   add( 1, 2 )", "m", "f", "def");
        assert_eq!(place.and_then(|place| moved.span(place)), Some((10, 21)));
    }
}
