//! The key of a statement, read off its tokens, and its places, counted in
//! tokens.
//!
//! A statement is keyed by what it says, not by where it stands or how it is
//! laid out: its tokens, each by its kind and its text, without comments or
//! whitespace, and with its own name replaced by a mark, so a statement
//! renamed keeps its entry. A place of the statement is the token it starts
//! at and the token it ends at, so whitespace or a comment added inside it
//! moves no place an entry keeps.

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

/// The key of a statement whose text is `text`, with its own name at the
/// bytes `own` of it, and the part of its item it is (`"def"`, `"decl"`).
///
/// # Cost
///
/// One lexing of the text, and one hash of its tokens.
pub(crate) fn statement_key(text: &str, own: Option<(u32, u32)>, part: &str) -> (Hash, Tokens) {
    let (tokens, _) = lex(FileId::new(0), text);
    let mut hasher = Hasher::new("luminus cache 1 statement");
    hasher.text(part);
    let mut found = Tokens::default();
    for token in &tokens {
        if token.kind == TokenKind::Eof {
            break;
        }
        let (start, end) = (token.span.start, token.span.end);
        found.starts.push(start);
        found.ends.push(end);
        if own == Some((start, end)) {
            hasher.u8(0);
            continue;
        }
        hasher.u8(1).text(&format!("{:?}", token.kind));
        let bytes = text.get(start as usize..end as usize).unwrap_or("");
        hasher.text(bytes);
    }
    (hasher.finish_hash(), found)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_and_comments_keep_the_key() {
        let one = statement_key("def f(x: Nat) -> Nat = x", Some((4, 5)), "def").0;
        let two = statement_key(
            "def f(x: Nat)   // a note\n    -> Nat\n  = x",
            Some((4, 5)),
            "def",
        )
        .0;
        assert_eq!(one, two);
    }

    #[test]
    fn the_own_name_is_not_in_the_key() {
        let one = statement_key("def f(x: Nat) -> Nat = x", Some((4, 5)), "def").0;
        let two = statement_key("def gg(x: Nat) -> Nat = x", Some((4, 6)), "def").0;
        assert_eq!(one, two);
        let three = statement_key("def f(y: Nat) -> Nat = y", Some((4, 5)), "def").0;
        assert_ne!(one, three);
    }

    #[test]
    fn a_place_is_kept_in_tokens() {
        let (_, tokens) = statement_key("def f = add(1, 2)", Some((4, 5)), "def");
        let place = tokens.place(8, 17);
        assert_eq!(place, Some((3, 8)));
        let (_, moved) = statement_key("def f =   add( 1, 2 )", Some((4, 5)), "def");
        assert_eq!(place.and_then(|place| moved.span(place)), Some((10, 21)));
    }
}
