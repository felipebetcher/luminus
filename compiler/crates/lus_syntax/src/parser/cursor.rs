//! The token cursor: what the parser is on, the lists separated by `,`, and
//! the scans that answer what one token of lookahead cannot.

use lus_diag::span::Span;

use crate::ast::Ident;
use crate::parser::{A_NAME, Parsed, Parser};
use crate::token::{Token, TokenKind};

/// What the scan of a statement met first outside every bracket.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Shape {
    /// An `=`: the statement is a binding or a definition.
    Binding,
    /// A `;`: the statement is an expression, or a declaration with no value.
    Plain,
    /// A `}` that closes a level the scan did not open, or the end of the
    /// file: what is left of the block is its last expression.
    Tail,
}

impl<'a> Parser<'a> {
    /// The token at `index`. Past the end it is the end of the file, so that no
    /// lookahead can read outside the vector.
    fn token(&self, index: usize) -> Token {
        match self.tokens.get(index) {
            Some(token) => *token,
            None => Token::new(TokenKind::Eof, self.end),
        }
    }

    /// The kind of the token the parser is on.
    pub(crate) fn peek(&self) -> TokenKind {
        self.token(self.at).kind
    }

    /// The kind of the token `ahead` tokens after the one the parser is on.
    pub(crate) fn peek_ahead(&self, ahead: usize) -> TokenKind {
        self.token(self.at.saturating_add(ahead)).kind
    }

    /// The span of the token the parser is on.
    pub(crate) fn here(&self) -> Span {
        self.token(self.at).span
    }

    /// The span of the token `ahead` tokens after the one the parser is on.
    pub(crate) fn span_ahead(&self, ahead: usize) -> Span {
        self.token(self.at.saturating_add(ahead)).span
    }

    /// True when the parser is on a token of that kind.
    pub(crate) fn at_kind(&self, kind: TokenKind) -> bool {
        self.peek() == kind
    }

    /// Takes the token the parser is on and moves to the next. At the end of
    /// the file it takes the `Eof` token and stays there, so a caller that
    /// loops has to stop at `Eof` itself.
    pub(crate) fn bump(&mut self) -> Token {
        let token = self.token(self.at);
        if token.kind != TokenKind::Eof {
            self.at = self.at.saturating_add(1);
        }
        token
    }

    /// Takes the token the parser is on when it is of that kind.
    pub(crate) fn eat(&mut self, kind: TokenKind) -> Option<Span> {
        if self.at_kind(kind) {
            Some(self.bump().span)
        } else {
            None
        }
    }

    /// Takes the token the parser is on, or reports LUS0001 with the tokens
    /// that could come there.
    pub(crate) fn expect(&mut self, kind: TokenKind, expected: &[&str]) -> Parsed<Span> {
        match self.eat(kind) {
            Some(span) => Ok(span),
            None => Err(self.syntax_error(expected)),
        }
    }

    /// Takes the token the parser is on, or reports that only it could come
    /// there.
    pub(crate) fn expect_only(&mut self, kind: TokenKind) -> Parsed<Span> {
        self.expect(kind, &[kind.describe()])
    }

    /// Takes a name and interns it.
    pub(crate) fn name(&mut self) -> Parsed<Ident> {
        let span = self.expect(TokenKind::Name, &[A_NAME])?;
        Ok(self.ident(span))
    }

    /// Takes a name when the parser is on one.
    pub(crate) fn optional_name(&mut self) -> Option<Ident> {
        let span = self.eat(TokenKind::Name)?;
        Some(self.ident(span))
    }

    /// The name written at `span`, interned.
    pub(crate) fn ident(&mut self, span: Span) -> Ident {
        let text = self.text_of(span);
        Ident::new(self.interner.intern(text), span)
    }

    /// The text `span` covers. A span outside the text gives nothing, which no
    /// span of a token is.
    pub(crate) fn text_of(&self, span: Span) -> &'a str {
        let text = self.text;
        text.get(span.range()).unwrap_or("")
    }

    /// The span from `start` to the last token that was taken, for a node whose
    /// end is wherever the parser stopped. It never reaches back before
    /// `start`: with nothing taken since `first`, it is `start` alone.
    pub(crate) fn span_since(&self, first: usize, start: Span) -> Span {
        if self.at > first {
            start.join(self.token(self.at.saturating_sub(1)).span)
        } else {
            start
        }
    }

    /// The span of the last token that was taken.
    pub(crate) fn last_span(&self) -> Span {
        match self.at.checked_sub(1) {
            Some(index) => self.token(index).span,
            None => self.here(),
        }
    }

    /// The kind of the last token that was taken, or the end of the file when
    /// none was.
    pub(crate) fn last_kind(&self) -> TokenKind {
        match self.at.checked_sub(1) {
            Some(index) => self.token(index).kind,
            None => TokenKind::Eof,
        }
    }

    /// True when a name is here and `after` follows it.
    pub(crate) fn at_name_before(&self, after: TokenKind) -> bool {
        self.at_kind(TokenKind::Name) && self.peek_ahead(1) == after
    }

    /// What kind of statement starts here (`lang.md` 2.1): the scan looks for
    /// the first `=` or `;` outside every bracket, where `(`, `{` and `[`
    /// open a level. `==` and `=>` are other tokens and do not count. It stops
    /// at the end of the file and at a `}` that closes a level it did not
    /// open.
    pub(crate) fn shape(&self) -> Shape {
        let mut depth = 0u32;
        let mut index = self.at;
        loop {
            match self.token(index).kind {
                TokenKind::Eof => return Shape::Tail,
                TokenKind::Eq if depth == 0 => return Shape::Binding,
                TokenKind::Semi if depth == 0 => return Shape::Plain,
                TokenKind::LParen | TokenKind::LBrace | TokenKind::LBracket => depth += 1,
                TokenKind::RBrace if depth == 0 => return Shape::Tail,
                TokenKind::RParen | TokenKind::RBrace | TokenKind::RBracket => {
                    depth = depth.saturating_sub(1);
                }
                _ => {}
            }
            index = index.saturating_add(1);
        }
    }

    /// True when a `:` stands outside every bracket before the `;` or the `}`
    /// that ends the statement that starts here. It tells a declaration that
    /// went wrong from an expression.
    pub(crate) fn colon_ahead(&self) -> bool {
        let mut depth = 0u32;
        let mut index = self.at;
        loop {
            match self.token(index).kind {
                TokenKind::Eof => return false,
                TokenKind::Colon if depth == 0 => return true,
                TokenKind::Semi | TokenKind::Eq if depth == 0 => return false,
                TokenKind::LParen | TokenKind::LBrace | TokenKind::LBracket => depth += 1,
                TokenKind::RBrace if depth == 0 => return false,
                TokenKind::RParen | TokenKind::RBrace | TokenKind::RBracket => {
                    depth = depth.saturating_sub(1);
                }
                _ => {}
            }
            index = index.saturating_add(1);
        }
    }

    /// The index of the token the parser is on, to measure a node with.
    pub(crate) fn mark(&self) -> usize {
        self.at
    }

    /// Reads the items of one list, each separated by `,` with one optional
    /// final `,` (`lang.md` 2.1), and takes the token that closes it. Every
    /// item takes a token or stops, so the loop always ends.
    pub(crate) fn comma_list<T>(
        &mut self,
        close: TokenKind,
        mut item: impl FnMut(&mut Self) -> Parsed<T>,
    ) -> Parsed<Vec<T>> {
        let mut items = Vec::new();
        loop {
            if self.at_kind(close) {
                break;
            }
            if self.at_kind(TokenKind::Eof) {
                return Err(self.syntax_error(&[close.describe()]));
            }
            items.push(item(self)?);
            if self.eat(TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect(close, &[TokenKind::Comma.describe(), close.describe()])?;
        Ok(items)
    }
}
