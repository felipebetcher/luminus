//! Patterns: the four forms of P9, and the parentheses of P6.

use crate::ast::{FieldPat, Pat, PatId};
use crate::parser::{A_PATTERN, Parsed, Parser};
use crate::token::TokenKind;

impl Parser<'_> {
    /// One pattern. `paths` is true where a path may rebind a field, which is
    /// a binding and nothing else (P9).
    pub(crate) fn pattern(&mut self, paths: bool) -> Parsed<PatId> {
        self.nested(|parser| match parser.peek() {
            TokenKind::Underscore => {
                let span = parser.bump().span;
                Ok(parser.builder.add_pat(Pat::Wildcard, span))
            }
            TokenKind::Name => parser.named_pattern(paths),
            TokenKind::LParen => parser.pattern_parentheses(paths),
            _ => Err(parser.syntax_error(&[A_PATTERN])),
        })
    }

    /// A pattern that starts with a name: a constructor with its fields, a path
    /// that rebinds a field, or a plain name.
    fn named_pattern(&mut self, paths: bool) -> Parsed<PatId> {
        let start = self.bump().span;
        let name = self.ident(start);
        match self.peek() {
            TokenKind::LParen => {
                self.bump();
                let fields =
                    self.comma_list(TokenKind::RParen, |parser| parser.field_pat(paths))?;
                let close = self.last_span();
                let fields = self.builder.add_field_pats(&fields);
                let pat = Pat::Ctor { name, fields };
                Ok(self.builder.add_pat(pat, start.join(close)))
            }
            TokenKind::Dot => {
                if !paths {
                    let span = self.here();
                    let found = self.peek().describe();
                    let message = "a path rebinds a field, which only a binding does";
                    return Err(self.syntax_message(span, found, message));
                }
                let mut fields = Vec::new();
                while self.eat(TokenKind::Dot).is_some() {
                    fields.push(self.name()?);
                }
                let end = self.last_span();
                let fields = self.builder.add_idents(&fields);
                let pat = Pat::Path { base: name, fields };
                Ok(self.builder.add_pat(pat, start.join(end)))
            }
            _ => Ok(self.builder.add_pat(Pat::Name(name), start)),
        }
    }

    /// `( pattern )` is grouping and has no node of its own. Two fields or more
    /// are a tuple, and a field may be bound by name (P6).
    fn pattern_parentheses(&mut self, paths: bool) -> Parsed<PatId> {
        let open = self.bump().span;
        if self.at_kind(TokenKind::RParen) {
            // P14: the span of these three is the pair of parentheses.
            let span = open.join(self.here());
            let found = self.peek().describe();
            return Err(self.syntax_message(span, found, "there is no empty tuple"));
        }
        let mut fields = Vec::new();
        let mut comma = false;
        loop {
            if self.at_kind(TokenKind::RParen) {
                break;
            }
            if self.at_kind(TokenKind::Eof) {
                return Err(self.syntax_error(&[TokenKind::RParen.describe()]));
            }
            fields.push(self.field_pat(paths)?);
            comma = self.eat(TokenKind::Comma).is_some();
            if !comma {
                break;
            }
        }
        let close = self.expect(
            TokenKind::RParen,
            &[TokenKind::Comma.describe(), TokenKind::RParen.describe()],
        )?;
        if let [only] = fields.as_slice() {
            if !comma && only.name.is_none() {
                // Grouping: the pattern keeps its own span.
                return Ok(only.pat);
            }
            let found = TokenKind::RParen.describe();
            let span = open.join(close);
            return Err(self.syntax_message(span, found, "there is no tuple of one"));
        }
        let fields = self.builder.add_field_pats(&fields);
        Ok(self
            .builder
            .add_pat(Pat::Tuple { fields }, open.join(close)))
    }

    /// One field of a pattern, or one parameter of a lambda. A name and a `:`
    /// in front bind an implicit field by name (P5).
    pub(crate) fn field_pat(&mut self, paths: bool) -> Parsed<FieldPat> {
        let named = self.at_kind(TokenKind::Name) && self.peek_ahead(1) == TokenKind::Colon;
        let name = if named {
            let span = self.bump().span;
            let name = self.ident(span);
            self.bump();
            Some(name)
        } else {
            None
        };
        let pat = self.pattern(paths)?;
        Ok(FieldPat { name, pat })
    }
}
