//! Patterns: `.Ctor`, tuples, names, `_`, `as`, and the path a binding
//! writes through (`lang.md` 2.1).

use lus_diag::span::Span;

use crate::ast::{FieldPat, Ident, Pat, PatId, Range, Step};
use crate::parser::{A_PATH_IS_NO_PATTERN, A_PATTERN, NO_LIST_PATTERN, Parsed, Parser, Place};
use crate::token::TokenKind;

/// Where a pattern stands, which says what it may hold.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PatPlace {
    /// The whole left side of a binding in a block. A path may stand here
    /// still: the old spelling of a write, read until the library moves.
    Binding,
    /// The tuple pattern of a statement of the top level: `pub` may stand
    /// before each of its entries.
    Module,
    /// Anywhere else: a branch, a parameter of a lambda, a field of a
    /// pattern.
    Nested,
}

impl Parser<'_> {
    /// One pattern, with the `as name` after it. One `as` only: a second one
    /// is left for the caller, which does not expect it.
    pub(crate) fn pattern(&mut self, place: PatPlace) -> Parsed<PatId> {
        self.nested(|parser| {
            let start = parser.here();
            let pat = parser.pattern_base(place)?;
            if !parser.at_kind(TokenKind::KwAs) {
                return Ok(pat);
            }
            parser.nested(|parser| {
                parser.bump();
                let name = parser.name()?;
                let span = start.join(name.span);
                Ok(parser.builder.add_pat(Pat::As { pat, name }, span))
            })
        })
    }

    /// One pattern with no `as` after it.
    fn pattern_base(&mut self, place: PatPlace) -> Parsed<PatId> {
        match self.peek() {
            TokenKind::Underscore => {
                let span = self.bump().span;
                Ok(self.builder.add_pat(Pat::Wildcard, span))
            }
            TokenKind::Dot => self.ctor_pattern(),
            TokenKind::Name => self.named_pattern(place),
            TokenKind::LParen => self.tuple_pattern(place),
            TokenKind::LBracket => Err(self.syntax_message_here(NO_LIST_PATTERN)),
            _ => Err(self.syntax_error(&[A_PATTERN])),
        }
    }

    /// `.Name` or `.Name(fields)`. The parentheses are kept even when empty,
    /// so that `.Yes()` is told from `.Yes`.
    fn ctor_pattern(&mut self) -> Parsed<PatId> {
        let start = self.bump().span;
        let name = self.name()?;
        if !self.at_kind(TokenKind::LParen) {
            let pat = Pat::Ctor {
                name,
                fields: Range::EMPTY,
                parens: false,
            };
            return Ok(self.builder.add_pat(pat, start.join(name.span)));
        }
        let fields = self.nested(|parser| {
            parser.bump();
            parser.comma_list(TokenKind::RParen, |parser| parser.field_pat(false))
        })?;
        let close = self.last_span();
        let fields = self.builder.add_field_pats(&fields);
        let pat = Pat::Ctor {
            name,
            fields,
            parens: true,
        };
        Ok(self.builder.add_pat(pat, start.join(close)))
    }

    /// A pattern that starts with a name: the name, or the path a binding
    /// writes through.
    fn named_pattern(&mut self, place: PatPlace) -> Parsed<PatId> {
        let start = self.bump().span;
        let base = self.ident(start);
        match self.peek() {
            TokenKind::LParen => {
                // A bare name binds, so a constructor needs its dot.
                let found = format!("`{}`", self.text_of(start));
                Err(self.syntax_message(start, &found, "a constructor is written `.name`"))
            }
            TokenKind::Dot | TokenKind::LBracket if place == PatPlace::Binding => {
                // The old spelling, read until the library moves.
                self.path_pattern(base, start)
            }
            TokenKind::Dot | TokenKind::LBracket => {
                // A write is a statement of its own, so two paths written
                // from one value are two statements.
                Err(self.syntax_message_here(A_PATH_IS_NO_PATTERN))
            }
            _ => Ok(self.builder.add_pat(Pat::Name(base), start)),
        }
    }

    /// `name step step*`, where a step is `.name` or `[expr]`.
    fn path_pattern(&mut self, base: Ident, start: Span) -> Parsed<PatId> {
        let mut steps = Vec::new();
        loop {
            match self.peek() {
                TokenKind::Dot => {
                    self.bump();
                    steps.push(Step::Field(self.name()?));
                }
                TokenKind::LBracket => {
                    let index = self.nested(|parser| {
                        parser.bump();
                        let index = parser.expression()?;
                        parser.expect_only(TokenKind::RBracket)?;
                        Ok(index)
                    })?;
                    steps.push(Step::Index(index));
                }
                _ => break,
            }
        }
        let end = self.last_span();
        let steps = self.builder.add_steps(&steps);
        let pat = Pat::Path { base, steps };
        Ok(self.builder.add_pat(pat, start.join(end)))
    }

    /// `( field, field, ... )`, or one field bound by name. A bare field alone
    /// is written without the parentheses, and there is no empty tuple.
    fn tuple_pattern(&mut self, place: PatPlace) -> Parsed<PatId> {
        self.nested(|parser| {
            let open = parser.bump().span;
            if parser.at_kind(TokenKind::RParen) {
                let span = open.join(parser.here());
                let found = parser.found();
                return Err(parser.syntax_message(span, &found, "there is no empty tuple"));
            }
            let pub_ok = place == PatPlace::Module;
            let fields = parser.comma_list(TokenKind::RParen, |parser| parser.field_pat(pub_ok))?;
            let close = parser.last_span();
            let span = open.join(close);
            if let [only] = fields.as_slice()
                && only.name.is_none()
            {
                let found = TokenKind::RParen.describe();
                let message = "no pattern of one entry: write the pattern bare";
                return Err(parser.syntax_message(span, found, message));
            }
            let fields = parser.builder.add_field_pats(&fields);
            Ok(parser.builder.add_pat(Pat::Tuple(fields), span))
        })
    }

    /// One field of a pattern, or one parameter of a lambda: `[pub] pattern`
    /// or `[pub] name = pattern`. `pub_ok` is true in the tuple pattern of a
    /// statement of the top level only; anywhere else `pub` is LUS0005.
    pub(crate) fn field_pat(&mut self, pub_ok: bool) -> Parsed<FieldPat> {
        let is_pub = match self.eat(TokenKind::KwPub) {
            // `pub` exports one name, so a name follows it, bare or as the
            // label of `name = pattern`. The entry is read on all the same,
            // so that each misplaced `pub` of the pattern is reported.
            Some(span) if pub_ok && !self.at_kind(TokenKind::Name) => {
                let _ = self.syntax_message(span, "`pub`", "`pub` goes before each name");
                false
            }
            Some(_) if pub_ok => true,
            Some(span) => {
                return Err(self.not_allowed(span, "`pub` in a pattern", Place::BelowTopLevel));
            }
            None => false,
        };
        let name = if self.at_name_before(TokenKind::Eq) {
            let span = self.bump().span;
            let name = self.ident(span);
            self.bump();
            Some(name)
        } else {
            None
        };
        let pat = self.pattern(PatPlace::Nested)?;
        Ok(FieldPat { is_pub, name, pat })
    }
}
