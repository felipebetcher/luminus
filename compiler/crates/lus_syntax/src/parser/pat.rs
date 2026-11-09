//! Patterns: `.Ctor`, tuples, names, `_`, `|` and `as` (`lang.md` 2.1).

use crate::ast::{FieldPat, Pat, PatId, Range};
use crate::parser::{A_PATH_IS_NO_PATTERN, A_PATTERN, NO_LIST_PATTERN, Parsed, Parser, Place};
use crate::token::TokenKind;

/// Where a pattern stands, which says what it may hold.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PatPlace {
    /// The tuple pattern of a statement of the top level: `public` may stand
    /// before each of its entries.
    Module,
    /// Anywhere else: a binding, a branch, a parameter of a lambda, a field
    /// of a pattern.
    Nested,
}

impl Parser<'_> {
    /// One pattern: patterns joined by `|`, with the `as name` after them.
    /// One `as` only: a second one is left for the caller, which does not
    /// expect it.
    pub(crate) fn pattern(&mut self, place: PatPlace) -> Parsed<PatId> {
        self.nested(|parser| {
            let start = parser.here();
            let mut pat = parser.pattern_base(place)?;
            while parser.at_kind(TokenKind::Bar) {
                pat = parser.nested(|parser| {
                    parser.bump();
                    let right = parser.pattern_base(place)?;
                    let span = start.join(parser.last_span());
                    Ok(parser.builder.add_pat(Pat::Or { left: pat, right }, span))
                })?;
            }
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
            TokenKind::Name => self.named_pattern(),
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

    /// A pattern that starts with a name: the name alone.
    fn named_pattern(&mut self) -> Parsed<PatId> {
        let start = self.bump().span;
        let base = self.ident(start);
        match self.peek() {
            TokenKind::LParen => {
                // A bare name binds, so a constructor needs its dot.
                let found = format!("`{}`", self.text_of(start));
                Err(self.syntax_message(start, &found, "a constructor is written `.name`"))
            }
            TokenKind::Dot | TokenKind::LBracket => {
                // A write is a statement of its own that starts with `mutable`,
                // so two paths written from one value are two statements.
                Err(self.syntax_message_here(A_PATH_IS_NO_PATTERN))
            }
            _ => Ok(self.builder.add_pat(Pat::Name(base), start)),
        }
    }

    /// `( field, field, ... )`. One entry alone is `(name = pattern)` or
    /// `(name)`, which binds the field of that name (`lang.md` 2.1). Nothing
    /// groups in a pattern, so any other pattern alone is written without
    /// the parentheses, and there is no empty tuple.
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
                && !matches!(parser.builder.pat(only.pat), Pat::Name(_))
            {
                let found = TokenKind::RParen.describe();
                let message =
                    "a pattern of one entry is `(name)` or `(name = pattern)`: write this one bare";
                return Err(parser.syntax_message(span, found, message));
            }
            let fields = parser.builder.add_field_pats(&fields);
            Ok(parser.builder.add_pat(Pat::Tuple(fields), span))
        })
    }

    /// One field of a pattern, or one parameter of a lambda: `[public] pattern`
    /// or `[public] name = pattern`. `pub_ok` is true in the tuple pattern of a
    /// statement of the top level only; anywhere else `public` is LUS0005.
    pub(crate) fn field_pat(&mut self, pub_ok: bool) -> Parsed<FieldPat> {
        let is_pub = match self.eat(TokenKind::KwPub) {
            // `public` exports one name, so a name follows it, bare or as the
            // label of `name = pattern`. The entry is read on all the same,
            // so that each misplaced `public` of the pattern is reported.
            Some(span) if pub_ok && !self.at_kind(TokenKind::Name) => {
                let _ = self.syntax_message(span, "`public`", "`public` goes before each name");
                false
            }
            Some(_) if pub_ok => true,
            Some(span) => {
                return Err(self.not_allowed(span, "`public` in a pattern", Place::BelowTopLevel));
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
