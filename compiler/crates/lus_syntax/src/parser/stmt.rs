//! Statements and blocks: the forms of P1, and the recovery of P13.

use lus_diag::span::Span;

use crate::ast::{Expr, ExprId, Ident, Pat, Range, Stmt, StmtId};
use crate::parser::cursor::Shape;
use crate::parser::{A_NAME, A_STATEMENT, Bail, Parsed, Parser, Place};
use crate::token::TokenKind;

impl Parser<'_> {
    /// Every statement of the file, in order. A statement that fails is an
    /// `Error` node, and the parser goes on with the next one.
    pub(crate) fn file_statements(&mut self) -> Range<StmtId> {
        let mut stmts = Vec::new();
        // Where the first statement that is not an import is, for LUS0006.
        let mut first_other: Option<Span> = None;
        while !self.at_kind(TokenKind::Eof) {
            let before = self.mark();
            let is_import = self.at_kind(TokenKind::KwImport);
            let id = self.top_statement(first_other);
            if !is_import && first_other.is_none() {
                first_other = Some(self.builder.stmt_span(id));
            }
            stmts.push(id);
            // Nothing above can leave the parser where it was, but a statement
            // that took no token would loop for ever, so the cursor moves.
            if self.mark() == before {
                self.bump();
            }
        }
        self.builder.add_stmt_list(&stmts)
    }

    /// One statement of the top level, with its recovery.
    fn top_statement(&mut self, first_other: Option<Span>) -> StmtId {
        let first = self.mark();
        let start = self.here();
        match self.top_statement_kind(start, first_other) {
            Ok(id) => id,
            Err(Bail) => {
                self.recover(first, false);
                // Nesting that was too deep ends here: the file goes on.
                self.depth_error = false;
                let span = self.span_since(first, start);
                self.builder.add_stmt(Stmt::Error, span)
            }
        }
    }

    /// One statement of the top level: an import, an `extern`, an `axiom`, a
    /// definition or a forward declaration. Anything else is LUS0005.
    fn top_statement_kind(&mut self, start: Span, first_other: Option<Span>) -> Parsed<StmtId> {
        if self.at_kind(TokenKind::KwImport) {
            return self.import_statement(start, first_other);
        }
        let is_pub = self.eat(TokenKind::KwPub).is_some();
        match self.peek() {
            TokenKind::KwExtern => {
                self.bump();
                let (name, ty, end) = self.declared_name()?;
                let stmt = Stmt::Extern { is_pub, name, ty };
                Ok(self.builder.add_stmt(stmt, start.join(end)))
            }
            TokenKind::KwAxiom => {
                self.bump();
                let (name, ty, end) = self.declared_name()?;
                let stmt = Stmt::Axiom { is_pub, name, ty };
                Ok(self.builder.add_stmt(stmt, start.join(end)))
            }
            _ => self.definition(start, is_pub),
        }
    }

    /// `import module [ ( name, ... ) ] ;`. An import that comes after a
    /// definition is LUS0006 and is parsed all the same.
    fn import_statement(&mut self, start: Span, first_other: Option<Span>) -> Parsed<StmtId> {
        self.bump();
        let mut module = vec![self.name()?];
        while self.eat(TokenKind::Dot).is_some() {
            module.push(self.name()?);
        }
        let names = if self.eat(TokenKind::LParen).is_some() {
            let names = self.comma_list(TokenKind::RParen, Self::import_name)?;
            Some(self.builder.add_idents(&names))
        } else {
            None
        };
        let end = self.expect_only(TokenKind::Semi)?;
        let module = self.builder.add_idents(&module);
        let span = start.join(end);
        let id = self.builder.add_stmt(Stmt::Import { module, names }, span);
        if let Some(first_other) = first_other {
            // P14: the error is on the `import` word, not on the whole
            // statement, which may name a long list.
            self.import_after_definition(start, first_other);
        }
        Ok(id)
    }

    /// One name of the list of an import.
    fn import_name(&mut self) -> Parsed<Ident> {
        self.name()
    }

    /// `name : expr ;`, which is what `extern` and `axiom` declare.
    fn declared_name(&mut self) -> Parsed<(Ident, ExprId, Span)> {
        let name = self.name()?;
        self.expect_only(TokenKind::Colon)?;
        let ty = self.expression()?;
        let end = self.expect_only(TokenKind::Semi)?;
        Ok((name, ty, end))
    }

    /// `[pub] name [: expr] = expr ;` or `[pub] name : expr ;`. The scan of P1
    /// says which, and anything that is not one of them is LUS0005 or a name
    /// that is missing.
    fn definition(&mut self, start: Span, is_pub: bool) -> Parsed<StmtId> {
        match self.shape() {
            Shape::Binding => {
                if !self.at_name_before(&[TokenKind::Colon, TokenKind::Eq]) {
                    return Err(self.not_a_definition(start, Shape::Binding));
                }
                let name = self.name()?;
                let ty = if self.eat(TokenKind::Colon).is_some() {
                    Some(self.expression()?)
                } else {
                    None
                };
                self.expect_only(TokenKind::Eq)?;
                let value = self.expression()?;
                let end = self.expect_only(TokenKind::Semi)?;
                let stmt = Stmt::Def {
                    is_pub,
                    name,
                    ty,
                    value: Some(value),
                };
                Ok(self.builder.add_stmt(stmt, start.join(end)))
            }
            Shape::Plain => {
                if !self.at_name_before(&[TokenKind::Colon]) {
                    return Err(self.not_a_definition(start, Shape::Plain));
                }
                let name = self.name()?;
                self.bump();
                let ty = self.expression()?;
                let end = self.expect_only(TokenKind::Semi)?;
                let stmt = Stmt::Def {
                    is_pub,
                    name,
                    ty: Some(ty),
                    value: None,
                };
                Ok(self.builder.add_stmt(stmt, start.join(end)))
            }
        }
    }

    /// True when a name is here and one of `after` follows it.
    fn at_name_before(&self, after: &[TokenKind]) -> bool {
        self.at_kind(TokenKind::Name) && after.contains(&self.peek_ahead(1))
    }

    /// What to say about a top-level statement that is neither a definition
    /// nor a declaration: LUS0005 when it is a statement of a block, and
    /// LUS0001 when it is not a statement at all.
    fn not_a_definition(&mut self, start: Span, shape: Shape) -> Bail {
        match shape {
            Shape::Binding if starts_a_pattern(self.peek()) => {
                self.not_allowed(start, "a pattern binding", Place::TopLevel)
            }
            Shape::Binding => self.syntax_error(&[A_NAME]),
            Shape::Plain if starts_an_expression(self.peek()) => {
                self.not_allowed(start, "an expression", Place::TopLevel)
            }
            Shape::Plain => self.syntax_error(&[A_STATEMENT]),
        }
    }

    /// `{ stmt* }`, which is a block expression, a function body or a lambda
    /// body. A missing `}` at the end of the file is one LUS0001 there.
    pub(crate) fn block(&mut self) -> Parsed<ExprId> {
        self.nested(|parser| {
            let open = parser.expect_only(TokenKind::LBrace)?;
            let mut stmts = Vec::new();
            loop {
                if parser.at_kind(TokenKind::RBrace) {
                    break;
                }
                if parser.at_kind(TokenKind::Eof) {
                    return Err(parser.syntax_error(&[TokenKind::RBrace.describe()]));
                }
                let before = parser.mark();
                let id = parser.block_statement();
                stmts.push(id);
                if parser.depth_error {
                    return Err(Bail);
                }
                if parser.mark() == before {
                    parser.bump();
                }
            }
            let close = parser.bump().span;
            let stmts = parser.builder.add_stmt_list(&stmts);
            Ok(parser
                .builder
                .add_expr(Expr::Block { stmts }, open.join(close)))
        })
    }

    /// One statement of a block, with its recovery.
    fn block_statement(&mut self) -> StmtId {
        let first = self.mark();
        let start = self.here();
        match self.block_statement_kind(start) {
            Ok(id) => id,
            Err(Bail) => {
                // Nesting that was too deep leaves nowhere to recover to, so
                // the block above gives up as well.
                if !self.depth_error {
                    self.recover(first, true);
                }
                let span = self.span_since(first, start);
                self.builder.add_stmt(Stmt::Error, span)
            }
        }
    }

    /// One statement of a block: a binding or an expression. A statement of the
    /// top level is LUS0005 here.
    fn block_statement_kind(&mut self, start: Span) -> Parsed<StmtId> {
        let word = match self.peek() {
            TokenKind::KwPub => Some("`pub`"),
            TokenKind::KwExtern => Some("`extern`"),
            TokenKind::KwAxiom => Some("`axiom`"),
            TokenKind::KwImport => Some("`import`"),
            _ => None,
        };
        if let Some(word) = word {
            return Err(self.not_allowed(start, word, Place::Block));
        }
        match self.shape() {
            Shape::Binding => self.binding(start),
            Shape::Plain => {
                if self.at_name_before(&[TokenKind::Colon]) {
                    let statement = "a declaration with no value";
                    return Err(self.not_allowed(start, statement, Place::Block));
                }
                let value = self.expression()?;
                let end = self.expect_only(TokenKind::Semi)?;
                Ok(self.builder.add_stmt(Stmt::Expr(value), start.join(end)))
            }
        }
    }

    /// `pattern [: expr] = expr [else { branch, ... }] ;`. With a declared type
    /// the pattern has to be a name, so the form is read from the two tokens in
    /// front.
    fn binding(&mut self, start: Span) -> Parsed<StmtId> {
        let (pat, ty) = if self.at_name_before(&[TokenKind::Colon]) {
            let name = self.name()?;
            let pat = self.builder.add_pat(Pat::Name(name), name.span);
            self.bump();
            (pat, Some(self.expression()?))
        } else {
            // A path or a constructor may not take a type: the `=` has to come
            // right after the pattern.
            (self.pattern(true)?, None)
        };
        self.expect_only(TokenKind::Eq)?;
        let value = self.expression()?;
        let else_branches = if self.eat(TokenKind::KwElse).is_some() {
            self.expect_only(TokenKind::LBrace)?;
            let (branches, _) = self.branches()?;
            Some(branches)
        } else {
            None
        };
        let end = self.expect_only(TokenKind::Semi)?;
        let stmt = Stmt::Let {
            pat,
            ty,
            value,
            else_branches,
        };
        Ok(self.builder.add_stmt(stmt, start.join(end)))
    }
}

/// True when a pattern can start with this token (P9).
fn starts_a_pattern(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Name | TokenKind::Underscore | TokenKind::LParen
    )
}

/// True when an expression can start with this token (P11).
fn starts_an_expression(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwType
            | TokenKind::KwTypeDef
            | TokenKind::KwFunction
            | TokenKind::KwTuple
            | TokenKind::KwMatch
            | TokenKind::KwLoop
            | TokenKind::Name
            | TokenKind::Underscore
            | TokenKind::Number
            | TokenKind::Str
            | TokenKind::LParen
            | TokenKind::LBrace
    )
}
