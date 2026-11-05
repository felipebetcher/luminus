//! Statements and blocks: the statements of the top level and of a block,
//! and the recovery of `lang.md` 2.1.

use lus_diag::span::Span;

use crate::ast::{Attr, Expr, ExprId, Ident, MachinePart, Pat, Range, Stmt, StmtId};
use crate::parser::cursor::Shape;
use crate::parser::pat::PatPlace;
use crate::parser::{
    A_STATEMENT, A_WRITE_TARGET, Bail, NO_LIST_PATTERN, Parsed, Parser, Place, REF_IN_A_WRITE,
};
use crate::token::TokenKind;

impl Parser<'_> {
    /// Every statement of the file, in order. A statement that fails is an
    /// `Error` node, and the parser goes on with the next one.
    pub(crate) fn file_statements(&mut self) -> Range<StmtId> {
        let mut stmts = Vec::new();
        while !self.at_kind(TokenKind::Eof) {
            let before = self.mark();
            let stmt = self.top_statement();
            let parts = match *self.builder.stmt(stmt) {
                Stmt::Def {
                    value: Some(function),
                    ..
                } => MachinePart::of_async(self.builder.tree(), function),
                _ => Vec::new(),
            };
            self.machine_parts(stmt, &parts, &mut stmts);
            stmts.push(stmt);
            self.machine_parts(stmt, MachinePart::AFTER.as_slice(), &mut stmts);
            // Nothing below can leave the parser where it was, but a statement
            // that took no token would loop for ever, so the cursor moves.
            if self.mark() == before {
                self.bump();
            }
        }
        self.builder.add_stmt_list(&stmts)
    }

    /// The definitions of `parts` of the machine of an async function, each
    /// bound to its part: `name#plain`, `name#Frame` and the rest of
    /// [`MachinePart::of_async`] before its own, which is the record of them
    /// and has them in scope; [`MachinePart::AFTER`] after it, public where
    /// the record is, since a call of the function in another module is a
    /// call of `name#future`.
    fn machine_parts(&mut self, stmt: StmtId, parts: &[MachinePart], stmts: &mut Vec<StmtId>) {
        let Stmt::Def {
            is_pub,
            name,
            value: Some(function),
            ..
        } = *self.builder.stmt(stmt)
        else {
            return;
        };
        if !matches!(self.builder.expr(function), Expr::Async(_)) {
            return;
        }
        let span = self.builder.stmt_span(stmt);
        let text = self.interner.get(name.sym).to_string();
        for &part in parts {
            let sym = self.interner.intern(&format!("{text}{}", part.suffix()));
            let value = self
                .builder
                .add_expr(Expr::Machine { function, part }, name.span);
            let def = Stmt::Def {
                is_pub: is_pub && MachinePart::AFTER.contains(&part),
                name: Ident::new(sym, name.span),
                ty: None,
                value: Some(value),
            };
            stmts.push(self.builder.add_stmt(def, span));
        }
    }

    /// One statement of the top level, with its recovery.
    fn top_statement(&mut self) -> StmtId {
        let first = self.mark();
        let start = self.here();
        match self.top_statement_kind(start) {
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

    /// One statement of the top level, after the attributes written before
    /// it. The attributes are read before whatever statement follows, and
    /// the names phase says which statement takes them (`lang.md` 2.2), so
    /// a misplaced one is a clear error there rather than a syntax error
    /// here. The span of the statement starts after them.
    fn top_statement_kind(&mut self, start: Span) -> Parsed<StmtId> {
        if !self.at_kind(TokenKind::Hash) {
            return self.top_statement_after_attributes(start);
        }
        let list_start = self.here();
        let attrs = self.attributes()?;
        let list = list_start.join(self.last_span());
        let start = self.here();
        let stmt = self.top_statement_after_attributes(start)?;
        self.builder.add_attributes(stmt, &attrs, list);
        Ok(stmt)
    }

    /// `#[attr, ...]`, where `attr` is `name [(expr, ...)]` (`lang.md` 2.1).
    fn attributes(&mut self) -> Parsed<Vec<Attr>> {
        self.bump();
        self.expect_only(TokenKind::LBracket)?;
        self.comma_list(TokenKind::RBracket, Self::attribute)
    }

    /// One attribute: a name, and the arguments in parentheses when they are
    /// written.
    fn attribute(&mut self) -> Parsed<Attr> {
        let name = self.name()?;
        if !self.at_kind(TokenKind::LParen) {
            let args = self.builder.add_expr_list(&[]);
            return Ok(Attr {
                name,
                args,
                span: name.span,
            });
        }
        let args = self.nested(|parser| {
            parser.bump();
            parser.comma_list(TokenKind::RParen, Self::expression)
        })?;
        let args = self.builder.add_expr_list(&args);
        let span = name.span.join(self.last_span());
        Ok(Attr { name, args, span })
    }

    /// One statement of the top level: an `external`, a definition, a forward
    /// declaration, or the tuple pattern that takes names from a module.
    /// Anything else is LUS0005, or LUS0001 when it is no statement at all.
    fn top_statement_after_attributes(&mut self, start: Span) -> Parsed<StmtId> {
        let is_pub = self.eat(TokenKind::KwPub).is_some();
        match self.peek() {
            TokenKind::KwExtern => {
                self.bump();
                let name = self.name()?;
                self.expect_only(TokenKind::Colon)?;
                self.extern_type = Some(self.mark());
                let ty = self.expression();
                self.extern_type = None;
                let ty = ty?;
                let symbol = match self.eat(TokenKind::Eq) {
                    Some(_) => Some(self.c_symbol()?),
                    None => None,
                };
                let end = self.expect_only(TokenKind::Semi)?;
                let stmt = Stmt::Extern {
                    is_pub,
                    name,
                    ty,
                    symbol,
                };
                Ok(self.builder.add_stmt(stmt, start.join(end)))
            }
            TokenKind::LParen if is_pub => {
                // `public` exports one name, so it stands inside the pattern,
                // before each entry it exports.
                Err(self.syntax_message(start, "`public`", "`public` goes before each name"))
            }
            TokenKind::Name => self.definition(start, is_pub),
            _ if is_pub => Err(self.syntax_error(&[TokenKind::KwExtern.describe(), "a name"])),
            _ => self.other_top_statement(start),
        }
    }

    /// The C symbol an `external` names after `=`: a string that holds a name
    /// of C, letters, digits and `_`, not first a digit (`lang.md` 2.2).
    fn c_symbol(&mut self) -> Parsed<Ident> {
        if !self.at_kind(TokenKind::Str) {
            return Err(self.syntax_error(&["a string that names a C symbol"]));
        }
        let span = self.bump().span;
        let text = self.text_of(span);
        let inner = text
            .strip_prefix('"')
            .and_then(|rest| rest.strip_suffix('"'))
            .unwrap_or("");
        let mut bytes = inner.bytes();
        let named = bytes
            .next()
            .is_some_and(|first| first == b'_' || first.is_ascii_alphabetic())
            && bytes.all(|byte| byte == b'_' || byte.is_ascii_alphanumeric());
        if !named {
            let found = text.to_string();
            return Err(self.syntax_message(
                span,
                &found,
                "a C symbol is a name of C: letters, digits and `_`, and not first a digit",
            ));
        }
        let sym = self.interner.intern(inner);
        Ok(Ident { sym, span })
    }

    /// `name = expr ;`, `name : expr = expr ;` or `name : expr ;`. A statement
    /// of the top level that starts with a name is one of these, but for an
    /// expression with no `:` in it, which is LUS0005.
    fn definition(&mut self, start: Span, is_pub: bool) -> Parsed<StmtId> {
        let name_before_colon = self.at_name_before(TokenKind::Colon);
        let name_before_eq = self.at_name_before(TokenKind::Eq);
        if !is_pub
            && !name_before_colon
            && !name_before_eq
            && self.shape() != Shape::Binding
            && !self.colon_ahead()
        {
            return Err(self.not_allowed(start, "an expression", Place::TopLevel));
        }
        let name = self.name()?;
        let ty = if self.eat(TokenKind::Colon).is_some() {
            Some(self.expression()?)
        } else {
            None
        };
        if ty.is_some()
            && let Some(end) = self.eat(TokenKind::Semi)
        {
            let stmt = Stmt::Def {
                is_pub,
                name,
                ty,
                value: None,
            };
            return Ok(self.builder.add_stmt(stmt, start.join(end)));
        }
        if ty.is_some() {
            self.expect(
                TokenKind::Eq,
                &[TokenKind::Eq.describe(), TokenKind::Semi.describe()],
            )?;
        } else {
            self.expect_only(TokenKind::Eq)?;
        }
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

    /// A statement of the top level that starts with neither `public`, `external`
    /// nor a name: the tuple pattern of a module, or an error.
    fn other_top_statement(&mut self, start: Span) -> Parsed<StmtId> {
        match self.shape() {
            Shape::Binding if self.at_kind(TokenKind::LParen) => {
                let pat = self.pattern(PatPlace::Module)?;
                self.expect_only(TokenKind::Eq)?;
                let value = self.expression()?;
                let end = self.expect_only(TokenKind::Semi)?;
                let stmt = Stmt::Let {
                    pat,
                    ty: None,
                    value,
                    exits: None,
                };
                Ok(self.builder.add_stmt(stmt, start.join(end)))
            }
            Shape::Binding if self.at_kind(TokenKind::LBracket) => {
                // The message of a list pattern, as everywhere else.
                Err(self.syntax_message_here(NO_LIST_PATTERN))
            }
            Shape::Binding if self.at_kind(TokenKind::KwMut) => {
                Err(self.not_allowed(start, "a write", Place::TopLevel))
            }
            Shape::Binding if starts_a_pattern(self.peek()) => {
                Err(self.not_allowed(start, "a pattern binding", Place::TopLevel))
            }
            Shape::Plain | Shape::Tail if starts_an_expression(self.peek()) => {
                Err(self.not_allowed(start, "an expression", Place::TopLevel))
            }
            _ => Err(self.syntax_error(&[A_STATEMENT])),
        }
    }

    /// `{ stmt* [expr] }`, where it stands as an operand. A block with no
    /// statement and one expression is that expression, and builds no node.
    pub(crate) fn block(&mut self) -> Parsed<ExprId> {
        self.block_of(false)
    }

    /// `{ stmt* [expr] }` as the body of a function, a lambda, a branch or a
    /// loop, which always keeps its node.
    pub(crate) fn body(&mut self) -> Parsed<ExprId> {
        self.block_of(true)
    }

    /// A block. `keep` says whether a block of one expression keeps its node.
    /// A missing `}` at the end of the file is one LUS0001 there.
    fn block_of(&mut self, keep: bool) -> Parsed<ExprId> {
        self.nested(|parser| {
            let open = parser.expect_only(TokenKind::LBrace)?;
            let mut stmts = Vec::new();
            let mut tail = None;
            loop {
                if parser.at_kind(TokenKind::RBrace) {
                    break;
                }
                if parser.at_kind(TokenKind::Eof) {
                    return Err(parser.syntax_error(&[TokenKind::RBrace.describe()]));
                }
                if parser.shape() == Shape::Tail {
                    // What is left before the `}` is the value of the block,
                    // which a statement of the top level is not either.
                    parser.top_level_only(parser.here())?;
                    let value = parser.expression()?;
                    if !parser.at_kind(TokenKind::RBrace) {
                        return Err(parser.syntax_error(&[
                            TokenKind::Semi.describe(),
                            TokenKind::RBrace.describe(),
                        ]));
                    }
                    tail = Some(value);
                    break;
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
            if !keep
                && stmts.is_empty()
                && let Some(value) = tail
            {
                return Ok(value);
            }
            let stmts = parser.builder.add_stmt_list(&stmts);
            let block = Expr::Block { stmts, tail };
            Ok(parser.builder.add_expr(block, open.join(close)))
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

    /// One statement of a block: a write, a binding or an expression with
    /// its `;`. A statement of the top level is LUS0005 here.
    fn block_statement_kind(&mut self, start: Span) -> Parsed<StmtId> {
        if self.at_kind(TokenKind::KwMut) {
            return self.write(start);
        }
        match self.shape() {
            Shape::Binding => {
                self.top_level_only(start)?;
                self.binding(start)
            }
            Shape::Plain | Shape::Tail => {
                self.top_level_only(start)?;
                let value = self.expression()?;
                let end = self.expect_only(TokenKind::Semi)?;
                Ok(self.builder.add_stmt(Stmt::Expr(value), start.join(end)))
            }
        }
    }

    /// `mutable name step* = expr ;`, a write to the place the path names. A
    /// statement that starts with `mutable` is one, and `mutable` stands nowhere
    /// else (`lang.md` 2.1).
    fn write(&mut self, start: Span) -> Parsed<StmtId> {
        self.bump();
        let head = self.name()?;
        let mut target = self.builder.add_expr(Expr::Name(head), head.span);
        let mut steps = 0;
        loop {
            match self.peek() {
                TokenKind::Dot if self.peek_ahead(1) == TokenKind::KwDeref => {
                    self.chain_step(&mut steps)?;
                    self.bump();
                    let end = self.bump().span;
                    let span = self.builder.expr_span(target).join(end);
                    target = self.builder.add_expr(Expr::Deref(target), span);
                }
                TokenKind::Dot if self.peek_ahead(1) == TokenKind::KwRef => {
                    self.bump();
                    return Err(self.syntax_message_here(REF_IN_A_WRITE));
                }
                TokenKind::Dot => {
                    self.chain_step(&mut steps)?;
                    self.bump();
                    let field = self.name()?;
                    let span = self.builder.expr_span(target).join(field.span);
                    let path = Expr::Path {
                        base: target,
                        field,
                    };
                    target = self.builder.add_expr(path, span);
                }
                TokenKind::LBracket => {
                    self.chain_step(&mut steps)?;
                    let index = self.nested(|parser| {
                        parser.bump();
                        let index = parser.expression()?;
                        parser.expect_only(TokenKind::RBracket)?;
                        Ok(index)
                    })?;
                    let span = self.builder.expr_span(target).join(self.last_span());
                    let step = Expr::Index {
                        base: target,
                        index,
                    };
                    target = self.builder.add_expr(step, span);
                }
                TokenKind::Eq => break,
                TokenKind::Semi | TokenKind::RBrace | TokenKind::Eof => {
                    return Err(self.syntax_error(&["`=`"]));
                }
                _ => return Err(self.syntax_message_here(A_WRITE_TARGET)),
            }
        }
        self.bump();
        let value = self.expression()?;
        let end = self.expect_only(TokenKind::Semi)?;
        Ok(self
            .builder
            .add_stmt(Stmt::Write { target, value }, start.join(end)))
    }

    /// Reports LUS0005 for what only the top level takes, where a statement
    /// of a block or its last expression starts: `public`, `external`, and a
    /// declaration with no value.
    fn top_level_only(&mut self, start: Span) -> Parsed<()> {
        let word = match self.peek() {
            TokenKind::KwPub => Some("`public`"),
            TokenKind::KwExtern => Some("`external`"),
            _ => None,
        };
        if let Some(word) = word {
            return Err(self.not_allowed(start, word, Place::Block));
        }
        if self.shape() != Shape::Binding && self.at_name_before(TokenKind::Colon) {
            let statement = "a declaration with no value";
            return Err(self.not_allowed(start, statement, Place::Block));
        }
        Ok(())
    }

    /// `name : expr = expr ;` or `pattern = expr [else { branch* }] ;`. With a
    /// declared type the pattern is a name, so the form is read from the two
    /// tokens in front.
    fn binding(&mut self, start: Span) -> Parsed<StmtId> {
        if self.at_name_before(TokenKind::Colon) {
            let name = self.name()?;
            let pat = self.builder.add_pat(Pat::Name(name), name.span);
            self.bump();
            let ty = self.expression()?;
            self.expect_only(TokenKind::Eq)?;
            let value = self.expression()?;
            let end = self.expect_only(TokenKind::Semi)?;
            let stmt = Stmt::Let {
                pat,
                ty: Some(ty),
                value,
                exits: None,
            };
            return Ok(self.builder.add_stmt(stmt, start.join(end)));
        }
        let pat = self.pattern(PatPlace::Nested)?;
        self.expect_only(TokenKind::Eq)?;
        let value = self.expression()?;
        let exits = if self.eat(TokenKind::KwElse).is_some() {
            self.expect_only(TokenKind::LBrace)?;
            let (branches, _) = self.branches()?;
            Some(branches)
        } else {
            None
        };
        let end = self.expect_only(TokenKind::Semi)?;
        let stmt = Stmt::Let {
            pat,
            ty: None,
            value,
            exits,
        };
        Ok(self.builder.add_stmt(stmt, start.join(end)))
    }
}

/// True when a pattern can start with this token.
fn starts_a_pattern(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Name
            | TokenKind::Underscore
            | TokenKind::LParen
            | TokenKind::Dot
            | TokenKind::LBracket
    )
}

/// True when an expression can start with this token.
fn starts_an_expression(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::KwType
            | TokenKind::KwTypeDef
            | TokenKind::KwFunction
            | TokenKind::KwMatch
            | TokenKind::KwLoop
            | TokenKind::KwSelf
            | TokenKind::KwSelfType
            | TokenKind::KwConst
            | TokenKind::KwFree
            | TokenKind::KwLinear
            | TokenKind::KwGhost
            | TokenKind::KwTracked
            | TokenKind::KwProp
            | TokenKind::KwAsync
            | TokenKind::KwAwait
            | TokenKind::Name
            | TokenKind::Underscore
            | TokenKind::Number
            | TokenKind::Str
            | TokenKind::Minus
            | TokenKind::Dot
            | TokenKind::LParen
            | TokenKind::LBracket
            | TokenKind::LBrace
    )
}
