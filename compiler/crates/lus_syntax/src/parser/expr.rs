//! Expressions: the Pratt loop of P7, the postfix forms of P8, and the forms
//! of P11 that start with a keyword.

use lus_diag::span::Span;

use crate::ast::{
    Arg, BinOp, Binder, Branch, CtorDecl, Ends, Expr, ExprId, FunctionData, Ident, LoopData,
    LoopState, Mark, MatchData, Range, TupleTypeData, TypeDefData,
};
use crate::parser::{A_BINDER, A_CONSTRUCTOR, AN_EXPRESSION, Bail, Parsed, Parser};
use crate::token::TokenKind;

/// How tightly an operator holds its two sides (P7). The left power decides
/// whether the loop takes the operator, and the right one what its right side
/// may hold, so a left associative operator has the higher power on its right.
fn power(op: BinOp) -> (u8, u8) {
    match op {
        BinOp::Lt | BinOp::EqEq => (1, 2),
        BinOp::Add | BinOp::Sub => (3, 4),
        BinOp::Div => (5, 6),
    }
}

/// The operator a token writes, when it writes one.
fn operator(kind: TokenKind) -> Option<BinOp> {
    match kind {
        TokenKind::Plus => Some(BinOp::Add),
        TokenKind::Minus => Some(BinOp::Sub),
        TokenKind::Slash => Some(BinOp::Div),
        TokenKind::Lt => Some(BinOp::Lt),
        TokenKind::EqEq => Some(BinOp::EqEq),
        _ => None,
    }
}

/// True for the two operators that do not chain: `a < b < c` is an error.
fn compares(op: BinOp) -> bool {
    matches!(op, BinOp::Lt | BinOp::EqEq)
}

impl Parser<'_> {
    /// One expression.
    pub(crate) fn expression(&mut self) -> Parsed<ExprId> {
        self.operators(0, false)
    }

    /// One expression in a place where the `{` that follows belongs to the form
    /// around it (P3): the result of a function, a measure, the scrutinee of a
    /// `match`. Only a bare block is refused; a form that starts with a keyword
    /// still owns its braces.
    pub(crate) fn expression_no_block(&mut self) -> Parsed<ExprId> {
        self.operators(0, true)
    }

    /// The Pratt loop: it takes every operator that holds at least as tightly
    /// as `least`, and builds the tree left to right.
    fn operators(&mut self, least: u8, no_block: bool) -> Parsed<ExprId> {
        self.nested(|parser| {
            let mut lhs = parser.postfix(no_block)?;
            // `<` and `==` have no associativity, so a second one in the same
            // loop is an error and not a nested tree.
            let mut compared = false;
            while let Some(op) = operator(parser.peek()) {
                let (left, right) = power(op);
                if left < least {
                    break;
                }
                if compared && compares(op) {
                    let span = parser.here();
                    let found = parser.peek().describe();
                    let message = "`<` and `==` do not chain";
                    return Err(parser.syntax_message(span, found, message));
                }
                parser.bump();
                let rhs = parser.operators(right, no_block)?;
                let span = parser
                    .builder
                    .expr_span(lhs)
                    .join(parser.builder.expr_span(rhs));
                lhs = parser.builder.add_expr(Expr::Binary { op, lhs, rhs }, span);
                compared = compares(op);
            }
            Ok(lhs)
        })
    }

    /// A primary expression and every `( args )` and `. name` after it (P8).
    fn postfix(&mut self, no_block: bool) -> Parsed<ExprId> {
        let mut expr = self.primary(no_block)?;
        loop {
            match self.peek() {
                TokenKind::LParen => {
                    self.bump();
                    let args = self.comma_list(TokenKind::RParen, Self::argument)?;
                    let end = self.last_span();
                    let args = self.builder.add_args(&args);
                    let span = self.builder.expr_span(expr).join(end);
                    let call = Expr::Call { callee: expr, args };
                    expr = self.builder.add_expr(call, span);
                }
                TokenKind::Dot => {
                    self.bump();
                    let field = self.name()?;
                    let span = self.builder.expr_span(expr).join(field.span);
                    let path = Expr::Path { base: expr, field };
                    expr = self.builder.add_expr(path, span);
                }
                _ => return Ok(expr),
            }
        }
    }

    /// One primary expression (P11).
    fn primary(&mut self, no_block: bool) -> Parsed<ExprId> {
        match self.peek() {
            TokenKind::KwType => {
                let span = self.bump().span;
                Ok(self.builder.add_expr(Expr::Type, span))
            }
            TokenKind::Underscore => {
                let span = self.bump().span;
                Ok(self.builder.add_expr(Expr::Hole, span))
            }
            TokenKind::Name => {
                let span = self.bump().span;
                let name = self.ident(span);
                Ok(self.builder.add_expr(Expr::Name(name), span))
            }
            TokenKind::Number => {
                let span = self.bump().span;
                let digits = self.text_of(span);
                let digits = self.interner.intern(digits);
                Ok(self.builder.add_expr(Expr::Number(digits), span))
            }
            TokenKind::Str => {
                let span = self.bump().span;
                Ok(self.builder.add_expr(Expr::Str(span), span))
            }
            TokenKind::LParen => self.parentheses(),
            TokenKind::LBrace if !no_block => self.block(),
            TokenKind::KwTypeDef => self.type_def(),
            TokenKind::KwFunction => self.function_or_lambda(),
            TokenKind::KwTuple => self.tuple_type(),
            TokenKind::KwMatch => self.match_expr(),
            TokenKind::KwLoop => self.loop_expr(),
            _ => Err(self.syntax_error(&[AN_EXPRESSION])),
        }
    }

    /// `( expr )` is grouping and has no node of its own. Two elements or more
    /// are a tuple, and an element may pass a field by name (P6).
    fn parentheses(&mut self) -> Parsed<ExprId> {
        let open = self.bump().span;
        if self.at_kind(TokenKind::RParen) {
            // P14: the span of these three is the pair of parentheses.
            let span = open.join(self.here());
            let found = self.peek().describe();
            return Err(self.syntax_message(span, found, "there is no empty tuple"));
        }
        let mut elems = Vec::new();
        let mut comma = false;
        loop {
            if self.at_kind(TokenKind::RParen) {
                break;
            }
            if self.at_kind(TokenKind::Eof) {
                return Err(self.syntax_error(&[TokenKind::RParen.describe()]));
            }
            elems.push(self.argument()?);
            comma = self.eat(TokenKind::Comma).is_some();
            if !comma {
                break;
            }
        }
        let close = self.expect(
            TokenKind::RParen,
            &[TokenKind::Comma.describe(), TokenKind::RParen.describe()],
        )?;
        if let [only] = elems.as_slice() {
            if !comma && only.name.is_none() {
                // Grouping: the expression keeps its own span.
                return Ok(only.value);
            }
            let found = TokenKind::RParen.describe();
            let span = open.join(close);
            return Err(self.syntax_message(span, found, "there is no tuple of one"));
        }
        let elems = self.builder.add_args(&elems);
        Ok(self
            .builder
            .add_expr(Expr::Tuple { elems }, open.join(close)))
    }

    /// One argument of a call, or one element of a tuple. A name and a `:` in
    /// front pass an implicit field by name, and `decreases` is a name there
    /// (P5).
    fn argument(&mut self) -> Parsed<Arg> {
        let named = matches!(self.peek(), TokenKind::Name | TokenKind::KwDecreases)
            && self.peek_ahead(1) == TokenKind::Colon;
        let name = if named {
            let span = self.bump().span;
            let name = self.ident(span);
            self.bump();
            Some(name)
        } else {
            None
        };
        let value = self.expression()?;
        Ok(Arg { name, value })
    }

    /// One binder: `[1|*] name : type`. No mark is erased, and a number that is
    /// not the mark `1` is an error (P4).
    fn binder(&mut self) -> Parsed<Binder> {
        let mark = match self.peek() {
            TokenKind::Star => {
                self.bump();
                Mark::Many
            }
            TokenKind::Number => {
                let one = self.text_of(self.here()) == "1";
                if !one || self.peek_ahead(1) != TokenKind::Name {
                    return Err(self.syntax_error(&[A_BINDER]));
                }
                self.bump();
                Mark::One
            }
            _ => Mark::Erased,
        };
        let name = self.name()?;
        self.expect_only(TokenKind::Colon)?;
        let ty = self.expression()?;
        Ok(Binder { mark, name, ty })
    }

    /// `type [Self] [(binders)] { ctor; ... }`. With no parentheses the type has
    /// no parameters at all, which is not an empty list.
    fn type_def(&mut self) -> Parsed<ExprId> {
        let start = self.bump().span;
        let self_name = self.optional_name();
        let params = if self.eat(TokenKind::LParen).is_some() {
            let binders = self.comma_list(TokenKind::RParen, Self::binder)?;
            Some(self.builder.add_binders(&binders))
        } else {
            None
        };
        self.expect_only(TokenKind::LBrace)?;
        let mut ctors = Vec::new();
        loop {
            if self.at_kind(TokenKind::RBrace) {
                break;
            }
            if self.at_kind(TokenKind::Eof) {
                return Err(self.syntax_error(&[TokenKind::RBrace.describe()]));
            }
            let before = self.mark();
            // P13 again: one constructor is what a constructor's error costs.
            match self.ctor_decl() {
                Ok(ctor) => ctors.push(ctor),
                Err(Bail) => {
                    if self.depth_error {
                        return Err(Bail);
                    }
                    self.recover(before, true);
                }
            }
            if self.mark() == before {
                self.bump();
            }
        }
        let close = self.bump().span;
        let ctors = self.builder.add_ctors(&ctors);
        let data = TypeDefData {
            self_name,
            params,
            ctors,
        };
        let id = self.builder.add_type_def(data);
        Ok(self.builder.add_expr(Expr::TypeDef(id), start.join(close)))
    }

    /// One constructor of a `type` body, and the `;` that ends it. The span of
    /// the constructor stops before that `;`.
    fn ctor_decl(&mut self) -> Parsed<CtorDecl> {
        let first = self.mark();
        let start = self.here();
        let is_pub = self.eat(TokenKind::KwPub).is_some();
        // P13: a constructor is what belongs here, so that is what is expected.
        let name_span = self.expect(TokenKind::Name, &[A_CONSTRUCTOR])?;
        let name = self.ident(name_span);
        let fields = if self.eat(TokenKind::LParen).is_some() {
            let binders = self.comma_list(TokenKind::RParen, Self::binder)?;
            Some(self.builder.add_binders(&binders))
        } else {
            None
        };
        let result = if self.eat(TokenKind::Colon).is_some() {
            Some(self.expression()?)
        } else {
            None
        };
        let span = self.span_since(first, start);
        self.expect_only(TokenKind::Semi)?;
        Ok(CtorDecl {
            is_pub,
            name,
            fields,
            result,
            span,
        })
    }

    /// `function [self] (binders) -> result [decreases m] [{ body }]`, or the
    /// lambda `function (fields) { body }`. The `)` that closes the list says
    /// which: an `->` after it makes it a function (P2).
    fn function_or_lambda(&mut self) -> Parsed<ExprId> {
        let start = self.bump().span;
        let has_name = self.at_kind(TokenKind::Name);
        let ahead = usize::from(has_name);
        if self.peek_ahead(ahead) != TokenKind::LParen {
            if has_name {
                self.bump();
            }
            return Err(self.syntax_error(&[TokenKind::LParen.describe()]));
        }
        let arrow = self.after_closing_paren(self.mark().saturating_add(ahead)) == TokenKind::Arrow;
        if !arrow {
            if has_name {
                // A lambda takes its types from the context and has no name to
                // recurse by, so the name says the writer meant a function.
                let span = self.here();
                let found = self.peek().describe();
                let message = "a function with a name declares its result: \
                    write `-> T` after the `)`, or drop the name";
                return Err(self.syntax_message(span, found, message));
            }
            return self.lambda(start);
        }
        let self_name = self.optional_name();
        self.bump();
        let binders = self.comma_list(TokenKind::RParen, Self::binder)?;
        self.expect_only(TokenKind::Arrow)?;
        let result = self.expression_no_block()?;
        let decreases = if self.eat(TokenKind::KwDecreases).is_some() {
            Some(self.expression_no_block()?)
        } else {
            None
        };
        // P3: the `{` here is the body of this function, and of no other.
        let body = if self.at_kind(TokenKind::LBrace) {
            Some(self.block()?)
        } else {
            None
        };
        let end = self.last_span();
        let binders = self.builder.add_binders(&binders);
        let data = FunctionData {
            self_name,
            binders,
            result,
            decreases,
            body,
        };
        let id = self.builder.add_function(data);
        Ok(self.builder.add_expr(Expr::Function(id), start.join(end)))
    }

    /// `function (fields) { body }`, whose parameter types come from the
    /// context. A path is not a pattern here (P9).
    fn lambda(&mut self, start: Span) -> Parsed<ExprId> {
        self.bump();
        let params = self.comma_list(TokenKind::RParen, |parser| parser.field_pat(false))?;
        let params = self.builder.add_field_pats(&params);
        let body = self.block()?;
        let span = start.join(self.builder.expr_span(body));
        Ok(self.builder.add_expr(Expr::Lambda { params, body }, span))
    }

    /// `tuple [self] (binders)`.
    fn tuple_type(&mut self) -> Parsed<ExprId> {
        let start = self.bump().span;
        let self_name = self.optional_name();
        self.expect_only(TokenKind::LParen)?;
        let binders = self.comma_list(TokenKind::RParen, Self::binder)?;
        let end = self.last_span();
        let binders = self.builder.add_binders(&binders);
        let data = TupleTypeData { self_name, binders };
        let id = self.builder.add_tuple_type(data);
        Ok(self.builder.add_expr(Expr::TupleType(id), start.join(end)))
    }

    /// `match e [as x return T] { branch, ... }`.
    fn match_expr(&mut self) -> Parsed<ExprId> {
        let start = self.bump().span;
        let scrutinee = self.expression_no_block()?;
        let motive = if self.eat(TokenKind::KwAs).is_some() {
            let name = self.name()?;
            self.expect_only(TokenKind::KwReturn)?;
            Some((name, self.expression_no_block()?))
        } else {
            None
        };
        self.expect_only(TokenKind::LBrace)?;
        let (branches, close) = self.branches()?;
        let data = MatchData {
            scrutinee,
            motive,
            branches,
        };
        let id = self.builder.add_match(data);
        Ok(self.builder.add_expr(Expr::Match(id), start.join(close)))
    }

    /// The branches of a `match` or of an `else`, and the `}` that closes them.
    /// The `{` is taken by the caller.
    pub(crate) fn branches(&mut self) -> Parsed<(Range<Branch>, Span)> {
        let branches = self.comma_list(TokenKind::RBrace, Self::branch)?;
        let close = self.last_span();
        Ok((self.builder.add_branches(&branches), close))
    }

    /// One branch: `pattern => expr`. A path is not a pattern here (P9).
    fn branch(&mut self) -> Parsed<Branch> {
        let pat = self.pattern(false)?;
        self.expect_only(TokenKind::FatArrow)?;
        let body = self.expression()?;
        Ok(Branch { pat, body })
    }

    /// `loop name (state, ...) [-> R] (decreases m | unbounded) { body }`.
    fn loop_expr(&mut self) -> Parsed<ExprId> {
        let start = self.bump().span;
        let name = self.name()?;
        self.expect_only(TokenKind::LParen)?;
        let state = self.comma_list(TokenKind::RParen, Self::loop_state)?;
        let result = if self.eat(TokenKind::Arrow).is_some() {
            Some(self.expression_no_block()?)
        } else {
            None
        };
        let ends = match self.peek() {
            TokenKind::KwDecreases => {
                self.bump();
                Ends::Decreases(self.expression_no_block()?)
            }
            TokenKind::KwUnbounded => {
                self.bump();
                Ends::Unbounded
            }
            // A loop that says nothing about how it ends is an error, so a
            // missing proof of termination is never silent.
            _ => {
                return Err(self.syntax_error(&[
                    TokenKind::KwDecreases.describe(),
                    TokenKind::KwUnbounded.describe(),
                ]));
            }
        };
        let body = self.block()?;
        let span = start.join(self.builder.expr_span(body));
        let state = self.builder.add_loop_states(&state);
        let data = LoopData {
            name,
            state,
            result,
            ends,
            body,
        };
        let id = self.builder.add_loop(data);
        Ok(self.builder.add_expr(Expr::Loop(id), span))
    }

    /// One state variable of a loop: `name [: type] [= init]`.
    fn loop_state(&mut self) -> Parsed<LoopState> {
        let name = self.name()?;
        let ty = if self.eat(TokenKind::Colon).is_some() {
            Some(self.expression()?)
        } else {
            None
        };
        let init = if self.eat(TokenKind::Eq).is_some() {
            Some(self.expression()?)
        } else {
            None
        };
        Ok(LoopState { name, ty, init })
    }

    /// The self name of a `function`, a `tuple` or a `type`, when one is
    /// written.
    fn optional_name(&mut self) -> Option<Ident> {
        if self.at_kind(TokenKind::Name) {
            let span = self.bump().span;
            Some(self.ident(span))
        } else {
            None
        }
    }
}
