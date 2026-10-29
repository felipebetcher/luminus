//! Expressions: the Pratt loop of the operators, the prefixes, the postfix
//! forms, and the primaries of `lang.md` 2.1.

use lus_diag::span::Span;

use crate::ast::{
    Arg, BinOp, Binder, Branch, CtorDecl, Expr, ExprId, FunctionData, Ident, LoopData, LoopState,
    MACHINE_NAMES, MachinePart, Mark, Range, TypeDefData,
};
use crate::parser::pat::PatPlace;
use crate::parser::{A_CONSTRUCTOR, AN_EXPRESSION, Bail, Parsed, Parser};
use crate::token::TokenKind;

/// How tightly an operator holds its two sides. The left power decides
/// whether the loop takes the operator, and the right one what its right side
/// may hold, so a left associative operator has the higher power on its right.
/// The seven levels are those of `lang.md` 2.1.
fn power(op: BinOp) -> (u8, u8) {
    match op {
        BinOp::Lt | BinOp::EqEq => (1, 2),
        BinOp::BitOr => (3, 4),
        BinOp::BitXor => (5, 6),
        BinOp::BitAnd => (7, 8),
        BinOp::Shl | BinOp::Shr => (9, 10),
        BinOp::Add | BinOp::Sub => (11, 12),
        BinOp::Mul | BinOp::Div | BinOp::Rem => (13, 14),
    }
}

/// The operator a token writes after an operand, when it writes one. There
/// `*` is the product and `-` the difference; where an operand starts they
/// are a mark and the sign of a literal.
fn operator(kind: TokenKind) -> Option<BinOp> {
    match kind {
        TokenKind::Plus => Some(BinOp::Add),
        TokenKind::Minus => Some(BinOp::Sub),
        TokenKind::Star => Some(BinOp::Mul),
        TokenKind::Slash => Some(BinOp::Div),
        TokenKind::Percent => Some(BinOp::Rem),
        TokenKind::Shl => Some(BinOp::Shl),
        TokenKind::Shr => Some(BinOp::Shr),
        TokenKind::Amp => Some(BinOp::BitAnd),
        TokenKind::Caret => Some(BinOp::BitXor),
        TokenKind::Pipe => Some(BinOp::BitOr),
        TokenKind::Lt => Some(BinOp::Lt),
        TokenKind::EqEq => Some(BinOp::EqEq),
        _ => None,
    }
}

/// True for the two operators that do not chain: `a < b < c` is an error.
fn compares(op: BinOp) -> bool {
    matches!(op, BinOp::Lt | BinOp::EqEq)
}

/// True when a mark written before a token of this kind is a mark, and not a
/// number or an operator (`lang.md` 2.1).
fn a_mark_goes_before(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Name
            | TokenKind::KwType
            | TokenKind::KwTypeDef
            | TokenKind::KwFunction
            | TokenKind::KwMatch
            | TokenKind::LParen
            | TokenKind::KwConst
            | TokenKind::KwSelfType
    )
}

/// One prefix of an operand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Prefix {
    /// `0`, `1`, `tracked` or `*`.
    Mark(Mark),
    /// `const`
    Const,
}

impl Prefix {
    /// Where the prefix stands among the others: a mark, then `const`
    /// (`lang.md` 2.1).
    fn rank(self) -> u8 {
        match self {
            Prefix::Mark(_) => 0,
            Prefix::Const => 1,
        }
    }

    /// How the prefix is written.
    fn spelling(self) -> &'static str {
        match self {
            Prefix::Mark(Mark::Zero) => "0",
            Prefix::Mark(Mark::One) => "1",
            Prefix::Mark(Mark::Tracked) => "tracked",
            Prefix::Mark(Mark::Many) => "*",
            Prefix::Const => "const",
        }
    }

    /// What may still come after this prefix, for the ordinary message.
    fn what_may_follow(self) -> &'static [&'static str] {
        match self {
            Prefix::Mark(_) => &["`const`", AN_EXPRESSION],
            Prefix::Const => &[AN_EXPRESSION],
        }
    }
}

/// Where `...` stands in a list of parameters: how many binders come
/// before it, and its span.
type Ellipsis = (u32, Span);

impl Parser<'_> {
    /// One expression.
    pub(crate) fn expression(&mut self) -> Parsed<ExprId> {
        self.operators(0)
    }

    /// The Pratt loop: it takes every operator that holds at least as tightly
    /// as `least`, and builds the tree left to right.
    fn operators(&mut self, least: u8) -> Parsed<ExprId> {
        self.nested(|parser| {
            // An operator stands from the first token of its left operand to
            // the last of its right one, the braces of a grouped operand
            // included.
            let start = parser.here();
            let mut lhs = parser.prefixed(None)?;
            // `<` and `==` have no associativity, so a second one in the same
            // loop is an error and not a nested tree.
            let mut compared = false;
            let mut steps = 0;
            while let Some(op) = operator(parser.peek()) {
                let (left, right) = power(op);
                if left < least {
                    break;
                }
                if compared && compares(op) {
                    return Err(parser.syntax_message_here("`<` and `==` do not chain"));
                }
                parser.chain_step(&mut steps)?;
                parser.bump();
                let rhs = parser.operators(right)?;
                let span = start.join(parser.last_span());
                lhs = parser.builder.add_expr(Expr::Binary { op, lhs, rhs }, span);
                compared = compares(op);
            }
            Ok(lhs)
        })
    }

    /// The prefix the parser is on, when it is on one. A number is a mark
    /// only when it is `0` or `1` and the next token may carry a mark, and so
    /// is `*`. `tracked` is always a mark.
    fn prefix_here(&self) -> Option<Prefix> {
        match self.peek() {
            TokenKind::KwTracked => Some(Prefix::Mark(Mark::Tracked)),
            TokenKind::KwConst => Some(Prefix::Const),
            TokenKind::Star if a_mark_goes_before(self.peek_ahead(1)) => {
                Some(Prefix::Mark(Mark::Many))
            }
            TokenKind::Number if a_mark_goes_before(self.peek_ahead(1)) => {
                match self.text_of(self.here()) {
                    "0" => Some(Prefix::Mark(Mark::Zero)),
                    "1" => Some(Prefix::Mark(Mark::One)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The prefixes of an operand and the operand. `last` is the prefix just
    /// taken, which the next one has to come after. A prefix binds looser
    /// than a postfix, so it is written on the whole operand with its calls,
    /// fields and indexes.
    fn prefixed(&mut self, last: Option<Prefix>) -> Parsed<ExprId> {
        let Some(prefix) = self.prefix_here() else {
            return self.operand();
        };
        if let Some(last) = last
            && prefix.rank() <= last.rank()
        {
            if prefix.rank() == last.rank() {
                return Err(self.syntax_error(last.what_may_follow()));
            }
            let message = format!("write `{} {} e`", prefix.spelling(), last.spelling());
            return Err(self.syntax_message_here(&message));
        }
        self.nested(|parser| {
            let start = parser.bump().span;
            let inner = parser.prefixed(Some(prefix))?;
            let span = start.join(parser.builder.expr_span(inner));
            let expr = match prefix {
                Prefix::Mark(mark) => Expr::Marked { mark, inner },
                Prefix::Const => Expr::Const(inner),
            };
            Ok(parser.builder.add_expr(expr, span))
        })
    }

    /// A primary and every `( args )`, `. name`, `. deref`, `. ref`, `. await`
    /// and `[ index ]` after it: `e.await` stands where a projection does, so
    /// `f().await.x` reads in the order it runs (`lang.md` 2.5). No postfix follows a primary that ends in `}`, so that a `.` after a
    /// block starts what comes next.
    fn operand(&mut self) -> Parsed<ExprId> {
        let mut expr = self.primary()?;
        if self.last_kind() == TokenKind::RBrace {
            return Ok(expr);
        }
        let mut steps = 0;
        loop {
            if matches!(
                self.peek(),
                TokenKind::LParen | TokenKind::Dot | TokenKind::LBracket
            ) {
                self.chain_step(&mut steps)?;
            }
            match self.peek() {
                TokenKind::LParen => {
                    let args = self.nested(|parser| {
                        parser.bump();
                        parser.comma_list(TokenKind::RParen, Self::argument)
                    })?;
                    let end = self.last_span();
                    let args = self.builder.add_args(&args);
                    let span = self.builder.expr_span(expr).join(end);
                    expr = self.builder.add_expr(Expr::Call { head: expr, args }, span);
                }
                TokenKind::Dot if self.peek_ahead(1) == TokenKind::KwDeref => {
                    self.bump();
                    let end = self.bump().span;
                    let span = self.builder.expr_span(expr).join(end);
                    expr = self.builder.add_expr(Expr::Deref(expr), span);
                }
                TokenKind::Dot if self.peek_ahead(1) == TokenKind::KwAwait => {
                    self.bump();
                    let end = self.bump().span;
                    let span = self.builder.expr_span(expr).join(end);
                    expr = self.builder.add_expr(Expr::Await(expr), span);
                }
                TokenKind::Dot if self.peek_ahead(1) == TokenKind::KwRef => {
                    self.bump();
                    let end = self.bump().span;
                    let span = self.builder.expr_span(expr).join(end);
                    expr = self.builder.add_expr(Expr::AddressOf(expr), span);
                }
                TokenKind::Dot => {
                    self.bump();
                    let field = self.name()?;
                    let span = self.builder.expr_span(expr).join(field.span);
                    expr = self
                        .builder
                        .add_expr(Expr::Path { base: expr, field }, span);
                }
                TokenKind::LBracket => {
                    let index = self.nested(|parser| {
                        parser.bump();
                        let index = parser.expression()?;
                        parser.expect_only(TokenKind::RBracket)?;
                        Ok(index)
                    })?;
                    let span = self.builder.expr_span(expr).join(self.last_span());
                    let index = Expr::Index { base: expr, index };
                    expr = self.builder.add_expr(index, span);
                }
                _ => return Ok(expr),
            }
        }
    }

    /// One primary.
    fn primary(&mut self) -> Parsed<ExprId> {
        let leaf = match self.peek() {
            TokenKind::KwType => Some(Expr::Type),
            TokenKind::KwSelf => Some(Expr::SelfFn),
            TokenKind::KwSelfType => Some(Expr::SelfType),
            TokenKind::Underscore => Some(Expr::Hole),
            _ => None,
        };
        if let Some(leaf) = leaf {
            let span = self.bump().span;
            return Ok(self.builder.add_expr(leaf, span));
        }
        match self.peek() {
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
            TokenKind::Minus if self.at_a_negative_literal() => {
                let sign = self.bump().span;
                let span = self.bump().span;
                let digits = self.text_of(span);
                let digits = self.interner.intern(digits);
                Ok(self
                    .builder
                    .add_expr(Expr::Negative(digits), sign.join(span)))
            }
            TokenKind::Str => {
                let span = self.bump().span;
                Ok(self.builder.add_expr(Expr::Str(span), span))
            }
            TokenKind::Dot => {
                // Where an operand is expected, a dot starts a constructor.
                let start = self.bump().span;
                let name = self.name()?;
                Ok(self
                    .builder
                    .add_expr(Expr::Ctor(name), start.join(name.span)))
            }
            TokenKind::LParen => self.parentheses(),
            TokenKind::LBracket => self.list(),
            TokenKind::LBrace => self.block(),
            TokenKind::KwTypeDef => self.type_def(),
            TokenKind::KwFunction => self.function(),
            TokenKind::KwMatch => self.match_expr(),
            TokenKind::KwLoop => self.loop_expr(),
            TokenKind::KwAsync => self.async_function(),
            _ => Err(self.syntax_error(&[AN_EXPRESSION])),
        }
    }

    /// `async function ...`: the mark goes before `function` alone, as
    /// `tracked` does (`lang.md` 2.5).
    fn async_function(&mut self) -> Parsed<ExprId> {
        let start = self.bump().span;
        for text in MACHINE_NAMES {
            self.interner.intern(text);
        }
        for text in MachinePart::numbered() {
            self.interner.intern(&text);
        }
        if !self.at_kind(TokenKind::KwFunction) {
            return Err(self.syntax_error(&[TokenKind::KwFunction.describe()]));
        }
        let function = self.function()?;
        let span = start.join(self.builder.expr_span(function));
        Ok(self.builder.add_expr(Expr::Async(function), span))
    }

    /// True on a `-` with a number right after it, nothing between: where an
    /// operand starts the two are one negative literal (`lang.md` 2.1).
    fn at_a_negative_literal(&self) -> bool {
        self.at_kind(TokenKind::Minus)
            && self.peek_ahead(1) == TokenKind::Number
            && self.here().end == self.span_ahead(1).start
    }

    /// `(` as a primary. The first entry decides: `name :` starts a tuple type,
    /// anything else a tuple value. Parentheses never group: `{ e }` does.
    /// One bare name, `(name)`, is the tuple value whose field `name` is the
    /// variable `name` (`lang.md` 2.13); any other entry alone is an error.
    fn parentheses(&mut self) -> Parsed<ExprId> {
        self.nested(|parser| {
            let open = parser.bump().span;
            if parser.at_kind(TokenKind::RParen) {
                let span = open.join(parser.here());
                let found = parser.found();
                return Err(parser.syntax_message(span, &found, "there is no empty tuple"));
            }
            if parser.at_name_before(TokenKind::Colon) {
                let binders = parser.comma_list(TokenKind::RParen, Self::tuple_binder)?;
                let span = open.join(parser.last_span());
                let binders = parser.builder.add_binders(&binders);
                return Ok(parser.builder.add_expr(Expr::TupleType(binders), span));
            }
            let args = parser.comma_list(TokenKind::RParen, Self::argument)?;
            let span = open.join(parser.last_span());
            if let [only] = args.as_slice()
                && only.name.is_none()
                && !matches!(parser.builder.expr(only.value), Expr::Name(_))
            {
                let found = TokenKind::RParen.describe();
                let message = "a list of one entry is not a value: write `{ x }`";
                return Err(parser.syntax_message(span, found, message));
            }
            let args = parser.builder.add_args(&args);
            Ok(parser.builder.add_expr(Expr::Tuple(args), span))
        })
    }

    /// One entry of a tuple type, which has to be a binder like the first.
    fn tuple_binder(&mut self) -> Parsed<Binder> {
        if !self.at_name_before(TokenKind::Colon) {
            return Err(self.syntax_message_here("`:` and `=` in one list"));
        }
        self.binder()
    }

    /// One argument of a call, or one element of a tuple value: `expr` or
    /// `name = expr`.
    fn argument(&mut self) -> Parsed<Arg> {
        if self.at_name_before(TokenKind::Colon) {
            return Err(self.syntax_message_here("an argument by name is `name = e`"));
        }
        let name = if self.at_name_before(TokenKind::Eq) {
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

    /// One binder: `name : type [= default]`.
    fn binder(&mut self) -> Parsed<Binder> {
        let name = self.name()?;
        self.expect_only(TokenKind::Colon)?;
        let ty = self.expression()?;
        let default = if self.eat(TokenKind::Eq).is_some() {
            Some(self.expression()?)
        } else {
            None
        };
        Ok(Binder { name, ty, default })
    }

    /// The binders of a list whose `(` the parser is on.
    fn binder_list(&mut self) -> Parsed<Range<Binder>> {
        let binders = self.nested(|parser| {
            parser.bump();
            parser.comma_list(TokenKind::RParen, Self::binder)
        })?;
        Ok(self.builder.add_binders(&binders))
    }

    /// The parameters of a function: binders, and at most one `...` after
    /// one of them, which ends the fixed parameters of a declared C function
    /// (`lang.md` 5). The binders after it, if any, are what a call passes
    /// after the fixed ones. Gives the binders, and with a `...` how many come
    /// before it and where it stands.
    fn parameter_list(&mut self) -> Parsed<(Range<Binder>, Option<Ellipsis>)> {
        let entries = self.nested(|parser| {
            parser.bump();
            parser.comma_list(TokenKind::RParen, |parser| {
                match parser.eat(TokenKind::Ellipsis) {
                    Some(span) => Ok(Err(span)),
                    None => parser.binder().map(Ok),
                }
            })
        })?;
        let mut binders = Vec::new();
        let mut variadic = None;
        for entry in &entries {
            match entry {
                Ok(binder) => binders.push(*binder),
                Err(at) => {
                    let message = if variadic.is_some() {
                        "`...` is written once: the parameters after the first are passed as C passes those of `...`"
                    } else if binders.is_empty() {
                        "`...` comes after a fixed parameter: C reads the arguments of `...` from one before them"
                    } else {
                        ""
                    };
                    if !message.is_empty() {
                        return Err(self.syntax_message(*at, "`...`", message));
                    }
                    let fixed = u32::try_from(binders.len()).unwrap_or(u32::MAX);
                    variadic = Some((fixed, *at));
                }
            }
        }
        Ok((self.builder.add_binders(&binders), variadic))
    }

    /// `[` as a primary: `[]`, `[e, ...]` or `[e; n]`, one node each.
    fn list(&mut self) -> Parsed<ExprId> {
        self.nested(|parser| {
            let open = parser.bump().span;
            if let Some(close) = parser.eat(TokenKind::RBracket) {
                let elems = parser.builder.add_expr_list(&[]);
                return Ok(parser.builder.add_expr(Expr::List(elems), open.join(close)));
            }
            let first = parser.expression()?;
            if parser.eat(TokenKind::Semi).is_some() {
                let count = parser.expression()?;
                let close = parser.expect_only(TokenKind::RBracket)?;
                let repeat = Expr::Repeat {
                    value: first,
                    count,
                };
                return Ok(parser.builder.add_expr(repeat, open.join(close)));
            }
            let mut elems = vec![first];
            let mut expected: &[&str] = &["`,`", "`;`", "`]`"];
            while parser.eat(TokenKind::Comma).is_some() {
                expected = &["`,`", "`]`"];
                if parser.at_kind(TokenKind::RBracket) {
                    break;
                }
                elems.push(parser.expression()?);
            }
            let close = parser.expect(TokenKind::RBracket, expected)?;
            let elems = parser.builder.add_expr_list(&elems);
            Ok(parser.builder.add_expr(Expr::List(elems), open.join(close)))
        })
    }

    /// `type [label] [(binders)] { ctor, ... }`.
    fn type_def(&mut self) -> Parsed<ExprId> {
        let start = self.bump().span;
        let label = self.optional_name();
        let params = if self.at_kind(TokenKind::LParen) {
            self.binder_list()?
        } else {
            Range::EMPTY
        };
        let (ctors, close) = self.nested(Self::ctor_list)?;
        let data = TypeDefData {
            label,
            params,
            ctors,
        };
        let id = self.builder.add_type_def(data);
        Ok(self.builder.add_expr(Expr::TypeDef(id), start.join(close)))
    }

    /// `{ ctor, ... }`, the body of a `type`, and the span of its `}`. A bad
    /// constructor costs that constructor only: the parser skips to the next
    /// `,` outside every bracket, or to the `}`.
    fn ctor_list(&mut self) -> Parsed<(Range<CtorDecl>, Span)> {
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
            match self.ctor_decl() {
                Ok(ctor) => {
                    ctors.push(ctor);
                    match self.peek() {
                        TokenKind::Comma => {
                            self.bump();
                        }
                        TokenKind::RBrace => {}
                        TokenKind::Semi => {
                            let _ = self.syntax_message_here("constructors are separated by `,`");
                            self.recover_ctor(self.mark());
                        }
                        _ => {
                            let _ = self.syntax_error(&[
                                TokenKind::Comma.describe(),
                                TokenKind::RBrace.describe(),
                            ]);
                            self.recover_ctor(self.mark());
                        }
                    }
                }
                Err(Bail) => {
                    if self.depth_error {
                        return Err(Bail);
                    }
                    self.recover_ctor(before);
                }
            }
            if self.mark() == before {
                self.bump();
            }
        }
        let close = self.bump().span;
        Ok((self.builder.add_ctors(&ctors), close))
    }

    /// Skips from `first` to the next `,` outside every bracket, which it
    /// takes, or to the `}` that closes the `type`, which it leaves.
    fn recover_ctor(&mut self, first: usize) {
        self.at = first;
        let mut depth = 0u32;
        loop {
            match self.peek() {
                TokenKind::Eof => return,
                TokenKind::Comma if depth == 0 => {
                    self.bump();
                    return;
                }
                TokenKind::RBrace if depth == 0 => return,
                TokenKind::LParen | TokenKind::LBrace | TokenKind::LBracket => depth += 1,
                TokenKind::RParen | TokenKind::RBrace | TokenKind::RBracket => {
                    depth = depth.saturating_sub(1);
                }
                _ => {}
            }
            self.bump();
        }
    }

    /// One constructor of a `type` body: `[pub] Name [(binders)] [: type]`.
    fn ctor_decl(&mut self) -> Parsed<CtorDecl> {
        let first = self.mark();
        let start = self.here();
        let is_pub = self.eat(TokenKind::KwPub).is_some();
        let name_span = self.expect(TokenKind::Name, &[A_CONSTRUCTOR])?;
        let name = self.ident(name_span);
        let fields = if self.at_kind(TokenKind::LParen) {
            self.binder_list()?
        } else {
            Range::EMPTY
        };
        let ty = if self.eat(TokenKind::Colon).is_some() {
            Some(self.expression()?)
        } else {
            None
        };
        let span = self.span_since(first, start);
        Ok(CtorDecl {
            is_pub,
            name,
            fields,
            ty,
            span,
        })
    }

    /// `function [label] ( ... )`. The first entry of the list decides
    /// (`lang.md` 2.1): `name :` is a function or a function type, `)` is read
    /// from what follows it, and anything else is a lambda.
    fn function(&mut self) -> Parsed<ExprId> {
        let declares_c = self.extern_type == Some(self.mark());
        let start = self.bump().span;
        let label = self.optional_name();
        if !self.at_kind(TokenKind::LParen) {
            return Err(self.syntax_error(&[TokenKind::LParen.describe()]));
        }
        let binders = (self.peek_ahead(1) == TokenKind::Name
            && self.peek_ahead(2) == TokenKind::Colon)
            || self.peek_ahead(1) == TokenKind::Ellipsis;
        if binders {
            return self.function_with_params(start, label, declares_c);
        }
        if self.peek_ahead(1) != TokenKind::RParen {
            if let Some(label) = label {
                let found = format!("`{}`", self.text_of(label.span));
                return Err(self.syntax_message(label.span, &found, "a lambda has no name"));
            }
            return self.lambda(start);
        }
        match self.peek_ahead(2) {
            TokenKind::LBrace if label.is_none() => self.lambda(start),
            _ => self.function_with_params(start, label, declares_c),
        }
    }

    /// A function or a function type: `( binders ) [-> result] [block]`. With
    /// no block it is a type, which has no label. `declares_c` is true for
    /// the type of an `extern`, the one place `...` may stand.
    fn function_with_params(
        &mut self,
        start: Span,
        label: Option<Ident>,
        declares_c: bool,
    ) -> Parsed<ExprId> {
        let (params, variadic) = self.parameter_list()?;
        let result = if self.eat(TokenKind::Arrow).is_some() {
            Some(self.result()?)
        } else {
            None
        };
        let body = if self.at_kind(TokenKind::LBrace) {
            Some(self.body()?)
        } else {
            None
        };
        if body.is_none()
            && let Some(label) = label
        {
            let found = format!("`{}`", self.text_of(label.span));
            return Err(self.syntax_message(label.span, &found, "a type has no label"));
        }
        let variadic = match variadic {
            Some((_, at)) if !declares_c || body.is_some() => {
                return Err(self.syntax_message(
                    at,
                    "`...`",
                    "`...` stands in the type of an `extern` alone: it declares a C function that takes more arguments, and the language defines none",
                ));
            }
            variadic => variadic.map(|(fixed, _)| fixed),
        };
        let data = FunctionData {
            label,
            params,
            variadic,
            result,
            body,
        };
        let id = self.builder.add_function(data);
        let span = start.join(self.last_span());
        Ok(self.builder.add_expr(Expr::Function(id), span))
    }

    /// What stands after the `->` of a function. A parenthesized list is a
    /// tuple type there, whatever its first entry, and one bare entry is
    /// allowed (`lang.md` 2.1). Anything else is an expression.
    fn result(&mut self) -> Parsed<ExprId> {
        if !self.at_kind(TokenKind::LParen) {
            return self.expression();
        }
        self.nested(|parser| {
            let open = parser.bump().span;
            if parser.at_kind(TokenKind::RParen) {
                let span = open.join(parser.here());
                let found = parser.found();
                return Err(parser.syntax_message(span, &found, "there is no empty tuple"));
            }
            let binders = parser.comma_list(TokenKind::RParen, Self::given)?;
            let span = open.join(parser.last_span());
            let binders = parser.builder.add_binders(&binders);
            Ok(parser.builder.add_expr(Expr::TupleType(binders), span))
        })
    }

    /// One entry of the tuple type of a result: a binder, or the bare name of
    /// a parameter, which is a field of that name with the parameter's type.
    fn given(&mut self) -> Parsed<Binder> {
        let bare = matches!(self.peek_ahead(1), TokenKind::Comma | TokenKind::RParen);
        if !(bare && self.at_kind(TokenKind::Name)) {
            return self.binder();
        }
        let name = self.name()?;
        let ty = self.builder.add_expr(Expr::Given, name.span);
        Ok(Binder {
            name,
            ty,
            default: None,
        })
    }

    /// `function (fields) { body }`, whose parameter types come from the
    /// context. A path is not a pattern here.
    fn lambda(&mut self, start: Span) -> Parsed<ExprId> {
        let params = self.nested(|parser| {
            parser.bump();
            parser.comma_list(TokenKind::RParen, |parser| parser.field_pat(false))
        })?;
        let params = self.builder.add_field_pats(&params);
        let body = self.body()?;
        let span = start.join(self.builder.expr_span(body));
        Ok(self.builder.add_expr(Expr::Lambda { params, body }, span))
    }

    /// `match e { branch* }`. The scrutinee is an expression with its
    /// prefixes.
    fn match_expr(&mut self) -> Parsed<ExprId> {
        let start = self.bump().span;
        let scrutinee = self.expression()?;
        if self.at_kind(TokenKind::KwAs) {
            return Err(self.syntax_message_here("put `as` on the branch"));
        }
        self.expect_only(TokenKind::LBrace)?;
        let (branches, close) = self.branches()?;
        let expr = Expr::Match {
            scrutinee,
            branches,
        };
        Ok(self.builder.add_expr(expr, start.join(close)))
    }

    /// The branches of a `match` or of an `else`, and the `}` that closes
    /// them. The `{` is taken by the caller. A branch is a pattern and a
    /// block, with nothing between two branches.
    pub(crate) fn branches(&mut self) -> Parsed<(Range<Branch>, Span)> {
        let branches = self.nested(|parser| {
            let mut branches = Vec::new();
            loop {
                if parser.at_kind(TokenKind::RBrace) {
                    break;
                }
                if parser.at_kind(TokenKind::Eof) {
                    return Err(parser.syntax_error(&[TokenKind::RBrace.describe()]));
                }
                let pat = parser.pattern(PatPlace::Nested)?;
                if !parser.at_kind(TokenKind::LBrace) {
                    return Err(parser.syntax_error(&[TokenKind::LBrace.describe()]));
                }
                let body = parser.body()?;
                branches.push(Branch { pat, body });
            }
            Ok(branches)
        })?;
        let close = self.bump().span;
        Ok((self.builder.add_branches(&branches), close))
    }

    /// `loop [label] ( state, ... ) [unbounded] { body }`.
    fn loop_expr(&mut self) -> Parsed<ExprId> {
        let start = self.bump().span;
        let label = self.optional_name();
        if !self.at_kind(TokenKind::LParen) {
            return Err(self.syntax_error(&[TokenKind::LParen.describe()]));
        }
        let states = self.nested(|parser| {
            parser.bump();
            parser.comma_list(TokenKind::RParen, Self::loop_state)
        })?;
        if self.at_kind(TokenKind::Arrow) {
            return Err(self.syntax_message_here("a loop has no result type: the binding does"));
        }
        let unbounded = self.eat(TokenKind::KwUnbounded).is_some();
        let body = self.body()?;
        let span = start.join(self.builder.expr_span(body));
        let states = self.builder.add_loop_states(&states);
        let data = LoopData {
            label,
            states,
            unbounded,
            body,
        };
        let id = self.builder.add_loop(data);
        Ok(self.builder.add_expr(Expr::Loop(id), span))
    }

    /// One state of a loop: `name [: type] [= start]`.
    fn loop_state(&mut self) -> Parsed<LoopState> {
        let name = self.name()?;
        let ty = if self.eat(TokenKind::Colon).is_some() {
            Some(self.expression()?)
        } else {
            None
        };
        let start = if self.eat(TokenKind::Eq).is_some() {
            Some(self.expression()?)
        } else {
            None
        };
        Ok(LoopState { name, ty, start })
    }
}
