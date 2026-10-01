//! The parser of the grammar of `lang.md` 2.1: the tokens of one file become
//! a tree.
//!
//! It is hand-written recursive descent with a Pratt loop for the operators.
//! Three rules hold everywhere, so that no input makes it panic, loop for ever
//! or run out of stack:
//!
//! - every loop consumes a token or stops;
//! - nesting is counted: every expression, block, pattern, prefix, bracket,
//!   `as` and `mut ... ->` is a level, and so is every step of a chain of
//!   postfixes or of operators, whose tree is as deep as the chain is long.
//!   Past [`MAX_DEPTH`] levels the parser reports LUS0007 and gives the
//!   statement up;
//! - an error unwinds to the statement it is in, which is then skipped to its
//!   `;`, so one statement reports at most one syntax error. The one
//!   exception is a constructor of a `type`, which costs that constructor
//!   only.

mod cursor;
mod expr;
mod pat;
mod stmt;

use lus_diag::codes::{
    CHARACTER_STARTS_NO_TOKEN, NESTING_TOO_DEEP, STATEMENT_NOT_ALLOWED, STRING_NOT_CLOSED,
    SYNTAX_ERROR,
};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{FileId, Loc, Span};

use crate::ast::{Ast, AstBuilder};
use crate::intern::Interner;
use crate::lexer::lex;
use crate::token::{Token, TokenKind};

/// How deep the parser may nest. Past it the parser reports LUS0007, which is
/// what keeps a hostile file from filling the stack.
const MAX_DEPTH: u32 = 256;

/// How `expected` names a name, which is written many ways.
const A_NAME: &str = "a name";
/// How `expected` names an expression.
const AN_EXPRESSION: &str = "an expression";
/// How `expected` names a pattern.
const A_PATTERN: &str = "a pattern";
/// How `expected` names a statement.
const A_STATEMENT: &str = "a statement";
/// What a pattern that starts with `[` is told, wherever it stands.
const NO_LIST_PATTERN: &str = "`[a, ..rest]` is not a pattern: write `.Cons(a, rest)`";
/// What a path in a pattern is told, wherever it stands but at the head of a
/// binding.
const A_PATH_IS_NO_PATTERN: &str = "a path is not a pattern: a write is `mut x.f = e`";
/// What a write with no path before its `=` is told.
const A_WRITE_TARGET: &str = "a write goes to a path: a name and its steps";
/// How `expected` names a constructor, in the body of a `type`.
const A_CONSTRUCTOR: &str = "a constructor";

/// Lexes and parses one file. It never fails and never panics: every input
/// gives a tree. When the lexer found a bad character or an open string the
/// diagnostics are its own only; otherwise the parser's follow them.
pub fn parse(file: FileId, text: &str, interner: &mut Interner) -> (Ast, Vec<Diagnostic>) {
    let (mut tokens, mut diags) = lex(file, text);
    name_the_library_ref(&mut tokens);
    // An error at the end of the file sits at the end of the last token, not
    // at the end of the text, so that nothing is ever reported on a line past
    // the last line the file has.
    let end = end_of_last_token(&tokens);
    if let Some(last) = tokens.last_mut()
        && last.kind == TokenKind::Eof
    {
        last.span = end;
    }
    let mut parser = Parser {
        file,
        text,
        tokens,
        end,
        at: 0,
        depth: 0,
        depth_error: false,
        reported_at_end: false,
        builder: AstBuilder::new(file),
        interner,
        diags: Vec::new(),
    };
    let top = parser.file_statements();
    // One cause gets one error, so a file the lexer found a bad character or
    // an open string in keeps its errors only. The tree is built either way.
    if !diags.iter().any(breaks_the_tokens) {
        diags.append(&mut parser.diags);
    }
    (parser.builder.finish(top), diags)
}

/// Makes a name of each `Ref` that is the name of the library and not the
/// word of the type of a reader. The word takes an operand, and none starts
/// with `:`, `,`, `)` or `=`; before a `(` it is the name too, applied, and
/// so it is after a dot, where no word stands.
fn name_the_library_ref(tokens: &mut [Token]) {
    for index in 0..tokens.len() {
        let Some(token) = tokens.get(index) else {
            continue;
        };
        if token.kind != TokenKind::KwRefType {
            continue;
        }
        let before = index.checked_sub(1).and_then(|at| tokens.get(at));
        let after = tokens.get(index + 1);
        let after_a_dot = before.is_some_and(|token| token.kind == TokenKind::Dot);
        let before_no_operand = after.is_some_and(|token| {
            matches!(
                token.kind,
                TokenKind::LParen
                    | TokenKind::Colon
                    | TokenKind::Comma
                    | TokenKind::RParen
                    | TokenKind::Eq
            )
        });
        if (after_a_dot || before_no_operand)
            && let Some(token) = tokens.get_mut(index)
        {
            token.kind = TokenKind::Name;
        }
    }
}

/// True for the two errors of the lexer that leave a token the language has no
/// place for, so that the parser's own error next to one is the same cause and
/// is dropped. An unknown escape is not one of them: the string is still one
/// whole token, so a syntax error beside it is a second cause.
fn breaks_the_tokens(diag: &Diagnostic) -> bool {
    diag.code == CHARACTER_STARTS_NO_TOKEN || diag.code == STRING_NOT_CLOSED
}

/// The empty span at the end of the last token of a file, which is where an
/// error found at the end of the file is reported. A file with no token has it
/// at offset 0.
fn end_of_last_token(tokens: &[Token]) -> Span {
    let last = tokens
        .iter()
        .rev()
        .find(|token| token.kind != TokenKind::Eof);
    Span::empty(last.map_or(0, |token| token.span.end))
}

/// What a parse gives back when it has reported an error and stopped. The
/// statement it happened in recovers, so it is the only error that statement
/// reports.
pub(crate) struct Bail;

/// A parse that gives a node, or that reported an error and stopped.
pub(crate) type Parsed<T> = Result<T, Bail>;

/// Where a statement or a `pub` was written, for LUS0005.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Place {
    /// Outside every block.
    TopLevel,
    /// Inside a block.
    Block,
    /// Inside a pattern that is not the tuple pattern of a statement of the
    /// top level.
    BelowTopLevel,
}

impl Place {
    /// How the data field `place` names it.
    fn name(self) -> &'static str {
        match self {
            Place::TopLevel => "the top level",
            Place::Block => "a block",
            Place::BelowTopLevel => "below the top level",
        }
    }

    /// How the message names it, with its preposition.
    fn phrase(self) -> &'static str {
        match self {
            Place::TopLevel => "at the top level",
            Place::Block => "in a block",
            Place::BelowTopLevel => "below the top level",
        }
    }
}

/// The state of one run over one file.
struct Parser<'a> {
    file: FileId,
    text: &'a str,
    tokens: Vec<Token>,
    /// The span of the `Eof` token: empty at the end of the last token of the
    /// file, and at offset 0 in a file with no token.
    end: Span,
    /// The index of the token the parser is on.
    at: usize,
    /// How many levels are open.
    depth: u32,
    /// True while LUS0007 is unwinding. Every statement inside the nesting
    /// gives up without a word of its own, and the statement of the top level
    /// clears it.
    depth_error: bool,
    /// True once a syntax error was reported at the end of the file. One is
    /// enough there, and both a statement and the block it is in would
    /// otherwise report it.
    reported_at_end: bool,
    builder: AstBuilder,
    interner: &'a mut Interner,
    diags: Vec<Diagnostic>,
}

impl Parser<'_> {
    /// The place `span` names in this file.
    fn loc(&self, span: Span) -> Loc {
        Loc::new(self.file, span)
    }

    /// Adds one error. A second syntax error at the end of the file is
    /// dropped: one is enough there.
    fn report(&mut self, diag: Diagnostic) {
        if diag.code == SYNTAX_ERROR && diag.loc.span == self.end {
            if self.reported_at_end {
                return;
            }
            self.reported_at_end = true;
        }
        self.diags.push(diag);
    }

    /// How a message names the token the parser is on: a name or a number by
    /// its text in backticks, any other token as [`TokenKind::describe`] says.
    fn found(&self) -> String {
        match self.peek() {
            TokenKind::Name | TokenKind::Number => format!("`{}`", self.text_of(self.here())),
            kind => kind.describe().to_string(),
        }
    }

    /// Reports LUS0001 at the token the parser is on, naming what could come
    /// there, and gives back [`Bail`]. This is the ordinary message of
    /// `lang.md` 2.1, for every error that has no message of its own.
    fn syntax_error(&mut self, expected: &[&str]) -> Bail {
        let span = self.here();
        let found = self.found();
        let message = format!("found {found}, expected {}", one_of(expected));
        let list = expected.iter().map(|word| Data::str(*word)).collect();
        let diag = Diagnostic::new(SYNTAX_ERROR, self.loc(span), message)
            .with_data("found", Data::str(found))
            .with_data("expected", Data::List(list));
        self.report(diag);
        Bail
    }

    /// Reports LUS0001 at `span` with a message of its own, for the errors
    /// where no list of tokens says what is wrong. `found` is what stands at
    /// the place of the error.
    fn syntax_message(&mut self, span: Span, found: &str, message: &str) -> Bail {
        let diag = Diagnostic::new(SYNTAX_ERROR, self.loc(span), message)
            .with_data("found", Data::str(found));
        self.report(diag);
        Bail
    }

    /// Reports LUS0001 with a message of its own at the token the parser is
    /// on.
    fn syntax_message_here(&mut self, message: &str) -> Bail {
        let span = self.here();
        let found = self.found();
        self.syntax_message(span, &found, message)
    }

    /// Reports LUS0007 at the token the parser is on. The error is reported
    /// once and unwinds to the statement of the top level, because a
    /// statement inside nesting that deep has nowhere to recover to.
    fn too_deep(&mut self) -> Bail {
        let span = self.here();
        let diag = Diagnostic::new(
            NESTING_TOO_DEEP,
            self.loc(span),
            format!(
                "the parser goes {MAX_DEPTH} levels deep: a bracket, a prefix, an operand, \
                 a step and an operator each count one"
            ),
        );
        self.report(diag);
        self.depth_error = true;
        Bail
    }

    /// Reports LUS0005 for what its place does not take.
    fn not_allowed(&mut self, span: Span, statement: &str, place: Place) -> Bail {
        let message = format!("{statement} is not allowed {}", place.phrase());
        let diag = Diagnostic::new(STATEMENT_NOT_ALLOWED, self.loc(span), message)
            .with_data("statement", Data::str(statement))
            .with_data("place", Data::str(place.name()));
        self.report(diag);
        Bail
    }

    /// Counts one level of nesting while `parse` runs, and reports LUS0007
    /// when it is one level too many.
    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        if self.depth >= MAX_DEPTH {
            return Err(self.too_deep());
        }
        self.depth += 1;
        let parsed = parse(self);
        self.depth = self.depth.saturating_sub(1);
        parsed
    }

    /// Counts one more step of a chain of postfixes or of operators. The tree
    /// of a chain is as deep as the chain is long, so a step counts as a level
    /// on top of the levels that are open, and one too many is LUS0007.
    fn chain_step(&mut self, steps: &mut u32) -> Parsed<()> {
        *steps = steps.saturating_add(1);
        if self.depth.saturating_add(*steps) > MAX_DEPTH {
            return Err(self.too_deep());
        }
        Ok(())
    }

    /// Skips what is left of a statement, as `lang.md` 2.1 says: to the `;`
    /// that ends it, which is the first one outside every brace and bracket
    /// the statement opened. It stops before a `}` that closes the block the
    /// statement is in, and at the end of the file.
    ///
    /// The scan starts again at `first`, the first token of the statement,
    /// because the depth that counts is the one it began at.
    ///
    /// Braces and square brackets count, parentheses do not: no `;` is rightly
    /// inside a pair of parentheses without a brace or a bracket between, so
    /// in `f(a; g(b);` the first `;` ends the bad statement. A brace resets
    /// the count of square brackets, so that a `[` no `]` closes cannot hide
    /// the rest of the file.
    fn recover(&mut self, first: usize, in_block: bool) {
        use crate::token::TokenKind::{Eof, LBrace, LBracket, RBrace, RBracket, Semi};
        self.at = first;
        let mut braces = 0u32;
        let mut brackets = 0u32;
        loop {
            match self.peek() {
                Eof => return,
                Semi if braces == 0 && brackets == 0 => {
                    self.bump();
                    return;
                }
                LBrace => {
                    braces += 1;
                    brackets = 0;
                }
                RBrace if braces == 0 && in_block => return,
                RBrace => {
                    braces = braces.saturating_sub(1);
                    brackets = 0;
                }
                LBracket => brackets += 1,
                RBracket => brackets = brackets.saturating_sub(1),
                _ => {}
            }
            self.bump();
        }
    }
}

/// The words of `expected`, joined as the message writes them.
fn one_of(words: &[&str]) -> String {
    let mut out = String::new();
    for (index, word) in words.iter().enumerate() {
        if index > 0 {
            out.push_str(if index + 1 == words.len() {
                " or "
            } else {
                ", "
            });
        }
        out.push_str(word);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Expr, Stmt};
    use crate::print::print_ast;

    /// Parses `source` and gives its printed tree and its diagnostics.
    fn parse_text(source: &str) -> (String, Vec<Diagnostic>) {
        let mut interner = Interner::new();
        let (ast, diags) = parse(FileId::new(0), source, &mut interner);
        (print_ast(&ast, source, &interner), diags)
    }

    /// The codes `source` gives, in the order they come out.
    fn codes_of(source: &str) -> Vec<u16> {
        parse_text(source)
            .1
            .iter()
            .map(|diag| diag.code.0)
            .collect()
    }

    #[test]
    fn an_empty_text_gives_an_empty_tree() {
        let (tree, diags) = parse_text("");
        assert_eq!(tree, "");
        assert!(diags.is_empty());
    }

    #[test]
    fn a_text_of_white_space_and_comments_gives_an_empty_tree() {
        let (tree, diags) = parse_text("// nothing\n\n  \n");
        assert_eq!(tree, "");
        assert!(diags.is_empty());
    }

    #[test]
    fn a_bad_character_or_an_open_string_is_the_only_error() {
        assert_eq!(codes_of("x = 1 \u{00a7} ;"), vec![2]);
        assert_eq!(codes_of("x = \"not closed\ny = 1;\n"), vec![3]);
        assert_eq!(codes_of("x = a > b;"), vec![2]);
    }

    #[test]
    fn an_unknown_escape_does_not_silence_the_parser() {
        assert_eq!(codes_of("x = \"a\\q\";\ny = (b);\n"), vec![4, 1]);
    }

    #[test]
    fn the_end_of_the_file_is_the_end_of_its_last_token() {
        let source = "f = function () -> R {\n    a;\n";
        let (_, diags) = parse_text(source);
        let [diag] = diags.as_slice() else {
            panic!("one error, not {diags:?}");
        };
        assert_eq!(diag.loc.span, Span::empty(29));
    }

    #[test]
    fn a_file_with_no_token_ends_at_offset_zero() {
        let tokens = lex(FileId::new(0), "// nothing\n").0;
        assert_eq!(end_of_last_token(&tokens), Span::empty(0));
        let tokens = lex(FileId::new(0), "x\n").0;
        assert_eq!(end_of_last_token(&tokens), Span::empty(1));
    }

    #[test]
    fn a_definition_holds_its_name_and_its_value() {
        let mut interner = Interner::new();
        let source = "x = 1;";
        let (ast, diags) = parse(FileId::new(0), source, &mut interner);
        assert!(diags.is_empty());
        let stmts = ast.stmt_list(ast.top);
        let [only] = stmts else {
            panic!("one statement, not {}", stmts.len());
        };
        let Stmt::Def {
            is_pub,
            name,
            ty,
            value,
        } = *ast.stmt(*only)
        else {
            panic!("a definition, not {:?}", ast.stmt(*only));
        };
        assert!(!is_pub);
        assert_eq!(interner.get(name.sym), "x");
        assert!(ty.is_none());
        let value = value.expect("a value");
        assert!(matches!(ast.expr(value), Expr::Number(_)));
        assert_eq!(ast.stmt_span(*only), Span::new(0, 6));
        assert_eq!(ast.expr_span(value), Span::new(4, 5));
    }

    #[test]
    fn a_name_or_a_number_is_found_by_its_text() {
        let (_, diags) = parse_text("x = a b;");
        let [diag] = diags.as_slice() else {
            panic!("one error, not {diags:?}");
        };
        assert_eq!(diag.message, "found `b`, expected `;`");
        let (_, diags) = parse_text("x = a 12;");
        assert_eq!(
            diags.first().map(|diag| diag.message.as_str()),
            Some("found `12`, expected `;`")
        );
    }

    #[test]
    fn one_of_joins_the_words_of_a_message() {
        assert_eq!(one_of(&["`;`"]), "`;`");
        assert_eq!(one_of(&["`;`", "`,`"]), "`;` or `,`");
        assert_eq!(one_of(&["`;`", "`,`", "a name"]), "`;`, `,` or a name");
        assert_eq!(one_of(&[]), "");
    }

    #[test]
    fn a_place_names_itself_for_the_message_and_for_the_data() {
        assert_eq!(Place::TopLevel.name(), "the top level");
        assert_eq!(Place::Block.phrase(), "in a block");
        assert_eq!(Place::BelowTopLevel.phrase(), "below the top level");
    }
}
