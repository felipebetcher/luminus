//! The lexer: from the text of a file to a vector of tokens.

use lus_diag::codes::{CHARACTER_STARTS_NO_TOKEN, Code, STRING_NOT_CLOSED, UNKNOWN_ESCAPE};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{FileId, Loc, Span};

use crate::token::{Token, TokenKind};

/// Reads `text` as the file `file`. The tokens always end with one `Eof` whose
/// span is empty at the end of the text. It never fails: a character that
/// starts no token becomes an `Error` token with a diagnostic beside it.
pub fn lex(file: FileId, text: &str) -> (Vec<Token>, Vec<Diagnostic>) {
    let mut lexer = Lexer {
        file,
        text,
        at: 0,
        tokens: Vec::new(),
        diags: Vec::new(),
    };
    lexer.run();
    (lexer.tokens, lexer.diags)
}

/// The bytes of a string literal, quotes and escapes taken off. `literal` is
/// the text of a `Str` token, with its quotes. A bad escape is kept as it is
/// written and a missing closing quote is tolerated, so this never fails.
pub fn unescape(literal: &str) -> Vec<u8> {
    let body = literal.strip_prefix('"').unwrap_or(literal);
    let bytes = body.as_bytes();
    let mut out = Vec::new();
    let mut at = 0;
    while let Some(&byte) = bytes.get(at) {
        if byte == b'"' {
            // The closing quote. Anything after it is not part of the string.
            break;
        }
        if byte != b'\\' {
            out.push(byte);
            at += 1;
            continue;
        }
        match bytes.get(at + 1) {
            Some(b'n') => push_escape(&mut out, b'\n', &mut at),
            Some(b't') => push_escape(&mut out, b'\t', &mut at),
            Some(b'\\') => push_escape(&mut out, b'\\', &mut at),
            Some(b'"') => push_escape(&mut out, b'"', &mut at),
            Some(b'0') => push_escape(&mut out, 0, &mut at),
            Some(b'x') => match hex_byte(bytes.get(at + 2), bytes.get(at + 3)) {
                Some(value) => {
                    out.push(value);
                    at += 4;
                }
                // Not an escape, so the backslash stands for itself and the
                // loop copies what follows it as it is written.
                None => keep_backslash(&mut out, &mut at),
            },
            _ => keep_backslash(&mut out, &mut at),
        }
    }
    out
}

/// Writes the byte an escape of two characters stands for.
fn push_escape(out: &mut Vec<u8>, byte: u8, at: &mut usize) {
    out.push(byte);
    *at += 2;
}

/// Keeps a backslash that starts no escape. What follows it is copied by the
/// next turn of the loop, and it is never a quote or a backslash, so it cannot
/// be read as the end of the string or as another escape.
fn keep_backslash(out: &mut Vec<u8>, at: &mut usize) {
    out.push(b'\\');
    *at += 1;
}

/// The byte two hexadecimal digits write, or nothing when they are not two
/// hexadecimal digits.
fn hex_byte(high: Option<&u8>, low: Option<&u8>) -> Option<u8> {
    let high = digit(*high?)?;
    let low = digit(*low?)?;
    Some(high * 16 + low)
}

/// The value of one hexadecimal digit, in either case.
fn digit(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

/// The state of one run over one file.
struct Lexer<'a> {
    file: FileId,
    text: &'a str,
    /// Where the next token starts. It is always on a character boundary.
    at: usize,
    tokens: Vec<Token>,
    diags: Vec<Diagnostic>,
}

impl Lexer<'_> {
    /// Reads the whole text and ends the token list with `Eof`.
    fn run(&mut self) {
        loop {
            self.skip_trivia();
            let Some(byte) = self.byte(self.at) else {
                let end = offset(self.text.len());
                self.tokens
                    .push(Token::new(TokenKind::Eof, Span::empty(end)));
                return;
            };
            match byte {
                b'(' => self.punctuation(TokenKind::LParen, 1),
                b')' => self.punctuation(TokenKind::RParen, 1),
                b'{' => self.punctuation(TokenKind::LBrace, 1),
                b'}' => self.punctuation(TokenKind::RBrace, 1),
                b'[' => self.punctuation(TokenKind::LBracket, 1),
                b']' => self.punctuation(TokenKind::RBracket, 1),
                b',' => self.punctuation(TokenKind::Comma, 1),
                b':' => self.punctuation(TokenKind::Colon, 1),
                b';' => self.punctuation(TokenKind::Semi, 1),
                b'.' => self.punctuation(TokenKind::Dot, 1),
                b'*' => self.punctuation(TokenKind::Star, 1),
                b'+' => self.punctuation(TokenKind::Plus, 1),
                b'%' => self.punctuation(TokenKind::Percent, 1),
                b'&' => self.punctuation(TokenKind::Amp, 1),
                b'^' => self.punctuation(TokenKind::Caret, 1),
                b'|' => self.punctuation(TokenKind::Pipe, 1),
                // A `//` was taken for a comment already, so this is a slash.
                b'/' => self.punctuation(TokenKind::Slash, 1),
                // The longest token wins.
                b'<' => match self.byte(self.at + 1) {
                    Some(b'<') => self.punctuation(TokenKind::Shl, 2),
                    _ => self.punctuation(TokenKind::Lt, 1),
                },
                // One `>` alone is no token: there is no such comparison.
                b'>' if self.byte(self.at + 1) == Some(b'>') => {
                    self.punctuation(TokenKind::Shr, 2);
                }
                b'=' => match self.byte(self.at + 1) {
                    Some(b'=') => self.punctuation(TokenKind::EqEq, 2),
                    Some(b'>') => self.punctuation(TokenKind::FatArrow, 2),
                    _ => self.punctuation(TokenKind::Eq, 1),
                },
                b'-' => match self.byte(self.at + 1) {
                    Some(b'>') => self.punctuation(TokenKind::Arrow, 2),
                    _ => self.punctuation(TokenKind::Minus, 1),
                },
                b'"' => self.string(),
                b'0'..=b'9' => self.number(),
                b'_' | b'a'..=b'z' | b'A'..=b'Z' => self.name(),
                _ => self.unknown(),
            }
        }
    }

    /// Skips white space and comments, which separate tokens and mean nothing.
    fn skip_trivia(&mut self) {
        while let Some(byte) = self.byte(self.at) {
            match byte {
                b' ' | b'\t' | b'\r' | b'\n' => self.at += 1,
                b'/' if self.byte(self.at + 1) == Some(b'/') => {
                    // A comment runs to the line end, which stays for the loop
                    // above. Bytes above 127 are allowed in it.
                    while let Some(byte) = self.byte(self.at) {
                        if byte == b'\n' {
                            break;
                        }
                        self.at += 1;
                    }
                }
                _ => return,
            }
        }
    }

    /// Takes a token of `len` bytes that is written one way only.
    fn punctuation(&mut self, kind: TokenKind, len: usize) {
        let start = self.at;
        self.at += len;
        self.push(kind, start);
    }

    /// Takes a run of decimal digits. `12ab` is a number and then a name, and
    /// the parser decides what the two mean together.
    fn number(&mut self) {
        let start = self.at;
        while let Some(byte) = self.byte(self.at) {
            if !byte.is_ascii_digit() {
                break;
            }
            self.at += 1;
        }
        self.push(TokenKind::Number, start);
    }

    /// Takes a name, which may turn out to be a reserved word or the hole.
    fn name(&mut self) {
        let start = self.at;
        while let Some(byte) = self.byte(self.at) {
            if !(byte == b'_' || byte.is_ascii_alphanumeric()) {
                break;
            }
            self.at += 1;
        }
        let word = self.text.get(start..self.at).unwrap_or_default();
        let kind = if word == "_" {
            TokenKind::Underscore
        } else {
            TokenKind::reserved(word).unwrap_or(TokenKind::Name)
        };
        self.push(kind, start);
    }

    /// Takes a string literal, from its opening quote to the closing one on the
    /// same line. The span holds both quotes.
    fn string(&mut self) {
        let start = self.at;
        self.at += 1;
        let mut closed = false;
        while let Some(c) = self.char_at(self.at) {
            match c {
                '\n' => break,
                '"' => {
                    self.at += 1;
                    closed = true;
                    break;
                }
                '\\' => {
                    if !self.escape() {
                        break;
                    }
                }
                _ => self.at += c.len_utf8(),
            }
        }
        if !closed {
            // The token stops before the line end, and the error points at the
            // quote that opened the string.
            self.at = self.line_end(self.at);
            let quote = Span::new(offset(start), offset(start + 1));
            self.report(STRING_NOT_CLOSED, quote, String::new(), Vec::new());
        }
        self.push(TokenKind::Str, start);
    }

    /// Takes one escape inside a string. It returns false when the line ended
    /// or the text ran out, which leaves the string unclosed.
    fn escape(&mut self) -> bool {
        let backslash = self.at;
        self.at += 1;
        let Some(c) = self.char_at(self.at) else {
            return false;
        };
        if c == '\n' {
            return false;
        }
        self.at += c.len_utf8();
        if c == 'x' {
            // `\x` needs two hexadecimal digits, and takes them with it.
            let high = self.byte(self.at).is_some_and(|b| b.is_ascii_hexdigit());
            let low = self
                .byte(self.at + 1)
                .is_some_and(|b| b.is_ascii_hexdigit());
            if high && low {
                self.at += 2;
                return true;
            }
        } else if matches!(c, 'n' | 't' | '\\' | '"' | '0') {
            return true;
        }
        let span = Span::new(offset(backslash), offset(self.at));
        self.report(UNKNOWN_ESCAPE, span, String::new(), Vec::new());
        true
    }

    /// Takes a run of characters that start no token. A character counts whole,
    /// with all its bytes, so a non-ASCII one is never cut.
    fn unknown(&mut self) {
        let start = self.at;
        let first = self.char_at(start);
        // The first character is taken whatever it is, so that the run always
        // moves forward and the lexer always ends.
        self.at += first.map_or(1, char::len_utf8);
        while let Some(c) = self.char_at(self.at) {
            if starts_a_token(c) {
                break;
            }
            self.at += c.len_utf8();
        }
        let span = Span::new(offset(start), offset(self.at));
        let message = match first {
            Some(c) => format!("found `{}`", shown(c)),
            None => String::new(),
        };
        let found = Data::Str(format!("`{}`", first.map_or(String::new(), shown)));
        self.report(
            CHARACTER_STARTS_NO_TOKEN,
            span,
            message,
            vec![("found", found)],
        );
        self.tokens.push(Token::new(TokenKind::Error, span));
    }

    /// Where the line that holds `at` ends: at the line end, and before the
    /// `\r` that belongs to it.
    fn line_end(&self, at: usize) -> usize {
        if self.byte(at) != Some(b'\n') {
            return at;
        }
        if at > 0 && self.byte(at - 1) == Some(b'\r') {
            return at - 1;
        }
        at
    }

    /// Adds a token that runs from `start` to where the lexer now stands.
    fn push(&mut self, kind: TokenKind, start: usize) {
        let span = Span::new(offset(start), offset(self.at));
        self.tokens.push(Token::new(kind, span));
    }

    /// Adds one error.
    fn report(&mut self, code: Code, span: Span, message: String, data: Vec<(&'static str, Data)>) {
        self.diags.push(Diagnostic {
            code,
            loc: Loc::new(self.file, span),
            message,
            data,
            notes: Vec::new(),
        });
    }

    /// The byte at `at`, or nothing past the end of the text.
    fn byte(&self, at: usize) -> Option<u8> {
        self.text.as_bytes().get(at).copied()
    }

    /// The character that starts at `at`. It gives nothing past the end of the
    /// text, and also inside a character, which cannot happen here.
    fn char_at(&self, at: usize) -> Option<char> {
        self.text.get(at..).and_then(|rest| rest.chars().next())
    }
}

/// True when `c` can start a token or separate two of them. Every other
/// character belongs to a run that starts no token.
fn starts_a_token(c: char) -> bool {
    matches!(
        c,
        ' ' | '\t'
            | '\r'
            | '\n'
            | '('
            | ')'
            | '{'
            | '}'
            | '['
            | ']'
            | ','
            | ':'
            | ';'
            | '.'
            | '='
            | '-'
            | '*'
            | '<'
            | '+'
            | '/'
            | '%'
            | '&'
            | '^'
            | '|'
            | '"'
            | '_'
    ) || c.is_ascii_alphanumeric()
}

/// How a character is written in a message. A control character would else be
/// copied raw into the output.
fn shown(c: char) -> String {
    if c.is_control() {
        c.escape_debug().to_string()
    } else {
        c.to_string()
    }
}

/// A byte offset as a span offset. A source file is at most `u32::MAX` bytes,
/// which the command checks, so this never cuts a real offset short.
fn offset(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Lexes a text as file zero.
    fn run(text: &str) -> (Vec<Token>, Vec<Diagnostic>) {
        lex(FileId::new(0), text)
    }

    /// The kinds of a text, without the `Eof` that always ends it.
    fn kinds(text: &str) -> Vec<TokenKind> {
        let (tokens, _) = run(text);
        let last = tokens.last().map(|token| token.kind);
        assert_eq!(last, Some(TokenKind::Eof), "{text:?}");
        tokens[..tokens.len() - 1]
            .iter()
            .map(|token| token.kind)
            .collect()
    }

    /// The kinds of a text that must give no error.
    fn clean(text: &str) -> Vec<TokenKind> {
        let (_, diags) = run(text);
        assert!(diags.is_empty(), "{text:?} gave {diags:?}");
        kinds(text)
    }

    /// The text of each token of a text, without the `Eof`.
    fn texts(text: &str) -> Vec<&str> {
        let (tokens, _) = run(text);
        tokens[..tokens.len() - 1]
            .iter()
            .filter_map(|token| text.get(token.span.range()))
            .collect()
    }

    /// The code and the span of each error of a text.
    fn errors(text: &str) -> Vec<(u16, Span)> {
        let (_, diags) = run(text);
        diags
            .iter()
            .map(|diag| (diag.code.0, diag.loc.span))
            .collect()
    }

    #[test]
    fn every_punctuation_has_its_kind() {
        assert_eq!(
            clean("( ) { } [ ] , : ; . = == -> => * < + - / % << >> & ^ |"),
            vec![
                TokenKind::LParen,
                TokenKind::RParen,
                TokenKind::LBrace,
                TokenKind::RBrace,
                TokenKind::LBracket,
                TokenKind::RBracket,
                TokenKind::Comma,
                TokenKind::Colon,
                TokenKind::Semi,
                TokenKind::Dot,
                TokenKind::Eq,
                TokenKind::EqEq,
                TokenKind::Arrow,
                TokenKind::FatArrow,
                TokenKind::Star,
                TokenKind::Lt,
                TokenKind::Plus,
                TokenKind::Minus,
                TokenKind::Slash,
                TokenKind::Percent,
                TokenKind::Shl,
                TokenKind::Shr,
                TokenKind::Amp,
                TokenKind::Caret,
                TokenKind::Pipe,
            ]
        );
    }

    #[test]
    fn every_other_kind_comes_out_of_some_text() {
        assert_eq!(clean("name"), vec![TokenKind::Name]);
        assert_eq!(clean("_"), vec![TokenKind::Underscore]);
        assert_eq!(clean("12"), vec![TokenKind::Number]);
        assert_eq!(clean("\"s\""), vec![TokenKind::Str]);
        assert_eq!(clean("type"), vec![TokenKind::KwTypeDef]);
        assert_eq!(kinds("@"), vec![TokenKind::Error]);
        assert_eq!(kinds(""), Vec::new());
    }

    #[test]
    fn the_longest_token_wins() {
        assert_eq!(
            clean("a->b"),
            vec![TokenKind::Name, TokenKind::Arrow, TokenKind::Name]
        );
        assert_eq!(
            clean("a==b"),
            vec![TokenKind::Name, TokenKind::EqEq, TokenKind::Name]
        );
        assert_eq!(
            clean("a=>b"),
            vec![TokenKind::Name, TokenKind::FatArrow, TokenKind::Name]
        );
        assert_eq!(
            clean("a=b"),
            vec![TokenKind::Name, TokenKind::Eq, TokenKind::Name]
        );
        assert_eq!(
            clean("a<<b"),
            vec![TokenKind::Name, TokenKind::Shl, TokenKind::Name]
        );
        assert_eq!(
            clean("a>>b"),
            vec![TokenKind::Name, TokenKind::Shr, TokenKind::Name]
        );
        assert_eq!(
            clean("a<b"),
            vec![TokenKind::Name, TokenKind::Lt, TokenKind::Name]
        );
        // A third `<` is a token of its own, and a third `>` is none.
        assert_eq!(
            clean("a<<<b"),
            vec![
                TokenKind::Name,
                TokenKind::Shl,
                TokenKind::Lt,
                TokenKind::Name
            ]
        );
        assert_eq!(
            kinds("a>>>b"),
            vec![
                TokenKind::Name,
                TokenKind::Shr,
                TokenKind::Error,
                TokenKind::Name
            ]
        );
    }

    #[test]
    fn a_minus_before_a_number_is_a_token_of_its_own() {
        // Whether `-` is part of a literal depends on where it stands, which
        // is the parser's to say (`lang.md` 2.1).
        assert_eq!(clean("-1"), vec![TokenKind::Minus, TokenKind::Number]);
        assert_eq!(
            clean("a -1"),
            vec![TokenKind::Name, TokenKind::Minus, TokenKind::Number]
        );
    }

    #[test]
    fn a_minus_and_a_greater_than_are_not_an_arrow() {
        // `>` starts no token of its own, so it is an error run.
        assert_eq!(
            kinds("a- >b"),
            vec![
                TokenKind::Name,
                TokenKind::Minus,
                TokenKind::Error,
                TokenKind::Name,
            ]
        );
        assert_eq!(errors("a- >b"), vec![(2, Span::new(3, 4))]);
    }

    #[test]
    fn an_underscore_alone_is_the_hole() {
        assert_eq!(clean("_"), vec![TokenKind::Underscore]);
        assert_eq!(clean("_x"), vec![TokenKind::Name]);
        assert_eq!(clean("x_"), vec![TokenKind::Name]);
        assert_eq!(clean("__"), vec![TokenKind::Name]);
        assert_eq!(
            clean("_ _"),
            vec![TokenKind::Underscore, TokenKind::Underscore]
        );
    }

    #[test]
    fn every_reserved_word_is_a_keyword() {
        let words = [
            ("Type", TokenKind::KwType),
            ("type", TokenKind::KwTypeDef),
            ("function", TokenKind::KwFunction),
            ("match", TokenKind::KwMatch),
            ("as", TokenKind::KwAs),
            ("else", TokenKind::KwElse),
            ("loop", TokenKind::KwLoop),
            ("unbounded", TokenKind::KwUnbounded),
            ("pub", TokenKind::KwPub),
            ("extern", TokenKind::KwExtern),
            ("self", TokenKind::KwSelf),
            ("Self", TokenKind::KwSelfType),
            ("const", TokenKind::KwConst),
            ("tracked", TokenKind::KwTracked),
            ("ref", TokenKind::KwRef),
            ("mut", TokenKind::KwMut),
            ("Const", TokenKind::KwConstType),
            ("Ref", TokenKind::KwRefType),
            ("Mut", TokenKind::KwMutType),
            ("deref", TokenKind::KwDeref),
        ];
        for (word, kind) in words {
            assert_eq!(clean(word), vec![kind], "{word}");
        }
    }

    #[test]
    fn a_word_that_is_no_longer_reserved_is_a_name() {
        for word in ["tuple", "return", "decreases", "import", "axiom"] {
            assert_eq!(clean(word), vec![TokenKind::Name], "{word}");
        }
    }

    #[test]
    fn a_word_with_one_letter_changed_is_a_name() {
        let near = [
            "Typo",
            "typo",
            "junction",
            "batch",
            "is",
            "elso",
            "loot",
            "unbounded_",
            "pun",
            "extern_",
            "sel",
            "Selff",
            "konst",
            "reff",
            "mutt",
            "Muts",
            "Refs",
            "Consts",
            "derefs",
            "Deref",
        ];
        for word in near {
            assert_eq!(clean(word), vec![TokenKind::Name], "{word}");
        }
    }

    #[test]
    fn case_tells_self_from_self_type() {
        assert_eq!(
            clean("self Self"),
            vec![TokenKind::KwSelf, TokenKind::KwSelfType]
        );
    }

    #[test]
    fn brackets_are_tokens_of_their_own() {
        assert_eq!(
            clean("xs[i]"),
            vec![
                TokenKind::Name,
                TokenKind::LBracket,
                TokenKind::Name,
                TokenKind::RBracket,
            ]
        );
        assert_eq!(texts("[a;3]"), vec!["[", "a", ";", "3", "]"]);
        assert_eq!(clean("[]"), vec![TokenKind::LBracket, TokenKind::RBracket]);
        // A bracket ends a bad run, as every other punctuation does.
        assert_eq!(
            kinds("@[@]"),
            vec![
                TokenKind::Error,
                TokenKind::LBracket,
                TokenKind::Error,
                TokenKind::RBracket,
            ]
        );
    }

    #[test]
    fn one_greater_than_starts_no_token() {
        assert_eq!(
            kinds("a > b"),
            vec![TokenKind::Name, TokenKind::Error, TokenKind::Name,]
        );
        assert_eq!(errors("a > b"), vec![(2, Span::new(2, 3))]);
    }

    #[test]
    fn case_tells_type_from_typedef() {
        assert_eq!(clean("Type"), vec![TokenKind::KwType]);
        assert_eq!(clean("type"), vec![TokenKind::KwTypeDef]);
        assert_eq!(
            clean("Type type"),
            vec![TokenKind::KwType, TokenKind::KwTypeDef]
        );
    }

    #[test]
    fn a_number_stops_at_a_letter() {
        // `12ab` is a number and then a name, which the parser reads.
        assert_eq!(clean("12ab"), vec![TokenKind::Number, TokenKind::Name]);
        assert_eq!(texts("12ab"), vec!["12", "ab"]);
        assert_eq!(clean("0"), vec![TokenKind::Number]);
        assert_eq!(texts("007"), vec!["007"]);
    }

    #[test]
    fn white_space_and_comments_are_skipped() {
        assert_eq!(
            clean(" \t\r\n a \t b \n"),
            vec![TokenKind::Name, TokenKind::Name]
        );
        assert_eq!(clean("a // b c\nd"), vec![TokenKind::Name, TokenKind::Name]);
    }

    #[test]
    fn a_comment_may_end_the_text_with_no_line_end() {
        assert_eq!(clean("a // the end"), vec![TokenKind::Name]);
        assert_eq!(clean("// only a comment"), Vec::new());
        assert_eq!(clean("// only a comment\n"), Vec::new());
        // A comment holds bytes above 127.
        assert_eq!(
            clean("a // caf\u{e9} \u{2014}\nb"),
            vec![TokenKind::Name, TokenKind::Name]
        );
    }

    #[test]
    fn a_single_slash_is_a_slash() {
        assert_eq!(
            clean("a / 2"),
            vec![TokenKind::Name, TokenKind::Slash, TokenKind::Number]
        );
        // `/*` is no block comment: there is none.
        assert_eq!(clean("/*"), vec![TokenKind::Slash, TokenKind::Star]);
    }

    #[test]
    fn an_empty_text_is_only_the_end_of_file() {
        let (tokens, diags) = run("");
        assert!(diags.is_empty());
        assert_eq!(tokens.len(), 1);
        assert_eq!(tokens[0], Token::new(TokenKind::Eof, Span::empty(0)));
    }

    #[test]
    fn the_end_of_file_is_empty_and_last() {
        let (tokens, _) = run("a b\n");
        let last = tokens.last().copied();
        assert_eq!(last, Some(Token::new(TokenKind::Eof, Span::empty(4))));
    }

    #[test]
    fn a_token_span_holds_the_text_of_the_token() {
        let text = "f(x, 12)";
        assert_eq!(texts(text), vec!["f", "(", "x", ",", "12", ")"]);
    }

    #[test]
    fn a_string_keeps_its_quotes_in_its_span() {
        assert_eq!(clean("\"ab\""), vec![TokenKind::Str]);
        assert_eq!(texts("\"ab\""), vec!["\"ab\""]);
        assert_eq!(texts(" \"\" "), vec!["\"\""]);
    }

    #[test]
    fn a_string_takes_every_escape() {
        let text = r#""a\nb\tc\\d\"e\0f\x41g""#;
        assert_eq!(clean(text), vec![TokenKind::Str]);
        assert_eq!(unescape(text), b"a\nb\tc\\d\"e\0f\x41g");
    }

    #[test]
    fn a_hexadecimal_escape_takes_either_case() {
        assert_eq!(unescape(r#""\xff\xFF\xAb""#), vec![0xff, 0xff, 0xab]);
        assert_eq!(unescape(r#""\x00""#), vec![0]);
    }

    #[test]
    fn a_string_holds_bytes_above_127() {
        let text = "\"caf\u{e9} \u{2014}\"";
        assert_eq!(clean(text), vec![TokenKind::Str]);
        assert_eq!(unescape(text), "caf\u{e9} \u{2014}".as_bytes());
    }

    #[test]
    fn a_quote_inside_a_string_is_escaped() {
        let text = r#""a\"b" c"#;
        assert_eq!(clean(text), vec![TokenKind::Str, TokenKind::Name]);
        assert_eq!(texts(text), vec![r#""a\"b""#, "c"]);
    }

    #[test]
    fn two_backslashes_do_not_escape_the_closing_quote() {
        let text = r#""a\\" b"#;
        assert_eq!(clean(text), vec![TokenKind::Str, TokenKind::Name]);
        assert_eq!(unescape(r#""a\\""#), b"a\\");
    }

    #[test]
    fn a_string_that_meets_a_line_end_is_not_closed() {
        let text = "\"ab\ncd";
        assert_eq!(
            kinds(text),
            vec![TokenKind::Str, TokenKind::Name],
            "{text:?}"
        );
        // The token stops before the line end and the error points at the quote.
        assert_eq!(texts(text), vec!["\"ab", "cd"]);
        assert_eq!(errors(text), vec![(3, Span::new(0, 1))]);
    }

    #[test]
    fn a_string_that_meets_the_end_of_the_text_is_not_closed() {
        let text = "\"ab";
        assert_eq!(kinds(text), vec![TokenKind::Str]);
        assert_eq!(texts(text), vec!["\"ab"]);
        assert_eq!(errors(text), vec![(3, Span::new(0, 1))]);
        assert_eq!(unescape("\"ab"), b"ab");
    }

    #[test]
    fn a_carriage_return_before_a_line_end_is_not_part_of_the_string() {
        let text = "\"ab\r\ncd";
        assert_eq!(texts(text), vec!["\"ab", "cd"]);
        assert_eq!(errors(text), vec![(3, Span::new(0, 1))]);
    }

    #[test]
    fn a_backslash_at_a_line_end_leaves_the_string_open() {
        let text = "\"ab\\\ncd";
        // One error only: the string is not closed. There is no character after
        // the backslash to call a bad escape.
        assert_eq!(errors(text), vec![(3, Span::new(0, 1))]);
        assert_eq!(texts(text), vec!["\"ab\\", "cd"]);
        assert_eq!(unescape("\"ab\\"), b"ab\\");
    }

    #[test]
    fn an_unknown_escape_is_reported_and_lexing_goes_on() {
        let text = "\"a\\qb\" c";
        assert_eq!(kinds(text), vec![TokenKind::Str, TokenKind::Name]);
        // The span covers the backslash and the character after it.
        assert_eq!(errors(text), vec![(4, Span::new(2, 4))]);
        // A bad escape is kept as it is written.
        assert_eq!(unescape("\"a\\qb\""), b"a\\qb");
    }

    #[test]
    fn an_unknown_escape_may_be_a_whole_character() {
        let text = "\"\\\u{2014}\"";
        assert_eq!(kinds(text), vec![TokenKind::Str]);
        assert_eq!(errors(text), vec![(4, Span::new(1, 5))]);
        assert_eq!(unescape(text), "\\\u{2014}".as_bytes());
    }

    #[test]
    fn a_hexadecimal_escape_without_two_digits_is_unknown() {
        assert_eq!(errors("\"\\xZZ\""), vec![(4, Span::new(1, 3))]);
        assert_eq!(unescape("\"\\xZZ\""), b"\\xZZ");
        assert_eq!(errors("\"\\x1\""), vec![(4, Span::new(1, 3))]);
        assert_eq!(unescape("\"\\x1\""), b"\\x1");
        assert_eq!(errors("\"\\x\""), vec![(4, Span::new(1, 3))]);
    }

    #[test]
    fn two_bad_escapes_give_two_errors() {
        let text = "\"\\q\\r\"";
        assert_eq!(
            errors(text),
            vec![(4, Span::new(1, 3)), (4, Span::new(3, 5))]
        );
    }

    #[test]
    fn a_character_that_starts_no_token_is_one_error_for_the_whole_run() {
        let text = "a @#$ b";
        assert_eq!(
            kinds(text),
            vec![TokenKind::Name, TokenKind::Error, TokenKind::Name]
        );
        assert_eq!(errors(text), vec![(2, Span::new(2, 5))]);
    }

    #[test]
    fn a_bad_run_names_its_first_character() {
        let (_, diags) = run("@#");
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].message, "found `@`");
        assert_eq!(diags[0].data, vec![("found", Data::Str("`@`".to_string()))]);
        assert_eq!(diags[0].loc.file, FileId::new(0));
    }

    #[test]
    fn a_non_ascii_character_outside_a_string_is_a_bad_run() {
        // The character counts whole: `\u{2014}` is three bytes.
        let text = "a \u{2014} b";
        assert_eq!(
            kinds(text),
            vec![TokenKind::Name, TokenKind::Error, TokenKind::Name]
        );
        assert_eq!(errors(text), vec![(2, Span::new(2, 5))]);
        let (_, diags) = run(text);
        assert_eq!(diags[0].message, "found `\u{2014}`");
    }

    #[test]
    fn a_bad_run_ends_at_the_next_token() {
        assert_eq!(
            kinds("@a"),
            vec![TokenKind::Error, TokenKind::Name],
            "a letter ends the run"
        );
        assert_eq!(kinds("@1"), vec![TokenKind::Error, TokenKind::Number]);
        assert_eq!(kinds("@_"), vec![TokenKind::Error, TokenKind::Underscore]);
        assert_eq!(kinds("@\"s\""), vec![TokenKind::Error, TokenKind::Str]);
        assert_eq!(kinds("@ @"), vec![TokenKind::Error, TokenKind::Error]);
    }

    #[test]
    fn a_control_character_is_written_so_it_can_be_read() {
        let (_, diags) = run("\u{7}");
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].message, "found `\\u{7}`");
    }

    #[test]
    fn unescape_takes_a_literal_with_no_closing_quote() {
        assert_eq!(unescape("\""), b"");
        assert_eq!(unescape("\"\""), b"");
        assert_eq!(unescape("\"a"), b"a");
    }

    #[test]
    fn a_whole_statement_lexes_into_its_tokens() {
        let text = "pub main : Nat = f(1, \"hi\").x; // done\n";
        assert_eq!(
            clean(text),
            vec![
                TokenKind::KwPub,
                TokenKind::Name,
                TokenKind::Colon,
                TokenKind::Name,
                TokenKind::Eq,
                TokenKind::Name,
                TokenKind::LParen,
                TokenKind::Number,
                TokenKind::Comma,
                TokenKind::Str,
                TokenKind::RParen,
                TokenKind::Dot,
                TokenKind::Name,
                TokenKind::Semi,
            ]
        );
    }

    #[test]
    fn a_mark_is_a_number_or_a_star_before_a_type() {
        use TokenKind::*;
        assert_eq!(
            clean("(x: 1 A, y: * B, n: 0 u64)"),
            vec![
                LParen, Name, Colon, Number, Name, Comma, Name, Colon, Star, Name, Comma, Name,
                Colon, Number, Name, RParen,
            ]
        );
        // `1ab` is a number and a name. What that means is the parser's.
        assert_eq!(clean("1ab"), vec![Number, Name]);
        assert_eq!(texts("1ab"), vec!["1", "ab"]);
    }

    #[test]
    fn prefixes_lex_in_the_order_they_are_written() {
        use TokenKind::*;
        assert_eq!(
            clean("* ref const f(x)"),
            vec![Star, KwRef, KwConst, Name, LParen, Name, RParen]
        );
        assert_eq!(
            clean("x: Mut Vec(T) -> Vec(U)"),
            vec![
                Name, Colon, KwMutType, Name, LParen, Name, RParen, Arrow, Name, LParen, Name,
                RParen,
            ]
        );
    }

    #[test]
    fn every_new_spelling_lexes_with_no_error() {
        use TokenKind::*;
        let cases: [(&str, &[TokenKind]); 12] = [
            (".Some(x)", &[Dot, Name, LParen, Name, RParen]),
            ("Option.None", &[Name, Dot, Name]),
            (
                "(a: u64, b: u64 = 0)",
                &[
                    LParen, Name, Colon, Name, Comma, Name, Colon, Name, Eq, Number, RParen,
                ],
            ),
            ("f(to = x)", &[Name, LParen, Name, Eq, Name, RParen]),
            (
                "[1, 2,]",
                &[LBracket, Number, Comma, Number, Comma, RBracket],
            ),
            ("[0; n]", &[LBracket, Number, Semi, Name, RBracket]),
            ("self(n) Self", &[KwSelf, LParen, Name, RParen, KwSelfType]),
            ("match ref v {", &[KwMatch, KwRef, Name, LBrace]),
            ("p as q", &[Name, KwAs, Name]),
            (
                "loop go () unbounded {",
                &[KwLoop, Name, LParen, RParen, KwUnbounded, LBrace],
            ),
            (
                "pub (a, pub b = c) = m;",
                &[
                    KwPub, LParen, Name, Comma, KwPub, Name, Eq, Name, RParen, Eq, Name, Semi,
                ],
            ),
            (
                "xs[i].f = v;",
                &[Name, LBracket, Name, RBracket, Dot, Name, Eq, Name, Semi],
            ),
        ];
        for (text, expected) in cases {
            assert_eq!(clean(text), expected.to_vec(), "{text:?}");
        }
    }

    #[test]
    fn every_prefix_of_a_hard_text_ends_and_stays_inside_it() {
        let text = "f(a, \"s\\q\\x4\") @\u{2014} xs[1] &y // c\r\n 12 -> _ \"open\\";
        for cut in 0..=text.len() {
            let Some(head) = text.get(..cut) else {
                // Not a character boundary, so there is no text to lex.
                continue;
            };
            let (tokens, _) = lex(FileId::new(0), head);
            assert_eq!(
                tokens.last().map(|token| token.kind),
                Some(TokenKind::Eof),
                "{head:?}"
            );
            for token in &tokens {
                assert!(head.get(token.span.range()).is_some(), "{token:?} {head:?}");
            }
        }
    }

    #[test]
    fn the_spans_of_the_tokens_do_not_overlap_and_go_forward() {
        let text = "f(a, \"s\\q\") @ // c\n 12 -> _\n";
        let (tokens, _) = run(text);
        let mut last = 0;
        for token in &tokens {
            assert!(token.span.start >= last, "{token:?}");
            assert!(token.span.end >= token.span.start, "{token:?}");
            assert!(text.get(token.span.range()).is_some(), "{token:?}");
            last = token.span.end;
        }
    }
}
