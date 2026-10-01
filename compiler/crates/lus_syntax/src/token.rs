//! The tokens the lexer makes, and how each one is named in an error.

use lus_diag::span::Span;

/// One token: what it is and where it is. The text is not kept, because the
/// parser reads `&text[span.range()]`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Token {
    /// What kind of token it is.
    pub kind: TokenKind,
    /// The bytes it covers in its file.
    pub span: Span,
}

impl Token {
    /// The token of that kind at that span.
    pub fn new(kind: TokenKind, span: Span) -> Self {
        Token { kind, span }
    }
}

/// Every token of the language, and the two that stand for a bad character and
/// for the end of the text.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TokenKind {
    /// `(`
    LParen,
    /// `)`
    RParen,
    /// `{`
    LBrace,
    /// `}`
    RBrace,
    /// `[`
    LBracket,
    /// `]`
    RBracket,
    /// `,`
    Comma,
    /// `:`
    Colon,
    /// `;`
    Semi,
    /// `.`
    Dot,
    /// `=`
    Eq,
    /// `==`
    EqEq,
    /// `->`
    Arrow,
    /// `=>`, which no rule of the grammar takes. It is a token so that `=>`
    /// is an ordinary syntax error and not a bad character.
    FatArrow,
    /// `*`
    Star,
    /// `<`
    Lt,
    /// `+`
    Plus,
    /// `-`
    Minus,
    /// `/`
    Slash,
    /// `%`
    Percent,
    /// `<<`
    Shl,
    /// `>>`
    Shr,
    /// `&`
    Amp,
    /// `^`
    Caret,
    /// `|`
    Pipe,
    /// `Type`, the type of types.
    KwType,
    /// `type`, an inductive type.
    KwTypeDef,
    /// `function`
    KwFunction,
    /// `match`
    KwMatch,
    /// `as`
    KwAs,
    /// `else`
    KwElse,
    /// `loop`
    KwLoop,
    /// `unbounded`
    KwUnbounded,
    /// `pub`
    KwPub,
    /// `extern`
    KwExtern,
    /// `self`, the innermost function or loop.
    KwSelf,
    /// `Self`, the innermost type.
    KwSelfType,
    /// `const`
    KwConst,
    /// `tracked`, the mark of what is owned out of the program.
    KwTracked,
    /// `ref`
    KwRef,
    /// `mut`
    KwMut,
    /// `Const`, the type of a value the checker computed.
    KwConstType,
    /// `Ref`, the type of a reader. Where the word is the name of the library
    /// the parser makes it a `Name` before it reads the file.
    KwRefType,
    /// `Mut`, the type of a writer.
    KwMutType,
    /// `deref`, the step to the cell a lend or a `Ptr` points to.
    KwDeref,
    /// A name that is no reserved word.
    Name,
    /// `_`, the hole.
    Underscore,
    /// Decimal digits.
    Number,
    /// A string literal, with its quotes.
    Str,
    /// A run of characters that start no token.
    Error,
    /// The end of the text. The list of tokens always ends with one.
    Eof,
}

/// The reserved words of `lang.md` 2.1, each with the token it makes.
const RESERVED: [(&str, TokenKind); 20] = [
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

impl TokenKind {
    /// Every kind, in the order they are declared. The tests that must
    /// cover every token (the lexer's, the robustness test's texts) read
    /// this one table, so that a kind added here reaches all of them.
    pub const ALL: [TokenKind; 51] = [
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
        TokenKind::KwType,
        TokenKind::KwTypeDef,
        TokenKind::KwFunction,
        TokenKind::KwMatch,
        TokenKind::KwAs,
        TokenKind::KwElse,
        TokenKind::KwLoop,
        TokenKind::KwUnbounded,
        TokenKind::KwPub,
        TokenKind::KwExtern,
        TokenKind::KwSelf,
        TokenKind::KwSelfType,
        TokenKind::KwConst,
        TokenKind::KwTracked,
        TokenKind::KwRef,
        TokenKind::KwMut,
        TokenKind::KwConstType,
        TokenKind::KwRefType,
        TokenKind::KwMutType,
        TokenKind::KwDeref,
        TokenKind::Name,
        TokenKind::Underscore,
        TokenKind::Number,
        TokenKind::Str,
        TokenKind::Error,
        TokenKind::Eof,
    ];

    /// The reserved word `text` makes, or nothing when `text` is a plain name.
    pub fn reserved(text: &str) -> Option<TokenKind> {
        RESERVED
            .iter()
            .find(|(word, _)| *word == text)
            .map(|(_, kind)| *kind)
    }

    /// The text that writes this token, for the kinds that are written one way
    /// only. A name, a number, a string, a bad run and the end of the text have
    /// no fixed spelling.
    pub fn spelling(self) -> Option<&'static str> {
        let text = match self {
            TokenKind::LParen => "(",
            TokenKind::RParen => ")",
            TokenKind::LBrace => "{",
            TokenKind::RBrace => "}",
            TokenKind::LBracket => "[",
            TokenKind::RBracket => "]",
            TokenKind::Comma => ",",
            TokenKind::Colon => ":",
            TokenKind::Semi => ";",
            TokenKind::Dot => ".",
            TokenKind::Eq => "=",
            TokenKind::EqEq => "==",
            TokenKind::Arrow => "->",
            TokenKind::FatArrow => "=>",
            TokenKind::Star => "*",
            TokenKind::Lt => "<",
            TokenKind::Plus => "+",
            TokenKind::Minus => "-",
            TokenKind::Slash => "/",
            TokenKind::Percent => "%",
            TokenKind::Shl => "<<",
            TokenKind::Shr => ">>",
            TokenKind::Amp => "&",
            TokenKind::Caret => "^",
            TokenKind::Pipe => "|",
            TokenKind::Underscore => "_",
            TokenKind::Name
            | TokenKind::Number
            | TokenKind::Str
            | TokenKind::Error
            | TokenKind::Eof => return None,
            other => return reserved_spelling(other),
        };
        Some(text)
    }

    /// How an error names this token: the spelling in backticks, or a
    /// description for the kinds that are written many ways.
    pub fn describe(self) -> &'static str {
        match self {
            TokenKind::Name => "a name",
            TokenKind::Number => "a number",
            TokenKind::Str => "a string",
            TokenKind::Error => "a character that starts no token",
            TokenKind::Eof => "end of file",
            other => other.quoted().unwrap_or("a token"),
        }
    }

    /// The spelling of this token in backticks, for the kinds that have one.
    fn quoted(self) -> Option<&'static str> {
        let text = match self {
            TokenKind::LParen => "`(`",
            TokenKind::RParen => "`)`",
            TokenKind::LBrace => "`{`",
            TokenKind::RBrace => "`}`",
            TokenKind::LBracket => "`[`",
            TokenKind::RBracket => "`]`",
            TokenKind::Comma => "`,`",
            TokenKind::Colon => "`:`",
            TokenKind::Semi => "`;`",
            TokenKind::Dot => "`.`",
            TokenKind::Eq => "`=`",
            TokenKind::EqEq => "`==`",
            TokenKind::Arrow => "`->`",
            TokenKind::FatArrow => "`=>`",
            TokenKind::Star => "`*`",
            TokenKind::Lt => "`<`",
            TokenKind::Plus => "`+`",
            TokenKind::Minus => "`-`",
            TokenKind::Slash => "`/`",
            TokenKind::Percent => "`%`",
            TokenKind::Shl => "`<<`",
            TokenKind::Shr => "`>>`",
            TokenKind::Amp => "`&`",
            TokenKind::Caret => "`^`",
            TokenKind::Pipe => "`|`",
            TokenKind::Underscore => "`_`",
            TokenKind::KwType => "`Type`",
            TokenKind::KwTypeDef => "`type`",
            TokenKind::KwFunction => "`function`",
            TokenKind::KwMatch => "`match`",
            TokenKind::KwAs => "`as`",
            TokenKind::KwElse => "`else`",
            TokenKind::KwLoop => "`loop`",
            TokenKind::KwUnbounded => "`unbounded`",
            TokenKind::KwPub => "`pub`",
            TokenKind::KwExtern => "`extern`",
            TokenKind::KwSelf => "`self`",
            TokenKind::KwSelfType => "`Self`",
            TokenKind::KwConst => "`const`",
            TokenKind::KwTracked => "`tracked`",
            TokenKind::KwRef => "`ref`",
            TokenKind::KwMut => "`mut`",
            TokenKind::KwConstType => "`Const`",
            TokenKind::KwRefType => "`Ref`",
            TokenKind::KwMutType => "`Mut`",
            TokenKind::KwDeref => "`deref`",
            TokenKind::Name
            | TokenKind::Number
            | TokenKind::Str
            | TokenKind::Error
            | TokenKind::Eof => return None,
        };
        Some(text)
    }
}

/// The word a reserved token is written with.
fn reserved_spelling(kind: TokenKind) -> Option<&'static str> {
    RESERVED
        .iter()
        .find(|(_, word_kind)| *word_kind == kind)
        .map(|(word, _)| *word)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_reserved_word_is_its_keyword() {
        assert_eq!(TokenKind::reserved("Type"), Some(TokenKind::KwType));
        assert_eq!(TokenKind::reserved("type"), Some(TokenKind::KwTypeDef));
        assert_eq!(TokenKind::reserved("self"), Some(TokenKind::KwSelf));
        assert_eq!(TokenKind::reserved("Self"), Some(TokenKind::KwSelfType));
        assert_eq!(TokenKind::reserved("mut"), Some(TokenKind::KwMut));
        assert_eq!(TokenKind::reserved("tracked"), Some(TokenKind::KwTracked));
    }

    #[test]
    fn a_plain_name_is_no_reserved_word() {
        assert_eq!(TokenKind::reserved("typed"), None);
        assert_eq!(TokenKind::reserved("Types"), None);
        assert_eq!(TokenKind::reserved("_"), None);
        assert_eq!(TokenKind::reserved(""), None);
        assert_eq!(TokenKind::reserved("SELF"), None);
    }

    #[test]
    fn five_old_words_are_plain_names() {
        for word in ["tuple", "return", "decreases", "import", "axiom"] {
            assert_eq!(TokenKind::reserved(word), None, "{word}");
        }
    }

    #[test]
    fn every_reserved_word_goes_back_to_its_own_word() {
        for (word, kind) in RESERVED {
            assert_eq!(TokenKind::reserved(word), Some(kind));
            assert_eq!(kind.spelling(), Some(word));
        }
    }

    #[test]
    fn no_two_reserved_words_make_one_kind() {
        for (index, (_, kind)) in RESERVED.iter().enumerate() {
            let mut later = RESERVED.iter().skip(index + 1);
            assert!(later.all(|(_, other)| other != kind), "{kind:?}");
        }
    }

    #[test]
    fn a_token_with_one_spelling_is_described_in_backticks() {
        assert_eq!(TokenKind::Arrow.describe(), "`->`");
        assert_eq!(TokenKind::Semi.describe(), "`;`");
        assert_eq!(TokenKind::LBracket.describe(), "`[`");
        assert_eq!(TokenKind::Underscore.describe(), "`_`");
        assert_eq!(TokenKind::KwFunction.describe(), "`function`");
        assert_eq!(TokenKind::KwSelfType.describe(), "`Self`");
    }

    #[test]
    fn a_token_with_many_spellings_is_described_in_words() {
        assert_eq!(TokenKind::Name.describe(), "a name");
        assert_eq!(TokenKind::Number.describe(), "a number");
        assert_eq!(TokenKind::Str.describe(), "a string");
        assert_eq!(TokenKind::Eof.describe(), "end of file");
    }

    #[test]
    fn only_the_open_kinds_have_no_spelling() {
        for kind in TokenKind::ALL {
            let open = matches!(
                kind,
                TokenKind::Name
                    | TokenKind::Number
                    | TokenKind::Str
                    | TokenKind::Error
                    | TokenKind::Eof
            );
            assert_eq!(kind.spelling().is_none(), open, "{kind:?}");
        }
    }

    #[test]
    fn every_kind_is_described_by_text_that_is_not_empty() {
        for kind in TokenKind::ALL {
            assert!(!kind.describe().is_empty(), "{kind:?}");
            assert_ne!(kind.describe(), "a token", "{kind:?}");
        }
    }

    #[test]
    fn a_spelling_is_the_description_without_its_backticks() {
        for kind in TokenKind::ALL {
            let Some(spelling) = kind.spelling() else {
                continue;
            };
            assert_eq!(kind.describe(), format!("`{spelling}`"), "{kind:?}");
        }
    }

    #[test]
    fn a_token_is_small() {
        assert_eq!(size_of::<TokenKind>(), 1);
        assert_eq!(size_of::<Token>(), 12);
    }
}
