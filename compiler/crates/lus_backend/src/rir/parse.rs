//! The reader of the text form (m5.md A4). One file is one program.
//!
//! A line is the unit. White space between tokens is free, `//` runs to the end
//! of the line, and a blank line is nothing. A line that is wrong is reported
//! and skipped, so a file gives at most one error per line, each with its line
//! and its column in bytes, both counted from one. A line end may be `\n` or
//! `\r\n`.
//!
//! ```text
//! program  ::= item*
//! item     ::= variant | layout | symbol | string | function | main
//!
//! variant  ::= "variant" NAME "{" (ctor ";")* "}"
//! ctor     ::= NAME [ "(" [ ty {"," ty} ] ")" ]
//! layout   ::= "layout" NAME "=" "struct" "{" [ lay {"," lay} ] "}"
//! symbol   ::= "symbol" NAME "(" [ cty {"," cty} ] ")" [ "->" cty ]
//! string   ::= "string" STRINGID "=" TEXT
//! main     ::= "main" "=" NAME
//!
//! ty       ::= "i64" | "ptr" | "code" | NAME          a variant
//! lay      ::= ty | NAME                              a leaf, or a struct layout
//! cty      ::= ty | NAME                              a leaf, or a struct by value
//!
//! function ::= head block* "}"
//! head     ::= "function" NAME "(" [ param {"," param} ] ")"
//!              "->" "(" [ ty {"," ty} ] ")" [ "total" ] [ "cycle" NUM ] "{"
//! param    ::= VALUE ":" ty fact*
//! fact     ::= "noalias" | "readonly" | "nonnull" | "deref" NUM
//! block    ::= label inst* end
//! label    ::= BLOCK "(" [ VALUE ":" ty {"," VALUE ":" ty} ] ")" ":"
//! inst     ::= [ VALUE {"," VALUE} "=" ] op
//!
//! op       ::= "const" NUM                            a 64 bit word
//!            | "null"
//!            | "string" STRINGID
//!            | "code" NAME                            a function's address
//!            | "sizeof" lay
//!            | ("add" | "sub" | "mul") [ "nowrap" ] VALUE "," VALUE
//!            | "shr" VALUE "," NUM
//!            | ("add" | "mul") "checked" VALUE "," VALUE ":" NAME
//!            | ("less" | "equal") VALUE "," VALUE ":" NAME
//!            | "make" NAME "." NAME "(" [ VALUE {"," VALUE} ] ")"
//!            | "fieldaddr" VALUE "," lay "," NUM
//!            | "elemaddr" [ "inbounds" ] VALUE "," lay "," VALUE
//!            | "load" VALUE ":" ty
//!            | "store" VALUE "," VALUE
//!            | "call" NAME "(" [ VALUE {"," VALUE} ] ")"
//!            | "callcode" VALUE "(" [ VALUE {"," VALUE} ] ")"
//!                         ":" "(" [ ty {"," ty} ] ")" "->" "(" [ ty {"," ty} ] ")"
//!            | "callsymbol" NAME "(" [ carg {"," carg} ] ")"
//! carg     ::= VALUE | NAME "{" [ VALUE {"," VALUE} ] "}"
//!
//! end      ::= "jump" BLOCK "(" [ VALUE {"," VALUE} ] ")"
//!            | "switch" VALUE "{" [ arm {"," arm} ] "}"
//!            | "return" [ VALUE {"," VALUE} ]
//!            | "tailcall" NAME "(" [ VALUE {"," VALUE} ] ")"
//!            | "unreachable"
//! arm      ::= (NAME | NUM) "=>" BLOCK                a constructor, or its number
//!
//! NAME     ::= a letter or "_", then letters, digits and "_"
//! NUM      ::= decimal digits, no sign and no separator
//! VALUE    ::= "v" NUM        BLOCK ::= "b" NUM        STRINGID ::= "s" NUM
//! TEXT     ::= a string between " and " on one line
//! ```
//!
//! What the numbers mean:
//!
//! - a variant, a struct layout, a symbol and a function get their id from the
//!   order of their definitions, and each name is defined once;
//! - the strings are declared `s0`, `s1` and on, in order;
//! - the blocks of a function are labelled `b0`, `b1` and on, in order, and
//!   `b0` is the entry: it repeats the parameters of the head, without their
//!   facts;
//! - a value carries any number, it is defined once, and it may be used in any
//!   block of its function. Which uses are in scope is the verifier's (A5);
//! - `deref 0` says nothing, and the printer leaves it out.
//!
//! A name may be used before it is defined, so a function may call one written
//! later. A `lay` that is a type gets a `Layout::Leaf` entry of its own, one
//! for each type, made the first time a layout names it: the fields of a
//! `layout` line come right after that line's own struct, and the layouts that
//! only instructions name come last, in the order they are written. A struct
//! layout may therefore not carry the name of a variant, and that is an error.
//!
//! The reader checks what it needs to build the program: that a name is
//! defined, that a value is defined once, that a block exists, and that the
//! number of values on the left of `=` is the number the op gives. Types,
//! dominance and the rest are the verifier's (A5).
//!
//! In a string, the escapes are the six of `lang.md` 2.1: `\n`, `\t`, `\\`,
//! `\"`, `\0` and `\xHH`. The printer writes every byte outside printable
//! ASCII as `\xHH`, so a file that holds those bytes as they are reads back
//! the same but prints out differently.

use std::collections::BTreeMap;

use super::{
    Block, CArg, CType, CtorDef, End, FuncId, Function, FunctionFacts, Inst, Layout, LayoutId, Op,
    ParamFacts, Program, StringId, Symbol, SymbolId, Ty, ValueId, VariantDef, VariantId,
};

/// What is wrong with one line of a text program, and where.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TextError {
    /// The line, counted from one.
    pub line: u32,
    /// The column in bytes, counted from one.
    pub column: u32,
    /// What is wrong, in one sentence.
    pub message: String,
}

impl std::fmt::Display for TextError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "{}:{}: {}", self.line, self.column, self.message)
    }
}

/// Reads a program in the text form. Every error it finds comes back, sorted
/// by line, at most one for each line.
pub fn parse_program(text: &str) -> Result<Program, Vec<TextError>> {
    let mut errors = Errors::default();
    let raw = read(text, &mut errors);
    let program = resolve(&raw, &mut errors);
    match errors.finish() {
        Some(found) => Err(found),
        None => Ok(program),
    }
}

/// The errors found so far, at most one for each line.
#[derive(Default)]
struct Errors {
    found: Vec<TextError>,
    lines: std::collections::BTreeSet<u32>,
}

impl Errors {
    /// Keeps an error, unless its line already has one.
    fn push(&mut self, error: TextError) {
        if self.lines.insert(error.line) {
            self.found.push(error);
        }
    }

    /// Keeps an error made from a place and a message.
    fn at(&mut self, pos: Pos, message: impl Into<String>) {
        self.push(TextError {
            line: pos.line,
            column: pos.column,
            message: message.into(),
        });
    }

    /// The errors, sorted, or `None` when there are none.
    fn finish(mut self) -> Option<Vec<TextError>> {
        if self.found.is_empty() {
            return None;
        }
        self.found.sort_by_key(|error| (error.line, error.column));
        Some(self.found)
    }
}

/// A place in the text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Pos {
    line: u32,
    column: u32,
}

// ---- tokens ---------------------------------------------------------------

/// What one token holds.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Tok {
    /// A name or a word of the grammar.
    Word(String),
    /// Decimal digits.
    Number(String),
    /// The bytes of a string, with the escapes read.
    Text(Vec<u8>),
    /// Punctuation.
    Punct(&'static str),
}

/// One token and where it starts.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Token {
    tok: Tok,
    column: u32,
}

/// The punctuation of the grammar. The two letter ones come first, so that
/// `->` is not read as `-`.
const PUNCTS: [&str; 11] = ["->", "=>", "(", ")", "{", "}", ",", ":", ";", "=", "."];

/// Cuts one line into tokens. A `//` ends the line.
fn lex_line(line: &str, number: u32) -> Result<Vec<Token>, TextError> {
    let bytes = line.as_bytes();
    let mut tokens = Vec::new();
    let mut at = 0usize;
    while let Some(&byte) = bytes.get(at) {
        let column = as_column(at);
        let pos = Pos {
            line: number,
            column,
        };
        if byte.is_ascii_whitespace() {
            at += 1;
            continue;
        }
        let rest = line.get(at..).unwrap_or_default();
        if rest.starts_with("//") {
            break;
        }
        if byte == b'"' {
            let (text, next) = lex_text(bytes, at, pos)?;
            tokens.push(Token {
                tok: Tok::Text(text),
                column,
            });
            at = next;
            continue;
        }
        if byte.is_ascii_digit() {
            let end = run(bytes, at, |byte| byte.is_ascii_digit());
            tokens.push(Token {
                tok: Tok::Number(slice(line, at, end)),
                column,
            });
            at = end;
            continue;
        }
        if byte.is_ascii_alphabetic() || byte == b'_' {
            let end = run(bytes, at, |byte| {
                byte.is_ascii_alphanumeric() || byte == b'_'
            });
            tokens.push(Token {
                tok: Tok::Word(slice(line, at, end)),
                column,
            });
            at = end;
            continue;
        }
        let punct = PUNCTS.iter().find(|punct| rest.starts_with(**punct));
        match punct {
            Some(punct) => {
                tokens.push(Token {
                    tok: Tok::Punct(punct),
                    column,
                });
                at += punct.len();
            }
            None => {
                return Err(TextError {
                    line: number,
                    column,
                    message: "this character cannot be here".to_string(),
                });
            }
        }
    }
    Ok(tokens)
}

/// Reads a string, from its opening quote to the byte after its closing one.
fn lex_text(bytes: &[u8], start: usize, pos: Pos) -> Result<(Vec<u8>, usize), TextError> {
    let mut out = Vec::new();
    let mut at = start + 1;
    loop {
        let Some(&byte) = bytes.get(at) else {
            return Err(error(pos, "the string is not closed"));
        };
        if byte == b'"' {
            return Ok((out, at + 1));
        }
        if byte != b'\\' {
            out.push(byte);
            at += 1;
            continue;
        }
        let escape = Pos {
            line: pos.line,
            column: as_column(at),
        };
        let Some(&next) = bytes.get(at + 1) else {
            return Err(error(escape, "the string is not closed"));
        };
        match next {
            b'n' => out.push(b'\n'),
            b't' => out.push(b'\t'),
            b'\\' => out.push(b'\\'),
            b'"' => out.push(b'"'),
            b'0' => out.push(0),
            b'x' => {
                let high = bytes.get(at + 2).copied().unwrap_or(0);
                let low = bytes.get(at + 3).copied().unwrap_or(0);
                let (Some(high), Some(low)) = (hex(high), hex(low)) else {
                    return Err(error(escape, "this escape needs two hexadecimal digits"));
                };
                out.push(high * 16 + low);
                at += 4;
                continue;
            }
            _ => return Err(error(escape, "this escape is not one of the six")),
        }
        at += 2;
    }
}

/// The value of one hexadecimal digit.
fn hex(byte: u8) -> Option<u8> {
    char::from(byte)
        .to_digit(16)
        .and_then(|d| u8::try_from(d).ok())
}

/// The end of a run of bytes that `keep` accepts.
fn run(bytes: &[u8], start: usize, keep: impl Fn(u8) -> bool) -> usize {
    let mut at = start;
    while let Some(&byte) = bytes.get(at) {
        if !keep(byte) {
            break;
        }
        at += 1;
    }
    at
}

/// The text between two byte offsets of a line.
fn slice(line: &str, start: usize, end: usize) -> String {
    line.get(start..end).unwrap_or_default().to_string()
}

/// A byte offset as a column, counted from one.
fn as_column(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX).saturating_add(1)
}

/// An error at a place.
fn error(pos: Pos, message: impl Into<String>) -> TextError {
    TextError {
        line: pos.line,
        column: pos.column,
        message: message.into(),
    }
}

// ---- one line of tokens ---------------------------------------------------

/// The tokens of one line, read from left to right.
struct Line {
    tokens: Vec<Token>,
    at: usize,
    number: u32,
    end: u32,
}

impl Line {
    /// The tokens of a line that was cut up.
    fn new(tokens: Vec<Token>, number: u32, length: usize) -> Self {
        Line {
            tokens,
            at: 0,
            number,
            end: as_column(length),
        }
    }

    /// Where the token to be read starts, or the end of the line.
    fn pos(&self) -> Pos {
        let column = match self.tokens.get(self.at) {
            Some(token) => token.column,
            None => self.end,
        };
        Pos {
            line: self.number,
            column,
        }
    }

    /// An error where the reading stands.
    fn error(&self, message: impl Into<String>) -> TextError {
        error(self.pos(), message)
    }

    /// The token to be read.
    fn peek(&self) -> Option<&Tok> {
        self.tokens.get(self.at).map(|token| &token.tok)
    }

    /// True when the line holds nothing more.
    fn done(&self) -> bool {
        self.at >= self.tokens.len()
    }

    /// Reads any word.
    fn word(&mut self) -> Result<String, TextError> {
        match self.peek() {
            Some(Tok::Word(word)) => {
                let word = word.clone();
                self.at += 1;
                Ok(word)
            }
            _ => Err(self.error("a name was expected here")),
        }
    }

    /// Reads a word and where it was.
    fn named(&mut self) -> Result<Named, TextError> {
        let pos = self.pos();
        let name = self.word()?;
        Ok(Named { name, pos })
    }

    /// True when the word to be read is `want`, and then it is read.
    fn eat_word(&mut self, want: &str) -> bool {
        if matches!(self.peek(), Some(Tok::Word(word)) if word == want) {
            self.at += 1;
            return true;
        }
        false
    }

    /// True when the punctuation to be read is `want`, and then it is read.
    fn eat_punct(&mut self, want: &str) -> bool {
        if matches!(self.peek(), Some(Tok::Punct(punct)) if *punct == want) {
            self.at += 1;
            return true;
        }
        false
    }

    /// Reads one piece of punctuation.
    fn punct(&mut self, want: &str) -> Result<(), TextError> {
        if self.eat_punct(want) {
            return Ok(());
        }
        Err(self.error(format!("`{want}` was expected here")))
    }

    /// Reads decimal digits.
    fn digits(&mut self) -> Result<(String, Pos), TextError> {
        let pos = self.pos();
        match self.peek() {
            Some(Tok::Number(digits)) => {
                let digits = digits.clone();
                self.at += 1;
                Ok((digits, pos))
            }
            _ => Err(self.error("a number was expected here")),
        }
    }

    /// Reads a number that has to fit in 64 bits.
    fn u64(&mut self) -> Result<u64, TextError> {
        let (digits, pos) = self.digits()?;
        digits
            .parse::<u64>()
            .map_err(|_| error(pos, "this number does not fit in 64 bits"))
    }

    /// Reads a number that has to fit in 32 bits.
    fn u32(&mut self) -> Result<u32, TextError> {
        let (digits, pos) = self.digits()?;
        digits
            .parse::<u32>()
            .map_err(|_| error(pos, "this number does not fit in 32 bits"))
    }

    /// Reads a number that has to fit in a byte.
    fn u8(&mut self) -> Result<u8, TextError> {
        let (digits, pos) = self.digits()?;
        digits
            .parse::<u8>()
            .map_err(|_| error(pos, "this number does not fit in a byte"))
    }

    /// Reads the bytes of a string.
    fn text(&mut self) -> Result<Vec<u8>, TextError> {
        match self.peek() {
            Some(Tok::Text(bytes)) => {
                let bytes = bytes.clone();
                self.at += 1;
                Ok(bytes)
            }
            _ => Err(self.error("a string was expected here")),
        }
    }

    /// Reads a word of the shape `v12`, `b3` or `s0`.
    fn tagged(&mut self, tag: char, what: &str) -> Result<Tagged, TextError> {
        let pos = self.pos();
        let Some(Tok::Word(word)) = self.peek() else {
            return Err(self.error(format!("{what} was expected here")));
        };
        let word = word.clone();
        let Some(digits) = digits_after(&word, tag) else {
            return Err(error(pos, format!("{what} was expected here")));
        };
        self.at += 1;
        // The id types keep the number plus one, so the last number is out.
        let number = match digits.parse::<u32>() {
            Ok(number) if number < u32::MAX => number,
            _ => return Err(error(pos, "this number does not fit in 32 bits")),
        };
        Ok(Tagged { number, pos })
    }

    /// Reads a list between two pieces of punctuation, separated by commas.
    fn list<T>(
        &mut self,
        open: &str,
        close: &str,
        mut item: impl FnMut(&mut Line) -> Result<T, TextError>,
    ) -> Result<Vec<T>, TextError> {
        self.punct(open)?;
        let mut items = Vec::new();
        if self.eat_punct(close) {
            return Ok(items);
        }
        loop {
            items.push(item(self)?);
            if self.eat_punct(close) {
                return Ok(items);
            }
            self.punct(",")?;
        }
    }

    /// Says that the line holds nothing more.
    fn nothing_more(&self, what: &str) -> Result<(), TextError> {
        if self.done() {
            return Ok(());
        }
        Err(self.error(format!("there is text after {what}")))
    }
}

/// The digits after a tag letter, when the word has that shape.
fn digits_after(word: &str, tag: char) -> Option<&str> {
    let rest = word.strip_prefix(tag)?;
    if rest.is_empty() || !rest.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    Some(rest)
}

/// A name and where it was written.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Named {
    name: String,
    pos: Pos,
}

/// A number behind a tag letter, and where it was written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Tagged {
    number: u32,
    pos: Pos,
}

// ---- the text as it was written -------------------------------------------

/// A type as written: a scalar, or a name to be resolved.
#[derive(Clone, PartialEq, Eq, Debug)]
enum RawTy {
    Scalar(Ty),
    Named(String),
}

/// A type and where it was written.
#[derive(Clone, PartialEq, Eq, Debug)]
struct RawTyAt {
    ty: RawTy,
    pos: Pos,
}

/// A whole file, with every name still as it was written.
#[derive(Default)]
struct RawProgram {
    variants: Vec<RawVariant>,
    layouts: Vec<RawLayout>,
    symbols: Vec<RawSymbol>,
    strings: Vec<RawString>,
    functions: Vec<RawFunction>,
    main: Option<Named>,
}

struct RawVariant {
    name: Named,
    ctors: Vec<RawCtor>,
}

struct RawCtor {
    name: Named,
    fields: Vec<RawTyAt>,
}

struct RawLayout {
    name: Named,
    fields: Vec<RawTyAt>,
}

struct RawSymbol {
    name: Named,
    params: Vec<RawTyAt>,
    result: Option<RawTyAt>,
}

struct RawString {
    id: Tagged,
    bytes: Vec<u8>,
}

struct RawFunction {
    name: Named,
    params: Vec<RawParam>,
    results: Vec<RawTyAt>,
    total: bool,
    cycle: Option<u32>,
    blocks: Vec<RawBlock>,
}

struct RawParam {
    value: Tagged,
    ty: RawTyAt,
    facts: ParamFacts,
}

struct RawBlock {
    pos: Pos,
    params: Vec<(Tagged, RawTyAt)>,
    insts: Vec<RawInst>,
    end: Option<RawEnd>,
}

struct RawInst {
    pos: Pos,
    results: Vec<Tagged>,
    op: RawOp,
}

/// Which of `add`, `sub` and `mul` an instruction is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Arith {
    Add,
    Sub,
    Mul,
}

/// An instruction as written.
enum RawOp {
    ConstI64(u64),
    ConstNull,
    ConstString(Tagged),
    ConstCode(Named),
    SizeOf(RawTyAt),
    Arith {
        kind: Arith,
        a: Tagged,
        b: Tagged,
        no_wrap: bool,
    },
    ShiftRight {
        a: Tagged,
        by: u8,
    },
    Checked {
        kind: Arith,
        a: Tagged,
        b: Tagged,
        option: Named,
    },
    Compare {
        equal: bool,
        a: Tagged,
        b: Tagged,
        dec: Named,
    },
    Make {
        variant: Named,
        ctor: Named,
        fields: Vec<Tagged>,
    },
    FieldAddr {
        base: Tagged,
        of: RawTyAt,
        field: u32,
    },
    ElemAddr {
        base: Tagged,
        of: RawTyAt,
        index: Tagged,
        in_bounds: bool,
    },
    Load {
        from: Tagged,
        ty: RawTyAt,
    },
    Store {
        to: Tagged,
        value: Tagged,
    },
    Call {
        func: Named,
        args: Vec<Tagged>,
    },
    CallCode {
        code: Tagged,
        params: Vec<RawTyAt>,
        results: Vec<RawTyAt>,
        args: Vec<Tagged>,
    },
    CallSymbol {
        symbol: Named,
        args: Vec<RawCArg>,
    },
}

/// One argument of a `callsymbol`, as written.
enum RawCArg {
    Leaf(Tagged),
    Struct(RawTyAt, Vec<Tagged>),
}

/// How a block ends, as written.
enum RawEnd {
    Jump {
        to: Tagged,
        args: Vec<Tagged>,
    },
    Switch {
        on: Tagged,
        arms: Vec<(RawArm, Tagged)>,
    },
    Return(Vec<Tagged>),
    TailCall {
        func: Named,
        args: Vec<Tagged>,
    },
    Unreachable,
}

/// The left side of a switch arm: a constructor's name or its number.
enum RawArm {
    Name(Named),
    Number(u32),
}

// ---- reading --------------------------------------------------------------

/// Where the reader stands between lines.
enum State {
    Top,
    InFunction(Box<RawFunction>),
    SkipFunction,
}

/// Reads the whole file into a raw program, one line at a time.
fn read(text: &str, errors: &mut Errors) -> RawProgram {
    let mut raw = RawProgram::default();
    let mut state = State::Top;
    let mut last = Pos { line: 1, column: 1 };
    for (index, source) in text.lines().enumerate() {
        let number = u32::try_from(index + 1).unwrap_or(u32::MAX);
        last = Pos {
            line: number,
            column: 1,
        };
        let tokens = match lex_line(source, number) {
            Ok(tokens) => tokens,
            Err(found) => {
                errors.push(found);
                continue;
            }
        };
        if tokens.is_empty() {
            continue;
        }
        let mut line = Line::new(tokens, number, source.len());
        state = match state {
            State::Top => read_top(&mut line, &mut raw, errors),
            State::SkipFunction => {
                if line.eat_punct("}") && line.done() {
                    State::Top
                } else {
                    State::SkipFunction
                }
            }
            State::InFunction(function) => read_in_function(&mut line, function, &mut raw, errors),
        };
    }
    if let State::InFunction(function) = state {
        errors.at(
            last,
            format!("the function `{}` is not closed", function.name.name),
        );
    }
    raw
}

/// Reads one line outside a function.
fn read_top(line: &mut Line, raw: &mut RawProgram, errors: &mut Errors) -> State {
    let pos = line.pos();
    let head = match line.peek() {
        Some(Tok::Word(word)) => word.clone(),
        _ => {
            errors.push(line.error("no item starts here"));
            return State::Top;
        }
    };
    line.at += 1;
    let done = match head.as_str() {
        "variant" => push_item(&mut raw.variants, read_variant(line)),
        "layout" => push_item(&mut raw.layouts, read_layout(line)),
        "symbol" => push_item(&mut raw.symbols, read_symbol(line)),
        "string" => push_item(&mut raw.strings, read_string(line)),
        "main" => match read_main(line) {
            Ok(name) => {
                raw.main = Some(name);
                Ok(())
            }
            Err(found) => Err(found),
        },
        "function" => match read_head(line) {
            Ok(function) => return State::InFunction(Box::new(function)),
            Err(found) => {
                errors.push(found);
                return State::SkipFunction;
            }
        },
        other => Err(error(pos, format!("`{other}` starts no item of a program"))),
    };
    if let Err(found) = done {
        errors.push(found);
    }
    State::Top
}

/// Keeps an item that was read, and passes on what went wrong instead.
fn push_item<T>(into: &mut Vec<T>, item: Result<T, TextError>) -> Result<(), TextError> {
    into.push(item?);
    Ok(())
}

/// `variant NAME { ctor; ctor; }`
fn read_variant(line: &mut Line) -> Result<RawVariant, TextError> {
    let name = line.named()?;
    line.punct("{")?;
    let mut ctors = Vec::new();
    while !line.eat_punct("}") {
        let ctor = line.named()?;
        let fields = match line.peek() {
            Some(Tok::Punct("(")) => line.list("(", ")", read_ty)?,
            _ => Vec::new(),
        };
        line.punct(";")?;
        ctors.push(RawCtor { name: ctor, fields });
    }
    line.nothing_more("a variant")?;
    Ok(RawVariant { name, ctors })
}

/// `layout NAME = struct { lay, lay }`
fn read_layout(line: &mut Line) -> Result<RawLayout, TextError> {
    let name = line.named()?;
    line.punct("=")?;
    if !line.eat_word("struct") {
        return Err(line.error("`struct` was expected here"));
    }
    let fields = line.list("{", "}", read_ty)?;
    line.nothing_more("a layout")?;
    Ok(RawLayout { name, fields })
}

/// `symbol NAME(cty, cty) -> cty`
fn read_symbol(line: &mut Line) -> Result<RawSymbol, TextError> {
    let name = line.named()?;
    let params = line.list("(", ")", read_ty)?;
    let result = match line.eat_punct("->") {
        true => Some(read_ty(line)?),
        false => None,
    };
    line.nothing_more("a symbol")?;
    Ok(RawSymbol {
        name,
        params,
        result,
    })
}

/// `string s0 = "..."`
fn read_string(line: &mut Line) -> Result<RawString, TextError> {
    let id = line.tagged('s', "the name of a string")?;
    line.punct("=")?;
    let bytes = line.text()?;
    line.nothing_more("a string")?;
    Ok(RawString { id, bytes })
}

/// `main = NAME`
fn read_main(line: &mut Line) -> Result<Named, TextError> {
    line.punct("=")?;
    let name = line.named()?;
    line.nothing_more("`main = name`")?;
    Ok(name)
}

/// A type or a layout, as written.
fn read_ty(line: &mut Line) -> Result<RawTyAt, TextError> {
    let pos = line.pos();
    let word = line.word()?;
    let ty = match word.as_str() {
        "i64" => RawTy::Scalar(Ty::I64),
        "ptr" => RawTy::Scalar(Ty::Ptr),
        "code" => RawTy::Scalar(Ty::Code),
        _ => RawTy::Named(word),
    };
    Ok(RawTyAt { ty, pos })
}

/// The head of a function, up to its opening brace.
fn read_head(line: &mut Line) -> Result<RawFunction, TextError> {
    let name = line.named()?;
    let params = line.list("(", ")", read_param)?;
    line.punct("->")?;
    let results = line.list("(", ")", read_ty)?;
    let total = line.eat_word("total");
    let cycle = match line.eat_word("cycle") {
        true => Some(line.u32()?),
        false => None,
    };
    line.punct("{")?;
    line.nothing_more("the head of a function")?;
    Ok(RawFunction {
        name,
        params,
        results,
        total,
        cycle,
        blocks: Vec::new(),
    })
}

/// `v0: ptr noalias nonnull deref 64`
fn read_param(line: &mut Line) -> Result<RawParam, TextError> {
    let value = line.tagged('v', "a value")?;
    line.punct(":")?;
    let ty = read_ty(line)?;
    let mut facts = ParamFacts::default();
    loop {
        if line.eat_word("noalias") {
            facts.noalias = true;
        } else if line.eat_word("readonly") {
            facts.readonly = true;
        } else if line.eat_word("nonnull") {
            facts.nonnull = true;
        } else if line.eat_word("deref") {
            facts.dereferenceable = line.u64()?;
        } else {
            return Ok(RawParam { value, ty, facts });
        }
    }
}

/// Reads one line inside a function.
fn read_in_function(
    line: &mut Line,
    mut function: Box<RawFunction>,
    raw: &mut RawProgram,
    errors: &mut Errors,
) -> State {
    if matches!(line.peek(), Some(Tok::Punct("}"))) {
        line.at += 1;
        if let Err(found) = line.nothing_more("a function") {
            errors.push(found);
        }
        if let Some(block) = function.blocks.last()
            && block.end.is_none()
        {
            errors.at(block.pos, "this block has no end");
        }
        raw.functions.push(*function);
        return State::Top;
    }
    let done = if is_label(line) {
        read_label(line, &mut function)
    } else if is_end(line) {
        read_end_line(line, &mut function)
    } else {
        read_inst_line(line, &mut function)
    };
    if let Err(found) = done {
        errors.push(found);
    }
    State::InFunction(function)
}

/// True when the line is a block label: `b3(` and not an instruction.
fn is_label(line: &Line) -> bool {
    let Some(Tok::Word(word)) = line.peek() else {
        return false;
    };
    if digits_after(word, 'b').is_none() {
        return false;
    }
    matches!(
        line.tokens.get(line.at + 1).map(|token| &token.tok),
        Some(Tok::Punct("("))
    )
}

/// True when the line ends a block.
fn is_end(line: &Line) -> bool {
    matches!(line.peek(), Some(Tok::Word(word))
        if matches!(word.as_str(), "jump" | "switch" | "return" | "tailcall" | "unreachable"))
}

/// `b1(v4: i64, v5: i64):`
fn read_label(line: &mut Line, function: &mut RawFunction) -> Result<(), TextError> {
    let pos = line.pos();
    let label = line.tagged('b', "a block")?;
    let params = line.list("(", ")", |line| {
        let value = line.tagged('v', "a value")?;
        line.punct(":")?;
        let ty = read_ty(line)?;
        Ok((value, ty))
    })?;
    line.punct(":")?;
    line.nothing_more("a block label")?;
    // The block is kept whatever is wrong with its label, so that the lines
    // below it are read against a block of their own.
    let mut problem = None;
    if let Some(block) = function.blocks.last()
        && block.end.is_none()
    {
        problem = Some(error(block.pos, "this block has no end"));
    }
    let want = u32::try_from(function.blocks.len()).unwrap_or(u32::MAX);
    if label.number != want && problem.is_none() {
        problem = Some(error(pos, format!("this block has to be `b{want}`")));
    }
    function.blocks.push(RawBlock {
        pos,
        params,
        insts: Vec::new(),
        end: None,
    });
    match problem {
        Some(found) => Err(found),
        None => Ok(()),
    }
}

/// An instruction line, with the values it defines in front of it.
fn read_inst_line(line: &mut Line, function: &mut RawFunction) -> Result<(), TextError> {
    let pos = line.pos();
    let mut results = Vec::new();
    if starts_results(line) {
        loop {
            results.push(line.tagged('v', "a value")?);
            if !line.eat_punct(",") {
                break;
            }
        }
        line.punct("=")?;
    }
    let op = read_op(line)?;
    line.nothing_more("an instruction")?;
    let Some(block) = function.blocks.last_mut() else {
        return Err(error(pos, "there is no block here"));
    };
    if block.end.is_some() {
        return Err(error(pos, "this block has ended already"));
    }
    block.insts.push(RawInst { pos, results, op });
    Ok(())
}

/// True when the line starts with the values an instruction defines.
fn starts_results(line: &Line) -> bool {
    let Some(Tok::Word(word)) = line.peek() else {
        return false;
    };
    if digits_after(word, 'v').is_none() {
        return false;
    }
    matches!(
        line.tokens.get(line.at + 1).map(|token| &token.tok),
        Some(Tok::Punct("=")) | Some(Tok::Punct(","))
    )
}

/// A line that ends a block.
fn read_end_line(line: &mut Line, function: &mut RawFunction) -> Result<(), TextError> {
    let pos = line.pos();
    let end = read_end(line)?;
    line.nothing_more("the end of a block")?;
    let Some(block) = function.blocks.last_mut() else {
        return Err(error(pos, "there is no block here"));
    };
    if block.end.is_some() {
        return Err(error(pos, "this block has ended already"));
    }
    block.end = Some(end);
    Ok(())
}

/// One instruction, without the values it defines.
fn read_op(line: &mut Line) -> Result<RawOp, TextError> {
    let pos = line.pos();
    let word = line
        .word()
        .map_err(|_| error(pos, "an instruction was expected here"))?;
    match word.as_str() {
        "const" => Ok(RawOp::ConstI64(line.u64()?)),
        "null" => Ok(RawOp::ConstNull),
        "string" => Ok(RawOp::ConstString(
            line.tagged('s', "the name of a string")?,
        )),
        "code" => Ok(RawOp::ConstCode(line.named()?)),
        "sizeof" => Ok(RawOp::SizeOf(read_ty(line)?)),
        "add" => read_arith(line, Arith::Add),
        "sub" => read_arith(line, Arith::Sub),
        "mul" => read_arith(line, Arith::Mul),
        "shr" => {
            let a = line.tagged('v', "a value")?;
            line.punct(",")?;
            Ok(RawOp::ShiftRight { a, by: line.u8()? })
        }
        "less" => read_compare(line, false),
        "equal" => read_compare(line, true),
        "make" => {
            let variant = line.named()?;
            line.punct(".")?;
            let ctor = line.named()?;
            let fields = line.list("(", ")", |line| line.tagged('v', "a value"))?;
            Ok(RawOp::Make {
                variant,
                ctor,
                fields,
            })
        }
        "fieldaddr" => {
            let base = line.tagged('v', "a value")?;
            line.punct(",")?;
            let of = read_ty(line)?;
            line.punct(",")?;
            Ok(RawOp::FieldAddr {
                base,
                of,
                field: line.u32()?,
            })
        }
        "elemaddr" => {
            let in_bounds = line.eat_word("inbounds");
            let base = line.tagged('v', "a value")?;
            line.punct(",")?;
            let of = read_ty(line)?;
            line.punct(",")?;
            let index = line.tagged('v', "a value")?;
            Ok(RawOp::ElemAddr {
                base,
                of,
                index,
                in_bounds,
            })
        }
        "load" => {
            let from = line.tagged('v', "a value")?;
            line.punct(":")?;
            Ok(RawOp::Load {
                from,
                ty: read_ty(line)?,
            })
        }
        "store" => {
            let to = line.tagged('v', "a value")?;
            line.punct(",")?;
            Ok(RawOp::Store {
                to,
                value: line.tagged('v', "a value")?,
            })
        }
        "call" => {
            let func = line.named()?;
            let args = line.list("(", ")", |line| line.tagged('v', "a value"))?;
            Ok(RawOp::Call { func, args })
        }
        "callcode" => {
            let code = line.tagged('v', "a value")?;
            let args = line.list("(", ")", |line| line.tagged('v', "a value"))?;
            line.punct(":")?;
            let params = line.list("(", ")", read_ty)?;
            line.punct("->")?;
            let results = line.list("(", ")", read_ty)?;
            Ok(RawOp::CallCode {
                code,
                params,
                results,
                args,
            })
        }
        "callsymbol" => {
            let symbol = line.named()?;
            let args = line.list("(", ")", read_carg)?;
            Ok(RawOp::CallSymbol { symbol, args })
        }
        other => Err(error(pos, format!("`{other}` is no instruction"))),
    }
}

/// `add`, `sub` and `mul`, plain, `nowrap` or `checked`.
fn read_arith(line: &mut Line, kind: Arith) -> Result<RawOp, TextError> {
    if line.eat_word("checked") {
        if kind == Arith::Sub {
            return Err(line.error("there is no checked `sub`"));
        }
        let a = line.tagged('v', "a value")?;
        line.punct(",")?;
        let b = line.tagged('v', "a value")?;
        line.punct(":")?;
        let option = line.named()?;
        return Ok(RawOp::Checked { kind, a, b, option });
    }
    let no_wrap = line.eat_word("nowrap");
    let a = line.tagged('v', "a value")?;
    line.punct(",")?;
    let b = line.tagged('v', "a value")?;
    Ok(RawOp::Arith {
        kind,
        a,
        b,
        no_wrap,
    })
}

/// `less` and `equal`, which name the variant they give back.
fn read_compare(line: &mut Line, equal: bool) -> Result<RawOp, TextError> {
    let a = line.tagged('v', "a value")?;
    line.punct(",")?;
    let b = line.tagged('v', "a value")?;
    line.punct(":")?;
    let dec = line.named()?;
    Ok(RawOp::Compare { equal, a, b, dec })
}

/// One argument of a `callsymbol`: a value, or a struct from its leaves.
fn read_carg(line: &mut Line) -> Result<RawCArg, TextError> {
    if let Some(Tok::Word(word)) = line.peek()
        && digits_after(word, 'v').is_some()
    {
        return Ok(RawCArg::Leaf(line.tagged('v', "a value")?));
    }
    let layout = read_ty(line)?;
    let leaves = line.list("{", "}", |line| line.tagged('v', "a value"))?;
    Ok(RawCArg::Struct(layout, leaves))
}

/// How a block ends.
fn read_end(line: &mut Line) -> Result<RawEnd, TextError> {
    let word = line.word()?;
    match word.as_str() {
        "jump" => {
            let to = line.tagged('b', "a block")?;
            let args = line.list("(", ")", |line| line.tagged('v', "a value"))?;
            Ok(RawEnd::Jump { to, args })
        }
        "switch" => {
            let on = line.tagged('v', "a value")?;
            let arms = line.list("{", "}", |line| {
                let arm = match line.peek() {
                    Some(Tok::Number(_)) => RawArm::Number(line.u32()?),
                    _ => RawArm::Name(line.named()?),
                };
                line.punct("=>")?;
                Ok((arm, line.tagged('b', "a block")?))
            })?;
            Ok(RawEnd::Switch { on, arms })
        }
        "return" => {
            let mut results = Vec::new();
            while !line.done() {
                results.push(line.tagged('v', "a value")?);
                if !line.eat_punct(",") {
                    break;
                }
            }
            Ok(RawEnd::Return(results))
        }
        "tailcall" => {
            let func = line.named()?;
            let args = line.list("(", ")", |line| line.tagged('v', "a value"))?;
            Ok(RawEnd::TailCall { func, args })
        }
        "unreachable" => Ok(RawEnd::Unreachable),
        other => Err(line.error(format!("`{other}` does not end a block"))),
    }
}

// ---- resolving ------------------------------------------------------------

/// The names of a program and the ids they stand for.
#[derive(Default)]
struct Names {
    variants: BTreeMap<String, VariantId>,
    /// The name of every struct layout, known before any id is given out.
    structs: std::collections::BTreeSet<String>,
    layouts: BTreeMap<String, LayoutId>,
    symbols: BTreeMap<String, SymbolId>,
    functions: BTreeMap<String, FuncId>,
    leaves: BTreeMap<Ty, LayoutId>,
}

/// Turns a raw program into a program, and says what it cannot resolve.
fn resolve(raw: &RawProgram, errors: &mut Errors) -> Program {
    let mut program = Program::new();
    let mut names = Names::default();
    declare(raw, &mut names, errors);
    resolve_variants(raw, &names, &mut program, errors);
    resolve_layouts(raw, &mut names, &mut program, errors);
    resolve_symbols(raw, &names, &mut program, errors);
    resolve_strings(raw, &mut program, errors);
    resolve_signatures(raw, &names, &mut program, errors);
    for (index, function) in raw.functions.iter().enumerate() {
        resolve_body(index, function, &mut names, &mut program, errors);
    }
    if let Some(main) = &raw.main {
        program.main = find(&names.functions, main, "function", errors);
    }
    program
}

/// Gives every name its id, and reports a name that is defined twice.
fn declare(raw: &RawProgram, names: &mut Names, errors: &mut Errors) {
    for (index, item) in raw.variants.iter().enumerate() {
        claim(
            &mut names.variants,
            &item.name,
            VariantId::new(as_id(index)),
            "variant",
            errors,
        );
    }
    for item in &raw.layouts {
        // The ids of the layouts are given out with the leaves, in
        // `resolve_layouts`; here only the names are collected.
        if !names.structs.insert(item.name.name.clone()) {
            errors.at(
                item.name.pos,
                format!("a layout is already named `{}`", item.name.name),
            );
        }
        // A name in layout position is a struct or a variant, so one name
        // cannot be both.
        if names.variants.contains_key(&item.name.name) {
            errors.at(
                item.name.pos,
                format!("a variant is already named `{}`", item.name.name),
            );
        }
    }
    for (index, item) in raw.symbols.iter().enumerate() {
        claim(
            &mut names.symbols,
            &item.name,
            SymbolId::new(as_id(index)),
            "symbol",
            errors,
        );
    }
    for (index, item) in raw.functions.iter().enumerate() {
        claim(
            &mut names.functions,
            &item.name,
            FuncId::new(as_id(index)),
            "function",
            errors,
        );
    }
}

/// Keeps the first definition of a name and reports any other.
fn claim<T>(into: &mut BTreeMap<String, T>, name: &Named, id: T, what: &str, errors: &mut Errors) {
    if into.contains_key(&name.name) {
        errors.at(
            name.pos,
            format!("a {what} is already named `{}`", name.name),
        );
        return;
    }
    into.insert(name.name.clone(), id);
}

/// The id of a name, or an error that says it is not defined.
fn find<T: Copy>(
    from: &BTreeMap<String, T>,
    name: &Named,
    what: &str,
    errors: &mut Errors,
) -> Option<T> {
    match from.get(&name.name) {
        Some(id) => Some(*id),
        None => {
            errors.at(name.pos, format!("no {what} is named `{}`", name.name));
            None
        }
    }
}

/// A type: a scalar, or the name of a variant.
fn resolve_ty(at: &RawTyAt, names: &Names, errors: &mut Errors) -> Option<Ty> {
    match &at.ty {
        RawTy::Scalar(ty) => Some(*ty),
        RawTy::Named(name) => match names.variants.get(name) {
            Some(id) => Some(Ty::Variant(*id)),
            None => {
                errors.at(at.pos, format!("no type is named `{name}`"));
                None
            }
        },
    }
}

/// A layout: a struct by name, or a leaf that gets its entry on demand.
fn resolve_layout(
    at: &RawTyAt,
    names: &mut Names,
    program: &mut Program,
    errors: &mut Errors,
) -> Option<LayoutId> {
    let leaf = match &at.ty {
        RawTy::Scalar(ty) => *ty,
        RawTy::Named(name) => match names.layouts.get(name) {
            Some(id) => return Some(*id),
            None => match names.variants.get(name) {
                Some(id) => Ty::Variant(*id),
                None => {
                    errors.at(at.pos, format!("no layout is named `{name}`"));
                    return None;
                }
            },
        },
    };
    Some(leaf_layout(leaf, names, program))
}

/// The layout of a leaf type, made the first time the type is named.
fn leaf_layout(ty: Ty, names: &mut Names, program: &mut Program) -> LayoutId {
    if let Some(id) = names.leaves.get(&ty) {
        return *id;
    }
    let id = LayoutId::new(as_id(program.layouts.len()));
    program.layouts.push(Layout::Leaf(ty));
    names.leaves.insert(ty, id);
    id
}

/// A C type: a struct by value, or a leaf.
fn resolve_ctype(at: &RawTyAt, names: &Names, errors: &mut Errors) -> Option<CType> {
    match &at.ty {
        RawTy::Scalar(ty) => Some(CType::Leaf(*ty)),
        RawTy::Named(name) => {
            if let Some(id) = names.layouts.get(name) {
                return Some(CType::Struct(*id));
            }
            if let Some(id) = names.variants.get(name) {
                return Some(CType::Leaf(Ty::Variant(*id)));
            }
            errors.at(at.pos, format!("no type is named `{name}`"));
            None
        }
    }
}

/// The variants, in the order they are written.
fn resolve_variants(raw: &RawProgram, names: &Names, program: &mut Program, errors: &mut Errors) {
    for item in &raw.variants {
        let mut ctors = Vec::new();
        let mut seen: BTreeMap<&str, ()> = BTreeMap::new();
        for ctor in &item.ctors {
            if seen.insert(ctor.name.name.as_str(), ()).is_some() {
                errors.at(
                    ctor.name.pos,
                    format!("a constructor is already named `{}`", ctor.name.name),
                );
            }
            let fields = ctor
                .fields
                .iter()
                .filter_map(|field| resolve_ty(field, names, errors))
                .collect();
            ctors.push(CtorDef {
                name: ctor.name.name.clone(),
                fields,
            });
        }
        program.variants.push(VariantDef {
            name: item.name.name.clone(),
            ctors,
        });
    }
}

/// The layouts. A struct takes the next id when its line is read, and the
/// leaves of its fields the ids right after it.
fn resolve_layouts(
    raw: &RawProgram,
    names: &mut Names,
    program: &mut Program,
    errors: &mut Errors,
) {
    let mut ids = Vec::with_capacity(raw.layouts.len());
    for item in &raw.layouts {
        let id = LayoutId::new(as_id(program.layouts.len()));
        ids.push(id);
        program.layouts.push(Layout::Struct {
            name: item.name.name.clone(),
            fields: Vec::new(),
        });
        names.layouts.entry(item.name.name.clone()).or_insert(id);
        for field in &item.fields {
            let leaf = match &field.ty {
                RawTy::Scalar(ty) => *ty,
                RawTy::Named(name) => {
                    if names.structs.contains(name) {
                        // Its id comes from its own line, which may be below.
                        continue;
                    }
                    match names.variants.get(name) {
                        Some(id) => Ty::Variant(*id),
                        // A name that is neither is reported below, when the
                        // fields are read again.
                        None => continue,
                    }
                }
            };
            leaf_layout(leaf, names, program);
        }
    }
    for (item, id) in raw.layouts.iter().zip(ids) {
        let fields: Vec<LayoutId> = item
            .fields
            .iter()
            .filter_map(|field| resolve_layout(field, names, program, errors))
            .collect();
        if let Some(Layout::Struct { fields: into, .. }) =
            program.layouts.get_mut(id.index() as usize)
        {
            *into = fields;
        }
    }
}

/// The symbols, in the order they are written.
fn resolve_symbols(raw: &RawProgram, names: &Names, program: &mut Program, errors: &mut Errors) {
    for item in &raw.symbols {
        let params = item
            .params
            .iter()
            .filter_map(|param| resolve_ctype(param, names, errors))
            .collect();
        let result = item
            .result
            .as_ref()
            .and_then(|result| resolve_ctype(result, names, errors));
        program.symbols.push(Symbol {
            name: item.name.name.clone(),
            params,
            result,
        });
    }
}

/// The strings. They are declared `s0`, `s1` and on, in order.
fn resolve_strings(raw: &RawProgram, program: &mut Program, errors: &mut Errors) {
    for (index, item) in raw.strings.iter().enumerate() {
        let want = as_id(index);
        if item.id.number != want {
            errors.at(item.id.pos, format!("this string has to be `s{want}`"));
        }
        program.strings.push(item.bytes.clone());
    }
}

/// The head of each function, so that a call knows what its callee gives back.
fn resolve_signatures(raw: &RawProgram, names: &Names, program: &mut Program, errors: &mut Errors) {
    for item in &raw.functions {
        let results = item
            .results
            .iter()
            .filter_map(|ty| resolve_ty(ty, names, errors))
            .collect();
        let params = item.params.iter().map(|param| param.facts).collect();
        for param in &item.params {
            // The type of a parameter is read again on the label of the entry
            // block; here it is read only to report a name that is unknown.
            let _ = resolve_ty(&param.ty, names, errors);
        }
        program.functions.push(Function {
            name: item.name.name.clone(),
            results,
            blocks: Vec::new(),
            cycle: item.cycle,
            facts: FunctionFacts {
                total: item.total,
                params,
            },
        });
    }
}

/// What one function's body knows while it is resolved.
struct Body<'a> {
    names: &'a mut Names,
    defined: BTreeMap<u32, Pos>,
    blocks: u32,
}

impl Body<'_> {
    /// The value of a name written in the body, when it is defined.
    fn value(&self, at: Tagged, errors: &mut Errors) -> Option<ValueId> {
        if !self.defined.contains_key(&at.number) {
            errors.at(at.pos, format!("no value `v{}` is defined here", at.number));
            return None;
        }
        Some(ValueId::new(at.number))
    }

    /// Every value of a list, when each is defined.
    fn values(&self, list: &[Tagged], errors: &mut Errors) -> Vec<ValueId> {
        list.iter()
            .filter_map(|value| self.value(*value, errors))
            .collect()
    }

    /// The block of a label, when the function has it.
    fn block(&self, at: Tagged, errors: &mut Errors) -> Option<super::BlockId> {
        if at.number >= self.blocks {
            errors.at(
                at.pos,
                format!("this function has no block `b{}`", at.number),
            );
            return None;
        }
        Some(super::BlockId::new(at.number))
    }
}

/// The blocks of one function.
fn resolve_body(
    index: usize,
    raw: &RawFunction,
    names: &mut Names,
    program: &mut Program,
    errors: &mut Errors,
) {
    let mut body = Body {
        names,
        defined: BTreeMap::new(),
        blocks: as_id(raw.blocks.len()),
    };
    collect_values(raw, &mut body, errors);
    check_entry(raw, errors);
    let mut blocks: Vec<Block> = Vec::new();
    for block in &raw.blocks {
        let params = block
            .params
            .iter()
            .filter_map(|(value, ty)| {
                let ty = resolve_ty(ty, body.names, errors)?;
                Some((ValueId::new(value.number), ty))
            })
            .collect();
        let insts = block
            .insts
            .iter()
            .filter_map(|inst| resolve_inst(inst, &mut body, program, errors))
            .collect();
        blocks.push(Block {
            params,
            insts,
            end: End::Unreachable,
        });
    }
    // The ends come after every instruction, so that a switch can look up the
    // variant of the value it takes apart wherever that value is defined.
    if let Some(function) = program.functions.get_mut(index) {
        function.blocks = blocks;
    }
    let types = match program.functions.get(index) {
        Some(function) => program.value_types(function),
        None => BTreeMap::new(),
    };
    let ends: Vec<End> = raw
        .blocks
        .iter()
        .map(|block| match &block.end {
            Some(end) => {
                resolve_end(end, &body, &types, program, errors).unwrap_or(End::Unreachable)
            }
            None => End::Unreachable,
        })
        .collect();
    if let Some(function) = program.functions.get_mut(index) {
        for (block, end) in function.blocks.iter_mut().zip(ends) {
            block.end = end;
        }
    }
}

/// Every value the function defines, with an error on a value defined twice.
fn collect_values(raw: &RawFunction, body: &mut Body<'_>, errors: &mut Errors) {
    let mut define = |value: Tagged, errors: &mut Errors| {
        if body.defined.insert(value.number, value.pos).is_some() {
            errors.at(
                value.pos,
                format!("the value `v{}` is defined twice", value.number),
            );
        }
    };
    for block in &raw.blocks {
        for (value, _) in &block.params {
            define(*value, errors);
        }
        for inst in &block.insts {
            for value in &inst.results {
                define(*value, errors);
            }
        }
    }
}

/// The entry block repeats the parameters of the head.
fn check_entry(raw: &RawFunction, errors: &mut Errors) {
    let Some(entry) = raw.blocks.first() else {
        if !raw.params.is_empty() {
            errors.at(raw.name.pos, "this function has no entry block");
        }
        return;
    };
    if entry.params.len() != raw.params.len() {
        errors.at(
            entry.pos,
            "the entry block does not take what the head of the function takes",
        );
        return;
    }
    for (head, (value, ty)) in raw.params.iter().zip(&entry.params) {
        if head.value.number != value.number || head.ty.ty != ty.ty {
            errors.at(
                value.pos,
                "the entry block does not take what the head of the function takes",
            );
            return;
        }
    }
}

/// One instruction, with the number of values it defines checked.
fn resolve_inst(
    raw: &RawInst,
    body: &mut Body<'_>,
    program: &mut Program,
    errors: &mut Errors,
) -> Option<Inst> {
    let op = resolve_op(&raw.op, body, program, errors)?;
    let count = program.op_result_count(&op)?;
    if count != raw.results.len() {
        let pos = raw
            .results
            .first()
            .map(|value| value.pos)
            .unwrap_or(raw.pos);
        errors.at(
            pos,
            format!(
                "this instruction gives {count} values, and {} are written",
                raw.results.len()
            ),
        );
        return None;
    }
    let results = raw
        .results
        .iter()
        .map(|value| ValueId::new(value.number))
        .collect();
    Some(Inst { results, op })
}

/// One instruction, with every name it holds resolved.
fn resolve_op(
    raw: &RawOp,
    body: &mut Body<'_>,
    program: &mut Program,
    errors: &mut Errors,
) -> Option<Op> {
    let op = match raw {
        RawOp::ConstI64(value) => Op::ConstI64(*value),
        RawOp::ConstNull => Op::ConstNull,
        RawOp::ConstString(id) => {
            if id.number as usize >= program.strings.len() {
                errors.at(id.pos, format!("no string `s{}` is declared", id.number));
                return None;
            }
            Op::ConstString(StringId::new(id.number))
        }
        RawOp::ConstCode(name) => {
            Op::ConstCode(find(&body.names.functions, name, "function", errors)?)
        }
        RawOp::SizeOf(at) => Op::SizeOf(resolve_layout(at, body.names, program, errors)?),
        RawOp::Arith {
            kind,
            a,
            b,
            no_wrap,
        } => {
            let a = body.value(*a, errors)?;
            let b = body.value(*b, errors)?;
            match kind {
                Arith::Add => Op::Add {
                    a,
                    b,
                    no_wrap: *no_wrap,
                },
                Arith::Sub => Op::Sub {
                    a,
                    b,
                    no_wrap: *no_wrap,
                },
                Arith::Mul => Op::Mul {
                    a,
                    b,
                    no_wrap: *no_wrap,
                },
            }
        }
        RawOp::ShiftRight { a, by } => Op::ShiftRight {
            a: body.value(*a, errors)?,
            by: *by,
        },
        RawOp::Checked { kind, a, b, option } => {
            let a = body.value(*a, errors)?;
            let b = body.value(*b, errors)?;
            let option = find(&body.names.variants, option, "variant", errors)?;
            match kind {
                Arith::Mul => Op::MulChecked { a, b, option },
                _ => Op::AddChecked { a, b, option },
            }
        }
        RawOp::Compare { equal, a, b, dec } => {
            let a = body.value(*a, errors)?;
            let b = body.value(*b, errors)?;
            let dec = find(&body.names.variants, dec, "variant", errors)?;
            match equal {
                true => Op::Equal { a, b, dec },
                false => Op::Less { a, b, dec },
            }
        }
        RawOp::Make {
            variant,
            ctor,
            fields,
        } => {
            let id = find(&body.names.variants, variant, "variant", errors)?;
            let number = program
                .variant(id)
                .and_then(|def| def.ctor_number(&ctor.name));
            let Some(number) = number else {
                errors.at(
                    ctor.pos,
                    format!(
                        "the variant `{}` has no constructor `{}`",
                        variant.name, ctor.name
                    ),
                );
                return None;
            };
            Op::Make {
                variant: id,
                ctor: number,
                fields: body.values(fields, errors),
            }
        }
        RawOp::FieldAddr { base, of, field } => Op::FieldAddr {
            base: body.value(*base, errors)?,
            of: resolve_layout(of, body.names, program, errors)?,
            field: *field,
        },
        RawOp::ElemAddr {
            base,
            of,
            index,
            in_bounds,
        } => Op::ElemAddr {
            base: body.value(*base, errors)?,
            of: resolve_layout(of, body.names, program, errors)?,
            index: body.value(*index, errors)?,
            in_bounds: *in_bounds,
        },
        RawOp::Load { from, ty } => Op::Load {
            from: body.value(*from, errors)?,
            ty: resolve_ty(ty, body.names, errors)?,
        },
        RawOp::Store { to, value } => Op::Store {
            to: body.value(*to, errors)?,
            value: body.value(*value, errors)?,
        },
        RawOp::Call { func, args } => Op::Call {
            func: find(&body.names.functions, func, "function", errors)?,
            args: body.values(args, errors),
        },
        RawOp::CallCode {
            code,
            params,
            results,
            args,
        } => Op::CallCode {
            code: body.value(*code, errors)?,
            params: params
                .iter()
                .filter_map(|ty| resolve_ty(ty, body.names, errors))
                .collect(),
            results: results
                .iter()
                .filter_map(|ty| resolve_ty(ty, body.names, errors))
                .collect(),
            args: body.values(args, errors),
        },
        RawOp::CallSymbol { symbol, args } => {
            let id = find(&body.names.symbols, symbol, "symbol", errors)?;
            let mut resolved = Vec::new();
            for arg in args {
                match arg {
                    RawCArg::Leaf(value) => resolved.push(CArg::Leaf(body.value(*value, errors)?)),
                    RawCArg::Struct(at, leaves) => {
                        let layout = resolve_layout(at, body.names, program, errors)?;
                        resolved.push(CArg::Struct(layout, body.values(leaves, errors)));
                    }
                }
            }
            Op::CallSymbol {
                symbol: id,
                args: resolved,
            }
        }
    };
    Some(op)
}

/// How a block ends, with every name it holds resolved.
fn resolve_end(
    raw: &RawEnd,
    body: &Body<'_>,
    types: &BTreeMap<u32, Ty>,
    program: &Program,
    errors: &mut Errors,
) -> Option<End> {
    let end = match raw {
        RawEnd::Jump { to, args } => End::Jump {
            to: body.block(*to, errors)?,
            args: body.values(args, errors),
        },
        RawEnd::Switch { on, arms } => {
            let on = body.value(*on, errors)?;
            let def = match types.get(&on.index()) {
                Some(Ty::Variant(id)) => program.variant(*id),
                _ => None,
            };
            let mut resolved = Vec::new();
            for (arm, label) in arms {
                let number = match arm {
                    RawArm::Number(number) => *number,
                    RawArm::Name(name) => {
                        let Some(number) = def.and_then(|def| def.ctor_number(&name.name)) else {
                            errors.at(
                                name.pos,
                                format!(
                                    "`v{}` is no variant with a constructor `{}`",
                                    on.index(),
                                    name.name
                                ),
                            );
                            return None;
                        };
                        number
                    }
                };
                resolved.push((number, body.block(*label, errors)?));
            }
            End::Switch { on, arms: resolved }
        }
        RawEnd::Return(results) => End::Return(body.values(results, errors)),
        RawEnd::TailCall { func, args } => End::TailCall {
            func: find(&body.names.functions, func, "function", errors)?,
            args: body.values(args, errors),
        },
        RawEnd::Unreachable => End::Unreachable,
    };
    Some(end)
}

/// An index as the number of an id. A program never has that many of
/// anything, so the saturation is not reachable; it only keeps this total.
fn as_id(index: usize) -> u32 {
    u32::try_from(index).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The errors of a text that does not read.
    fn errors_of(text: &str) -> Vec<TextError> {
        match parse_program(text) {
            Ok(_) => Vec::new(),
            Err(found) => found,
        }
    }

    /// The one error of a text, as line, column and message.
    fn one_error(text: &str) -> (u32, u32, String) {
        let found = errors_of(text);
        assert_eq!(found.len(), 1, "{found:?}");
        match found.first() {
            Some(error) => (error.line, error.column, error.message.clone()),
            None => (0, 0, String::new()),
        }
    }

    #[test]
    fn an_empty_text_is_an_empty_program() {
        assert_eq!(parse_program(""), Ok(Program::new()));
        assert_eq!(parse_program("// nothing here\n\n"), Ok(Program::new()));
    }

    #[test]
    fn a_comment_ends_the_line_but_not_inside_a_string() {
        let program =
            parse_program("string s0 = \"a // b\" // the rest\n").expect("the line reads");
        assert_eq!(program.strings, vec![b"a // b".to_vec()]);
    }

    #[test]
    fn a_line_may_end_with_a_carriage_return() {
        let program = parse_program("variant Dec { yes; no; }\r\n").expect("the line reads");
        assert_eq!(program.variants.len(), 1);
    }

    #[test]
    fn an_unknown_instruction_names_its_word() {
        let text = "function f() -> () {\nb0():\n    v0 = frob v1\n    return\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (3, 10));
        assert!(message.contains("frob"), "{message}");
    }

    #[test]
    fn an_unknown_value_is_found_where_it_is_used() {
        let text =
            "function f() -> () {\nb0():\n    v0 = const 1\n    store v0, v9\n    return\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (4, 15));
        assert!(message.contains("v9"), "{message}");
    }

    #[test]
    fn a_value_defined_twice_is_found_at_the_second_one() {
        let text =
            "function f() -> () {\nb0():\n    v0 = const 1\n    v0 = const 2\n    return\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (4, 5));
        assert!(message.contains("twice"), "{message}");
    }

    #[test]
    fn an_unknown_block_is_found_in_the_jump() {
        let text = "function f() -> () {\nb0():\n    jump b7()\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (3, 10));
        assert!(message.contains("b7"), "{message}");
    }

    #[test]
    fn a_wrong_number_of_results_is_reported() {
        let text = "function f() -> () {\nb0():\n    v0, v1 = const 3\n    return\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (3, 5));
        assert!(message.contains("1 values"), "{message}");
    }

    #[test]
    fn a_string_that_is_not_closed_is_found_at_its_quote() {
        let (line, column, message) = one_error("string s0 = \"abc\n");
        assert_eq!((line, column), (1, 13));
        assert!(message.contains("not closed"), "{message}");
    }

    #[test]
    fn a_bad_escape_is_found_at_its_backslash() {
        let (line, column, message) = one_error("string s0 = \"a\\qb\"\n");
        assert_eq!((line, column), (1, 15));
        assert!(message.contains("escape"), "{message}");
    }

    #[test]
    fn a_short_hexadecimal_escape_is_reported() {
        let (line, column, message) = one_error("string s0 = \"\\xZ\"\n");
        assert_eq!((line, column), (1, 14));
        assert!(message.contains("hexadecimal"), "{message}");
    }

    #[test]
    fn a_number_that_does_not_fit_is_reported() {
        let text =
            "function f() -> () {\nb0():\n    v0 = const 99999999999999999999999\n    return\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (3, 16));
        assert!(message.contains("64 bits"), "{message}");
    }

    #[test]
    fn an_unknown_variant_is_reported() {
        let text = "function f() -> () {\nb0():\n    v0 = make Nope.some()\n    return\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (3, 15));
        assert!(message.contains("Nope"), "{message}");
    }

    #[test]
    fn an_unknown_constructor_is_reported() {
        let text = "variant Dec { yes; no; }\nfunction f() -> () {\nb0():\n    v0 = make Dec.maybe()\n    return\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (4, 19));
        assert!(message.contains("maybe"), "{message}");
    }

    #[test]
    fn text_after_main_is_reported() {
        let (line, column, message) =
            one_error("function f() -> () {\nb0():\n    return\n}\nmain = f g\n");
        assert_eq!((line, column), (5, 10));
        assert!(message.contains("text after"), "{message}");
    }

    #[test]
    fn every_line_that_is_wrong_gives_one_error() {
        let text = "variant\nlayout\nsymbol\n";
        assert_eq!(errors_of(text).len(), 3);
    }

    #[test]
    fn a_broken_head_skips_the_whole_function() {
        let text = "function f( -> () {\nb0():\n    v0 = frob\n}\nvariant Dec { yes; no; }\n";
        let found = errors_of(text);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found.first().is_some_and(|error| error.line == 1));
    }

    #[test]
    fn a_block_out_of_order_is_reported() {
        let text = "function f() -> () {\nb0():\n    return\nb3():\n    return\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (4, 1));
        assert!(message.contains("b1"), "{message}");
    }

    #[test]
    fn a_block_without_an_end_is_reported() {
        let text = "function f() -> () {\nb0():\n    v0 = const 1\n}\n";
        let (line, _, message) = one_error(text);
        assert_eq!(line, 2);
        assert!(message.contains("no end"), "{message}");
    }

    #[test]
    fn a_function_that_is_not_closed_is_reported() {
        let text = "function f() -> () {\nb0():\n    return\n";
        let (line, _, message) = one_error(text);
        assert_eq!(line, 3);
        assert!(message.contains("not closed"), "{message}");
    }

    #[test]
    fn a_string_out_of_order_is_reported() {
        let (line, column, message) = one_error("string s1 = \"a\"\n");
        assert_eq!((line, column), (1, 8));
        assert!(message.contains("s0"), "{message}");
    }

    #[test]
    fn a_name_that_is_defined_twice_is_reported() {
        let text = "variant Dec { yes; no; }\nvariant Dec { a; b; }\n";
        let (line, column, _) = one_error(text);
        assert_eq!((line, column), (2, 9));
    }

    #[test]
    fn a_layout_may_not_carry_the_name_of_a_variant() {
        let text = "variant Node { a; b; }\nlayout Node = struct { i64 }\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (2, 8));
        assert!(message.contains("variant"), "{message}");
    }

    #[test]
    fn the_entry_block_repeats_the_parameters_of_the_head() {
        let text = "function f(v0: i64) -> () {\nb0(v1: i64):\n    return\n}\n";
        let (line, column, _) = one_error(text);
        assert_eq!((line, column), (2, 4));
    }

    #[test]
    fn a_leaf_layout_is_made_once_for_each_type() {
        let text = "layout Node = struct { i64, ptr }\nlayout Pair = struct { i64, Node }\n";
        let program = parse_program(text).expect("both layouts read");
        assert_eq!(program.layouts.len(), 4);
        // `Node` takes the first id, the leaves of its fields the two after,
        // and `Pair` the one after those.
        assert_eq!(
            program.layouts.first(),
            Some(&Layout::Struct {
                name: "Node".to_string(),
                fields: vec![LayoutId::new(1), LayoutId::new(2)],
            })
        );
        assert_eq!(program.layouts.get(1), Some(&Layout::Leaf(Ty::I64)));
        assert_eq!(program.layouts.get(2), Some(&Layout::Leaf(Ty::Ptr)));
        assert_eq!(
            program.layouts.get(3),
            Some(&Layout::Struct {
                name: "Pair".to_string(),
                fields: vec![LayoutId::new(1), LayoutId::new(0)],
            })
        );
    }

    #[test]
    fn a_switch_arm_may_be_written_by_its_number() {
        let text = "variant Dec { yes; no; }\nfunction f(v0: i64) -> () {\nb0(v0: i64):\n    v1 = less v0, v0 : Dec\n    switch v1 { 0 => b1, 1 => b1 }\nb1():\n    return\n}\n";
        let program = parse_program(text).expect("the switch reads");
        let function = program
            .function(FuncId::new(0))
            .expect("the function is there");
        let entry = function.entry().expect("the entry is there");
        assert_eq!(
            entry.end,
            End::Switch {
                on: ValueId::new(1),
                arms: vec![
                    (0, super::super::BlockId::new(1)),
                    (1, super::super::BlockId::new(1))
                ],
            }
        );
    }

    #[test]
    fn a_switch_on_a_value_that_is_no_variant_is_reported() {
        let text = "function f(v0: i64) -> () {\nb0(v0: i64):\n    switch v0 { yes => b1 }\nb1():\n    return\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (3, 17));
        assert!(message.contains("yes"), "{message}");
    }

    #[test]
    fn a_function_may_call_one_written_later() {
        let text = "function f() -> () {\nb0():\n    call g()\n    return\n}\n\nfunction g() -> () {\nb0():\n    return\n}\n";
        let program = parse_program(text).expect("the call reads");
        assert_eq!(program.functions.len(), 2);
    }
}
