//! The reader of the text form. One file is one program.
//!
//! A line is the unit. White space between tokens is free, `//` runs to the end
//! of the line, and a blank line is nothing. A line that is wrong is reported
//! and skipped, so a file gives at most one error per line, each with its line
//! and its column in bytes, both counted from one. A line end may be `\n` or
//! `\r\n`, and a line may be of any length: what the printer writes is read.
//!
//! ```text
//! program  ::= item*
//! item     ::= variant | layout | symbol | declared | string | data | function
//!            | export | main
//!
//! variant  ::= "variant" [ "niche" | "untagged" | "tagged" "(" width ")" ]
//!              NAME "{" (ctor ";")* "}"            two constructors or more
//! width    ::= "i8" | "i16" | "i32" | "i64"         the integer of the tag
//! ctor     ::= NAME [ "(" [ lay {"," lay} ] ")" ]   a field that is a struct,
//!                                                     an array or at
//!                                                     alignment 1 is held so
//!                                                     in memory, and its
//!                                                     leaves are fields
//! layout   ::= "layout" NAME "=" "struct" "{" [ lay {"," lay} ] "}"
//! symbol   ::= "symbol" NAME "(" [ cty {"," cty} ] [ "," "..." ] ")" [ "->" cty ]
//!                                                     with `...`, a call
//!                                                     passes more arguments,
//!                                                     as C passes those of
//!                                                     `...`
//! declared ::= "declared" NAME ":" lay                a declared value: a data
//!                                                     symbol the linker
//!                                                     resolves, with what is
//!                                                     at its address
//! string   ::= "string" STRINGID "=" TEXT
//!            | "string" STRINGID "=" "{" TEXT* "}"    the same over lines:
//!                                                     `{` ends the first, each
//!                                                     piece is a line, and `}`
//!                                                     is the last, alone; the
//!                                                     string is its pieces
//!                                                     end to end
//! data     ::= "data" DATAID ":" lay "=" "{" [ datum {"," datum} ] "}"
//!                                                     a constant in read-only
//!                                                     static data, one datum
//!                                                     for each leaf of `lay`
//!            | "data" DATAID ":" lay "=" "{" row* "}" the same over lines:
//!                                                     `{` ends the first, each
//!                                                     row is a line, and `}`
//!                                                     is the last, alone
//!            | "cell" DATAID ":" lay "=" ...          a cell of static memory,
//!                                                     written as a constant
//!                                                     is: the program writes
//!                                                     it, and these are the
//!                                                     values it starts with
//! row      ::= datum {"," datum} [ "," ]
//! datum    ::= NUM                                    a 64 bit word
//!            | int NUM                                an integer of that width
//!            | vec lanes                              a vector
//!            | "null"
//!            | "string" STRINGID                      the address of a string
//!            | "data" DATAID                          of another constant
//!            | "code" NAME                            of a function
//!            | "declared" NAME                        of a declared value
//!            | "fieldaddr" "(" datum "," lay "," NUM ")"   of a field of the
//!                                                     struct at that address
//!            | "elemaddr" "(" datum "," lay "," NUM ")"    of an element of
//!                                                     the array at it
//!            | NAME "." NAME "(" [ datum {"," datum} ] ")"   a variant, nested
//!                                                     at most
//!                                                     `VARIANT_DEPTH_LIMIT` deep
//! export   ::= "export" NAME "(" [ xparam {"," xparam} ] ")"
//!              [ "->" [ "into" ] cty ] "=" NAME       a function C calls under
//!                                                     the first name, with
//!                                                     these C types; the
//!                                                     result `into` a block
//!                                                     whose address it takes
//! xparam   ::= [ "at" ] cty                           `at`: the address of
//!                                                     the block that holds it
//! main     ::= "main" "=" NAME
//!
//! ty       ::= int | float | vec | "byte" | "ptr" | "code" | NAME
//!                                                     a variant, by its name
//! int      ::= "i8" | "i16" | "i32" | "i64"           an integer of that width
//! float    ::= "f32" | "f64"                          a float of that width
//! vec      ::= int "x" NUM                            one word, as `i32x4`: a
//!                                                     vector of NUM lanes of
//!                                                     that width; NUM is 2, 4,
//!                                                     8, 16, 32 or 64
//! lay      ::= ty | NAME                              a leaf, or a struct layout
//!            | "[" lay ";" NUM "]"                    an array
//!            | "unaligned" lay                        the same at alignment 1;
//!                                                     the two nest at most
//!                                                     `MOST_ARRAY_DEPTH` deep
//! lanes    ::= "[" NUM {"," NUM} "]"                  the bits of each lane,
//!                                                     lane 0 first
//! cty      ::= ty | "int" | "const" "ptr" | NAME      a leaf, C's `int`, a
//!            | "signed" int                           `const` pointer, a
//!                                                     struct by value, or a
//!                                                     signed integer
//!
//! function ::= head block+ "}"
//! head     ::= "function" NAME "(" [ param {"," param} ] ")"
//!              "->" "(" [ result {"," result} ] ")" [ "total" ]
//!              [ "inline" | "noinline" ] [ "cold" ] [ "cycle" NUM ] "{"
//! param    ::= VALUE ":" ty fact*
//! result   ::= ty [ "nonnull" ]                     `nonnull` on the one result
//! fact     ::= "noalias" | "readonly" | "nonnull" | "deref" NUM | "pow2"
//! block    ::= label inst* end
//! label    ::= BLOCK "(" [ VALUE ":" ty {"," VALUE ":" ty} ] ")" ":"
//! inst     ::= [ VALUE {"," VALUE} "=" ] op
//!
//! op       ::= "const" NUM                            a 64 bit word
//!            | "const" int NUM                        an integer of that width
//!            | "const" vec lanes                      a vector
//!            | "int" intop int VALUE "," VALUE        two integers of one width
//!            | "int" intop vec VALUE "," VALUE        each pair of lanes
//!            | "unary" unop int VALUE                 one integer
//!            | "unary" unop vec VALUE                 each lane
//!            | "wide" wideop int VALUE "," VALUE [ "," VALUE ]
//!                                                     two words; the third
//!                                                     value is a carry
//!            | "checked" chkop [ "signed" ] int VALUE "," VALUE ":" NAME
//!            | "compare" cmp int VALUE "," VALUE ":" NAME
//!            | "compare" cmp vec VALUE "," VALUE      a mask of each pair of lanes
//!            | "splat" vec VALUE                      every lane one integer
//!            | "extract" vec VALUE "," VALUE          a vector and the lane
//!            | "insert" vec VALUE "," VALUE "," VALUE a vector, the lane, and
//!                                                     the integer it becomes
//!            | "select" vec VALUE "," VALUE "," VALUE a mask, then what a lane
//!                                                     whose top bit is set
//!                                                     picks, then the other
//!            | "shuffle" vec VALUE "," VALUE "to" vec "[" NUM { "," NUM } "]"
//!                                                     the lanes the indices
//!                                                     pick of both, the
//!                                                     first then the second
//!            | "reduce" redop vec VALUE               the lanes folded
//!            | "convert" [ "signed" ] int "to" int VALUE
//!                                                     the bits at another width;
//!                                                     `signed` is of the source
//!            | "convert" "checked" [ "signed" ] int "to" [ "signed" ] int
//!                          VALUE ":" NAME             the number at another type
//!            | "bitcast" ty "to" ty VALUE              a float and the integer of
//!                                                     its width, either way
//!            | "sign" signop float VALUE [ "," VALUE ]
//!                                                     the second value is the
//!                                                     sign of `copy_sign`
//!            | "ftest" ftest float VALUE ":" NAME
//!            | "fcompare" fcmp float VALUE "," VALUE ":" NAME
//!            | "fptoint" [ "signed" ] float "to" int VALUE
//!                                                     saturated; `signed` is of
//!                                                     the result
//!            | "inttofp" [ "signed" ] int "to" float VALUE
//!                                                     `signed` is of the source
//!            | "fpconvert" float "to" float VALUE    two float types
//!            | "null"
//!            | "string" STRINGID
//!            | "data" DATAID                          a constant's address
//!            | "code" NAME                            a function's address
//!            | "sizeof" lay
//!            | "equal" VALUE "," VALUE ":" NAME          two addresses
//!            | "make" NAME "." NAME "(" [ VALUE {"," VALUE} ] ")"
//!            | "fieldaddr" VALUE "," NAME "," NUM      a struct layout
//!            | "elemaddr" [ "inbounds" ] VALUE "," lay "," VALUE
//!            | "load" [ "volatile" ] [ "unaligned" ] VALUE ":" ty
//!            | "store" [ "volatile" ] [ "unaligned" ] VALUE "," VALUE
//!            | "atomicload" order VALUE               an atomic cell of an `i64`
//!            | "atomicstore" order VALUE "," VALUE
//!            | "atomicexchange" order order VALUE "," VALUE "," VALUE ":" NAME
//!                                                     the order when the value is
//!                                                     the one expected, then when
//!                                                     it is not
//!            | ("atomicadd" | "atomicsub" | "atomicor" | "atomicand") order VALUE "," VALUE
//!            | "fence" order
//!            | "assume" VALUE fact*                   `nonnull`, `deref` and `pow2` only
//!            | "byteof" VALUE                         an `i8` as a `byte`
//!            | "numberof" VALUE                       a `byte` as an `i8`
//!            | "freeze" VALUE                         a `byte` that stays
//!            | "address" VALUE                        the number of an address
//!            | "offset" VALUE "," VALUE               an address and bytes
//!            | "expose" VALUE                         the number, exposed
//!            | "fromexposed" VALUE                    the address of a number
//!            | "threadcreate" VALUE "," NAME "," VALUE   where the handle goes, the
//!                                                     function the thread runs,
//!                                                     and what it runs it on
//!            | "threadjoin" VALUE
//!            | "slot" lay                             a stack slot of the function
//!            | "alloca" lay "," VALUE                 an array on the stack
//!            | "call" NAME "(" [ VALUE {"," VALUE} ] ")"
//!            | "callcode" VALUE "(" [ VALUE {"," VALUE} ] ")"
//!                         ":" "(" [ ty {"," ty} ] ")" "->" "(" [ ty {"," ty} ] ")"
//!            | "callsymbol" NAME "(" [ carg {"," carg} ] ")" [ "into" VALUE ]
//! carg     ::= VALUE | NAME "{" [ VALUE {"," VALUE} ] "}"   a struct layout
//!            | "at" VALUE                                 a block it is read from
//! order    ::= "relaxed" | "acquire" | "release" | "acqrel" | "seqcst" | "seqcell"
//! intop    ::= "add" | "addnuw" | "addnsw" | "sub" | "subnuw" | "subnsw"
//!            | "mul" | "mulnuw" | "mulnsw" | "udiv" | "sdiv" | "urem" | "srem"
//!            | "and" | "or" | "xor" | "shl" | "lshr" | "ashr"
//!            | "umin" | "smin" | "umax" | "smax" | "rotl" | "rotr"
//! unop     ::= "not" | "ctpop" | "ctlz" | "cttz" | "bswap" | "bitreverse"
//! wideop   ::= "mulwide" | "addcarry" | "subborrow"
//! chkop    ::= "add" | "sub" | "mul" | "div" | "rem" | "shl" | "shr"
//! cmp      ::= "ult" | "slt" | "eq"
//! signop   ::= "fneg" | "fabs" | "copysign"
//! ftest    ::= "negative" | "nan" | "infinite" | "zero" | "subnormal"
//! fcmp     ::= "olt" | "ole" | "oeq"
//! redop    ::= "add" | "and" | "or" | "xor" | "umin" | "smin" | "umax" | "smax"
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
//! DATAID   ::= "d" NUM
//! TEXT     ::= a string between " and " on one line
//! ```
//!
//! What the numbers mean:
//!
//! - a variant, a struct layout, a symbol and a function get their id from the
//!   order of their definitions, and each name is defined once; so is the
//!   name of an export, which may be the name of a symbol;
//! - the strings are declared `s0`, `s1` and on, in order, and so are the
//!   constants, `d0`, `d1` and on; a constant may name one declared later;
//! - the blocks of a function are labelled `b0`, `b1` and on, in order, and
//!   `b0` is the entry: it repeats the parameters of the head, without their
//!   facts;
//! - a value carries any number, it is defined once, and it may be used in any
//!   block of its function. Which uses are in scope is the verifier's (A5);
//! - `deref 0` says nothing, and the printer leaves it out;
//! - `niche` is written exactly on a variant of two constructors, one of which
//!   holds one `ptr` and the other nothing: the shape decides the layout, and
//!   the word says it where a reader sees it;
//! - `untagged` is written on a variant with no tag, which is a layout of
//!   memory alone: no shape tells it, so the word is what makes it one;
//! - `tagged(width)` is written on a variant whose tag has the width its
//!   type fixes, which has the tag shape at that width and is no niche
//!   (`lang.md` 2.2, 5).
//!
//! A name may be used before it is defined, so a function may call one written
//! later. A `LayoutId` names a struct and nothing else: a `lay` that is a type
//! is a leaf and has no entry of its own, and the two places that need a
//! struct, `fieldaddr` and a struct argument of a `callsymbol`, take the name
//! of one. A variant and a struct layout share one namespace, because a name
//! in a `lay` is one or the other, and neither may be called `i8`, `i16`,
//! `i32`, `i64`, `f32`, `f64`, `byte`, `ptr`, `code`, `int`, `const`,
//! `signed` or `unaligned`, or an integer type, `x` and digits, which name
//! types wherever they stand.
//!
//! The reader checks what it needs to build the program: that a name is
//! defined, that a value is defined once, that a block exists, that the number
//! of values on the left of `=` is the number the op gives, that a function
//! has a block, that a variant has two constructors or more, and that no list
//! ends with a comma. Types, dominance and the rest are the verifier's (A5).
//! Nothing the reader reads is dropped without a word: it keeps an instruction
//! even when the number of its results is wrong.
//!
//! In a string, the escapes are the six of `lang.md` 2.1: `\n`, `\t`, `\\`,
//! `\"`, `\0` and `\xHH`. The printer writes every byte outside printable
//! ASCII as `\xHH`, so a file that holds those bytes as they are reads back
//! the same but prints out differently.

use std::collections::BTreeMap;

use super::build::is_type_word;
use super::verify::VARIANT_DEPTH_LIMIT;
use super::{
    Block, CArg, CType, CheckedOp, Compare, CtorDef, DataDef, DataId, Datum, Declared, DeclaredId,
    End, Export, FloatArith, FloatCompare, FloatTest, FuncId, Function, FunctionFacts, Inlining,
    Inst, IntOp, Lay, LayoutId, LeavesError, Op, Order, ParamFacts, Program, ReduceOp, Rmw, SignOp,
    StringId, StructDef, Symbol, SymbolId, Ty, UnaryOp, ValueId, VariantDef, VariantId, VectorTy,
    WideOp,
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

/// The punctuation of the grammar. The longer ones come first, so that
/// `->` is not read as `-` and `...` not as `.`.
const PUNCTS: [&str; 15] = [
    "...", "..=", "->", "=>", "(", ")", "{", "}", "[", "]", ",", ":", ";", "=", ".",
];

/// How deep one array may be written inside another: the one limit of
/// nesting ([`super::MOST_NESTING`]), which keeps every walk over a layout
/// bounded.
pub const MOST_ARRAY_DEPTH: usize = super::MOST_NESTING;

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

    /// The token after the one to be read.
    fn peek_next(&self) -> Option<&Tok> {
        self.tokens.get(self.at + 1).map(|token| &token.tok)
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

    /// True when what is left of the line is `{` alone: the line opens an
    /// item that goes on over the lines after it.
    fn opens(&self) -> bool {
        self.at + 1 == self.tokens.len() && matches!(self.peek(), Some(Tok::Punct("{")))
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
    /// C's `int`, which only a `symbol` line may name.
    Int,
    /// C's `const T *`, which only a `symbol` line may name.
    ConstPtr,
    /// A signed integer of C, which only a `symbol` line may name.
    Signed(Ty),
    Named(String),
    /// What it holds, at alignment 1.
    Unaligned(Box<RawTy>),
    /// An unsigned integer that holds only `lo ..= hi`, as a field of a
    /// struct or of a constructor holds it.
    Bounded {
        of: Ty,
        lo: u64,
        hi: u64,
    },
    /// An array: what it holds under every bracket, and the count of each
    /// bracket from the outside in.
    Array {
        of: Box<RawTy>,
        counts: Vec<u64>,
    },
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
    declared: Vec<RawDeclared>,
    strings: Vec<RawString>,
    data: Vec<RawData>,
    functions: Vec<RawFunction>,
    exports: Vec<RawExport>,
    main: Option<Named>,
}

struct RawExport {
    name: Named,
    /// Each C type, after whether it is marked `at`.
    params: Vec<(bool, RawTyAt)>,
    result: Option<RawTyAt>,
    /// Whether the result is marked `into`.
    into: bool,
    func: Named,
}

struct RawVariant {
    name: Named,
    /// Where `niche` is written, when it is.
    niche: Option<Pos>,
    /// `untagged` is written.
    untagged: bool,
    /// The bytes of the tag `tagged(width)` writes, when it is written.
    tagged: Option<u32>,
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
    variadic: bool,
    result: Option<RawTyAt>,
}

struct RawDeclared {
    name: Named,
    lay: RawTyAt,
}

struct RawString {
    id: Tagged,
    bytes: Vec<u8>,
}

struct RawData {
    /// True for a cell of static memory, written `cell`.
    cell: bool,
    id: Tagged,
    lay: RawTyAt,
    leaves: Vec<RawDatum>,
}

/// The value of one leaf of a constant, as written.
enum RawDatum {
    I64(u64),
    Int(Ty, u64),
    Vector(VectorTy, Vec<u64>),
    Null,
    String(Tagged),
    Data(Tagged),
    Code(Named),
    Declared(Named),
    Field {
        base: Box<RawDatum>,
        of: RawTyAt,
        field: u32,
    },
    Elem {
        base: Box<RawDatum>,
        of: RawTyAt,
        index: u64,
    },
    Make {
        variant: Named,
        ctor: Named,
        fields: Vec<RawDatum>,
    },
}

struct RawFunction {
    name: Named,
    params: Vec<RawParam>,
    results: Vec<RawTyAt>,
    /// A result said to be `nonnull`.
    nonnull_result: bool,
    total: bool,
    inline: Inlining,
    cold: bool,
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

/// An instruction as written.
enum RawOp {
    ConstI64(u64),
    Const(Ty, u64),
    ConstVector(VectorTy, Vec<u64>),
    Splat {
        ty: VectorTy,
        a: Tagged,
    },
    Extract {
        ty: VectorTy,
        v: Tagged,
        index: Tagged,
    },
    Insert {
        ty: VectorTy,
        v: Tagged,
        index: Tagged,
        a: Tagged,
    },
    VectorInt {
        op: IntOp,
        ty: VectorTy,
        a: Tagged,
        b: Tagged,
    },
    VectorUnary {
        op: UnaryOp,
        ty: VectorTy,
        a: Tagged,
    },
    VectorCompare {
        op: Compare,
        ty: VectorTy,
        a: Tagged,
        b: Tagged,
    },
    VectorSelect {
        ty: VectorTy,
        mask: Tagged,
        a: Tagged,
        b: Tagged,
    },
    VectorReduce {
        op: ReduceOp,
        ty: VectorTy,
        a: Tagged,
    },
    Shuffle {
        ty: VectorTy,
        out: VectorTy,
        a: Tagged,
        b: Tagged,
        mask: Vec<u32>,
    },
    Int {
        op: IntOp,
        ty: Ty,
        a: Tagged,
        b: Tagged,
    },
    IntUnary {
        op: UnaryOp,
        ty: Ty,
        a: Tagged,
    },
    IntWide {
        op: WideOp,
        ty: Ty,
        a: Tagged,
        b: Tagged,
        carry: Option<Tagged>,
    },
    IntChecked {
        op: CheckedOp,
        signed: bool,
        ty: Ty,
        a: Tagged,
        b: Tagged,
        option: Named,
    },
    Bitcast {
        from: Ty,
        to: Ty,
        a: Tagged,
    },
    FloatSign {
        op: SignOp,
        ty: Ty,
        a: Tagged,
        b: Option<Tagged>,
    },
    FloatArith {
        op: FloatArith,
        ty: Ty,
        a: Tagged,
        b: Option<Tagged>,
        c: Option<Tagged>,
    },
    FloatTest {
        test: FloatTest,
        ty: Ty,
        a: Tagged,
        dec: Named,
    },
    FloatCompare {
        op: FloatCompare,
        ty: Ty,
        a: Tagged,
        b: Tagged,
        dec: Named,
    },
    FloatToInt {
        from: Ty,
        to: Ty,
        signed: bool,
        a: Tagged,
    },
    IntToFloat {
        from: Ty,
        signed: bool,
        to: Ty,
        a: Tagged,
    },
    FloatConvert {
        from: Ty,
        to: Ty,
        a: Tagged,
    },
    IntCompare {
        op: Compare,
        ty: Ty,
        a: Tagged,
        b: Tagged,
        dec: Named,
    },
    Convert {
        from: Ty,
        signed: bool,
        to: Ty,
        a: Tagged,
    },
    ConvertChecked {
        from: Ty,
        from_signed: bool,
        to: Ty,
        to_signed: bool,
        a: Tagged,
        option: Named,
    },
    ConstNull,
    ConstString(Tagged),
    ConstData(Tagged),
    ConstDeclared(Named),
    ConstCode(Named),
    SizeOf(RawTyAt),
    Equal {
        a: Tagged,
        b: Tagged,
        dec: Named,
    },
    Unequal {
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
        volatile: bool,
        unaligned: bool,
    },
    Store {
        to: Tagged,
        value: Tagged,
        volatile: bool,
        unaligned: bool,
    },
    AtomicLoad {
        from: Tagged,
        order: Order,
    },
    AtomicStore {
        to: Tagged,
        value: Tagged,
        order: Order,
    },
    AtomicExchange {
        at: Tagged,
        expected: Tagged,
        desired: Tagged,
        success: Order,
        failure: Order,
        dec: Named,
    },
    AtomicArith {
        op: Rmw,
        at: Tagged,
        by: Tagged,
        order: Order,
    },
    Fence(Order),
    Assume(Tagged, ParamFacts),
    ByteOf(Tagged),
    NumberOf(Tagged),
    Freeze(Tagged),
    Address(Tagged),
    Offset {
        base: Tagged,
        by: Tagged,
    },
    Expose(Tagged),
    FromExposed(Tagged),
    ThreadCreate {
        handle: Tagged,
        entry: Named,
        arg: Tagged,
    },
    ThreadJoin(Tagged),
    Slot(RawTyAt),
    Alloca {
        of: RawTyAt,
        count: Tagged,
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
        into: Option<Tagged>,
    },
}

/// One argument of a `callsymbol`, as written.
enum RawCArg {
    Leaf(Tagged),
    Struct(RawTyAt, Vec<Tagged>),
    Block(Tagged),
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
    /// Inside a constant written over lines. `None` when its first line was
    /// wrong: its rows are skipped up to the line that closes it.
    InData(Option<Box<RawData>>),
    /// Inside a string written over lines. `None` when its first line was
    /// wrong: its pieces are skipped up to the line that closes it.
    InString(Option<Box<RawString>>),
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
            State::InData(data) => read_in_data(&mut line, data, &mut raw, errors),
            State::InString(string) => read_in_string(&mut line, string, &mut raw, errors),
        };
    }
    match state {
        State::InFunction(function) => errors.at(
            last,
            format!("the function `{}` is not closed", function.name.name),
        ),
        State::InData(_) => errors.at(last, "the constant is not closed"),
        State::InString(_) => errors.at(last, "the string is not closed"),
        State::Top | State::SkipFunction => {}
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
        "declared" => push_item(&mut raw.declared, read_declared(line)),
        "string" => {
            // As for a constant: a first line that is wrong still opens the
            // pieces after it.
            let opens = matches!(line.tokens.last(), Some(token) if token.tok == Tok::Punct("{"));
            match read_string(line) {
                Ok((string, false)) => {
                    raw.strings.push(string);
                    Ok(())
                }
                Ok((string, true)) => return State::InString(Some(Box::new(string))),
                Err(found) if opens => {
                    errors.push(found);
                    return State::InString(None);
                }
                Err(found) => Err(found),
            }
        }
        "data" | "cell" => {
            // The last token is read before the line is: a first line that
            // is wrong still opens the rows after it.
            let opens = matches!(line.tokens.last(), Some(token) if token.tok == Tok::Punct("{"));
            match read_data(line, head == "cell") {
                Ok((data, false)) => {
                    raw.data.push(data);
                    Ok(())
                }
                Ok((data, true)) => return State::InData(Some(Box::new(data))),
                Err(found) if opens => {
                    errors.push(found);
                    return State::InData(None);
                }
                Err(found) => Err(found),
            }
        }
        "export" => push_item(&mut raw.exports, read_export(line)),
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

/// `variant niche NAME { ctor; ctor; }`, where `niche` may be left out or be
/// `untagged` or `tagged(width)`.
fn read_variant(line: &mut Line) -> Result<RawVariant, TextError> {
    // `niche` and `untagged` are the word only when a name follows: a
    // variant may be called so itself.
    let pos = line.pos();
    let marked = |line: &Line, mark: &str| {
        matches!(line.peek(), Some(Tok::Word(word)) if word == mark)
            && matches!(
                line.tokens.get(line.at + 1).map(|token| &token.tok),
                Some(Tok::Word(_))
            )
    };
    let niche = if marked(line, "niche") {
        line.at += 1;
        Some(pos)
    } else {
        None
    };
    let untagged = niche.is_none() && marked(line, "untagged");
    if untagged {
        line.at += 1;
    }
    // `tagged` is the word only when `(` follows: a variant may be called
    // so itself.
    let tagged = match (line.peek(), line.peek_next()) {
        (Some(Tok::Word(word)), Some(Tok::Punct("(")))
            if niche.is_none() && !untagged && word == "tagged" =>
        {
            line.at += 1;
            line.punct("(")?;
            let width = match line.word()?.as_str() {
                "i8" => 1,
                "i16" => 2,
                "i32" => 4,
                "i64" => 8,
                _ => {
                    return Err(error(
                        pos,
                        "the tag of a variant is `i8`, `i16`, `i32` or `i64`",
                    ));
                }
            };
            line.punct(")")?;
            Some(width)
        }
        _ => None,
    };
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
    Ok(RawVariant {
        name,
        niche,
        untagged,
        tagged,
        ctors,
    })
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
    let entries = line.list("(", ")", |line| match line.eat_punct("...") {
        true => Ok(None),
        false => read_cty(line).map(Some),
    })?;
    let mut params = Vec::new();
    let mut variadic = false;
    for entry in entries {
        match entry {
            Some(_) if variadic => return Err(line.error("`...` is the last of a symbol")),
            Some(param) => params.push(param),
            None if !variadic => variadic = true,
            None => return Err(line.error("a symbol has one `...`")),
        }
    }
    let result = match line.eat_punct("->") {
        true => Some(read_cty(line)?),
        false => None,
    };
    line.nothing_more("a symbol")?;
    Ok(RawSymbol {
        name,
        params,
        variadic,
        result,
    })
}

/// `declared NAME: lay`.
fn read_declared(line: &mut Line) -> Result<RawDeclared, TextError> {
    let name = line.named()?;
    line.punct(":")?;
    let lay = read_ty(line)?;
    line.nothing_more("a declared value")?;
    Ok(RawDeclared { name, lay })
}

/// `string s0 = "..."`, or `string s0 = {` and nothing more, the first line
/// of a string written over lines. True for the second.
fn read_string(line: &mut Line) -> Result<(RawString, bool), TextError> {
    let id = line.tagged('s', "the name of a string")?;
    line.punct("=")?;
    if line.opens() {
        let bytes = Vec::new();
        return Ok((RawString { id, bytes }, true));
    }
    let bytes = line.text()?;
    line.nothing_more("a string")?;
    Ok((RawString { id, bytes }, false))
}

/// Reads one line inside a string written over lines: one piece of its
/// bytes, or the `}` that closes it.
fn read_in_string(
    line: &mut Line,
    string: Option<Box<RawString>>,
    raw: &mut RawProgram,
    errors: &mut Errors,
) -> State {
    if line.eat_punct("}") {
        if let Err(found) = line.nothing_more("a string") {
            errors.push(found);
        }
        if let Some(string) = string {
            raw.strings.push(*string);
        }
        return State::Top;
    }
    let Some(mut string) = string else {
        return State::InString(None);
    };
    match line.text() {
        Ok(piece) => {
            string.bytes.extend(piece);
            if let Err(found) = line.nothing_more("a piece of a string") {
                errors.push(found);
            }
        }
        Err(found) => errors.push(found),
    }
    State::InString(Some(string))
}

/// `data d0: lay = { datum, datum }`, or `data d0: lay = {` and nothing
/// more, the first line of a constant written over lines. True for the
/// second.
fn read_data(line: &mut Line, cell: bool) -> Result<(RawData, bool), TextError> {
    let id = line.tagged('d', "the name of a constant")?;
    line.punct(":")?;
    let lay = read_ty(line)?;
    line.punct("=")?;
    if line.opens() {
        let leaves = Vec::new();
        let data = RawData {
            cell,
            id,
            lay,
            leaves,
        };
        return Ok((data, true));
    }
    let leaves = line.list("{", "}", |line| read_datum(line, 0))?;
    line.nothing_more("a constant")?;
    let data = RawData {
        cell,
        id,
        lay,
        leaves,
    };
    Ok((data, false))
}

/// Reads one line inside a constant written over lines: a row of its leaves,
/// or the `}` that closes it.
fn read_in_data(
    line: &mut Line,
    data: Option<Box<RawData>>,
    raw: &mut RawProgram,
    errors: &mut Errors,
) -> State {
    if line.eat_punct("}") {
        if let Err(found) = line.nothing_more("a constant") {
            errors.push(found);
        }
        if let Some(data) = data {
            raw.data.push(*data);
        }
        return State::Top;
    }
    let Some(mut data) = data else {
        return State::InData(None);
    };
    if let Err(found) = read_row(line, &mut data.leaves) {
        errors.push(found);
    }
    State::InData(Some(data))
}

/// `datum, datum,`: the leaves of one row, where the last comma may be left
/// out.
fn read_row(line: &mut Line, leaves: &mut Vec<RawDatum>) -> Result<(), TextError> {
    loop {
        leaves.push(read_datum(line, 0)?);
        if line.done() {
            return Ok(());
        }
        line.punct(",")?;
        if line.done() {
            return Ok(());
        }
    }
}

/// The value of one leaf of a constant. A variant holds values in turn, as
/// deep as variants nest and no deeper, so a long line never goes deep on the
/// machine stack.
fn read_datum(line: &mut Line, depth: u32) -> Result<RawDatum, TextError> {
    let pos = line.pos();
    if let Some(Tok::Number(_)) = line.peek() {
        return Ok(RawDatum::I64(line.u64()?));
    }
    let word = line
        .word()
        .map_err(|_| error(pos, "the value of a leaf was expected here"))?;
    if let Some(ty) = Ty::of_integer_text(&word) {
        return Ok(RawDatum::Int(ty, line.u64()?));
    }
    if let Some(ty) = VectorTy::of_text(&word) {
        let ty = ty.map_err(|why| error(pos, why))?;
        return Ok(RawDatum::Vector(ty, read_lane_bits(line)?));
    }
    match word.as_str() {
        "null" => Ok(RawDatum::Null),
        "string" => Ok(RawDatum::String(line.tagged('s', "the name of a string")?)),
        "data" => Ok(RawDatum::Data(line.tagged('d', "the name of a constant")?)),
        "code" => Ok(RawDatum::Code(line.named()?)),
        "declared" => Ok(RawDatum::Declared(line.named()?)),
        "fieldaddr" | "elemaddr" => {
            if depth >= VARIANT_DEPTH_LIMIT {
                return Err(error(
                    pos,
                    format!("an address nests at most {VARIANT_DEPTH_LIMIT} deep"),
                ));
            }
            line.punct("(")?;
            let base = Box::new(read_datum(line, depth + 1)?);
            line.punct(",")?;
            let of = read_ty(line)?;
            line.punct(",")?;
            let made = match word.as_str() {
                "fieldaddr" => RawDatum::Field {
                    base,
                    of,
                    field: line.u32()?,
                },
                _ => RawDatum::Elem {
                    base,
                    of,
                    index: line.u64()?,
                },
            };
            line.punct(")")?;
            Ok(made)
        }
        _ => {
            if depth >= VARIANT_DEPTH_LIMIT {
                return Err(error(
                    pos,
                    format!("a variant nests at most {VARIANT_DEPTH_LIMIT} deep"),
                ));
            }
            let variant = Named { name: word, pos };
            line.punct(".")?;
            let ctor = line.named()?;
            let fields = line.list("(", ")", |line| read_datum(line, depth + 1))?;
            Ok(RawDatum::Make {
                variant,
                ctor,
                fields,
            })
        }
    }
}

/// `export NAME(cty, at cty) -> into cty = NAME`
fn read_export(line: &mut Line) -> Result<RawExport, TextError> {
    let name = line.named()?;
    let params = line.list("(", ")", |line| {
        let at = eat_mark(line, "at");
        Ok((at, read_cty(line)?))
    })?;
    let (into, result) = match line.eat_punct("->") {
        true => (eat_mark(line, "into"), Some(read_cty(line)?)),
        false => (false, None),
    };
    line.punct("=")?;
    let func = line.named()?;
    line.nothing_more("an export")?;
    Ok(RawExport {
        name,
        params,
        result,
        into,
        func,
    })
}

/// True when the word to be read is the mark `want` before a C type, and
/// then it is read. A layout may have the name of the mark: then no word
/// follows it.
fn eat_mark(line: &mut Line, want: &str) -> bool {
    matches!(line.peek_next(), Some(Tok::Word(_))) && line.eat_word(want)
}

/// `main = NAME`
fn read_main(line: &mut Line) -> Result<Named, TextError> {
    line.punct("=")?;
    let name = line.named()?;
    line.nothing_more("`main = name`")?;
    Ok(name)
}

/// A C type as a symbol line writes it: a type, or `const ptr`.
fn read_cty(line: &mut Line) -> Result<RawTyAt, TextError> {
    let pos = line.pos();
    if line.eat_word("signed") {
        return Ok(RawTyAt {
            ty: RawTy::Signed(read_int_ty(line)?),
            pos,
        });
    }
    if !line.eat_word("const") {
        return read_ty(line);
    }
    if !line.eat_word("ptr") {
        return Err(error(pos, "`const` stands before `ptr` alone"));
    }
    Ok(RawTyAt {
        ty: RawTy::ConstPtr,
        pos,
    })
}

/// A type or a layout, as written. The brackets of an array and the marks
/// of alignment 1 are counted and read with no recursion.
fn read_ty(line: &mut Line) -> Result<RawTyAt, TextError> {
    let pos = line.pos();
    // What stands around the innermost type, from the outside in: true for
    // the bracket of an array, false for a mark of alignment 1.
    let mut around: Vec<bool> = Vec::new();
    loop {
        if line.eat_punct("[") {
            around.push(true);
        } else if line.eat_word("unaligned") {
            around.push(false);
        } else {
            break;
        }
        if around.len() > MOST_ARRAY_DEPTH {
            return Err(error(
                pos,
                format!("an array nests at most {MOST_ARRAY_DEPTH} deep"),
            ));
        }
    }
    let word = line.word()?;
    let ty = match word.as_str() {
        "i64" => RawTy::Scalar(Ty::I64),
        "i32" => RawTy::Scalar(Ty::I32),
        "i16" => RawTy::Scalar(Ty::I16),
        "i8" => RawTy::Scalar(Ty::I8),
        "f32" => RawTy::Scalar(Ty::F32),
        "f64" => RawTy::Scalar(Ty::F64),
        "byte" => RawTy::Scalar(Ty::Byte),
        "ptr" => RawTy::Scalar(Ty::Ptr),
        "code" => RawTy::Scalar(Ty::Code),
        "int" => RawTy::Int,
        _ => match VectorTy::of_text(&word) {
            Some(Ok(vector)) => RawTy::Scalar(Ty::Vector(vector)),
            Some(Err(why)) => return Err(error(pos, why)),
            None => RawTy::Named(word),
        },
    };
    let ty = match ty {
        RawTy::Scalar(of) if line.eat_word("in") => {
            let lo = line.u64()?;
            line.punct("..=")?;
            let hi = line.u64()?;
            RawTy::Bounded { of, lo, hi }
        }
        other => other,
    };
    // The innermost bracket closes first, so the type is built from the
    // inside out.
    let mut ty = ty;
    for array in around.iter().rev() {
        ty = match array {
            true => {
                line.punct(";")?;
                let count = line.u64()?;
                line.punct("]")?;
                RawTy::Array {
                    of: Box::new(ty),
                    counts: vec![count],
                }
            }
            false => RawTy::Unaligned(Box::new(ty)),
        };
    }
    Ok(RawTyAt { ty, pos })
}

/// The head of a function, up to its opening brace.
fn read_head(line: &mut Line) -> Result<RawFunction, TextError> {
    let name = line.named()?;
    let params = line.list("(", ")", read_param)?;
    line.punct("->")?;
    let mut nonnull_result = false;
    let results = line.list("(", ")", |line| {
        let ty = read_ty(line)?;
        nonnull_result |= line.eat_word("nonnull");
        Ok(ty)
    })?;
    let total = line.eat_word("total");
    let inline = if line.eat_word("inline") {
        Inlining::Always
    } else if line.eat_word("noinline") {
        Inlining::Never
    } else {
        Inlining::Default
    };
    let cold = line.eat_word("cold");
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
        nonnull_result,
        total,
        inline,
        cold,
        cycle,
        blocks: Vec::new(),
    })
}

/// `v0: ptr noalias nonnull deref 64`, or `v1: i64 pow2`
fn read_param(line: &mut Line) -> Result<RawParam, TextError> {
    let value = line.tagged('v', "a value")?;
    line.punct(":")?;
    let ty = read_ty(line)?;
    let facts = read_facts(line)?;
    Ok(RawParam { value, ty, facts })
}

/// The facts after a parameter or an `assume`: `noalias nonnull deref 64`.
fn read_facts(line: &mut Line) -> Result<ParamFacts, TextError> {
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
        } else if line.eat_word("pow2") {
            facts.power_of_two = true;
        } else {
            return Ok(facts);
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
        if function.blocks.is_empty() {
            errors.at(
                line.pos(),
                format!("the function `{}` has no block", function.name.name),
            );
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
        "const" => match line.peek() {
            Some(Tok::Word(_)) => match read_lanes(line)? {
                Lanes::One(ty) => Ok(RawOp::Const(ty, line.u64()?)),
                Lanes::Vector(ty) => Ok(RawOp::ConstVector(ty, read_lane_bits(line)?)),
            },
            _ => Ok(RawOp::ConstI64(line.u64()?)),
        },
        "int" => {
            let at = line.pos();
            let name = line.word()?;
            let op = IntOp::of_text(&name)
                .ok_or_else(|| error(at, format!("`{name}` is no operation on integers")))?;
            let ty = read_lanes(line)?;
            let a = line.tagged('v', "a value")?;
            line.punct(",")?;
            let b = line.tagged('v', "a value")?;
            Ok(match ty {
                Lanes::One(ty) => RawOp::Int { op, ty, a, b },
                Lanes::Vector(ty) => RawOp::VectorInt { op, ty, a, b },
            })
        }
        "unary" => {
            let at = line.pos();
            let name = line.word()?;
            let op = UnaryOp::of_text(&name)
                .ok_or_else(|| error(at, format!("`{name}` is no operation on one integer")))?;
            let ty = read_lanes(line)?;
            let a = line.tagged('v', "a value")?;
            Ok(match ty {
                Lanes::One(ty) => RawOp::IntUnary { op, ty, a },
                Lanes::Vector(ty) => RawOp::VectorUnary { op, ty, a },
            })
        }
        "wide" => {
            let at = line.pos();
            let name = line.word()?;
            let op = WideOp::of_text(&name)
                .ok_or_else(|| error(at, format!("`{name}` is no operation in two words")))?;
            let ty = read_int_ty(line)?;
            let a = line.tagged('v', "a value")?;
            line.punct(",")?;
            let b = line.tagged('v', "a value")?;
            let carry = match op.carries() {
                true => {
                    line.punct(",")?;
                    Some(line.tagged('v', "a value")?)
                }
                false => None,
            };
            Ok(RawOp::IntWide {
                op,
                ty,
                a,
                b,
                carry,
            })
        }
        "checked" => {
            let at = line.pos();
            let name = line.word()?;
            let op = CheckedOp::of_text(&name)
                .ok_or_else(|| error(at, format!("`{name}` is no checked operation")))?;
            let signed = line.eat_word("signed");
            let ty = read_int_ty(line)?;
            let a = line.tagged('v', "a value")?;
            line.punct(",")?;
            let b = line.tagged('v', "a value")?;
            line.punct(":")?;
            Ok(RawOp::IntChecked {
                op,
                signed,
                ty,
                a,
                b,
                option: line.named()?,
            })
        }
        "compare" => {
            let at = line.pos();
            let name = line.word()?;
            let op = Compare::of_text(&name)
                .ok_or_else(|| error(at, format!("`{name}` is no comparison")))?;
            let ty = match read_lanes(line)? {
                Lanes::One(ty) => ty,
                Lanes::Vector(ty) => {
                    let a = line.tagged('v', "a value")?;
                    line.punct(",")?;
                    let b = line.tagged('v', "a value")?;
                    return Ok(RawOp::VectorCompare { op, ty, a, b });
                }
            };
            let a = line.tagged('v', "a value")?;
            line.punct(",")?;
            let b = line.tagged('v', "a value")?;
            line.punct(":")?;
            Ok(RawOp::IntCompare {
                op,
                ty,
                a,
                b,
                dec: line.named()?,
            })
        }
        "convert" => {
            let checked = line.eat_word("checked");
            let from_signed = line.eat_word("signed");
            let from = read_int_ty(line)?;
            if !line.eat_word("to") {
                return Err(line.error("`to` was expected here"));
            }
            let at = line.pos();
            let to_signed = line.eat_word("signed");
            if to_signed && !checked {
                return Err(error(
                    at,
                    "a `convert` that is not `checked` has the sign of its source alone",
                ));
            }
            let to = read_int_ty(line)?;
            let a = line.tagged('v', "a value")?;
            if !checked {
                return Ok(RawOp::Convert {
                    from,
                    signed: from_signed,
                    to,
                    a,
                });
            }
            line.punct(":")?;
            Ok(RawOp::ConvertChecked {
                from,
                from_signed,
                to,
                to_signed,
                a,
                option: line.named()?,
            })
        }
        "bitcast" => {
            let from = read_scalar_ty(line)?;
            if !line.eat_word("to") {
                return Err(line.error("`to` was expected here"));
            }
            let to = read_scalar_ty(line)?;
            let a = line.tagged('v', "a value")?;
            Ok(RawOp::Bitcast { from, to, a })
        }
        "sign" => {
            let at = line.pos();
            let name = line.word()?;
            let op = SignOp::of_text(&name)
                .ok_or_else(|| error(at, format!("`{name}` is no change of a sign")))?;
            let ty = read_float_ty(line)?;
            let a = line.tagged('v', "a value")?;
            let b = match op.binary() {
                true => {
                    line.punct(",")?;
                    Some(line.tagged('v', "a value")?)
                }
                false => None,
            };
            Ok(RawOp::FloatSign { op, ty, a, b })
        }
        "farith" => {
            let at = line.pos();
            let name = line.word()?;
            let op = FloatArith::of_text(&name).ok_or_else(|| {
                error(
                    at,
                    format!("`{name}` is no operation of arithmetic on floats"),
                )
            })?;
            let ty = read_float_ty(line)?;
            let a = line.tagged('v', "a value")?;
            let mut more = Vec::new();
            for _ in 1..op.operands() {
                line.punct(",")?;
                more.push(line.tagged('v', "a value")?);
            }
            let mut more = more.into_iter();
            let (b, c) = (more.next(), more.next());
            Ok(RawOp::FloatArith { op, ty, a, b, c })
        }
        "ftest" => {
            let at = line.pos();
            let name = line.word()?;
            let test = FloatTest::of_text(&name)
                .ok_or_else(|| error(at, format!("`{name}` is no test of a float")))?;
            let ty = read_float_ty(line)?;
            let a = line.tagged('v', "a value")?;
            line.punct(":")?;
            Ok(RawOp::FloatTest {
                test,
                ty,
                a,
                dec: line.named()?,
            })
        }
        "fcompare" => {
            let at = line.pos();
            let name = line.word()?;
            let op = FloatCompare::of_text(&name)
                .ok_or_else(|| error(at, format!("`{name}` is no comparison of floats")))?;
            let ty = read_float_ty(line)?;
            let a = line.tagged('v', "a value")?;
            line.punct(",")?;
            let b = line.tagged('v', "a value")?;
            line.punct(":")?;
            Ok(RawOp::FloatCompare {
                op,
                ty,
                a,
                b,
                dec: line.named()?,
            })
        }
        "fptoint" => {
            let signed = line.eat_word("signed");
            let from = read_float_ty(line)?;
            if !line.eat_word("to") {
                return Err(line.error("`to` was expected here"));
            }
            let to = read_int_ty(line)?;
            let a = line.tagged('v', "a value")?;
            Ok(RawOp::FloatToInt {
                from,
                to,
                signed,
                a,
            })
        }
        "inttofp" => {
            let signed = line.eat_word("signed");
            let from = read_int_ty(line)?;
            if !line.eat_word("to") {
                return Err(line.error("`to` was expected here"));
            }
            let to = read_float_ty(line)?;
            let a = line.tagged('v', "a value")?;
            Ok(RawOp::IntToFloat {
                from,
                signed,
                to,
                a,
            })
        }
        "fpconvert" => {
            let from = read_float_ty(line)?;
            if !line.eat_word("to") {
                return Err(line.error("`to` was expected here"));
            }
            let to = read_float_ty(line)?;
            let a = line.tagged('v', "a value")?;
            Ok(RawOp::FloatConvert { from, to, a })
        }
        "splat" => {
            let ty = read_vector_ty(line)?;
            let a = line.tagged('v', "a value")?;
            Ok(RawOp::Splat { ty, a })
        }
        "extract" => {
            let ty = read_vector_ty(line)?;
            let v = line.tagged('v', "a value")?;
            line.punct(",")?;
            let index = line.tagged('v', "a value")?;
            Ok(RawOp::Extract { ty, v, index })
        }
        "insert" => {
            let ty = read_vector_ty(line)?;
            let v = line.tagged('v', "a value")?;
            line.punct(",")?;
            let index = line.tagged('v', "a value")?;
            line.punct(",")?;
            let a = line.tagged('v', "a value")?;
            Ok(RawOp::Insert { ty, v, index, a })
        }
        "select" => {
            let ty = read_vector_ty(line)?;
            let mask = line.tagged('v', "a value")?;
            line.punct(",")?;
            let a = line.tagged('v', "a value")?;
            line.punct(",")?;
            let b = line.tagged('v', "a value")?;
            Ok(RawOp::VectorSelect { ty, mask, a, b })
        }
        "shuffle" => {
            let ty = read_vector_ty(line)?;
            let a = line.tagged('v', "a value")?;
            line.punct(",")?;
            let b = line.tagged('v', "a value")?;
            if !line.eat_word("to") {
                return Err(line.error("`to` was expected here"));
            }
            let out = read_vector_ty(line)?;
            let mask = line.list("[", "]", |line| {
                let (digits, pos) = line.digits()?;
                digits
                    .parse::<u32>()
                    .map_err(|_| error(pos, "this index does not fit in 32 bits"))
            })?;
            Ok(RawOp::Shuffle {
                ty,
                out,
                a,
                b,
                mask,
            })
        }
        "reduce" => {
            let at = line.pos();
            let name = line.word()?;
            let op = ReduceOp::of_text(&name).ok_or_else(|| {
                error(at, format!("`{name}` is no fold of the lanes of a vector"))
            })?;
            let ty = read_vector_ty(line)?;
            let a = line.tagged('v', "a value")?;
            Ok(RawOp::VectorReduce { op, ty, a })
        }
        "null" => Ok(RawOp::ConstNull),
        "string" => Ok(RawOp::ConstString(
            line.tagged('s', "the name of a string")?,
        )),
        "data" => Ok(RawOp::ConstData(
            line.tagged('d', "the name of a constant")?,
        )),
        "declared" => Ok(RawOp::ConstDeclared(line.named()?)),
        "code" => Ok(RawOp::ConstCode(line.named()?)),
        "sizeof" => Ok(RawOp::SizeOf(read_ty(line)?)),
        "equal" | "unequal" => {
            let a = line.tagged('v', "a value")?;
            line.punct(",")?;
            let b = line.tagged('v', "a value")?;
            line.punct(":")?;
            let dec = line.named()?;
            Ok(match word.as_str() {
                "equal" => RawOp::Equal { a, b, dec },
                _ => RawOp::Unequal { a, b, dec },
            })
        }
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
            let volatile = line.eat_word("volatile");
            let unaligned = line.eat_word("unaligned");
            let from = line.tagged('v', "a value")?;
            line.punct(":")?;
            Ok(RawOp::Load {
                from,
                ty: read_ty(line)?,
                volatile,
                unaligned,
            })
        }
        "store" => {
            let volatile = line.eat_word("volatile");
            let unaligned = line.eat_word("unaligned");
            let to = line.tagged('v', "a value")?;
            line.punct(",")?;
            Ok(RawOp::Store {
                to,
                value: line.tagged('v', "a value")?,
                volatile,
                unaligned,
            })
        }
        "atomicload" => {
            let order = read_order(line)?;
            Ok(RawOp::AtomicLoad {
                from: line.tagged('v', "a value")?,
                order,
            })
        }
        "atomicstore" => {
            let order = read_order(line)?;
            let to = line.tagged('v', "a value")?;
            line.punct(",")?;
            Ok(RawOp::AtomicStore {
                to,
                value: line.tagged('v', "a value")?,
                order,
            })
        }
        "atomicexchange" => {
            let success = read_order(line)?;
            let failure = read_order(line)?;
            let at = line.tagged('v', "a value")?;
            line.punct(",")?;
            let expected = line.tagged('v', "a value")?;
            line.punct(",")?;
            let desired = line.tagged('v', "a value")?;
            line.punct(":")?;
            Ok(RawOp::AtomicExchange {
                at,
                expected,
                desired,
                success,
                failure,
                dec: line.named()?,
            })
        }
        "atomicadd" => read_atomic_arith(line, Rmw::Add),
        "atomicsub" => read_atomic_arith(line, Rmw::Sub),
        "atomicor" => read_atomic_arith(line, Rmw::Or),
        "atomicand" => read_atomic_arith(line, Rmw::And),
        "fence" => Ok(RawOp::Fence(read_order(line)?)),
        "assume" => {
            let value = line.tagged('v', "a value")?;
            Ok(RawOp::Assume(value, read_facts(line)?))
        }
        "byteof" => Ok(RawOp::ByteOf(line.tagged('v', "a value")?)),
        "numberof" => Ok(RawOp::NumberOf(line.tagged('v', "a value")?)),
        "freeze" => Ok(RawOp::Freeze(line.tagged('v', "a value")?)),
        "address" => Ok(RawOp::Address(line.tagged('v', "a value")?)),
        "offset" => {
            let base = line.tagged('v', "a value")?;
            line.punct(",")?;
            Ok(RawOp::Offset {
                base,
                by: line.tagged('v', "a value")?,
            })
        }
        "expose" => Ok(RawOp::Expose(line.tagged('v', "a value")?)),
        "fromexposed" => Ok(RawOp::FromExposed(line.tagged('v', "a value")?)),
        "threadcreate" => {
            let handle = line.tagged('v', "a value")?;
            line.punct(",")?;
            let entry = line.named()?;
            line.punct(",")?;
            Ok(RawOp::ThreadCreate {
                handle,
                entry,
                arg: line.tagged('v', "a value")?,
            })
        }
        "threadjoin" => Ok(RawOp::ThreadJoin(line.tagged('v', "a value")?)),
        "slot" => Ok(RawOp::Slot(read_ty(line)?)),
        "alloca" => {
            let of = read_ty(line)?;
            line.punct(",")?;
            Ok(RawOp::Alloca {
                of,
                count: line.tagged('v', "a value")?,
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
            let into = match line.eat_word("into") {
                true => Some(line.tagged('v', "a value")?),
                false => None,
            };
            Ok(RawOp::CallSymbol { symbol, args, into })
        }
        other => Err(error(pos, format!("`{other}` is no instruction"))),
    }
}

/// An integer type, where an instruction names the width it works at.
fn read_int_ty(line: &mut Line) -> Result<Ty, TextError> {
    let pos = line.pos();
    let word = line
        .word()
        .map_err(|_| error(pos, "an integer type was expected here"))?;
    Ty::of_integer_text(&word).ok_or_else(|| error(pos, format!("`{word}` is no integer type")))
}

/// The bits of each lane of a vector constant, in brackets.
fn read_lane_bits(line: &mut Line) -> Result<Vec<u64>, TextError> {
    line.list("[", "]", Line::u64)
}

/// What an instruction on integers or on their vectors works at.
enum Lanes {
    /// One integer of this type.
    One(Ty),
    /// Each lane of a vector of this type.
    Vector(VectorTy),
}

/// An integer type or a vector type, where an instruction names what it
/// works at.
fn read_lanes(line: &mut Line) -> Result<Lanes, TextError> {
    let pos = line.pos();
    let word = line
        .word()
        .map_err(|_| error(pos, "an integer or a vector type was expected here"))?;
    if let Some(ty) = Ty::of_integer_text(&word) {
        return Ok(Lanes::One(ty));
    }
    match VectorTy::of_text(&word) {
        Some(found) => found.map(Lanes::Vector).map_err(|why| error(pos, why)),
        None => Err(error(
            pos,
            format!("`{word}` is no integer type and no vector type"),
        )),
    }
}

/// A vector type, where an instruction names the vector it works on.
fn read_vector_ty(line: &mut Line) -> Result<VectorTy, TextError> {
    let pos = line.pos();
    let word = line
        .word()
        .map_err(|_| error(pos, "a vector type was expected here"))?;
    match VectorTy::of_text(&word) {
        Some(found) => found.map_err(|why| error(pos, why)),
        None => Err(error(pos, format!("`{word}` is no vector type"))),
    }
}

/// A float type, where an instruction names the width it works at.
fn read_float_ty(line: &mut Line) -> Result<Ty, TextError> {
    let pos = line.pos();
    let word = line
        .word()
        .map_err(|_| error(pos, "a float type was expected here"))?;
    match word.as_str() {
        "f32" => Ok(Ty::F32),
        "f64" => Ok(Ty::F64),
        _ => Err(error(pos, format!("`{word}` is no float type"))),
    }
}

/// An integer type or a float type: what a `bitcast` goes between.
fn read_scalar_ty(line: &mut Line) -> Result<Ty, TextError> {
    let pos = line.pos();
    let word = line
        .word()
        .map_err(|_| error(pos, "an integer or a float type was expected here"))?;
    match word.as_str() {
        "f32" => Ok(Ty::F32),
        "f64" => Ok(Ty::F64),
        _ => Ty::of_integer_text(&word)
            .ok_or_else(|| error(pos, format!("`{word}` is no integer or float type"))),
    }
}

/// The memory order of an atomic instruction.
fn read_order(line: &mut Line) -> Result<Order, TextError> {
    let pos = line.pos();
    let word = line
        .word()
        .map_err(|_| error(pos, "a memory order was expected here"))?;
    Order::of_text(&word).ok_or_else(|| error(pos, format!("`{word}` is no memory order")))
}

/// `atomicadd`, `atomicsub`, `atomicor` and `atomicand`: an order, the cell
/// and the operand.
fn read_atomic_arith(line: &mut Line, op: Rmw) -> Result<RawOp, TextError> {
    let order = read_order(line)?;
    let at = line.tagged('v', "a value")?;
    line.punct(",")?;
    Ok(RawOp::AtomicArith {
        op,
        at,
        by: line.tagged('v', "a value")?,
        order,
    })
}

/// One argument of a `callsymbol`: a value, a struct from its leaves, or
/// `at` a value, the block a struct is read from.
fn read_carg(line: &mut Line) -> Result<RawCArg, TextError> {
    if let Some(Tok::Word(word)) = line.peek()
        && digits_after(word, 'v').is_some()
    {
        return Ok(RawCArg::Leaf(line.tagged('v', "a value")?));
    }
    // A layout may be called `at`: it is followed by its leaves, and a
    // block by a value.
    if let Some(Tok::Word(next)) = line.peek_next()
        && digits_after(next, 'v').is_some()
        && line.eat_word("at")
    {
        return Ok(RawCArg::Block(line.tagged('v', "a value")?));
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
            if !line.done() {
                loop {
                    results.push(line.tagged('v', "a value")?);
                    if !line.eat_punct(",") {
                        break;
                    }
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
    layouts: BTreeMap<String, LayoutId>,
    /// Where each struct layout is written, by the index of its id. A struct
    /// that holds itself is reported there.
    layout_pos: Vec<Pos>,
    symbols: BTreeMap<String, SymbolId>,
    declared: BTreeMap<String, DeclaredId>,
    functions: BTreeMap<String, FuncId>,
}

/// Turns a raw program into a program, and says what it cannot resolve.
fn resolve(raw: &RawProgram, errors: &mut Errors) -> Program {
    let mut program = Program::new();
    let mut names = Names::default();
    declare(raw, &mut names, errors);
    // The layouts first: a constructor that holds a struct in memory lists
    // the struct's leaves.
    resolve_layouts(raw, &names, &mut program, errors);
    resolve_variants(raw, &names, &mut program, errors);
    resolve_symbols(raw, &names, &mut program, errors);
    resolve_declared(raw, &names, &mut program, errors);
    resolve_strings(raw, &mut program, errors);
    resolve_data(raw, &names, &mut program, errors);
    resolve_signatures(raw, &names, &mut program, errors);
    for (index, function) in raw.functions.iter().enumerate() {
        resolve_body(index, function, &names, &mut program, errors);
    }
    resolve_exports(raw, &names, &mut program, errors);
    if let Some(main) = &raw.main {
        program.main = find(&names.functions, main, "function", errors);
    }
    program
}

/// Gives every name its id, and reports a name that is defined twice.
fn declare(raw: &RawProgram, names: &mut Names, errors: &mut Errors) {
    for (index, item) in raw.variants.iter().enumerate() {
        not_a_type_word(&item.name, errors);
        claim(
            &mut names.variants,
            &item.name,
            VariantId::new(as_id(index)),
            "variant",
            errors,
        );
    }
    for (index, item) in raw.layouts.iter().enumerate() {
        not_a_type_word(&item.name, errors);
        claim(
            &mut names.layouts,
            &item.name,
            LayoutId::new(as_id(index)),
            "layout",
            errors,
        );
        names.layout_pos.push(item.name.pos);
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
    for (index, item) in raw.declared.iter().enumerate() {
        claim(
            &mut names.declared,
            &item.name,
            DeclaredId::new(as_id(index)),
            "declared value",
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

/// Says that a variant or a layout is not named after a type of the grammar.
/// Such a name would never be read back, since the type wins everywhere.
fn not_a_type_word(name: &Named, errors: &mut Errors) {
    if is_type_word(&name.name) {
        errors.at(
            name.pos,
            format!(
                "`{}` is a type of the text form, and names nothing else",
                name.name
            ),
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
        RawTy::Array { .. } | RawTy::Unaligned(_) => {
            errors.at(
                at.pos,
                "an array is a place in memory, and no value has it as its type",
            );
            None
        }
        RawTy::Scalar(ty) => Some(*ty),
        RawTy::Bounded { .. } => {
            errors.at(
                at.pos,
                "a bound is on a place in memory, and no value has it in its type",
            );
            None
        }
        RawTy::Int => {
            errors.at(at.pos, "`int` is a C type, and only a symbol may name it");
            None
        }
        RawTy::ConstPtr => {
            errors.at(
                at.pos,
                "`const ptr` is a C type, and only a symbol may name it",
            );
            None
        }
        RawTy::Signed(_) => {
            errors.at(
                at.pos,
                "a signed integer is a C type, and only a symbol may name it",
            );
            None
        }
        RawTy::Named(name) => match names.variants.get(name) {
            Some(id) => Some(Ty::Variant(*id)),
            None => {
                errors.at(at.pos, format!("no type is named `{name}`"));
                None
            }
        },
    }
}

/// What a place in memory holds: a struct by its name, a leaf, or an array of
/// either.
fn resolve_lay(at: &RawTyAt, names: &Names, errors: &mut Errors) -> Option<Lay> {
    match &at.ty {
        RawTy::Array { of, counts } => {
            let inner = RawTyAt {
                ty: (**of).clone(),
                pos: at.pos,
            };
            let mut lay = resolve_lay(&inner, names, errors)?;
            for count in counts.iter().rev() {
                lay = Lay::array(lay, *count);
            }
            Some(lay)
        }
        RawTy::Unaligned(of) => {
            let inner = RawTyAt {
                ty: (**of).clone(),
                pos: at.pos,
            };
            Some(Lay::unaligned(resolve_lay(&inner, names, errors)?))
        }
        RawTy::Scalar(ty) => Some(Lay::Leaf(*ty)),
        RawTy::Bounded { of, lo, hi } => Some(Lay::Bounded {
            of: *of,
            lo: u128::from(*lo),
            hi: u128::from(*hi),
        }),
        RawTy::Int => {
            errors.at(at.pos, "`int` is a C type, and only a symbol may name it");
            None
        }
        RawTy::ConstPtr => {
            errors.at(
                at.pos,
                "`const ptr` is a C type, and only a symbol may name it",
            );
            None
        }
        RawTy::Signed(_) => {
            errors.at(
                at.pos,
                "a signed integer is a C type, and only a symbol may name it",
            );
            None
        }
        RawTy::Named(name) => {
            if let Some(id) = names.layouts.get(name) {
                return Some(Lay::Struct(*id));
            }
            if let Some(id) = names.variants.get(name) {
                return Some(Lay::Leaf(Ty::Variant(*id)));
            }
            errors.at(at.pos, format!("no layout is named `{name}`"));
            None
        }
    }
}

/// A struct layout by name. A leaf has no id, so a type here is an error.
fn resolve_layout_id(at: &RawTyAt, names: &Names, errors: &mut Errors) -> Option<LayoutId> {
    match &at.ty {
        RawTy::Named(name) => match names.layouts.get(name) {
            Some(id) => Some(*id),
            None => {
                errors.at(at.pos, format!("no struct layout is named `{name}`"));
                None
            }
        },
        _ => {
            errors.at(at.pos, "a struct layout was expected here");
            None
        }
    }
}

/// A C type: a struct by value, C's `int`, or a leaf.
fn resolve_ctype(at: &RawTyAt, names: &Names, errors: &mut Errors) -> Option<CType> {
    match &at.ty {
        RawTy::Array { .. } | RawTy::Unaligned(_) => {
            errors.at(
                at.pos,
                "C passes no array by value; an array crosses inside a struct",
            );
            None
        }
        RawTy::Scalar(ty) => Some(CType::Leaf(*ty)),
        RawTy::Bounded { .. } => {
            errors.at(
                at.pos,
                "a bound is on a place in memory, and C passes no bound",
            );
            None
        }
        RawTy::Int => Some(CType::Int),
        RawTy::ConstPtr => Some(CType::ConstPtr),
        RawTy::Signed(ty) => Some(CType::Signed(*ty)),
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
    let counts = program.leaf_counts();
    for item in &raw.variants {
        if item.ctors.len() < 2 {
            errors.at(
                item.name.pos,
                format!(
                    "the variant `{}` has fewer than two constructors",
                    item.name.name
                ),
            );
        }
        let mut ctors = Vec::new();
        let mut seen: BTreeMap<&str, ()> = BTreeMap::new();
        for ctor in &item.ctors {
            if seen.insert(ctor.name.name.as_str(), ()).is_some() {
                errors.at(
                    ctor.name.pos,
                    format!("a constructor is already named `{}`", ctor.name.name),
                );
            }
            let lays: Vec<Lay> = ctor
                .fields
                .iter()
                .filter_map(|field| resolve_lay(field, names, errors))
                .collect();
            ctors.push(ctor_of(ctor, lays, program, &counts, errors));
        }
        let def = VariantDef {
            name: item.name.name.clone(),
            ctors,
            untagged: item.untagged,
            tagged: item.tagged,
        };
        // A constructor whose field did not resolve has been reported, and
        // the shape is not worth a second word then.
        let whole = item.ctors.iter().zip(&def.ctors).all(|(raw, ctor)| {
            raw.fields.len() == ctor.memory.as_ref().map_or(ctor.fields.len(), Vec::len)
        });
        match (item.niche, def.niche().is_some()) {
            (Some(pos), false) if whole => errors.at(
                pos,
                format!(
                    "the variant `{}` is no niche: a niche has two constructors, one holding one `ptr` and the other nothing",
                    item.name.name
                ),
            ),
            (None, true) if whole => errors.at(
                item.name.pos,
                format!(
                    "the variant `{}` is a niche, one address with null for its empty constructor: write `variant niche`",
                    item.name.name
                ),
            ),
            _ => {}
        }
        program.variants.push(def);
    }
}

/// How many leaves a constructor written in the text may hold in memory.
const MOST_CTOR_LEAVES: usize = 1 << 22;

/// A constructor from what each of its fields holds in memory. A field that
/// is a leaf is that leaf; one that is a struct, an array or at alignment 1
/// is held as written, and its leaves are the constructor's.
fn ctor_of(
    raw: &RawCtor,
    lays: Vec<Lay>,
    program: &Program,
    counts: &[Option<u64>],
    errors: &mut Errors,
) -> CtorDef {
    let name = raw.name.name.clone();
    let mut fields = Vec::with_capacity(lays.len());
    if lays.iter().all(|lay| matches!(lay, Lay::Leaf(_))) {
        fields.extend(lays.iter().filter_map(|lay| match lay {
            Lay::Leaf(ty) => Some(*ty),
            _ => None,
        }));
        return CtorDef {
            name,
            fields,
            memory: None,
        };
    }
    for lay in &lays {
        let room = MOST_CTOR_LEAVES
            .saturating_sub(fields.len())
            .saturating_add(1);
        match program.first_leaves(counts, lay, room) {
            Some(found) => fields.extend(found),
            None => {
                errors.at(
                    raw.name.pos,
                    format!("the constructor `{name}` holds a struct that holds itself"),
                );
                break;
            }
        }
        if fields.len() > MOST_CTOR_LEAVES {
            errors.at(
                raw.name.pos,
                format!("the constructor `{name}` holds more than {MOST_CTOR_LEAVES} leaves"),
            );
            break;
        }
    }
    CtorDef {
        name,
        fields,
        memory: Some(lays),
    }
}

/// The layouts, in the order they are written. A `LayoutId` names a struct,
/// and a leaf field is the type itself.
fn resolve_layouts(raw: &RawProgram, names: &Names, program: &mut Program, errors: &mut Errors) {
    for item in &raw.layouts {
        let fields = item
            .fields
            .iter()
            .filter_map(|field| resolve_lay(field, names, errors))
            .collect();
        program.layouts.push(StructDef {
            name: item.name.name.clone(),
            fields,
        });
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
            variadic: item.variadic,
            result,
        });
    }
}

/// The declared values, in the order they are written. One whose layout is
/// not resolved is reported and holds nothing, so the ids stay as declared.
fn resolve_declared(raw: &RawProgram, names: &Names, program: &mut Program, errors: &mut Errors) {
    for item in &raw.declared {
        let lay = resolve_lay(&item.lay, names, errors);
        program.declared.push(Declared {
            name: item.name.name.clone(),
            lay: lay.unwrap_or(Lay::array(Lay::Leaf(Ty::Byte), 0)),
        });
    }
}

/// The exports, in the order they are written. One whose function is not
/// defined is reported and left out.
fn resolve_exports(raw: &RawProgram, names: &Names, program: &mut Program, errors: &mut Errors) {
    let mut taken: Vec<&str> = Vec::new();
    for item in &raw.exports {
        if taken.contains(&item.name.name.as_str()) {
            errors.at(
                item.name.pos,
                format!("an export is already named `{}`", item.name.name),
            );
        }
        taken.push(&item.name.name);
        let (params, at) = item
            .params
            .iter()
            .filter_map(|(at, param)| Some((resolve_ctype(param, names, errors)?, *at)))
            .unzip();
        let result = item
            .result
            .as_ref()
            .and_then(|result| resolve_ctype(result, names, errors));
        let Some(func) = find(&names.functions, &item.func, "function", errors) else {
            continue;
        };
        program.exports.push(Export {
            name: item.name.name.clone(),
            func,
            params,
            result,
            at,
            into: item.into,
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

/// The constants. They are declared `d0`, `d1` and on, in order, and one may
/// name another that is declared later.
fn resolve_data(raw: &RawProgram, names: &Names, program: &mut Program, errors: &mut Errors) {
    for (index, item) in raw.data.iter().enumerate() {
        let want = as_id(index);
        if item.id.number != want {
            errors.at(item.id.pos, format!("this constant has to be `d{want}`"));
        }
        let lay = resolve_lay(&item.lay, names, errors);
        let leaves = item
            .leaves
            .iter()
            .map(|datum| resolve_datum(datum, raw, names, program, errors))
            .collect();
        // A layout that does not resolve is reported; the constant keeps its
        // place, so that the ones after it keep their numbers.
        program.data.push(DataDef {
            lay: lay.unwrap_or(Lay::Leaf(Ty::I64)),
            leaves,
            cell: item.cell,
        });
    }
}

/// One value of a constant. What does not resolve is reported and read as
/// `null`, so that the values after it keep their places.
fn resolve_datum(
    datum: &RawDatum,
    raw: &RawProgram,
    names: &Names,
    program: &Program,
    errors: &mut Errors,
) -> Datum {
    match datum {
        RawDatum::I64(value) => Datum::I64(*value),
        RawDatum::Vector(ty, lanes) => Datum::Vector {
            ty: *ty,
            lanes: lanes.clone(),
        },
        RawDatum::Int(ty, bits) => Datum::Int {
            ty: *ty,
            bits: *bits,
        },
        RawDatum::Null => Datum::Null,
        RawDatum::String(id) => {
            if id.number as usize >= program.strings.len() {
                errors.at(id.pos, format!("no string `s{}` is declared", id.number));
                return Datum::Null;
            }
            Datum::String(StringId::new(id.number))
        }
        RawDatum::Data(id) => {
            if id.number as usize >= raw.data.len() {
                errors.at(id.pos, format!("no constant `d{}` is declared", id.number));
                return Datum::Null;
            }
            Datum::Data(DataId::new(id.number))
        }
        RawDatum::Code(name) => match find(&names.functions, name, "function", errors) {
            Some(func) => Datum::Code(func),
            None => Datum::Null,
        },
        RawDatum::Declared(name) => match find(&names.declared, name, "declared value", errors) {
            Some(id) => Datum::Declared(id),
            None => Datum::Null,
        },
        RawDatum::Field { base, of, field } => {
            let base = Box::new(resolve_datum(base, raw, names, program, errors));
            match resolve_layout_id(of, names, errors) {
                Some(of) => Datum::Field {
                    base,
                    of,
                    field: *field,
                },
                None => Datum::Null,
            }
        }
        RawDatum::Elem { base, of, index } => {
            let base = Box::new(resolve_datum(base, raw, names, program, errors));
            match resolve_lay(of, names, errors) {
                Some(of) => Datum::Elem {
                    base,
                    of,
                    index: *index,
                },
                None => Datum::Null,
            }
        }
        RawDatum::Make {
            variant,
            ctor,
            fields,
        } => {
            let Some(id) = find(&names.variants, variant, "variant", errors) else {
                return Datum::Null;
            };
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
                return Datum::Null;
            };
            // The reader bounds how deep the values nest.
            let fields = fields
                .iter()
                .map(|field| resolve_datum(field, raw, names, program, errors))
                .collect();
            Datum::Make {
                variant: id,
                ctor: number,
                fields,
            }
        }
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
        // A2: the facts are empty when no parameter has one, and one entry for
        // each parameter when any has, so that a program has one form.
        let mut params: Vec<ParamFacts> = item.params.iter().map(|param| param.facts).collect();
        if params.iter().all(|param| *param == ParamFacts::default()) {
            params.clear();
        }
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
                nonnull_result: item.nonnull_result,
                inline: item.inline,
                cold: item.cold,
            },
        });
    }
}

/// What one function's body knows while it is resolved.
struct Body<'a> {
    names: &'a Names,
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
    names: &Names,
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
            .filter_map(|inst| resolve_inst(inst, &body, program, errors))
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
        // A function with no block at all is reported at its closing brace.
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

/// One instruction, with the number of values it defines checked. An
/// instruction whose op was read is kept whatever else is wrong with it, so
/// that nothing is dropped without a word.
fn resolve_inst(
    raw: &RawInst,
    body: &Body<'_>,
    program: &Program,
    errors: &mut Errors,
) -> Option<Inst> {
    let op = resolve_op(&raw.op, body, program, errors)?;
    let pos = raw
        .results
        .first()
        .map(|value| value.pos)
        .unwrap_or(raw.pos);
    match program.op_result_count(&op) {
        Some(count) if count == raw.results.len() => {}
        Some(count) => errors.at(
            pos,
            format!(
                "this instruction gives {count} values, and {} are written",
                raw.results.len()
            ),
        ),
        None => report_no_count(&op, body, program, pos, errors),
    }
    let results = raw
        .results
        .iter()
        .map(|value| ValueId::new(value.number))
        .collect();
    Some(Inst { results, op })
}

/// Says why the values an instruction gives cannot be counted. Only a struct
/// that holds itself can do it, and then the error is at the line of that
/// struct, where the reader can point at something.
fn report_no_count(op: &Op, body: &Body<'_>, program: &Program, pos: Pos, errors: &mut Errors) {
    let Op::CallSymbol { symbol, .. } = op else {
        errors.at(pos, "the values this instruction gives cannot be counted");
        return;
    };
    let result = program.symbol(*symbol).and_then(|symbol| symbol.result);
    let Some(CType::Struct(id)) = result else {
        errors.at(pos, "the values this instruction gives cannot be counted");
        return;
    };
    match program.layout_leaves(id) {
        Err(LeavesError::Cycle(cycle)) => {
            let name = program
                .layout(cycle)
                .map(|def| def.name.clone())
                .unwrap_or_else(|| format!("?{}", cycle.index()));
            let at = body
                .names
                .layout_pos
                .get(cycle.index() as usize)
                .copied()
                .unwrap_or(pos);
            errors.at(at, format!("the layout `{name}` holds itself by value"));
        }
        _ => errors.at(pos, "the values this instruction gives cannot be counted"),
    }
}

/// One instruction, with every name it holds resolved.
fn resolve_op(raw: &RawOp, body: &Body<'_>, program: &Program, errors: &mut Errors) -> Option<Op> {
    let op = match raw {
        RawOp::ConstI64(value) => Op::ConstI64(*value),
        RawOp::Const(ty, bits) => Op::Const {
            ty: *ty,
            bits: *bits,
        },
        RawOp::ConstVector(ty, lanes) => Op::ConstVector {
            ty: *ty,
            lanes: lanes.clone(),
        },
        RawOp::Int { op, ty, a, b } => Op::Int {
            op: *op,
            ty: *ty,
            a: body.value(*a, errors)?,
            b: body.value(*b, errors)?,
        },
        RawOp::Splat { ty, a } => Op::Splat {
            ty: *ty,
            a: body.value(*a, errors)?,
        },
        RawOp::Extract { ty, v, index } => Op::Extract {
            ty: *ty,
            v: body.value(*v, errors)?,
            index: body.value(*index, errors)?,
        },
        RawOp::Insert { ty, v, index, a } => Op::Insert {
            ty: *ty,
            v: body.value(*v, errors)?,
            index: body.value(*index, errors)?,
            a: body.value(*a, errors)?,
        },
        RawOp::VectorInt { op, ty, a, b } => Op::VectorInt {
            op: *op,
            ty: *ty,
            a: body.value(*a, errors)?,
            b: body.value(*b, errors)?,
        },
        RawOp::VectorUnary { op, ty, a } => Op::VectorUnary {
            op: *op,
            ty: *ty,
            a: body.value(*a, errors)?,
        },
        RawOp::VectorCompare { op, ty, a, b } => Op::VectorCompare {
            op: *op,
            ty: *ty,
            a: body.value(*a, errors)?,
            b: body.value(*b, errors)?,
        },
        RawOp::VectorSelect { ty, mask, a, b } => Op::VectorSelect {
            ty: *ty,
            mask: body.value(*mask, errors)?,
            a: body.value(*a, errors)?,
            b: body.value(*b, errors)?,
        },
        RawOp::VectorReduce { op, ty, a } => Op::VectorReduce {
            op: *op,
            ty: *ty,
            a: body.value(*a, errors)?,
        },
        RawOp::Shuffle {
            ty,
            out,
            a,
            b,
            mask,
        } => Op::Shuffle {
            ty: *ty,
            out: *out,
            a: body.value(*a, errors)?,
            b: body.value(*b, errors)?,
            mask: mask.clone(),
        },
        RawOp::IntUnary { op, ty, a } => Op::IntUnary {
            op: *op,
            ty: *ty,
            a: body.value(*a, errors)?,
        },
        RawOp::IntWide {
            op,
            ty,
            a,
            b,
            carry,
        } => Op::IntWide {
            op: *op,
            ty: *ty,
            a: body.value(*a, errors)?,
            b: body.value(*b, errors)?,
            carry: match carry {
                Some(carry) => Some(body.value(*carry, errors)?),
                None => None,
            },
        },
        RawOp::IntChecked {
            op,
            signed,
            ty,
            a,
            b,
            option,
        } => Op::IntChecked {
            op: *op,
            signed: *signed,
            ty: *ty,
            a: body.value(*a, errors)?,
            b: body.value(*b, errors)?,
            option: find(&body.names.variants, option, "variant", errors)?,
        },
        RawOp::Bitcast { from, to, a } => Op::Bitcast {
            from: *from,
            to: *to,
            a: body.value(*a, errors)?,
        },
        RawOp::FloatSign { op, ty, a, b } => Op::FloatSign {
            op: *op,
            ty: *ty,
            a: body.value(*a, errors)?,
            b: match b {
                Some(b) => Some(body.value(*b, errors)?),
                None => None,
            },
        },
        RawOp::FloatArith { op, ty, a, b, c } => Op::FloatArith {
            op: *op,
            ty: *ty,
            a: body.value(*a, errors)?,
            b: match b {
                Some(b) => Some(body.value(*b, errors)?),
                None => None,
            },
            c: match c {
                Some(c) => Some(body.value(*c, errors)?),
                None => None,
            },
        },
        RawOp::FloatTest { test, ty, a, dec } => Op::FloatTest {
            test: *test,
            ty: *ty,
            a: body.value(*a, errors)?,
            dec: find(&body.names.variants, dec, "variant", errors)?,
        },
        RawOp::FloatCompare { op, ty, a, b, dec } => Op::FloatCompare {
            op: *op,
            ty: *ty,
            a: body.value(*a, errors)?,
            b: body.value(*b, errors)?,
            dec: find(&body.names.variants, dec, "variant", errors)?,
        },
        RawOp::FloatToInt {
            from,
            to,
            signed,
            a,
        } => Op::FloatToInt {
            from: *from,
            to: *to,
            signed: *signed,
            a: body.value(*a, errors)?,
        },
        RawOp::IntToFloat {
            from,
            signed,
            to,
            a,
        } => Op::IntToFloat {
            from: *from,
            signed: *signed,
            to: *to,
            a: body.value(*a, errors)?,
        },
        RawOp::FloatConvert { from, to, a } => Op::FloatConvert {
            from: *from,
            to: *to,
            a: body.value(*a, errors)?,
        },
        RawOp::IntCompare { op, ty, a, b, dec } => Op::IntCompare {
            op: *op,
            ty: *ty,
            a: body.value(*a, errors)?,
            b: body.value(*b, errors)?,
            dec: find(&body.names.variants, dec, "variant", errors)?,
        },
        RawOp::Convert {
            from,
            signed,
            to,
            a,
        } => Op::Convert {
            from: *from,
            signed: *signed,
            to: *to,
            a: body.value(*a, errors)?,
        },
        RawOp::ConvertChecked {
            from,
            from_signed,
            to,
            to_signed,
            a,
            option,
        } => Op::ConvertChecked {
            from: *from,
            from_signed: *from_signed,
            to: *to,
            to_signed: *to_signed,
            a: body.value(*a, errors)?,
            option: find(&body.names.variants, option, "variant", errors)?,
        },
        RawOp::ConstNull => Op::ConstNull,
        RawOp::ConstString(id) => {
            if id.number as usize >= program.strings.len() {
                errors.at(id.pos, format!("no string `s{}` is declared", id.number));
                return None;
            }
            Op::ConstString(StringId::new(id.number))
        }
        RawOp::ConstDeclared(name) => {
            Op::ConstDeclared(find(&body.names.declared, name, "declared value", errors)?)
        }
        RawOp::ConstData(id) => {
            if id.number as usize >= program.data.len() {
                errors.at(id.pos, format!("no constant `d{}` is declared", id.number));
                return None;
            }
            Op::ConstData(DataId::new(id.number))
        }
        RawOp::ConstCode(name) => {
            Op::ConstCode(find(&body.names.functions, name, "function", errors)?)
        }
        RawOp::SizeOf(at) => Op::SizeOf(resolve_lay(at, body.names, errors)?),
        RawOp::Equal { a, b, dec } | RawOp::Unequal { a, b, dec } => {
            let same = matches!(raw, RawOp::Equal { .. });
            let a = body.value(*a, errors)?;
            let b = body.value(*b, errors)?;
            let dec = find(&body.names.variants, dec, "variant", errors)?;
            match same {
                true => Op::Equal { a, b, dec },
                false => Op::Unequal { a, b, dec },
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
            of: resolve_layout_id(of, body.names, errors)?,
            field: *field,
        },
        RawOp::ElemAddr {
            base,
            of,
            index,
            in_bounds,
        } => Op::ElemAddr {
            base: body.value(*base, errors)?,
            of: resolve_lay(of, body.names, errors)?,
            index: body.value(*index, errors)?,
            in_bounds: *in_bounds,
        },
        RawOp::Load {
            from,
            ty,
            volatile,
            unaligned,
        } => Op::Load {
            from: body.value(*from, errors)?,
            ty: resolve_ty(ty, body.names, errors)?,
            volatile: *volatile,
            unaligned: *unaligned,
        },
        RawOp::Store {
            to,
            value,
            volatile,
            unaligned,
        } => Op::Store {
            to: body.value(*to, errors)?,
            value: body.value(*value, errors)?,
            volatile: *volatile,
            unaligned: *unaligned,
        },
        RawOp::AtomicLoad { from, order } => Op::AtomicLoad {
            from: body.value(*from, errors)?,
            order: *order,
        },
        RawOp::AtomicStore { to, value, order } => Op::AtomicStore {
            to: body.value(*to, errors)?,
            value: body.value(*value, errors)?,
            order: *order,
        },
        RawOp::AtomicExchange {
            at,
            expected,
            desired,
            success,
            failure,
            dec,
        } => Op::AtomicExchange {
            at: body.value(*at, errors)?,
            expected: body.value(*expected, errors)?,
            desired: body.value(*desired, errors)?,
            success: *success,
            failure: *failure,
            dec: find(&body.names.variants, dec, "variant", errors)?,
        },
        RawOp::AtomicArith { op, at, by, order } => Op::AtomicRmw {
            op: *op,
            at: body.value(*at, errors)?,
            by: body.value(*by, errors)?,
            order: *order,
        },
        RawOp::Fence(order) => Op::Fence { order: *order },
        RawOp::Assume(value, facts) => Op::Assume {
            value: body.value(*value, errors)?,
            facts: *facts,
        },
        RawOp::ByteOf(number) => Op::ByteOf {
            number: body.value(*number, errors)?,
        },
        RawOp::NumberOf(byte) => Op::NumberOf {
            byte: body.value(*byte, errors)?,
        },
        RawOp::Freeze(byte) => Op::Freeze {
            byte: body.value(*byte, errors)?,
        },
        RawOp::Address(of) => Op::Address {
            of: body.value(*of, errors)?,
        },
        RawOp::Offset { base, by } => Op::Offset {
            base: body.value(*base, errors)?,
            by: body.value(*by, errors)?,
        },
        RawOp::Expose(of) => Op::Expose {
            of: body.value(*of, errors)?,
        },
        RawOp::FromExposed(number) => Op::FromExposed {
            number: body.value(*number, errors)?,
        },
        RawOp::ThreadCreate { handle, entry, arg } => Op::ThreadCreate {
            handle: body.value(*handle, errors)?,
            entry: find(&body.names.functions, entry, "function", errors)?,
            arg: body.value(*arg, errors)?,
        },
        RawOp::ThreadJoin(thread) => Op::ThreadJoin {
            thread: body.value(*thread, errors)?,
        },
        RawOp::Slot(at) => Op::Slot(resolve_lay(at, body.names, errors)?),
        RawOp::Alloca { of, count } => Op::Alloca {
            of: resolve_lay(of, body.names, errors)?,
            count: body.value(*count, errors)?,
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
        RawOp::CallSymbol { symbol, args, into } => {
            let id = find(&body.names.symbols, symbol, "symbol", errors)?;
            let mut resolved = Vec::new();
            for arg in args {
                match arg {
                    RawCArg::Leaf(value) => resolved.push(CArg::Leaf(body.value(*value, errors)?)),
                    RawCArg::Struct(at, leaves) => {
                        let layout = resolve_layout_id(at, body.names, errors)?;
                        resolved.push(CArg::Struct(layout, body.values(leaves, errors)));
                    }
                    RawCArg::Block(at) => resolved.push(CArg::Block(body.value(*at, errors)?)),
                }
            }
            match into {
                Some(into) => Op::CallSymbolInto {
                    symbol: id,
                    args: resolved,
                    into: body.value(*into, errors)?,
                },
                None => Op::CallSymbol {
                    symbol: id,
                    args: resolved,
                },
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
        let program = parse_program("variant Decision { yes; no; }\r\n").expect("the line reads");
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
        let text = "function f( -> () {\nb0():\n    v0 = frob\n}\nvariant Decision { yes; no; }\n";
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
    fn a_constant_out_of_order_is_reported() {
        let (line, column, message) = one_error("data d1: i64 = { 0 }\n");
        assert_eq!((line, column), (1, 6));
        assert!(message.contains("d0"), "{message}");
    }

    #[test]
    fn a_constant_names_only_what_is_declared() {
        let (_, column, message) = one_error("data d0: ptr = { data d1 }\n");
        assert_eq!(column, 23);
        assert!(message.contains("no constant `d1`"), "{message}");
        let (_, _, message) = one_error("data d0: ptr = { string s0 }\n");
        assert!(message.contains("no string `s0`"), "{message}");
        let (_, _, message) = one_error("data d0: code = { code f }\n");
        assert!(message.contains("no function is named `f`"), "{message}");
        let (_, _, message) =
            one_error("variant Decision { yes; no; }\ndata d0: Decision = { Decision.maybe() }\n");
        assert!(message.contains("no constructor `maybe`"), "{message}");
        let (_, _, message) =
            one_error("function f() -> (ptr) {\nb0():\n    v0 = data d0\n    return v0\n}\n");
        assert!(message.contains("no constant `d0`"), "{message}");
        // One declared later is there.
        assert!(parse_program("data d0: ptr = { data d1 }\ndata d1: i64 = { 7 }\n").is_ok());
    }

    #[test]
    fn the_values_of_a_constant_nest_as_deep_as_variants_do_and_no_deeper() {
        let nested = |depth: u32| {
            let mut value = "0".to_string();
            for _ in 0..depth {
                value = format!("Box.full({value})");
            }
            format!("variant Box {{ full(i64); none; }}\ndata d0: Box = {{ {value} }}\n")
        };
        assert!(parse_program(&nested(VARIANT_DEPTH_LIMIT)).is_ok());
        let found = errors_of(&nested(VARIANT_DEPTH_LIMIT + 1));
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].message.contains("deep"), "{}", found[0].message);
    }

    #[test]
    fn a_name_that_is_defined_twice_is_reported() {
        let text = "variant Decision { yes; no; }\nvariant Decision { a; b; }\n";
        let (line, column, _) = one_error(text);
        assert_eq!((line, column), (2, 9));
    }

    #[test]
    fn a_variant_or_a_layout_may_not_be_named_after_a_type() {
        let (line, column, message) = one_error("variant int { a; b; }\n");
        assert_eq!((line, column), (1, 9));
        assert!(message.contains("type of the text form"), "{message}");
        assert!(parse_program("layout i64 = struct { ptr }\n").is_err());
    }

    #[test]
    fn a_tag_of_a_fixed_width_is_read_and_written_and_makes_no_niche() {
        let text = "variant tagged(i16) Slot { Empty; Full(ptr); }\n";
        let program = parse_program(text).expect("the variant reads");
        let def = program.variants.first().expect("one variant");
        assert_eq!(def.tagged, Some(2));
        assert_eq!(def.niche(), None);
        assert_eq!(crate::rir::print::print_program(&program), text);
        let (_, _, message) = one_error("variant tagged(i7) Slot { Empty; Full(ptr); }\n");
        assert!(message.contains("`i8`, `i16`, `i32` or `i64`"), "{message}");
        // A variant may be called `tagged`.
        assert!(parse_program("variant tagged { a; b; }\n").is_ok());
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
    fn a_layout_id_names_a_struct_and_a_leaf_is_its_type() {
        let text = "layout Node = struct { i64, ptr }\nlayout Pair = struct { i64, Node }\n";
        let program = parse_program(text).expect("both layouts read");
        assert_eq!(program.layouts.len(), 2);
        assert_eq!(
            program.layouts.first(),
            Some(&StructDef {
                name: "Node".to_string(),
                fields: vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::Ptr)],
            })
        );
        assert_eq!(
            program.layouts.get(1),
            Some(&StructDef {
                name: "Pair".to_string(),
                fields: vec![Lay::Leaf(Ty::I64), Lay::Struct(LayoutId::new(0))],
            })
        );
    }

    #[test]
    fn a_struct_argument_names_a_struct_layout() {
        let text = "symbol take(i64)\nfunction f(v0: i64) -> () {\nb0(v0: i64):\n    callsymbol take(i64{v0})\n    return\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (4, 21));
        assert!(message.contains("struct layout"), "{message}");
    }

    #[test]
    fn a_field_address_names_a_struct_layout() {
        let text = "function f(v0: ptr) -> () {\nb0(v0: ptr):\n    v1 = fieldaddr v0, i64, 0\n    return\n}\n";
        let (line, column, message) = one_error(text);
        assert_eq!((line, column), (3, 24));
        assert!(message.contains("struct layout"), "{message}");
    }

    #[test]
    fn a_const_pointer_is_a_type_of_a_symbol_alone_and_prints_back() {
        let text = "symbol memmove(ptr, const ptr, i64) -> ptr\n";
        let program = parse_program(text).expect("the symbol reads");
        assert_eq!(
            program.symbol(SymbolId::new(0)).map(|s| s.params.clone()),
            Some(vec![
                CType::Leaf(Ty::Ptr),
                CType::ConstPtr,
                CType::Leaf(Ty::I64)
            ])
        );
        assert_eq!(crate::rir::print::print_program(&program), text);
        let text = "function f(v0: const ptr) -> () {\nb0(v0: ptr):\n    return\n}\n";
        assert!(!errors_of(text).is_empty());
        let (_, _, message) = one_error("symbol f(const i64)\n");
        assert!(message.contains("`const`"), "{message}");
    }

    #[test]
    fn c_int_is_a_type_of_a_symbol_alone() {
        let program = parse_program("symbol puts(ptr) -> int\nsymbol exit(int)\n")
            .expect("both symbols read");
        assert_eq!(
            program.symbol(SymbolId::new(0)).map(|s| s.result),
            Some(Some(CType::Int))
        );
        assert_eq!(
            program.symbol(SymbolId::new(1)).map(|s| s.params.clone()),
            Some(vec![CType::Int])
        );
        let text = "function f(v0: int) -> () {\nb0(v0: int):\n    return\n}\n";
        let found = errors_of(text);
        assert!(
            found
                .first()
                .is_some_and(|error| error.message.contains("C type")),
            "{found:?}"
        );
    }

    #[test]
    fn a_variant_of_fewer_than_two_constructors_is_refused() {
        let (line, column, message) = one_error("variant One { only; }\n");
        assert_eq!((line, column), (1, 9));
        assert!(message.contains("two constructors"), "{message}");
        let (_, _, message) = one_error("variant None { }\n");
        assert!(message.contains("two constructors"), "{message}");
    }

    #[test]
    fn a_function_with_no_block_is_refused() {
        let (line, column, message) = one_error("function f() -> () {\n}\n");
        assert_eq!((line, column), (2, 2));
        assert!(message.contains("no block"), "{message}");
    }

    #[test]
    fn a_list_may_not_end_with_a_comma() {
        let text = "function f(v0: i64) -> (i64) {\nb0(v0: i64):\n    return v0,\n}\n";
        let found = errors_of(text);
        // The line is refused, so the block has no end either.
        assert_eq!(found.len(), 2, "{found:?}");
        assert_eq!(
            found.get(1).map(|error| (error.line, error.column)),
            Some((3, 15))
        );
        assert!(parse_program("symbol f(i64,)\n").is_err());
        assert!(parse_program("layout N = struct { i64, }\n").is_err());
        let call =
            "function f() -> () {\nb0():\n    v0 = const 1\n    call f(v0,)\n    return\n}\n";
        assert!(parse_program(call).is_err());
    }

    #[test]
    fn a_line_of_any_length_is_read() {
        // A head of six thousand parameters is longer than any row the
        // printer writes a constant in, and is read as any other.
        let params: Vec<String> = (0..6000).map(|at| format!("v{at}: i64")).collect();
        let text = format!(
            "function f({}) -> () {{\nb0({}):\n    return\n}}\n",
            params.join(", "),
            params.join(", ")
        );
        assert!(text.len() > 65_536);
        let program = parse_program(&text).expect("the program reads");
        assert_eq!(
            program
                .functions
                .first()
                .map(|function| function.params().len()),
            Some(6000)
        );
    }

    #[test]
    fn a_struct_that_holds_itself_is_reported_at_its_layout() {
        // The reader needs the leaves of `A` to count the results of the call,
        // and the error is where the layout is written.
        let text = "layout A = struct { A }\nsymbol make() -> A\nfunction f() -> () {\nb0():\n    v0 = callsymbol make()\n    return\n}\n";
        let found = errors_of(text);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(
            found.first().map(|error| (error.line, error.column)),
            Some((1, 8))
        );
        assert!(
            found
                .first()
                .is_some_and(|error| error.message.contains("holds itself")),
            "{found:?}"
        );
    }

    #[test]
    fn a_struct_of_many_leaves_keeps_its_call() {
        // Twelve doubling layouts hold 4096 leaves, as many as a struct that
        // crosses to C may have. The call that gives them back stays whole,
        // and the text round trips.
        let mut text = String::from("layout L0 = struct { i64 }\n");
        for level in 1..=12 {
            let below = level - 1;
            text.push_str(&format!(
                "layout L{level} = struct {{ L{below}, L{below} }}\n"
            ));
        }
        text.push_str("symbol wide() -> L12\n\nfunction f() -> () {\nb0():\n");
        let results: Vec<String> = (0..4096).map(|number| format!("v{number}")).collect();
        text.push_str(&format!("    {} = callsymbol wide()\n", results.join(", ")));
        text.push_str("    return\n}\n");
        let program = parse_program(&text).expect("the program reads");
        let entry = program
            .function(FuncId::new(0))
            .and_then(Function::entry)
            .expect("the entry is there");
        assert_eq!(entry.insts.len(), 1);
        assert_eq!(
            entry.insts.first().map(|inst| inst.results.len()),
            Some(4096)
        );
        let printed = crate::rir::print::print_program(&program);
        assert_eq!(printed, text);
        assert_eq!(parse_program(&printed).as_ref(), Ok(&program));
    }

    #[test]
    fn a_function_whose_parameters_have_no_fact_has_no_facts_at_all() {
        let text = "function f(v0: ptr, v1: i64) -> () {\nb0(v0: ptr, v1: i64):\n    return\n}\n";
        let program = parse_program(text).expect("the program reads");
        let function = program
            .function(FuncId::new(0))
            .expect("the function is there");
        assert!(function.facts.params.is_empty());
        let text =
            "function f(v0: ptr nonnull, v1: i64) -> () {\nb0(v0: ptr, v1: i64):\n    return\n}\n";
        let program = parse_program(text).expect("the program reads");
        let function = program
            .function(FuncId::new(0))
            .expect("the function is there");
        assert_eq!(function.facts.params.len(), 2);
    }

    #[test]
    fn an_instruction_whose_results_are_wrong_in_number_is_kept() {
        let text = "function f() -> () {\nb0():\n    v0, v1 = const 3\n    return\n}\n";
        let found = errors_of(text);
        assert_eq!(found.len(), 1, "{found:?}");
        // The reader drops nothing it has read; the program is refused, not cut
        // down.
        let raw = read(text, &mut Errors::default());
        assert_eq!(
            raw.functions
                .first()
                .and_then(|function| function.blocks.first())
                .map(|block| block.insts.len()),
            Some(1)
        );
    }

    #[test]
    fn a_switch_arm_may_be_written_by_its_number() {
        let text = "variant Decision { yes; no; }\nfunction f(v0: i64) -> () {\nb0(v0: i64):\n    v1 = compare ult i64 v0, v0 : Decision\n    switch v1 { 0 => b1, 1 => b1 }\nb1():\n    return\n}\n";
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
