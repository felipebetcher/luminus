//! The front of the compiler: the interner, the lexer, the AST and the parser.

#![forbid(unsafe_code)]

pub mod ast;
pub mod intern;
pub mod lexer;
pub mod parser;
pub mod print;
pub mod scope;
pub mod token;
