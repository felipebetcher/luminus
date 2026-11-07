//! The integration tests of `lus_backend`, one module for each former test
//! file, linked as one binary.

#[path = "../rir_lib/mod.rs"]
mod rir_lib;

mod abi;
mod alias;
mod body_tokens;
mod elide;
mod erase;
mod exports;
mod facts;
mod floats;
mod inline;
mod instance;
mod instructions;
mod integers;
mod interp;
mod layout;
mod leaves;
mod llvm;
mod rir_programs;
mod text;
mod tracked;
mod vectors;
mod verify;
mod widths;
