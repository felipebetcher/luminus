//! LLVM IR for functions, blocks, scalars, calls and tail calls (M5.B5).

pub mod facts;
pub mod memory;
pub mod variant;

use crate::layout::{LayoutError, Target};
use crate::rir::Program;

/// What the emitter may rely on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EmitOptions {
    /// When false, no fact that a proof gave reaches LLVM: this is
    /// `--no-attributes`.
    pub facts: bool,
}

/// Why a program has no LLVM IR.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EmitError {
    /// The program uses something a later package builds. The text says what.
    NotBuiltYet(&'static str),
    /// A type of the program has no layout.
    Layout(LayoutError),
    /// The program is not one that `verify` accepts. The text says where.
    Broken(String),
}

/// The LLVM IR of a whole program, as text, for one target.
pub fn emit(program: &Program, target: Target, options: EmitOptions) -> Result<String, EmitError> {
    let _ = (program, target, options);
    Err(EmitError::NotBuiltYet("the emitter"))
}
