//! LLVM IR for a whole program (M5.B5, M5.B7): functions, blocks, scalars,
//! calls, tail calls, variants and memory.
//!
//! One program is one module, as text, for one target. [`emit`] expects a
//! program the verifier of m5.md A5 accepted; on one it did not it gives back
//! [`EmitError::Broken`] with the place, and it never panics.
//!
//! One thing waits for a later package and gives back
//! [`EmitError::NotBuiltYet`]: a `callsymbol` that takes or gives back a
//! struct, which needs the C ABI of the target (M6.B1). A variant with fields
//! that crosses to C is such a struct; one with no field is a word and crosses
//! today.

pub mod facts;
pub mod func;
pub mod intrinsic;
pub mod memory;
pub mod text;
pub mod ty;
pub mod variant;

use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::layout::{LayoutError, Layouts, Target};
use crate::llvm::func::{Collected, convention, function_text};
use crate::llvm::text::string_constant;
use crate::llvm::ty::symbol_declaration;
use crate::rir::build::is_name;
use crate::rir::{FuncId, Program, SymbolId};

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

impl std::fmt::Display for EmitError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EmitError::NotBuiltYet(what) => write!(out, "{what} is not built yet"),
            EmitError::Layout(error) => write!(out, "{error}"),
            EmitError::Broken(where_) => write!(out, "the program is broken: {where_}"),
        }
    }
}

/// The LLVM IR of a whole program, as text, for one target.
pub fn emit(program: &Program, target: Target, options: EmitOptions) -> Result<String, EmitError> {
    let layouts = Layouts::new(program, target).map_err(EmitError::Layout)?;
    let mut collected = Collected::default();
    let mut bodies = String::new();
    let mut names = BTreeSet::new();
    for function in &program.functions {
        if !names.insert(function.name.as_str()) {
            return Err(EmitError::Broken(format!(
                "two functions are called `{}`",
                function.name
            )));
        }
        bodies.push('\n');
        bodies.push_str(&function_text(
            program,
            &layouts,
            options,
            function,
            &mut collected,
        )?);
    }
    if let Some(main) = program.main {
        bodies.push('\n');
        bodies.push_str(&c_main(program, main)?);
    }

    let mut out = String::new();
    let _ = writeln!(out, "; the LLVM IR of a Luminus program (m5.md B2)");
    let _ = writeln!(out, "target triple = \"{}\"", target.triple());
    if !program.strings.is_empty() {
        out.push('\n');
        for (index, bytes) in program.strings.iter().enumerate() {
            let _ = writeln!(
                out,
                "@s.{index} = private constant [{} x i8] c\"{}\"",
                bytes.len() + 1,
                string_constant(bytes)
            );
        }
    }
    let declarations = declarations(program, &collected)?;
    if !declarations.is_empty() {
        out.push('\n');
        out.push_str(&declarations);
    }
    let intrinsics = collected.intrinsics.declarations();
    if !intrinsics.is_empty() {
        out.push('\n');
        out.push_str(&intrinsics);
    }
    out.push_str(&bodies);
    Ok(out)
}

/// The C functions the program calls, declared once each, in the order the
/// program declares them. A symbol it never calls is left out.
fn declarations(program: &Program, collected: &Collected) -> Result<String, EmitError> {
    let mut out = String::new();
    let mut names = BTreeSet::new();
    for index in &collected.symbols {
        let symbol = program
            .symbol(SymbolId::new(*index))
            .ok_or_else(|| EmitError::Broken(format!("no symbol has the id {index}")))?;
        if !names.insert(symbol.name.as_str()) {
            return Err(EmitError::Broken(format!(
                "two C symbols are called `{}`",
                symbol.name
            )));
        }
        if program.main.is_some() && symbol.name == "main" {
            return Err(EmitError::Broken(
                "a C symbol is called `main`, which is the entry point of the program".to_string(),
            ));
        }
        let _ = writeln!(out, "{}", symbol_declaration(program, symbol)?);
    }
    Ok(out)
}

/// The entry point C looks for. It calls the `main` of the program, which
/// takes nothing and gives nothing back, and ends with a status of 0.
fn c_main(program: &Program, main: FuncId) -> Result<String, EmitError> {
    let function = program
        .function(main)
        .ok_or_else(|| EmitError::Broken(format!("no function has the id {}", main.index())))?;
    if !is_name(&function.name) {
        return Err(EmitError::Broken(
            "a function has a name the text form cannot write".to_string(),
        ));
    }
    if !function.params().is_empty() || !function.results.is_empty() {
        return Err(EmitError::Broken(format!(
            "the main of the program is `{}`, which does not take and give back nothing",
            function.name
        )));
    }
    let mut out = String::new();
    let _ = writeln!(out, "; the entry point of C");
    // Every result but `void` is `noundef`, and this one is always 0.
    out.push_str("define noundef i32 @main() nounwind {\n");
    out.push_str("b0:\n");
    let _ = writeln!(
        out,
        "  call {} void @f.{}()",
        convention(function),
        function.name
    );
    out.push_str("  ret i32 0\n");
    out.push_str("}\n");
    Ok(out)
}
