//! LLVM IR for a whole program: functions, blocks, scalars, calls, tail
//! calls, variants and memory.
//!
//! One program is one module, as text, for one target. [`emit`] expects a
//! program the verifier in `rir::verify` accepted; on one it did not it gives
//! back [`EmitError::Broken`] with the place, and it never panics. A
//! `callsymbol` that hands a struct over or takes one back crosses in the C
//! ABI of [`crate::abi`], and so does an export, which C calls.

pub mod atomic;
pub mod data;
pub mod export;
pub mod facts;
pub mod func;
pub mod intrinsic;
pub mod memory;
pub mod text;
pub mod ty;
pub mod variant;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::layout::{LayoutError, Layouts, Target};
use crate::llvm::export::{alias_text, entry_text};
use crate::llvm::func::{Collected, convention, function_text};
use crate::llvm::text::string_constant;
use crate::llvm::ty::symbol_declaration;
use crate::llvm::variant::spell_bytes;
use crate::rir::build::is_name;
use crate::rir::{Export, FuncId, Program, SymbolId};

/// What the emitter may rely on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EmitOptions {
    /// When false, no fact that a proof gave reaches LLVM: this is
    /// `--no-attributes`.
    pub facts: bool,
}

/// What the LLVM that reads the text has beyond the oldest one this compiler
/// writes for. Nothing is assumed of an LLVM whose version is not known.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Dialect {
    /// `ptrtoaddr`, the number of an address that exposes nothing: LLVM 22
    /// and later. Without it the number is `ptrtoint`, the same number
    /// (`lang.md` 5).
    pub ptrtoaddr: bool,
    /// The byte type, `b8`, which holds a number or a piece of an address:
    /// LLVM 23 and later. Without it a byte is an `i8` that is not said to
    /// be defined.
    pub byte_type: bool,
}

impl Dialect {
    /// What LLVM of this major version has.
    pub fn of_llvm(major: u32) -> Dialect {
        Dialect {
            ptrtoaddr: major >= 22,
            byte_type: major >= 23,
        }
    }
}

/// Why a program has no LLVM IR.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EmitError {
    /// A type of the program has no layout.
    Layout(LayoutError),
    /// The program is not one that `verify` accepts. The text says where.
    Broken(String),
}

impl std::fmt::Display for EmitError {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EmitError::Layout(error) => write!(out, "{error}"),
            EmitError::Broken(where_) => write!(out, "the program is broken: {where_}"),
        }
    }
}

/// The LLVM IR of a whole program, as text, for one target, as the oldest
/// LLVM this compiler writes for reads it.
pub fn emit(program: &Program, target: Target, options: EmitOptions) -> Result<String, EmitError> {
    emit_for(program, target, options, Dialect::default())
}

/// The LLVM IR of a whole program, as text, for one target and for the LLVM
/// that has what `dialect` says.
pub fn emit_for(
    program: &Program,
    target: Target,
    options: EmitOptions,
    dialect: Dialect,
) -> Result<String, EmitError> {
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
            (options, dialect),
            function,
            &mut collected,
        )?);
    }
    for index in &collected.thread_entries {
        bodies.push('\n');
        bodies.push_str(&thread_entry(program, FuncId::new(*index))?);
    }
    bodies.push_str(&exports(program, &layouts, dialect, &collected)?);
    if let Some(main) = program.main {
        bodies.push('\n');
        bodies.push_str(&c_main(program, main)?);
    }

    let mut out = String::new();
    let _ = writeln!(out, "; the LLVM IR of a Luminus program");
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
    if !program.data.is_empty() {
        out.push('\n');
        for index in 0..program.data.len() {
            let _ = writeln!(out, "{}", data::constant(program, &layouts, index)?);
        }
    }
    if !program.declared.is_empty() {
        out.push('\n');
        out.push_str(&declared_values(program, &layouts)?);
    }
    let declarations = declarations(program, &layouts, &collected)?;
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
    Ok(spell_bytes(&out, dialect.byte_type))
}

/// The declared values, each a data symbol the linker resolves
/// (`lang.md` 2.2 and 5): the program gives it no value, and says how many
/// bytes are there and how they are aligned.
fn declared_values(program: &Program, layouts: &Layouts) -> Result<String, EmitError> {
    let mut out = String::new();
    let mut names = BTreeSet::new();
    for declared in &program.declared {
        let name = declared.name.as_str();
        if !crate::rir::build::is_name(name) || !names.insert(name) {
            return Err(EmitError::Broken(format!(
                "a declared value is called `{name}`, which is no name or is taken"
            )));
        }
        let taken = program.symbols.iter().any(|symbol| symbol.name == name)
            || program.exports.iter().any(|export| export.name == name)
            || (program.main.is_some() && name == "main");
        if taken {
            return Err(EmitError::Broken(format!(
                "a declared value is called `{name}`, which a function is called"
            )));
        }
        let whole = layouts.of_lay(&declared.lay).ok_or_else(|| {
            EmitError::Broken(format!(
                "the declared value `{name}` is of nothing the program has"
            ))
        })?;
        let _ = writeln!(
            out,
            "@{name} = external global [{} x i8], align {}",
            whole.size, whole.align
        );
    }
    Ok(out)
}

/// The C functions the program calls, declared once each, in the order the
/// program declares them. A symbol it never calls is left out. The target
/// decides how a struct crosses, so the layouts come along.
fn declarations(
    program: &Program,
    layouts: &Layouts,
    collected: &Collected,
) -> Result<String, EmitError> {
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
        // An export of that name is its definition, and LLVM takes a name
        // once.
        if program
            .exports
            .iter()
            .any(|export| export.name == symbol.name)
        {
            continue;
        }
        if collected
            .intrinsics
            .c_names()
            .any(|name| name == symbol.name)
        {
            return Err(EmitError::Broken(format!(
                "a C symbol is called `{}`, which the program calls to make or join a thread",
                symbol.name
            )));
        }
        if program.main.is_some() && symbol.name == "main" {
            return Err(EmitError::Broken(
                "a C symbol is called `main`, which is the entry point of the program".to_string(),
            ));
        }
        let _ = writeln!(out, "{}", symbol_declaration(program, layouts, symbol)?);
    }
    Ok(out)
}

/// The exports, each with a blank line before it: the entry of the first of
/// each function, and an alias of it for another of the same function with
/// the same C types (`lang.md` 5).
fn exports(
    program: &Program,
    layouts: &Layouts,
    dialect: Dialect,
    collected: &Collected,
) -> Result<String, EmitError> {
    let mut out = String::new();
    let mut names = BTreeSet::new();
    let mut entries: BTreeMap<u32, Vec<(&Export, String)>> = BTreeMap::new();
    for export in &program.exports {
        let name = export.name.as_str();
        if !names.insert(name) {
            return Err(EmitError::Broken(format!(
                "two exports are called `{name}`"
            )));
        }
        if program.main.is_some() && name == "main" {
            return Err(EmitError::Broken(
                "an export is called `main`, which is the entry point of the program".to_string(),
            ));
        }
        if collected.intrinsics.c_names().any(|taken| taken == name) {
            return Err(EmitError::Broken(format!(
                "an export is called `{name}`, which the program calls as a function of C"
            )));
        }
        out.push('\n');
        let of_function = entries.entry(export.func.index()).or_default();
        let same = of_function.iter().find(|(first, _)| {
            (&first.params, first.result, &first.at, first.into)
                == (&export.params, export.result, &export.at, export.into)
        });
        if let Some((first, ty)) = same {
            out.push_str(&alias_text(export, first, ty));
            continue;
        }
        let entry = entry_text(program, layouts, dialect, export)?;
        out.push_str(&entry.text);
        of_function.push((export, entry.ty));
    }
    Ok(out)
}

/// The entry of a thread as `pthread_create` calls it: a function of C that
/// takes one address and gives one back. It calls the function of the
/// program with that function's convention and gives null, which nothing
/// reads: what a thread gives is in the block it was handed (`lang.md` 5).
fn thread_entry(program: &Program, entry: FuncId) -> Result<String, EmitError> {
    let function = program
        .function(entry)
        .ok_or_else(|| EmitError::Broken(format!("no function has the id {}", entry.index())))?;
    let mut out = String::new();
    let _ = writeln!(out, "; the entry of a thread, for {}", function.name);
    let _ = writeln!(
        out,
        "define internal ptr @t.{}(ptr noundef %arg) nounwind {{",
        function.name
    );
    out.push_str("b0:\n");
    let _ = writeln!(
        out,
        "  call {} void @f.{}(ptr noundef %arg)",
        convention(function),
        function.name
    );
    out.push_str("  ret ptr null\n");
    out.push_str("}\n");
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
