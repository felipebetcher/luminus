//! The constants of read-only static data in LLVM IR.
//!
//! A constant is one global, `@d.N`, that nothing writes. A cell of static
//! memory is one too, written by the program, with the same initializer. Its initializer is
//! a packed struct of the scalars the constant holds, each at the offset
//! [`crate::layout`] gives it, with the bytes between two of them written as
//! zero: the bytes are those a `load` of the same layout reads, whatever
//! LLVM would have made of the padding. A variant is its tag word and then
//! the leaves of its constructor, and a niche is its one address or null
//! (`lang.md` 5).

use std::fmt::Write as _;

use crate::layout::{Layouts, Scalar};
use crate::llvm::EmitError;
use crate::llvm::variant::{vector_constant, vector_kind};
use crate::rir::build::is_name;
use crate::rir::{DeclaredId, Program};

/// The name of a declared value, which the module declares as a data
/// symbol.
fn declared_name<'a>(
    program: &'a Program,
    id: DeclaredId,
    broken: &dyn Fn(&str) -> EmitError,
) -> Result<&'a str, EmitError> {
    let declared = program
        .declared(id)
        .ok_or_else(|| broken("it names a declared value the program does not have"))?;
    if !is_name(&declared.name) {
        return Err(broken(
            "a declared value has a name the text form cannot write",
        ));
    }
    Ok(&declared.name)
}

/// The definition of the constant at `index`, one line with no line end.
pub fn constant(program: &Program, layouts: &Layouts, index: usize) -> Result<String, EmitError> {
    let broken = |what: &str| EmitError::Broken(format!("in the constant d{index}: {what}"));
    let def = program
        .data
        .get(index)
        .ok_or_else(|| broken("the program has no such constant"))?;
    let whole = layouts
        .of_lay(&def.lay)
        .ok_or_else(|| broken("its layout is of nothing the program has"))?;
    let scalars = layouts
        .data_scalars(program, def)
        .ok_or_else(|| broken("its values are not those of its layout"))?;
    let mut types: Vec<String> = Vec::with_capacity(scalars.len());
    let mut values: Vec<String> = Vec::with_capacity(scalars.len());
    let zeroes = |types: &mut Vec<String>, values: &mut Vec<String>, bytes: u64| {
        if bytes > 0 {
            types.push(format!("[{bytes} x i8]"));
            values.push(format!("[{bytes} x i8] zeroinitializer"));
        }
    };
    let mut at = 0u64;
    for (offset, scalar) in scalars {
        let size = layouts
            .of_ty(scalar.ty())
            .ok_or_else(|| broken("a scalar the target has no size for"))?
            .size;
        // The scalars come in the order of their offsets, and no two share
        // a byte.
        let gap = offset
            .checked_sub(at)
            .ok_or_else(|| broken("two of its values share a byte"))?;
        zeroes(&mut types, &mut values, gap);
        let (kind, text) = match scalar {
            Scalar::Word(word) => ("i64", word.to_string()),
            Scalar::Int(ty, bits) => {
                let kind = ty
                    .integer_text()
                    .ok_or_else(|| broken("a number of a type that is no integer"))?;
                (kind, bits.to_string())
            }
            // A vector is one constant vector of LLVM, whose bytes are its
            // lanes side by side, lane 0 at the lowest address (`lang.md` 5).
            Scalar::Vector(ty, lanes) => {
                if lanes.len() != ty.count() as usize {
                    return Err(broken("a vector of another count of lanes than its type"));
                }
                (vector_kind(ty), vector_constant(ty, &lanes))
            }
            Scalar::Null => ("ptr", "null".to_string()),
            Scalar::String(id) => {
                if program.string(id).is_none() {
                    return Err(broken("it names a string the program does not have"));
                }
                ("ptr", format!("@s.{}", id.index()))
            }
            Scalar::Data(id) => {
                if program.data(id).is_none() {
                    return Err(broken("it names a constant the program does not have"));
                }
                ("ptr", format!("@d.{}", id.index()))
            }
            Scalar::Declared(id) => ("ptr", format!("@{}", declared_name(program, id, &broken)?)),
            // A symbol and a constant offset, which the linker resolves.
            Scalar::DataAt(id, by) => {
                if program.data(id).is_none() {
                    return Err(broken("it names a constant the program does not have"));
                }
                (
                    "ptr",
                    format!("getelementptr (i8, ptr @d.{}, i64 {by})", id.index()),
                )
            }
            Scalar::DeclaredAt(id, by) => (
                "ptr",
                format!(
                    "getelementptr (i8, ptr @{}, i64 {by})",
                    declared_name(program, id, &broken)?
                ),
            ),
            Scalar::Code(id) => {
                let callee = program
                    .function(id)
                    .ok_or_else(|| broken("it names a function the program does not have"))?;
                if !is_name(&callee.name) {
                    return Err(broken("a function has a name the text form cannot write"));
                }
                // A code address is called with the plain convention, as
                // the one a `code` instruction gives is.
                if callee.cycle.is_some() {
                    return Err(broken("it holds the address of a function of a cycle"));
                }
                ("ptr", format!("@f.{}", callee.name))
            }
        };
        types.push(kind.to_string());
        values.push(format!("{kind} {text}"));
        at = offset
            .checked_add(size)
            .ok_or_else(|| broken("it is larger than a machine word counts"))?;
    }
    let rest = whole
        .size
        .checked_sub(at)
        .ok_or_else(|| broken("its values go past its layout"))?;
    zeroes(&mut types, &mut values, rest);
    let mut out = String::new();
    // A cell of static memory is written by the program, so it is no
    // constant of LLVM: it is a global that starts with these bytes.
    let kind = if def.cell { "global" } else { "constant" };
    // A constant of no byte still has an address.
    if types.is_empty() {
        let _ = write!(out, "@d.{index} = private {kind} [0 x i8] zeroinitializer");
        return Ok(out);
    }
    let _ = write!(
        out,
        "@d.{index} = private {kind} <{{ {} }}> <{{ {} }}>, align {}",
        types.join(", "),
        values.join(", "),
        whole.align.max(1)
    );
    Ok(out)
}
