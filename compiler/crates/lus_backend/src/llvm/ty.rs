//! The LLVM type of each runtime type, and how a variant is held in registers
//! (M5.B5).

use std::fmt::Write as _;

use crate::llvm::EmitError;
use crate::rir::{CType, Program, Symbol, Ty, VariantDef};

/// The text `emit` gives back for a variant M5.B7 owns.
pub const VARIANT_WITH_A_FIELD: &str = "a variant that holds a field";

/// How a variant is held in registers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VariantKind {
    /// Two constructors and no field: an `i1` that holds the constructor's
    /// number.
    Bit,
    /// Three constructors or more and no field: an `i64` that holds the
    /// constructor's number.
    Word,
    /// A constructor holds a field. M5.B7 builds these; until then the emitter
    /// stops here.
    Fields,
}

/// How a variant is held in registers. This is the seam of M5.B7: everything
/// that answers `Fields` today is what that package fills in.
pub fn variant_kind(def: &VariantDef) -> VariantKind {
    if def.ctors.iter().any(|ctor| !ctor.fields.is_empty()) {
        return VariantKind::Fields;
    }
    if def.ctors.len() == 2 {
        VariantKind::Bit
    } else {
        VariantKind::Word
    }
}

/// The LLVM type of a runtime type. A code address is a pointer like any
/// other, and a variant that holds a field has no type yet.
pub fn ty_text(program: &Program, ty: Ty) -> Result<&'static str, EmitError> {
    match ty {
        Ty::I64 => Ok("i64"),
        Ty::Ptr | Ty::Code => Ok("ptr"),
        Ty::Variant(id) => {
            let def = program.variant(id).ok_or_else(|| {
                EmitError::Broken(format!("no variant has the id {}", id.index()))
            })?;
            match variant_kind(def) {
                VariantKind::Bit => Ok("i1"),
                VariantKind::Word => Ok("i64"),
                VariantKind::Fields => Err(EmitError::NotBuiltYet(VARIANT_WITH_A_FIELD)),
            }
        }
    }
}

/// The LLVM type a list of results comes back as: `void` for none, the type
/// itself for one, a literal struct for more.
pub fn results_text(program: &Program, results: &[Ty]) -> Result<String, EmitError> {
    match results {
        [] => Ok("void".to_string()),
        [only] => Ok(ty_text(program, *only)?.to_string()),
        many => {
            let mut out = String::from("{ ");
            for (index, ty) in many.iter().enumerate() {
                if index > 0 {
                    out.push_str(", ");
                }
                out.push_str(ty_text(program, *ty)?);
            }
            out.push_str(" }");
            Ok(out)
        }
    }
}

/// The LLVM type of what a C type takes or gives back. C's `int` is an `i32`
/// on both first targets; a struct by value is M6.B1.
pub fn ctype_text(program: &Program, ctype: CType) -> Result<&'static str, EmitError> {
    match ctype {
        CType::Leaf(ty) => ty_text(program, ty),
        CType::Int => Ok("i32"),
        // This is the seam of M6.B1: a struct by value needs the C ABI of the
        // target, which that package builds.
        CType::Struct(_) => Err(EmitError::NotBuiltYet(STRUCT_ACROSS_C)),
    }
}

/// The text `emit` gives back for a `callsymbol` M6.B1 owns.
pub const STRUCT_ACROSS_C: &str = "a `callsymbol` that takes or gives back a struct";

/// One `declare` line for a C function: what it gives back, its name and what
/// it takes. C's `int` result is not `noundef`, because the sign extension
/// that follows is what makes the `i64`.
pub fn symbol_declaration(program: &Program, symbol: &Symbol) -> Result<String, EmitError> {
    let mut out = String::from("declare ");
    match symbol.result {
        None => out.push_str("void"),
        Some(CType::Int) => out.push_str("i32"),
        Some(ctype) => {
            let _ = write!(out, "noundef {}", ctype_text(program, ctype)?);
        }
    }
    let _ = write!(out, " @{}(", symbol.name);
    for (index, ctype) in symbol.params.iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{} noundef", ctype_text(program, *ctype)?);
    }
    out.push(')');
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rir::{CtorDef, VariantId};

    /// A program with `Dec` of two constructors, `Colour` of three, and
    /// `OptionI64` whose first constructor holds a word.
    fn program() -> Program {
        let mut program = Program::new();
        let bare = |name: &str| CtorDef {
            name: name.to_string(),
            fields: Vec::new(),
        };
        program.variants = vec![
            VariantDef {
                name: "Dec".to_string(),
                ctors: vec![bare("yes"), bare("no")],
            },
            VariantDef {
                name: "Colour".to_string(),
                ctors: vec![bare("red"), bare("green"), bare("blue")],
            },
            VariantDef {
                name: "OptionI64".to_string(),
                ctors: vec![
                    CtorDef {
                        name: "some".to_string(),
                        fields: vec![Ty::I64],
                    },
                    bare("none"),
                ],
            },
        ];
        program
    }

    #[test]
    fn a_variant_without_a_field_is_a_bit_or_a_word() {
        let program = program();
        assert_eq!(ty_text(&program, Ty::Variant(VariantId::new(0))), Ok("i1"));
        assert_eq!(ty_text(&program, Ty::Variant(VariantId::new(1))), Ok("i64"));
    }

    #[test]
    fn a_variant_with_a_field_waits_for_the_next_package() {
        let program = program();
        assert_eq!(
            ty_text(&program, Ty::Variant(VariantId::new(2))),
            Err(EmitError::NotBuiltYet(VARIANT_WITH_A_FIELD))
        );
    }

    #[test]
    fn a_variant_no_definition_has_is_broken() {
        let program = program();
        assert!(matches!(
            ty_text(&program, Ty::Variant(VariantId::new(9))),
            Err(EmitError::Broken(_))
        ));
    }

    #[test]
    fn an_address_and_a_code_address_are_one_llvm_type() {
        let program = Program::new();
        assert_eq!(ty_text(&program, Ty::Ptr), Ok("ptr"));
        assert_eq!(ty_text(&program, Ty::Code), Ok("ptr"));
        assert_eq!(ty_text(&program, Ty::I64), Ok("i64"));
    }

    #[test]
    fn no_result_is_void_one_is_bare_and_more_are_a_literal_struct() {
        let program = Program::new();
        assert_eq!(results_text(&program, &[]).as_deref(), Ok("void"));
        assert_eq!(results_text(&program, &[Ty::I64]).as_deref(), Ok("i64"));
        assert_eq!(
            results_text(&program, &[Ty::I64, Ty::Ptr, Ty::Code]).as_deref(),
            Ok("{ i64, ptr, ptr }")
        );
    }

    #[test]
    fn a_declaration_says_what_a_c_function_takes_and_gives_back() {
        let program = program();
        let putchar = Symbol {
            name: "putchar".to_string(),
            params: vec![CType::Int],
            result: Some(CType::Int),
        };
        assert_eq!(
            symbol_declaration(&program, &putchar).as_deref(),
            Ok("declare i32 @putchar(i32 noundef)")
        );
        let malloc = Symbol {
            name: "malloc".to_string(),
            params: vec![CType::Leaf(Ty::I64)],
            result: Some(CType::Leaf(Ty::Ptr)),
        };
        assert_eq!(
            symbol_declaration(&program, &malloc).as_deref(),
            Ok("declare noundef ptr @malloc(i64 noundef)")
        );
        let exit = Symbol {
            name: "exit".to_string(),
            params: vec![CType::Int],
            result: None,
        };
        assert_eq!(
            symbol_declaration(&program, &exit).as_deref(),
            Ok("declare void @exit(i32 noundef)")
        );
    }
}
