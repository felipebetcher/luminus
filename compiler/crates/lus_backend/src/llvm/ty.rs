//! The LLVM scalars of each runtime type, and how a variant is held in
//! registers.

use std::fmt::Write as _;

use crate::abi::{
    AbiError, Crossings, Pass, crossings, sret_parameter, struct_parameters, struct_result,
};
use crate::layout::Layouts;
use crate::llvm::EmitError;
use crate::llvm::variant::{
    ADDRESS, BIT, BYTE, DOUBLE, FLOAT, HALF, OCTET, SHORT, WORD, integer_kind, slots_of,
    vector_kind,
};
use crate::rir::verify::holds_code;
use crate::rir::{CType, Function, Program, Symbol, Ty, VariantDef, VariantId};

/// The name of the address a function of a cycle writes its results to. No
/// value of the RIR is called this: a value is `%vN` and a temporary `%t.N`.
pub const RESULT_ADDRESS: &str = "%ret";

/// How many LLVM scalars still fit the registers a result comes back in. Two
/// `tailcc` functions that `musttail` each other and give back a literal
/// struct stop building at four scalars on `x86_64-unknown-linux-gnu` and at
/// nine on `arm64-apple-macosx`, because LLVM then returns the struct through
/// memory of its own and `musttail` refuses that. Three holds on both.
pub const SCALARS_IN_REGISTERS: usize = 3;

/// How a variant is held in registers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VariantKind {
    /// Two constructors and no field: an `i1` that holds the constructor's
    /// number.
    Bit,
    /// Three constructors or more and no field: an `i64` that holds the
    /// constructor's number.
    Word,
    /// A constructor holds a field: the tag and then the slots of
    /// [`crate::llvm::variant`].
    Fields,
    /// A niche: one `ptr`, null for the constructor that holds nothing.
    Niche,
}

/// How a variant is held in registers.
pub fn variant_kind(def: &VariantDef) -> VariantKind {
    if def.niche().is_some() {
        return VariantKind::Niche;
    }
    if def.ctors.iter().any(|ctor| !ctor.fields.is_empty()) {
        return VariantKind::Fields;
    }
    if def.ctors.len() == 2 {
        VariantKind::Bit
    } else {
        VariantKind::Word
    }
}

/// The definition of a variant, read once and checked. A variant has two
/// constructors or more: one constructor is a record, which is flattened away
/// before the RIR, and none at all has no value.
pub fn variant_def(program: &Program, id: VariantId) -> Result<&VariantDef, EmitError> {
    let def = program
        .variant(id)
        .ok_or_else(|| EmitError::Broken(format!("no variant has the id {}", id.index())))?;
    if def.ctors.len() < 2 {
        return Err(EmitError::Broken(format!(
            "the variant `{}` has {} constructors, and a variant has two or more",
            def.name,
            def.ctors.len()
        )));
    }
    Ok(def)
}

/// The LLVM scalars a value of one runtime type takes, in order. A machine
/// word, an address and a code address are one each; a variant is its tag and
/// then its slots.
pub fn scalar_types(program: &Program, ty: Ty) -> Result<Vec<&'static str>, EmitError> {
    match ty {
        Ty::I64 => Ok(vec![WORD]),
        Ty::I32 => Ok(vec![HALF]),
        Ty::I16 => Ok(vec![SHORT]),
        Ty::I8 => Ok(vec![OCTET]),
        Ty::F32 => Ok(vec![FLOAT]),
        Ty::F64 => Ok(vec![DOUBLE]),
        Ty::Vector(vector) => Ok(vec![vector_kind(vector)]),
        Ty::Byte => Ok(vec![BYTE]),
        Ty::Ptr | Ty::Code => Ok(vec![ADDRESS]),
        Ty::Variant(id) => Ok(slots_of(program, id)?.scalar_types()),
    }
}

/// Whether each LLVM scalar of a value of one runtime type is always defined,
/// in the order of [`scalar_types`]. A slot of a variant is when every
/// constructor puts a scalar there that is itself always defined: a slot that
/// some constructor leaves alone holds `poison`, as its bytes in memory are
/// padding (`lang.md` 5), and so does a slot that holds a slot of a variant
/// held in a field, where that variant is of a constructor that leaves it
/// alone. The depth is that of the variants held, which [`slots_of`] bounds.
pub fn scalars_defined(program: &Program, ty: Ty) -> Result<Vec<bool>, EmitError> {
    let Ty::Variant(id) = ty else {
        return Ok(vec![true]);
    };
    let slots = slots_of(program, id)?;
    if slots.niche().is_some() {
        return Ok(vec![true]);
    }
    let def = variant_def(program, id)?;
    let mut always = vec![true; slots.slots().len()];
    for (number, ctor) in def.ctors.iter().enumerate() {
        let places = slots
            .ctor(u32::try_from(number).unwrap_or(u32::MAX))
            .ok_or_else(|| {
                EmitError::Broken(format!("`{}` has no constructor {number}", def.name))
            })?;
        let mut taken = vec![false; always.len()];
        for (field, place) in ctor.fields.iter().zip(places) {
            for (slot, defined) in place.iter().zip(scalars_defined(program, *field)?) {
                if let Some(seen) = taken.get_mut(*slot) {
                    *seen = true;
                }
                if !defined && let Some(holds) = always.get_mut(*slot) {
                    *holds = false;
                }
            }
        }
        for (holds, seen) in always.iter_mut().zip(taken) {
            *holds &= seen;
        }
    }
    let mut out = Vec::with_capacity(always.len() + 1);
    out.push(true);
    out.extend(always);
    Ok(out)
}

/// True when every scalar of a whole list of results is always defined, so
/// that the result may be said `noundef`.
pub fn results_defined(program: &Program, results: &[Ty]) -> Result<bool, EmitError> {
    for ty in results {
        if scalars_defined(program, *ty)?.contains(&false) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The one LLVM type of a runtime type. A variant that holds a field is a list
/// of scalars and has none, so asking for it is a mistake of the emitter and
/// not of the program; it says so and does not panic.
pub fn ty_text(program: &Program, ty: Ty) -> Result<&'static str, EmitError> {
    match scalar_types(program, ty)?.as_slice() {
        [only] => Ok(only),
        many => Err(EmitError::Broken(format!(
            "the type {ty:?} takes {} LLVM scalars and not one",
            many.len()
        ))),
    }
}

/// How many LLVM scalars one value of a type takes.
pub fn scalars_of(program: &Program, ty: Ty) -> Result<usize, EmitError> {
    Ok(scalar_types(program, ty)?.len())
}

/// The LLVM scalars a whole list of results takes, in order.
pub fn result_types(program: &Program, results: &[Ty]) -> Result<Vec<&'static str>, EmitError> {
    let mut found = Vec::with_capacity(results.len());
    for ty in results {
        found.extend(scalar_types(program, *ty)?);
    }
    Ok(found)
}

/// How many LLVM scalars a whole list of results takes.
pub fn result_scalars(program: &Program, results: &[Ty]) -> Result<usize, EmitError> {
    Ok(result_types(program, results)?.len())
}

/// True when a function writes its results to an address it is given instead
/// of giving them back in registers.
///
/// Only a function of a `cycle` does. Its `TailCall` is a `musttail`, and
/// `musttail` refuses a call whose result LLVM returns through memory of its
/// own, which is what LLVM does once the literal struct outgrows the return
/// registers ([`SCALARS_IN_REGISTERS`]). So such a cycle takes the address of
/// the place its results go as its first parameter and passes it along. A
/// function outside a cycle gives back its struct however large it is.
pub fn returns_through_memory(program: &Program, function: &Function) -> Result<bool, EmitError> {
    if function.cycle.is_none() {
        return Ok(false);
    }
    Ok(result_scalars(program, &function.results)? > SCALARS_IN_REGISTERS)
}

/// The LLVM type a list of results comes back as: `void` for no scalar, the
/// scalar itself for one, a literal struct for more. One result that is a
/// variant of several scalars is a struct like any other.
pub fn results_text(program: &Program, results: &[Ty]) -> Result<String, EmitError> {
    match result_types(program, results)?.as_slice() {
        [] => Ok("void".to_string()),
        [only] => Ok((*only).to_string()),
        many => {
            let mut out = String::from("{ ");
            for (index, kind) in many.iter().enumerate() {
                if index > 0 {
                    out.push_str(", ");
                }
                out.push_str(kind);
            }
            out.push_str(" }");
            Ok(out)
        }
    }
}

/// The one LLVM type of a C type that crosses on its own. C's `int` is an
/// `i32` on both first targets, and a variant with no field is a word, which
/// the call site extends on the way out and truncates on the way in.
///
/// A struct and a variant with fields cross as the words of
/// [`crate::abi`] and have no one type, so asking for one is a mistake of the
/// emitter and not of the program; it says so and does not panic.
pub fn ctype_text(program: &Program, ctype: CType) -> Result<&'static str, EmitError> {
    let aggregate = |what: &str| {
        Err(EmitError::Broken(format!(
            "a {what} crosses to C in words and has no one LLVM type"
        )))
    };
    match ctype {
        CType::Leaf(Ty::Variant(id)) => match variant_kind(variant_def(program, id)?) {
            VariantKind::Bit | VariantKind::Word => Ok(WORD),
            VariantKind::Niche => Ok(ADDRESS),
            VariantKind::Fields => aggregate("variant with fields"),
        },
        // A byte crosses as the `unsigned char` it is to C, a number.
        CType::Leaf(Ty::Byte) => Ok(OCTET),
        CType::Leaf(ty) => ty_text(program, ty),
        CType::Signed(ty) => integer_kind(ty).ok_or_else(|| {
            EmitError::Broken(format!(
                "a signed integer of C is of the type {ty:?}, which is no integer"
            ))
        }),
        CType::ConstPtr => Ok(ADDRESS),
        CType::Int => Ok("i32"),
        CType::Struct(_) => aggregate("struct"),
    }
}

/// How the C ABI extends a leaf that crosses on its own to a register: an
/// integer of 8 or of 16 bits by its sign, and a byte as the `unsigned char`
/// it is. A wider one, and anything else, is not extended.
pub fn ctype_extension(ctype: CType) -> &'static str {
    match ctype {
        CType::Leaf(Ty::I8 | Ty::I16 | Ty::Byte) => "zeroext",
        CType::Signed(Ty::I8 | Ty::I16) => "signext",
        _ => "",
    }
}

/// True when a C type is a variant of two constructors that hold nothing,
/// which crosses as a word and is an `i1` on this side.
pub fn ctype_is_a_bit(program: &Program, ctype: CType) -> Result<bool, EmitError> {
    match ctype {
        CType::Leaf(Ty::Variant(id)) => {
            Ok(variant_kind(variant_def(program, id)?) == VariantKind::Bit)
        }
        _ => Ok(false),
    }
}

/// A code address may not cross into C. Every function of the program is
/// `fastcc` or `tailcc`, and C would call one with its own convention, so a
/// `code` leaf in a parameter or a result, on its own or inside a struct, is a
/// broken program. The verifier refuses it; the emitter says so too.
pub fn no_code_across_c(program: &Program, symbol: &Symbol) -> Result<(), EmitError> {
    let broken = |where_: &str| {
        EmitError::Broken(format!(
            "the {where_} of the C symbol `{}` holds a code address, which cannot cross into C",
            symbol.name
        ))
    };
    if symbol
        .result
        .is_some_and(|ctype| holds_code(program, ctype))
    {
        return Err(broken("result"));
    }
    if symbol
        .params
        .iter()
        .any(|ctype| holds_code(program, *ctype))
    {
        return Err(broken("parameters"));
    }
    Ok(())
}

/// What a C symbol the emitter cannot classify says, with the symbol's name.
pub fn abi_broken(symbol: &Symbol, error: &AbiError) -> EmitError {
    EmitError::Broken(format!(
        "the C symbol `{}` cannot cross: {error}",
        symbol.name
    ))
}

/// How every parameter and the result of a C symbol cross on this target.
pub fn symbol_crossings(
    program: &Program,
    layouts: &Layouts,
    symbol: &Symbol,
) -> Result<Crossings, EmitError> {
    crossings(program, layouts, layouts.target(), symbol)
        .map_err(|error| abi_broken(symbol, &error))
}

/// One `declare` line for a C function: what it gives back, its name and what
/// it takes, as the C ABI of the target writes them ([`crate::abi`]).
///
/// No result of a C function is `noundef`: that would be a claim about foreign
/// code and not a fact of the construction, so the emitter freezes the value
/// at the call site instead.
pub fn symbol_declaration(
    program: &Program,
    layouts: &Layouts,
    symbol: &Symbol,
) -> Result<String, EmitError> {
    no_code_across_c(program, symbol)?;
    let target = layouts.target();
    let found = symbol_crossings(program, layouts, symbol)?;
    let mut list: Vec<String> = Vec::new();
    let mut ret = "void".to_string();
    match (symbol.result, found.abi.result, &found.result) {
        (Some(ctype), Some(Pass::Direct), _) => {
            ret = match ctype_extension(ctype) {
                "" => ctype_text(program, ctype)?.to_string(),
                extension => format!("{extension} {}", ctype_text(program, ctype)?),
            };
        }
        (Some(_), Some(pass), Some(result)) => match struct_result(target, pass, result) {
            Some(text) => ret = text,
            // A result that comes back through memory is the first argument,
            // and the function itself is `void`.
            None => list.push(sret_parameter(result.size, result.align)),
        },
        _ => {}
    }
    for ((ctype, pass), crossing) in symbol
        .params
        .iter()
        .zip(&found.abi.params)
        .zip(&found.params)
    {
        if *pass == Pass::Direct {
            list.push(direct_parameter(program, *ctype)?);
        } else {
            list.extend(struct_parameters(target, *pass, crossing));
        }
    }
    if symbol.variadic {
        list.push("...".to_string());
    }
    let mut out = String::from("declare ");
    let _ = write!(out, "{ret} @{}({})", symbol.name, list.join(", "));
    Ok(out)
}

/// A parameter that crosses on its own, with its attributes and without its
/// value: its type, `noundef`, and how the C ABI extends it.
pub fn direct_parameter(program: &Program, ctype: CType) -> Result<String, EmitError> {
    let ty = ctype_text(program, ctype)?;
    Ok(match ctype_extension(ctype) {
        "" => format!("{ty} noundef"),
        extension => format!("{ty} noundef {extension}"),
    })
}

/// The tag of a variant, as LLVM holds it. It is the one scalar of a variant
/// with no field, and the first of one with fields.
///
/// Beside fields the tag is a word, as it is in memory (`lang.md` 5), even
/// for two constructors. An `i1` there is a condition to LLVM: where each
/// constructor is made on one side of a compare, LLVM takes the compare for
/// the tag, and a loop that gives such a value computes it on every turn.
/// A word tag is set once, where the value is made.
pub fn tag_text(def: &VariantDef) -> &'static str {
    if variant_kind(def) == VariantKind::Bit {
        BIT
    } else {
        WORD
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::Target;
    use crate::rir::{CtorDef, VariantId};

    /// The layouts of a program on the Apple target, or the test fails.
    fn layouts(program: &Program) -> Layouts {
        match Layouts::new(program, Target::Arm64Apple) {
            Ok(found) => found,
            Err(error) => panic!("the program has no layout: {error}"),
        }
    }

    /// The `declare` line of a symbol on the Apple target.
    fn declared(program: &Program, symbol: &Symbol) -> Result<String, EmitError> {
        symbol_declaration(program, &layouts(program), symbol)
    }

    /// A program with `Decision` of two constructors, `Colour` of three, and
    /// `OptionI64` whose first constructor holds a word.
    fn program() -> Program {
        let mut program = Program::new();
        let bare = |name: &str| CtorDef {
            name: name.to_string(),
            fields: Vec::new(),
            memory: None,
        };
        program.variants = vec![
            VariantDef {
                name: "Decision".to_string(),
                ctors: vec![bare("yes"), bare("no")],
                untagged: false,
                tagged: None,
            },
            VariantDef {
                name: "Colour".to_string(),
                ctors: vec![bare("red"), bare("green"), bare("blue")],
                untagged: false,
                tagged: None,
            },
            VariantDef {
                name: "OptionI64".to_string(),
                ctors: vec![
                    CtorDef {
                        name: "some".to_string(),
                        fields: vec![Ty::I64],
                        memory: None,
                    },
                    bare("none"),
                ],
                untagged: false,
                tagged: None,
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
    fn a_variant_with_a_field_is_a_list_of_scalars_and_not_one_type() {
        let program = program();
        assert_eq!(
            scalar_types(&program, Ty::Variant(VariantId::new(2))),
            Ok(vec!["i64", "i64"])
        );
        assert_eq!(scalars_of(&program, Ty::Variant(VariantId::new(2))), Ok(2));
        assert!(matches!(
            ty_text(&program, Ty::Variant(VariantId::new(2))),
            Err(EmitError::Broken(_))
        ));
    }

    #[test]
    fn a_slot_a_constructor_leaves_alone_is_not_said_defined() {
        let mut program = program();
        assert_eq!(
            scalars_defined(&program, Ty::Variant(VariantId::new(2))),
            Ok(vec![true, false])
        );
        assert_eq!(
            scalars_defined(&program, Ty::Variant(VariantId::new(1))),
            Ok(vec![true])
        );
        assert_eq!(scalars_defined(&program, Ty::I64), Ok(vec![true]));
        assert_eq!(
            results_defined(&program, &[Ty::I64, Ty::Variant(VariantId::new(1))]),
            Ok(true)
        );
        assert_eq!(
            results_defined(&program, &[Ty::Variant(VariantId::new(2))]),
            Ok(false)
        );
        // A slot that every constructor uses is always defined.
        program.variants.push(VariantDef {
            name: "EitherI64".to_string(),
            ctors: ["left", "right"]
                .map(|name| CtorDef {
                    name: name.to_string(),
                    fields: vec![Ty::I64],
                    memory: None,
                })
                .to_vec(),
            untagged: false,
            tagged: None,
        });
        assert_eq!(
            scalars_defined(&program, Ty::Variant(VariantId::new(3))),
            Ok(vec![true, true])
        );
        // Both constructors put the `OptionI64` in the same slots, but its
        // number is `poison` where it is `none`.
        program.variants.push(VariantDef {
            name: "EitherOption".to_string(),
            ctors: ["left", "right"]
                .map(|name| CtorDef {
                    name: name.to_string(),
                    fields: vec![Ty::Variant(VariantId::new(2))],
                    memory: None,
                })
                .to_vec(),
            untagged: false,
            tagged: None,
        });
        assert_eq!(
            scalars_defined(&program, Ty::Variant(VariantId::new(4))),
            Ok(vec![true, true, false])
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
    fn a_variant_of_fewer_than_two_constructors_is_broken() {
        let mut program = Program::new();
        program.variants = vec![
            VariantDef {
                name: "One".to_string(),
                ctors: vec![CtorDef {
                    name: "only".to_string(),
                    fields: Vec::new(),
                    memory: None,
                }],
                untagged: false,
                tagged: None,
            },
            VariantDef {
                name: "None".to_string(),
                ctors: Vec::new(),
                untagged: false,
                tagged: None,
            },
        ];
        for index in [0, 1] {
            assert!(
                matches!(
                    ty_text(&program, Ty::Variant(VariantId::new(index))),
                    Err(EmitError::Broken(_))
                ),
                "the variant {index} came out"
            );
        }
    }

    #[test]
    fn a_cycle_gives_back_more_than_three_scalars_through_memory() {
        let program = program();
        let cycle = |results: Vec<Ty>, cycle: Option<u32>| Function {
            name: "walk".to_string(),
            results,
            blocks: Vec::new(),
            cycle,
            facts: crate::rir::FunctionFacts::default(),
        };
        for count in 0..=3 {
            let function = cycle(vec![Ty::I64; count], Some(0));
            assert_eq!(returns_through_memory(&program, &function), Ok(false));
        }
        for count in 4..=9 {
            let function = cycle(vec![Ty::I64; count], Some(0));
            assert_eq!(returns_through_memory(&program, &function), Ok(true));
        }
        // A function outside a cycle has no `musttail`, so it keeps its struct.
        let plain = cycle(vec![Ty::I64; 9], None);
        assert_eq!(returns_through_memory(&program, &plain), Ok(false));
    }

    #[test]
    fn a_variant_counts_every_scalar_it_takes() {
        // One result of two scalars stays in registers; two of them do not, and
        // the one result is a struct either way.
        let program = program();
        let option = Ty::Variant(VariantId::new(2));
        let cycle = |results: Vec<Ty>| Function {
            name: "walk".to_string(),
            results,
            blocks: Vec::new(),
            cycle: Some(0),
            facts: crate::rir::FunctionFacts::default(),
        };
        let one = cycle(vec![option]);
        assert_eq!(returns_through_memory(&program, &one), Ok(false));
        assert_eq!(
            results_text(&program, &one.results).as_deref(),
            Ok("{ i64, i64 }")
        );
        let two = cycle(vec![option, option]);
        assert_eq!(returns_through_memory(&program, &two), Ok(true));
        assert_eq!(
            results_text(&program, &two.results).as_deref(),
            Ok("{ i64, i64, i64, i64 }")
        );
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
    fn a_code_address_may_not_cross_into_c() {
        let mut program = Program::new();
        program.layouts = vec![crate::rir::StructDef {
            name: "Pair".to_string(),
            fields: vec![
                crate::rir::Lay::Leaf(Ty::I64),
                crate::rir::Lay::Leaf(Ty::Code),
            ],
        }];
        let takes = Symbol {
            name: "qsort".to_string(),
            params: vec![CType::Leaf(Ty::Ptr), CType::Leaf(Ty::Code)],
            variadic: false,
            result: None,
        };
        let gives = Symbol {
            name: "lookup".to_string(),
            params: Vec::new(),
            variadic: false,
            result: Some(CType::Leaf(Ty::Code)),
        };
        let hidden = Symbol {
            name: "pass".to_string(),
            params: vec![CType::Struct(crate::rir::LayoutId::new(0))],
            variadic: false,
            result: None,
        };
        for symbol in [&takes, &gives, &hidden] {
            assert!(
                matches!(
                    no_code_across_c(&program, symbol),
                    Err(EmitError::Broken(_))
                ),
                "`{}` came out",
                symbol.name
            );
        }
        let plain = Symbol {
            name: "puts".to_string(),
            params: vec![CType::Leaf(Ty::Ptr)],
            variadic: false,
            result: Some(CType::Int),
        };
        assert_eq!(no_code_across_c(&program, &plain), Ok(()));
    }

    #[test]
    fn a_declaration_says_what_a_c_function_takes_and_gives_back() {
        let program = program();
        let putchar = Symbol {
            name: "putchar".to_string(),
            params: vec![CType::Int],
            variadic: false,
            result: Some(CType::Int),
        };
        assert_eq!(
            declared(&program, &putchar).as_deref(),
            Ok("declare i32 @putchar(i32 noundef)")
        );
        // No result of a C function is `noundef`, whatever its type.
        let malloc = Symbol {
            name: "malloc".to_string(),
            params: vec![CType::Leaf(Ty::I64)],
            variadic: false,
            result: Some(CType::Leaf(Ty::Ptr)),
        };
        assert_eq!(
            declared(&program, &malloc).as_deref(),
            Ok("declare ptr @malloc(i64 noundef)")
        );
        let exit = Symbol {
            name: "exit".to_string(),
            params: vec![CType::Int],
            variadic: false,
            result: None,
        };
        assert_eq!(
            declared(&program, &exit).as_deref(),
            Ok("declare void @exit(i32 noundef)")
        );
    }

    #[test]
    fn a_variant_with_no_field_crosses_to_c_as_a_word() {
        let program = program();
        let ask = Symbol {
            name: "ask".to_string(),
            params: vec![CType::Leaf(Ty::Variant(VariantId::new(0)))],
            variadic: false,
            result: Some(CType::Leaf(Ty::Variant(VariantId::new(1)))),
        };
        assert_eq!(
            declared(&program, &ask).as_deref(),
            Ok("declare i64 @ask(i64 noundef)")
        );
        assert_eq!(
            ctype_is_a_bit(&program, CType::Leaf(Ty::Variant(VariantId::new(0)))),
            Ok(true)
        );
        assert_eq!(
            ctype_is_a_bit(&program, CType::Leaf(Ty::Variant(VariantId::new(1)))),
            Ok(false)
        );
    }

    #[test]
    fn a_variant_with_a_field_crosses_as_the_struct_of_its_tag_and_its_payload() {
        let program = program();
        let option = CType::Leaf(Ty::Variant(VariantId::new(2)));
        let give = Symbol {
            name: "give".to_string(),
            params: vec![option],
            variadic: false,
            result: Some(option),
        };
        // An Option of a word is two words, so it crosses in registers: one
        // value on arm64 and one argument for each word on x86-64.
        assert_eq!(
            symbol_declaration(&program, &layouts(&program), &give).as_deref(),
            Ok("declare [2 x i64] @give([2 x i64] noundef)")
        );
        let linux = match Layouts::new(&program, Target::X8664Linux) {
            Ok(found) => found,
            Err(error) => panic!("the program has no layout: {error}"),
        };
        assert_eq!(
            symbol_declaration(&program, &linux, &give).as_deref(),
            Ok("declare { i8, i64 } @give(i8 noundef, i64 noundef)")
        );
        // It is not one LLVM type on this side of the boundary.
        assert!(matches!(
            ctype_text(&program, option),
            Err(EmitError::Broken(_))
        ));
    }
}
