//! Facts as LLVM attributes, and `--no-attributes`.
//!
//! What a proof gave about a function and its parameters (`FunctionFacts` and
//! `ParamFacts`, see [`crate::rir`]) is written on the DEFINITION of the
//! function and nowhere else. A call site carries none: every function is
//! `internal`, so LLVM reads the callee.
//!
//! | Fact | Attribute | Where |
//! |---|---|---|
//! | `noalias` | `noalias` | the parameter |
//! | `readonly` | `readonly` | the parameter |
//! | `nonnull` | `nonnull` | the parameter |
//! | `dereferenceable` = n > 0 | `dereferenceable(n)` | the parameter |
//! | `total` | `mustprogress willreturn` | the function, before `nounwind` |
//! | `inline` = `Always` | `alwaysinline` | the function, before `nounwind` |
//! | `inline` = `Never` | `noinline` | the function, before `nounwind` |
//! | `cold` | `cold` | the function, before `nounwind` |
//! | `nonnull_result` | `nonnull` | what the function gives back in a register |
//! | `power_of_two` | `llvm.assume(ctpop(x) == 1)` | the first lines of the entry block |
//! | an `assume` of a value | `llvm.assume(ctpop(x) == 1)`, and `llvm.assume(i1 true)` with the bundles `"nonnull"` and `"dereferenceable"` | where the `assume` stands |
//!
//! The order is fixed: `noundef` first, then the rows above in that order.
//! A power of two is no attribute: LLVM has none for it, and reads it from
//! an assume (`ValueTracking`'s `isKnownToBeAPowerOfTwo`).
//!
//! [`proof_facts_written`] is the one place the whole emitter reads
//! [`EmitOptions::facts`]. `--no-attributes` turns every fact a proof gave off
//! at once, and what is left is the differential test that finds a wrong fact.
//! `inline`, `noinline` and `cold` come from the attributes of the source and
//! not from a proof, so they are written either way (`lang.md` 5).

use std::fmt::Write as _;

use crate::llvm::ty::{VariantKind, variant_def, variant_kind};
use crate::llvm::{EmitError, EmitOptions};
use crate::rir::{Function, Inlining, ParamFacts, Program, Ty};

/// True when a fact a proof gave is written into the LLVM IR.
///
/// This is the one place `EmitOptions::facts` is read. `nuw`, `inbounds`, the
/// attributes of this module and an `unreachable` with no `llvm.trap` before
/// it all hang on it, so `--no-attributes` takes them away together.
pub fn proof_facts_written(options: EmitOptions) -> bool {
    options.facts
}

/// The first parameter of a function that writes its results to an address:
/// its type, its attributes and its name.
///
/// These hold with the facts on and off. They are facts of the construction
/// and not of a proof: the address is a fresh `alloca` of the caller, or the
/// caller's own `%ret` passed on, so it is there and nothing else points at
/// it.
pub fn result_address(name: &str) -> String {
    format!("ptr noundef nonnull noalias {name}")
}

/// What is written after the `noundef` of each parameter of a function, in the
/// order the parameters come. An entry is empty or starts with a space.
///
/// A parameter that carries a fact and is not an address is a broken program,
/// and so is one that is a variant with fields: that one is several LLVM
/// parameters, and a fact of the RIR belongs to a parameter and not to a
/// scalar. The check holds with the facts on and off, so `--no-attributes`
/// refuses the very same programs.
pub fn parameter_attributes(
    program: &Program,
    function: &Function,
    options: EmitOptions,
) -> Result<Vec<String>, EmitError> {
    let params = function.params();
    let facts = &function.facts.params;
    // A2: the facts are empty when no parameter has one, and one entry for
    // each parameter when any has.
    if !facts.is_empty() && facts.len() != params.len() {
        return Err(EmitError::Broken(format!(
            "the function `{}` takes {} parameters and its facts have {} entries",
            function.name,
            params.len(),
            facts.len()
        )));
    }
    let mut found = Vec::with_capacity(params.len());
    for (index, (_, ty)) in params.iter().enumerate() {
        let fact = match facts.get(index) {
            Some(fact) => *fact,
            None => ParamFacts::default(),
        };
        if !fact.of_address() {
            found.push(String::new());
            continue;
        }
        carries_facts(program, function, index, *ty)?;
        if !proof_facts_written(options) {
            found.push(String::new());
            continue;
        }
        found.push(attributes_of(&fact));
    }
    Ok(found)
}

/// What is written after the parameter list of a function and before its
/// `nounwind`. It is empty or starts with a space. What the attributes of the
/// source ask is written with the facts off too: it is no fact a proof gave
/// (`lang.md` 5).
pub fn function_attributes(function: &Function, options: EmitOptions) -> String {
    let mut out = String::new();
    if function.facts.total && proof_facts_written(options) {
        out.push_str(" mustprogress willreturn");
    }
    match function.facts.inline {
        Inlining::Default => {}
        Inlining::Always => out.push_str(" alwaysinline"),
        Inlining::Never => out.push_str(" noinline"),
    }
    if function.facts.cold {
        out.push_str(" cold");
    }
    out
}

/// What is written after the `noundef` of what a function gives back in a
/// register: `nonnull ` when that is one address that is never null. It is
/// empty or ends with a space. The fact on what is no one address is a
/// broken program, with the facts on and off, as the verifier says.
pub fn result_attributes(
    function: &Function,
    options: EmitOptions,
) -> Result<&'static str, EmitError> {
    if !function.facts.nonnull_result {
        return Ok("");
    }
    if function.results != [Ty::Ptr] {
        return Err(EmitError::Broken(format!(
            "the function `{}` says its result is never null, and it gives back no one address",
            function.name
        )));
    }
    Ok(if proof_facts_written(options) {
        "nonnull "
    } else {
        ""
    })
}

/// The parameters a function says are powers of two, by their number, when
/// the facts are written. One that is no integer is a broken program, with
/// the facts on and off.
pub fn powers_of_two(function: &Function, options: EmitOptions) -> Result<Vec<usize>, EmitError> {
    let params = function.params();
    let mut found = Vec::new();
    for (index, fact) in function.facts.params.iter().enumerate() {
        if !fact.power_of_two {
            continue;
        }
        match params.get(index) {
            Some((_, ty)) if Ty::INTEGERS.contains(ty) => found.push(index),
            other => {
                return Err(EmitError::Broken(format!(
                    "the parameter {index} of the function `{}` is {:?} and is said to be \
                     a power of two, which only an integer may be",
                    function.name,
                    other.map(|(_, ty)| *ty)
                )));
            }
        }
    }
    if !proof_facts_written(options) {
        found.clear();
    }
    Ok(found)
}

/// The attributes of one parameter that carries facts, in the fixed order.
fn attributes_of(fact: &ParamFacts) -> String {
    let mut out = String::new();
    if fact.noalias {
        out.push_str(" noalias");
    }
    if fact.readonly {
        out.push_str(" readonly");
    }
    if fact.nonnull {
        out.push_str(" nonnull");
    }
    if fact.dereferenceable != 0 {
        let _ = write!(out, " dereferenceable({})", fact.dereferenceable);
    }
    out
}

/// Checks that a parameter may carry a fact at all. Every fact of `ParamFacts`
/// is about an address, and the verifier refuses the rest (`FactOnALeaf`); the
/// emitter says so too instead of writing an attribute LLVM reads another way.
fn carries_facts(
    program: &Program,
    function: &Function,
    index: usize,
    ty: Ty,
) -> Result<(), EmitError> {
    if ty == Ty::Ptr {
        return Ok(());
    }
    if let Ty::Variant(id) = ty
        && variant_kind(variant_def(program, id)?) == VariantKind::Fields
    {
        return Err(EmitError::Broken(format!(
            "the parameter {index} of the function `{}` is a variant with fields, \
             which is several LLVM parameters and carries no fact",
            function.name
        )));
    }
    Err(EmitError::Broken(format!(
        "the parameter {index} of the function `{}` is {ty:?} and carries a fact \
         only an address may carry",
        function.name
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rir::{Block, CtorDef, End, FunctionFacts, ValueId, VariantDef, VariantId};

    /// A program with `OptionI64`, whose first constructor holds a word.
    fn program() -> Program {
        let mut program = Program::new();
        program.variants = vec![VariantDef {
            name: "OptionI64".to_string(),
            ctors: vec![
                CtorDef {
                    name: "some".to_string(),
                    fields: vec![Ty::I64],
                    memory: None,
                },
                CtorDef {
                    name: "none".to_string(),
                    fields: Vec::new(),
                    memory: None,
                },
            ],
            untagged: false,
            tagged: None,
        }];
        program
    }

    /// A function that takes `params` and gives back nothing, with `facts`.
    fn function(params: Vec<Ty>, facts: FunctionFacts) -> Function {
        let params = params
            .into_iter()
            .enumerate()
            .map(|(index, ty)| (ValueId::new(as_number(index)), ty))
            .collect();
        Function {
            name: "reads".to_string(),
            results: Vec::new(),
            blocks: vec![Block {
                params,
                insts: Vec::new(),
                end: End::Return(Vec::new()),
            }],
            cycle: None,
            facts,
        }
    }

    /// An index as the number of a value.
    fn as_number(index: usize) -> u32 {
        u32::try_from(index).unwrap_or(u32::MAX)
    }

    /// Every fact a parameter can carry.
    fn every_fact() -> ParamFacts {
        ParamFacts {
            noalias: true,
            readonly: true,
            nonnull: true,
            dereferenceable: 16,
            power_of_two: false,
        }
    }

    #[test]
    fn the_attributes_of_a_parameter_come_in_the_order_of_the_table() {
        let function = function(
            vec![Ty::Ptr],
            FunctionFacts {
                total: false,
                params: vec![every_fact()],
                nonnull_result: false,
                ..FunctionFacts::default()
            },
        );
        assert_eq!(
            parameter_attributes(&program(), &function, EmitOptions { facts: true }),
            Ok(vec![
                " noalias readonly nonnull dereferenceable(16)".to_string()
            ])
        );
    }

    #[test]
    fn a_parameter_with_no_fact_carries_nothing() {
        let some = ParamFacts {
            readonly: true,
            ..ParamFacts::default()
        };
        let function = function(
            vec![Ty::Ptr, Ty::I64, Ty::Ptr],
            FunctionFacts {
                total: false,
                params: vec![some, ParamFacts::default(), ParamFacts::default()],
                nonnull_result: false,
                ..FunctionFacts::default()
            },
        );
        assert_eq!(
            parameter_attributes(&program(), &function, EmitOptions { facts: true }),
            Ok(vec![" readonly".to_string(), String::new(), String::new()])
        );
    }

    #[test]
    fn without_the_facts_no_parameter_carries_anything() {
        let function = function(
            vec![Ty::Ptr],
            FunctionFacts {
                total: true,
                params: vec![every_fact()],
                nonnull_result: false,
                ..FunctionFacts::default()
            },
        );
        assert_eq!(
            parameter_attributes(&program(), &function, EmitOptions { facts: false }),
            Ok(vec![String::new()])
        );
        assert_eq!(
            function_attributes(&function, EmitOptions { facts: false }),
            ""
        );
        assert_eq!(
            function_attributes(&function, EmitOptions { facts: true }),
            " mustprogress willreturn"
        );
    }

    #[test]
    fn the_attributes_of_the_source_are_written_with_the_facts_on_and_off() {
        let mut facts = FunctionFacts {
            total: true,
            inline: Inlining::Always,
            cold: true,
            ..FunctionFacts::default()
        };
        let inlined = function(Vec::new(), facts.clone());
        assert_eq!(
            function_attributes(&inlined, EmitOptions { facts: true }),
            " mustprogress willreturn alwaysinline cold"
        );
        assert_eq!(
            function_attributes(&inlined, EmitOptions { facts: false }),
            " alwaysinline cold"
        );
        facts.inline = Inlining::Never;
        facts.cold = false;
        let kept_apart = function(Vec::new(), facts);
        assert_eq!(
            function_attributes(&kept_apart, EmitOptions { facts: false }),
            " noinline"
        );
    }

    #[test]
    fn a_fact_on_something_that_is_not_an_address_is_broken() {
        // With the facts on and with them off: `--no-attributes` refuses the
        // very same programs.
        for ty in [Ty::I64, Ty::Code, Ty::Variant(VariantId::new(0))] {
            let function = function(
                vec![ty],
                FunctionFacts {
                    total: false,
                    params: vec![every_fact()],
                    nonnull_result: false,
                    ..FunctionFacts::default()
                },
            );
            for facts in [true, false] {
                let found = parameter_attributes(&program(), &function, EmitOptions { facts });
                assert!(
                    matches!(&found, Err(EmitError::Broken(where_)) if where_.contains("reads")),
                    "{ty:?} with facts {facts}: {found:?}"
                );
            }
        }
    }

    #[test]
    fn a_variant_with_fields_says_why_it_carries_no_fact() {
        let function = function(
            vec![Ty::Variant(VariantId::new(0))],
            FunctionFacts {
                total: false,
                params: vec![every_fact()],
                nonnull_result: false,
                ..FunctionFacts::default()
            },
        );
        let found = parameter_attributes(&program(), &function, EmitOptions { facts: true });
        assert!(
            matches!(&found, Err(EmitError::Broken(where_))
                if where_.contains("several LLVM parameters")),
            "{found:?}"
        );
    }

    #[test]
    fn facts_of_the_wrong_length_are_broken() {
        let function = function(
            vec![Ty::Ptr, Ty::Ptr],
            FunctionFacts {
                total: false,
                params: vec![every_fact()],
                nonnull_result: false,
                ..FunctionFacts::default()
            },
        );
        let found = parameter_attributes(&program(), &function, EmitOptions { facts: true });
        assert!(
            matches!(&found, Err(EmitError::Broken(where_)) if where_.contains("2 parameters")),
            "{found:?}"
        );
    }

    #[test]
    fn the_address_a_function_writes_its_results_to_is_always_its_own() {
        assert_eq!(result_address("%ret"), "ptr noundef nonnull noalias %ret");
    }
}
