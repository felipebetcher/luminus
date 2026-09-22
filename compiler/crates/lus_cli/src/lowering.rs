//! Why the lowering refused a checked program, as diagnostics.
//!
//! The lowering answers with data: a code of `lang.md` section 8, the origins
//! and the terms. Only the elaboration knows the places and the names, so the
//! text of each error is made here.

use lus_backend::lower::{CaptureKey, ClosureKey, Instance, InstanceArg, LowerError, NoLayout};
use lus_backend::rir::{CType, Ty};
use lus_core::ids::{GlobalId, Origin, TermId};
use lus_diag::codes::{self, Code};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{FileId, Loc, Span};
use lus_elab::Elaboration;

/// The type `main` has to have (`lang.md` 5).
pub(crate) const MAIN_TYPE: &str = "function (1 world: World) -> World";

/// LUS6005 for a file that defines no `main`: it points at the start of the
/// file, since there is no definition to point at.
pub(crate) fn no_main(file: FileId) -> Diagnostic {
    Diagnostic::new(
        codes::MAIN_HAS_THE_WRONG_TYPE,
        Loc::new(file, Span::empty(0)),
        "the file has no `main`",
    )
    .with_data("expected", Data::str(MAIN_TYPE))
}

/// One error of the lowering as a reader sees it: its place, a message, what
/// its row of `lang.md` section 8 says it shows, and the other places it
/// points at. `main` is where an error with no place of its own points, and
/// `global_name` gives the qualified name of a global.
pub(crate) fn diagnostic(
    run: &Elaboration,
    main: Loc,
    global_name: &dyn Fn(GlobalId) -> String,
    error: &LowerError,
) -> Diagnostic {
    let code = Code(error.code());
    let at = |origin: Origin| place(run, origin, main);
    match error {
        LowerError::NoLayout { origin, ty, why } => {
            let made = Diagnostic::new(code, at(*origin), no_layout_message(run, global_name, why))
                .with_data("type", Data::str(term(run, *ty)));
            match why {
                NoLayout::StuckOnErased(value) => {
                    made.with_data("stuck_on", Data::str(term(run, *value)))
                }
                _ => made,
            }
        }
        LowerError::LambdaOverAFunctionValue {
            call,
            lambda,
            captured,
        } => Diagnostic::new(
            code,
            at(*call),
            "a function-typed argument of a recursive call is passed on as it is, \
             is a named function, or is a lambda that captures no function value",
        )
        .with_note(at(*lambda), "the lambda is written here")
        .with_note(
            at(*captured),
            "the function value it captures is bound here",
        ),
        LowerError::PolymorphicRecursion {
            call,
            building,
            asked,
        } => Diagnostic::new(code, at(*call), "")
            .with_data("building", Data::str(instance(global_name, building)))
            .with_data("asked", Data::str(instance(global_name, asked))),
        LowerError::GrowingChain { call, first, asked } => Diagnostic::new(
            code,
            at(*call),
            "the chain of instances grows past the depth monomorphization allows",
        )
        .with_data("first", Data::str(instance(global_name, first)))
        .with_data("asked", Data::str(instance(global_name, asked))),
        LowerError::SymbolHasTwoTypes {
            origin,
            declared,
            symbol,
            first,
            second,
        } => Diagnostic::new(code, at(*origin), format!("`{symbol}`"))
            .with_data("symbol", Data::str(symbol.clone()))
            .with_data("declared", Data::str(global_name(*declared)))
            .with_data("first", Data::str(c_signature(first)))
            .with_data("second", Data::str(c_signature(second))),
        LowerError::WrongMain { origin, found } => Diagnostic::new(code, at(*origin), "")
            .with_data("type", Data::str(term(run, *found)))
            .with_data("expected", Data::str(MAIN_TYPE)),
        LowerError::TooDeep { origin } => Diagnostic::new(
            code,
            at(*origin),
            "this definition is deeper than the compiler goes to lower it",
        ),
        LowerError::Internal { origin, what } => Diagnostic::new(
            code,
            at(*origin),
            format!("the compiler found its own data wrong: {what}"),
        )
        .with_data("what", Data::str(*what)),
    }
}

/// Where an origin points. The checker's origin names no place, so an error
/// that carries it points at `main`, where the walk of the lowering starts.
fn place(run: &Elaboration, origin: Origin, main: Loc) -> Loc {
    if origin.is_checker() {
        return main;
    }
    run.ctx().loc(origin)
}

/// A term of the core as the printer writes it. The lowering hands over the
/// term alone, without the binders it stands under, so a variable is written
/// by its number.
fn term(run: &Elaboration, term: TermId) -> String {
    run.ctx().print(term, &[])
}

/// What the message of LUS6002 says for each shape of `lang.md` 5 that has no
/// layout.
fn no_layout_message(
    run: &Elaboration,
    global_name: &dyn Fn(GlobalId) -> String,
    why: &NoLayout,
) -> String {
    match why {
        NoLayout::StuckOnErased(_) => "the type is stuck on an erased value".to_string(),
        NoLayout::TypeInAField => {
            "a runtime field's type mentions a `Type` that the same constructor or tuple binds"
                .to_string()
        }
        NoLayout::HoldsItself(id) => {
            let name = run
                .ctx()
                .cx()
                .signature()
                .type_con(*id)
                .map_or_else(|| "_".to_string(), |decl| run.ctx().text_of(decl.name));
            format!(
                "the type holds a value of `{name}` in a runtime field not behind a `Ptr`, \
                 or holds it again at a larger type"
            )
        }
        NoLayout::UnknownExtern(id) => format!(
            "the backend has no layout for the extern type `{}`: it knows `u64`, `Ptr` and `Str`",
            global_name(*id)
        ),
        NoLayout::NoSize => {
            "the type has no size, so a value of it occupies no place in memory".to_string()
        }
    }
}

/// An instance as `name(arg, ...)`: `_` for a binder the instance does not
/// depend on, the number of a type key, or the closure passed. The key of a
/// type is a number of the lowering's own table, which does not outlive it,
/// so the type itself cannot be written here.
fn instance(global_name: &dyn Fn(GlobalId) -> String, instance: &Instance) -> String {
    let name = global_name(instance.global);
    if instance.args.iter().all(|arg| *arg == InstanceArg::Plain) {
        return name;
    }
    let args: Vec<String> = instance
        .args
        .iter()
        .map(|arg| match arg {
            InstanceArg::Plain => "_".to_string(),
            InstanceArg::Type(key) => format!("type #{}", key.index()),
            InstanceArg::Closure(closure) => closure_text(closure),
        })
        .collect();
    format!("{name}({})", args.join(", "))
}

/// A closure of an instance: a code address, or a lambda and what it captures.
fn closure_text(closure: &ClosureKey) -> String {
    match closure {
        ClosureKey::Named => "a named function".to_string(),
        ClosureKey::Lambda { captures, .. } => {
            let captures: Vec<String> = captures
                .iter()
                .map(|capture| match capture {
                    CaptureKey::Type(key) => format!("type #{}", key.index()),
                    CaptureKey::Closure { key, .. } => closure_text(key),
                })
                .collect();
            format!("a lambda capturing [{}]", captures.join(", "))
        }
    }
}

/// The C type of a symbol as `(params) -> result`. A struct or a variant is
/// written by its number: the program that would name it was not made.
fn c_signature((params, result): &(Vec<CType>, Option<CType>)) -> String {
    let params: Vec<String> = params.iter().map(|ctype| c_type(*ctype)).collect();
    match result {
        Some(result) => format!("({}) -> {}", params.join(", "), c_type(*result)),
        None => format!("({})", params.join(", ")),
    }
}

/// One C type, as the text form of the runtime IR writes a leaf.
fn c_type(ctype: CType) -> String {
    match ctype {
        CType::Int => "int".to_string(),
        CType::Struct(id) => format!("struct ?{}", id.index()),
        CType::Leaf(Ty::I64) => "i64".to_string(),
        CType::Leaf(Ty::Ptr) => "ptr".to_string(),
        CType::Leaf(Ty::Code) => "code".to_string(),
        CType::Leaf(Ty::Variant(id)) => format!("variant ?{}", id.index()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_backend::lower::InstanceArg;
    use lus_backend::rir::{LayoutId, VariantId};

    #[test]
    fn a_c_signature_is_written_as_the_text_form_writes_a_symbol() {
        let first = (vec![CType::Leaf(Ty::Ptr)], Some(CType::Int));
        assert_eq!(c_signature(&first), "(ptr) -> int");
        let second = (
            vec![
                CType::Leaf(Ty::I64),
                CType::Leaf(Ty::Code),
                CType::Struct(LayoutId::new(2)),
                CType::Leaf(Ty::Variant(VariantId::new(1))),
            ],
            None,
        );
        assert_eq!(c_signature(&second), "(i64, code, struct ?2, variant ?1)");
    }

    #[test]
    fn an_instance_that_fixes_nothing_is_its_name() {
        let name = |_: GlobalId| "vec.new".to_string();
        let plain = Instance {
            global: GlobalId::new(3),
            args: vec![InstanceArg::Plain],
        };
        assert_eq!(instance(&name, &plain), "vec.new");
        let fixed = Instance {
            global: GlobalId::new(3),
            args: vec![
                InstanceArg::Plain,
                InstanceArg::Closure(ClosureKey::Named),
                InstanceArg::Closure(ClosureKey::Lambda {
                    term: TermId::new(0),
                    origin: Origin(1),
                    captures: vec![CaptureKey::Closure {
                        key: ClosureKey::Named,
                        origin: Origin(2),
                    }],
                }),
            ],
        };
        assert_eq!(
            instance(&name, &fixed),
            "vec.new(_, a named function, a lambda capturing [a named function])"
        );
    }
}
