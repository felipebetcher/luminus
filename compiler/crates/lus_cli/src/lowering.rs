//! Why the kernel or the lowering refused a checked program, as diagnostics.
//!
//! Both answer with data: the lowering with a code of `lang.md` section 8,
//! the origins and the terms, the kernel with the origin, the global and the
//! reason. Only the elaboration knows the places and the names, so the text
//! of each error is made here.

use lus_backend::lower::{LowerError, NoLayout};
use lus_backend::rir::{CType, Ty};
use lus_core::ids::{GlobalId, Origin, TermId};
use lus_diag::codes::{self, Code};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{FileId, Loc, Span};
use lus_elab::items::ItemRef;
use lus_elab::{Elaboration, Session};
use lus_kernel::{Refusal, Why};

/// What a refusal of the kernel tells the reader to do: the program is not
/// wrong, the compiler is (`lang.md` section 8, LUS7001).
pub(crate) const KERNEL_NOTE: &str =
    "this is a bug in the compiler: the file that shows it is worth reporting";

/// LUS7001 for one refusal of the kernel: at the term the kernel stopped at,
/// with the definition, the reason in one sentence, and the note that asks
/// for the file. A refusal that names no place stands at the definition.
pub(crate) fn kernel_refusal(
    session: &Session,
    run: &Elaboration,
    global_name: &dyn Fn(GlobalId) -> String,
    refusal: &Refusal,
) -> Diagnostic {
    let definition = definition_loc(session, run, refusal.global);
    let at = if refusal.origin.is_checker() {
        definition
    } else {
        run.ctx().loc(refusal.origin)
    };
    let made = Diagnostic::new(
        codes::KERNEL_REFUSES_A_DEFINITION,
        at,
        refusal.why.to_string(),
    )
    .with_data("definition", Data::str(global_name(refusal.global)));
    let made = match refusal.why {
        Why::Coverage(ctor) => made.with_data("constructor", Data::str(ctor_name(run, ctor))),
        Why::Positivity { ctor, field } => made
            .with_data("constructor", Data::str(ctor_name(run, ctor)))
            .with_data("field", Data::str(field.to_string())),
        Why::Ending(entry) => made.with_data("entry", Data::str(global_name(entry))),
        _ => made,
    };
    made.with_note(definition, KERNEL_NOTE)
}

/// Where the definition a global belongs to writes its name. A global with no
/// item of its own, such as a `type` declared inside a definition, belongs
/// to the definition its type was written in.
fn definition_loc(session: &Session, run: &Elaboration, global: GlobalId) -> Loc {
    item_of(run, global)
        .and_then(|item| item_name_loc(session, item))
        .unwrap_or_else(|| run.ctx().definition_loc())
}

/// The item a global belongs to: its own, or the one of the definition its
/// type was written in.
pub(crate) fn item_of(run: &Elaboration, global: GlobalId) -> Option<ItemRef> {
    if let Some(item) = run.ctx().item_of_global(global) {
        return Some(item);
    }
    let cx = run.ctx().cx();
    let ty = cx.signature().global(global)?.ty;
    let origin = cx.store().origin(ty)?;
    run.ctx()
        .definition_of_origin(origin)
        .map(|definition| definition.item)
}

/// Where an item writes its name.
fn item_name_loc(session: &Session, item: ItemRef) -> Option<Loc> {
    let file = session.module(item.module)?.file;
    let found = session.items(item.module).get(item.index as usize)?;
    Some(Loc::new(file, found.name.span))
}

/// The name of a constructor, as the source wrote it.
fn ctor_name(run: &Elaboration, ctor: lus_core::ids::CtorId) -> String {
    run.ctx()
        .cx()
        .signature()
        .ctor(ctor)
        .map_or_else(|| "_".to_string(), |decl| run.ctx().text_of(decl.name))
}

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
            building_text,
            asked_text,
            ..
        } => Diagnostic::new(
            code,
            at(*call),
            format!("`{building_text}` calls `{asked_text}`"),
        )
        .with_data("building", Data::str(building_text.clone()))
        .with_data("asked", Data::str(asked_text.clone())),
        LowerError::GrowingChain {
            call,
            first_text,
            asked_text,
            ..
        } => Diagnostic::new(
            code,
            at(*call),
            "the chain of instances grows past the depth monomorphization allows",
        )
        .with_data("first", Data::str(first_text.clone()))
        .with_data("asked", Data::str(asked_text.clone())),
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
        LowerError::WrongMain {
            origin, found_text, ..
        } => Diagnostic::new(code, at(*origin), "")
            .with_data("type", Data::str(found_text.clone()))
            .with_data("expected", Data::str(MAIN_TYPE)),
        LowerError::CapturesStored {
            origin,
            captures,
            names,
            place,
        } => {
            let listed: Vec<String> = names.iter().map(|name| format!("`{name}`")).collect();
            let made = Diagnostic::new(
                code,
                at(*origin),
                format!(
                    "this lambda captures {} at runtime, and it is put where a function \
                     is a code address: only a named function or a lambda with no runtime \
                     capture may go there",
                    listed.join(", ")
                ),
            )
            .with_data(
                "captures",
                Data::List(names.iter().map(|name| Data::str(name.clone())).collect()),
            )
            .with_note(
                at(*place),
                "it is put here: a field, a result, the value of a `match` or a state of a `loop`",
            );
            captures
                .iter()
                .zip(names.iter())
                .fold(made, |made, (bound, name)| {
                    made.with_note(at(*bound), format!("`{name}` is bound here"))
                })
        }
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
    use lus_backend::rir::{LayoutId, VariantId};
    use lus_core::ids::CtorId;

    /// A type and a function over it, with the two modules every module
    /// imports left empty.
    const BIT: &str = "\
pub Bit = type { pub off; pub on; };
pub flip = function (* b: Bit) -> Bit {
    match b {
        off => on,
        on => off,
    };
};
";

    /// A directory of its own with `text` in `a.lus`.
    fn written(name: &str, text: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("lus-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (file, text) in [("prelude.lus", ""), ("machine.lus", ""), ("a.lus", text)] {
            let path = dir.join(file);
            if let Some(parent) = path.parent() {
                let _ = std::fs::create_dir_all(parent);
            }
            std::fs::write(&path, text)
                .unwrap_or_else(|error| panic!("cannot write {}: {error}", path.display()));
        }
        dir
    }

    /// The global of the top-level definition `name`.
    fn global_named(run: &Elaboration, name: &str) -> GlobalId {
        let found = run
            .definitions()
            .iter()
            .find(|defined| run.ctx().text_of(defined.name) == name)
            .map(|defined| defined.global);
        found.unwrap_or_else(|| panic!("no `{name}` among the definitions"))
    }

    #[test]
    #[ignore = "LATER: B3"]
    fn the_kernel_runs_only_on_a_run_with_no_error_and_then_on_every_global() {
        // `wrong` fails in phase 2 and `unused` is refused by the count of the
        // uses, so the run compiles nothing and the kernel says nothing
        // (`lang.md` section 8), whatever `flip` is.
        let text = format!(
            "{BIT}pub wrong = function (* b: Bit) -> Bit {{ flip; }};\n\
             pub unused = function (1 b: Bit) -> Bit {{ off; }};\n"
        );
        let dir = written("kernel-with-errors", &text);
        let session = crate::session_of(&[], &[dir.to_string_lossy().into_owned()]);
        let mut run = lus_elab::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        let codes: Vec<u16> = session
            .diagnostics()
            .iter()
            .chain(run.diagnostics())
            .chain(&passes)
            .map(|diag| diag.code.0)
            .collect();
        assert_eq!(codes, [2001, 4001]);
        assert!(crate::kernel(&session, &run, &passes).is_empty());
        let _ = std::fs::remove_dir_all(&dir);

        // With no error, every global of the run goes to the kernel, which
        // accepts them.
        let text = format!("{BIT}pub twice = function (* b: Bit) -> Bit {{ flip(flip(b)); }};\n");
        let dir = written("kernel-clean", &text);
        let session = crate::session_of(&[], &[dir.to_string_lossy().into_owned()]);
        let mut run = lus_elab::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
        assert!(passes.is_empty(), "{passes:?}");
        let globals = crate::kernel_globals(&run);
        for name in ["flip", "twice"] {
            assert!(globals.contains(&global_named(&run, name)), "{name}");
        }
        assert!(crate::kernel(&session, &run, &passes).is_empty());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    #[ignore = "LATER: B3"]
    fn a_refusal_of_the_kernel_names_the_definition_and_asks_for_the_file() {
        let dir = written("kernel-refusal", BIT);
        let session = crate::session_of(&[], &[dir.to_string_lossy().into_owned()]);
        let mut run = lus_elab::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        assert!(run.diagnostics().is_empty() && passes.is_empty());
        let flip = global_named(&run, "flip");
        let names = crate::build::qualified_names(&session, &run);
        let refusal = Refusal {
            origin: Origin::CHECKER,
            global: flip,
            why: Why::Marks,
        };
        let made = kernel_refusal(&session, &run, &names, &refusal);
        assert_eq!(made.code, codes::KERNEL_REFUSES_A_DEFINITION);
        assert_eq!(made.message, Why::Marks.to_string());
        assert_eq!(made.data, vec![("definition", Data::str(names(flip)))]);
        // A refusal with no place of its own stands at the name of the
        // definition, and so does the note.
        let text = session.sources.text(made.loc.file);
        assert_eq!(text.get(made.loc.span.range()), Some("flip"));
        assert_eq!(made.notes.len(), 1);
        assert_eq!(made.notes[0].loc, made.loc);
        assert_eq!(made.notes[0].message, KERNEL_NOTE);

        let signature = run.ctx().cx().signature();
        let Some(off) = (0..signature.ctor_count()).map(CtorId::new).find(|id| {
            signature
                .ctor(*id)
                .is_some_and(|decl| run.ctx().text_of(decl.name) == "off")
        }) else {
            panic!("no constructor `off`");
        };
        let refusal = Refusal {
            why: Why::Coverage(off),
            ..refusal
        };
        let made = kernel_refusal(&session, &run, &names, &refusal);
        assert_eq!(made.data.get(1), Some(&("constructor", Data::str("off"))));
        let _ = std::fs::remove_dir_all(&dir);
    }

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
}
