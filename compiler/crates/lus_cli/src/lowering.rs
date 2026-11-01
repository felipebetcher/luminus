//! Why the kernel or the lowering refused a checked program, as diagnostics.
//!
//! Both answer with data: the lowering with a code of `lang.md` section 8,
//! the origins and the terms, the kernel with the origin, the global and the
//! reason. Only the elaboration knows the places and the names, so the text
//! of each error is made here.

use lus_backend::lower::{ErasedUse, LowerError, NoLayout, VariadicWrong};
use lus_backend::rir::{CType, Ty};
use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Term};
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

/// What LUS9002 says of a definition the kernel could not finish.
pub(crate) const KERNEL_LIMIT: &str =
    "this definition is deeper than the kernel goes, or takes more steps than it counts";

/// LUS7001 for one refusal of the kernel: at the term the kernel stopped at,
/// with the definition, the reason in one sentence, and the note that asks
/// for the file. A refusal that names no place stands at the definition. A
/// limit the kernel reached is LUS9002 at the definition, with no note.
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
    // A limit of the kernel is a limit of the compiler, as the checker's
    // are: no rule was broken (`lang.md` section 8, LUS9002).
    if refusal.why == Why::Limit {
        return Diagnostic::new(codes::TERM_TOO_DEEP, definition, KERNEL_LIMIT)
            .with_data("definition", Data::str(global_name(refusal.global)));
    }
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
        Why::Reading(differs) => made.with_data("first difference", Data::str(differs.to_string())),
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

/// LUS6009 for each declared type or former of class `*` or `1` that the
/// backend has no layout for, at its declaration (`lang.md` 2.2). A value
/// of such a type would be in the program with bytes nobody knows, so the
/// declaration is refused whether or not the program has such a value. A
/// declaration that already gave an error gives no second one.
pub(crate) fn declared_types_with_no_layout(
    session: &Session,
    run: &Elaboration,
) -> Vec<Diagnostic> {
    let cx = run.ctx().cx();
    let mut found = Vec::new();
    for declared in run.declared() {
        for index in declared.globals.0..declared.globals.1 {
            let id = GlobalId::new(index);
            let Some(decl) = cx.signature().global(id) else {
                continue;
            };
            if decl.kind != GlobalKind::Extern {
                continue;
            }
            let Some(class) = declared_class(run, decl.ty) else {
                continue;
            };
            if lus_backend::lower::leaves::in_table(cx, id) {
                continue;
            }
            let Some(item) = run.ctx().item_of_global(id) else {
                continue;
            };
            if run.failed(item) {
                continue;
            }
            let Some(loc) = item_name_loc(session, item) else {
                continue;
            };
            let name = run.ctx().text_of(decl.name);
            found.push(
                Diagnostic::new(
                    codes::DECLARED_TYPE_UNKNOWN_TO_THE_BACKEND,
                    loc,
                    format!(
                        "`{name}` is declared `{class} Type` and the backend has no layout for \
                         it: declare a token `tracked Type`, or an opaque type `0 Type` held \
                         behind a `Ref`, or define a `type` with its fields"
                    ),
                )
                .with_data("declaration", Data::str(name))
                .with_data("class", Data::str(class)),
            );
        }
    }
    found
}

/// The class a declaration gives the type or the former it declares, when
/// it is one of the two that are in the program: `*` or `1`. The type of a
/// former is a function type whose last result is the sort.
fn declared_class(run: &Elaboration, ty: TermId) -> Option<&'static str> {
    let store = run.ctx().cx().store();
    let mut at = ty;
    // A function type nests no deeper than the parser reads.
    for _ in 0..512 {
        match store.term(at)? {
            Term::Pi(_, result, _) => at = result,
            Term::Sort(_, SortClass::Many) => return Some("*"),
            Term::Sort(_, SortClass::One) => return Some("1"),
            _ => return None,
        }
    }
    None
}

/// The name of a constructor, as the source wrote it.
fn ctor_name(run: &Elaboration, ctor: lus_core::ids::CtorId) -> String {
    run.ctx()
        .cx()
        .signature()
        .ctor(ctor)
        .map_or_else(|| "_".to_string(), |decl| run.ctx().text_of(decl.name))
}

/// LUS6005 for a file that defines no `main`: it points at the start of the
/// file, since there is no definition to point at. `expected` is the type
/// `main` has to have (`lang.md` 4.2 and 5).
pub(crate) fn no_main(file: FileId, expected: &'static str) -> Diagnostic {
    Diagnostic::new(
        codes::MAIN_HAS_THE_WRONG_TYPE,
        Loc::new(file, Span::empty(0)),
        "the file has no `main`",
    )
    .with_data("expected", Data::str(expected))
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
    let code = code_of(error);
    let at = |origin: Origin| place(run, origin, main);
    let internal = |at: Loc, what: &'static str| {
        Diagnostic::new(
            code,
            at,
            format!("the compiler found its own data wrong: {what}"),
        )
        .with_data("what", Data::str(what))
    };
    match error {
        LowerError::NoLayout {
            origin,
            why,
            ty_text,
            why_text,
            ..
        } => {
            let on = why_text.as_deref().unwrap_or("_");
            let made = Diagnostic::new(
                code,
                at(*origin),
                no_layout_message(run, global_name, ty_text, on, why),
            )
            .with_data("type", Data::str(ty_text.clone()));
            match why {
                NoLayout::StuckOnErased(_) => made.with_data("stuck_on", Data::str(on)),
                NoLayout::LengthRuns(_) | NoLayout::SizeRuns(_) => {
                    made.with_data("length", Data::str(on))
                }
                _ => made,
            }
        }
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
            variadic: [was, now],
        } => Diagnostic::new(code, at(*origin), format!("`{symbol}`"))
            .with_data("symbol", Data::str(symbol.clone()))
            .with_data("declared", Data::str(global_name(*declared)))
            .with_data("first", Data::str(c_signature(first, *was)))
            .with_data("second", Data::str(c_signature(second, *now))),
        LowerError::ArrayToC { origin, declared } => Diagnostic::new(
            code,
            at(*origin),
            format!(
                "`{}` takes or gives an array by value, and C has none: pass its address, \
                 a `Ref(Array(..))`, or put the array in a record, which crosses as a C struct",
                global_name(*declared)
            ),
        )
        .with_data("declared", Data::str(global_name(*declared))),
        LowerError::CodeToC { origin, declared } => Diagnostic::new(
            code,
            at(*origin),
            format!(
                "`{}` takes or gives a code address, and C calls with its own convention, \
                 which a function of the program does not have",
                global_name(*declared)
            ),
        )
        .with_data("declared", Data::str(global_name(*declared))),
        LowerError::Variadic {
            origin,
            declared,
            wrong,
        } => Diagnostic::new(
            code,
            at(*origin),
            variadic_message(run, &global_name(*declared), *declared, *wrong),
        )
        .with_data("declared", Data::str(global_name(*declared))),
        LowerError::DeclaredAsValue { origin, declared } => Diagnostic::new(
            code,
            at(*origin),
            format!(
                "`{}` is a C function: call it, or wrap the call in a function of the \
                 program, whose value has the program's convention",
                global_name(*declared)
            ),
        )
        .with_data("declared", Data::str(global_name(*declared))),
        LowerError::FloatToC { origin, declared } => Diagnostic::new(
            code,
            at(*origin),
            format!(
                "`{}` takes or gives a float, and no float crosses to C yet: pass its bits, \
                 `to_bits` of it, or the address of a cell that holds it",
                global_name(*declared)
            ),
        )
        .with_data("declared", Data::str(global_name(*declared))),
        LowerError::VectorToC { origin, declared } => Diagnostic::new(
            code,
            at(*origin),
            format!(
                "`{}` takes or gives a vector, and no vector crosses to C: pass the address \
                 of a cell that holds it",
                global_name(*declared)
            ),
        )
        .with_data("declared", Data::str(global_name(*declared))),
        LowerError::WrongMain {
            origin,
            found_text,
            expected,
            ..
        } => Diagnostic::new(code, at(*origin), "")
            .with_data("type", Data::str(found_text.clone()))
            .with_data("expected", Data::str(*expected)),
        LowerError::ErasedAtInstance {
            origin,
            definition,
            argument,
            binder,
            used,
        } => Diagnostic::new(
            code,
            at(*origin),
            erased_at_instance_message(&global_name(*definition), argument, binder, *used),
        )
        .with_data("definition", Data::str(global_name(*definition)))
        .with_data("argument", Data::str(argument.clone()))
        .with_data("binder", Data::str(binder.clone())),
        LowerError::TooDeep { origin } => Diagnostic::new(
            code,
            at(*origin),
            "this definition is deeper than the compiler goes to lower it",
        ),
        LowerError::Internal { origin, what } => internal(at(*origin), what),
        LowerError::ErasedBinder { origin, used } => internal(at(*origin), used.what()),
    }
}

/// What LUS6008 says: what the body does with the binder the instance
/// erases, and the way out. Only a `match` is helped by a type with a tag
/// (`lang.md` 5).
fn erased_at_instance_message(
    definition: &str,
    argument: &str,
    binder: &str,
    used: ErasedUse,
) -> String {
    let class = format!("give `{binder}` the class `*` or `1`");
    match used {
        ErasedUse::Read => format!("`{definition}` at `{argument}` erases what it reads: {class}"),
        ErasedUse::Match => format!(
            "`{definition}` at `{argument}` erases what it matches on: {class}, or match on a \
             type with a tag"
        ),
    }
}

/// What LUS6013 says: what the declared C function takes where C does not
/// pass it, and what to write instead (`lang.md` 5).
fn variadic_message(
    run: &Elaboration,
    declared: &str,
    global: GlobalId,
    wrong: VariadicWrong,
) -> String {
    let binder = |index: usize| binder_name(run, global, index);
    match wrong {
        VariadicWrong::NoFixed => format!(
            "`{declared}` has no parameter with a size before `...`, and C reads the arguments \
             of `...` from one that has: put one there"
        ),
        VariadicWrong::Nothing(index) => format!(
            "`{}` after `...` of `{declared}` crosses to C as nothing: put a token or an \
             erased binder before `...`",
            binder(index)
        ),
        VariadicWrong::Promoted(index) => format!(
            "`{}` after `...` of `{declared}` is narrower than 32 bits, and C promotes it to \
             `int` before the call: write `u32` or `i32`, or a wider integer",
            binder(index)
        ),
        VariadicWrong::Struct(index) => format!(
            "`{}` after `...` of `{declared}` is a struct, which each target passes there in a \
             way of its own: pass its address",
            binder(index)
        ),
        VariadicWrong::FixedStruct => format!(
            "`{declared}` has `...`, and takes or gives a struct by value before it: pass its \
             address"
        ),
    }
}

/// The name of a binder of the type of a global, by its position.
fn binder_name(run: &Elaboration, global: GlobalId, index: usize) -> String {
    let cx = run.ctx().cx();
    let name = cx
        .signature()
        .global(global)
        .and_then(|decl| cx.store().term(decl.ty))
        .and_then(|ty| match ty {
            Term::Pi(binders, _, _) => cx.store().telescope(binders),
            _ => None,
        })
        .and_then(|binders| binders.get(index))
        .map(|binder| binder.name);
    name.map_or_else(|| "_".to_string(), |name| run.ctx().text_of(name))
}

/// The code of `lang.md` section 8 that an error of the lowering is. The
/// lowering answers with data and names no code, so each of its errors is
/// given its code here and nowhere else.
pub(crate) fn code_of(error: &LowerError) -> Code {
    match error {
        LowerError::NoLayout { .. } => codes::RUNTIME_BINDER_HAS_NO_LAYOUT,
        LowerError::PolymorphicRecursion { .. } | LowerError::GrowingChain { .. } => {
            codes::DEFINITION_CALLS_ITSELF_AT_A_LARGER_TYPE
        }
        LowerError::WrongMain { .. } => codes::MAIN_HAS_THE_WRONG_TYPE,
        LowerError::SymbolHasTwoTypes { .. } => codes::EXTERN_SYMBOL_HAS_TWO_C_TYPES,
        LowerError::ErasedAtInstance { .. } => codes::ERASED_AT_AN_INSTANCE,
        LowerError::ArrayToC { .. } => codes::ARRAY_TO_C_BY_VALUE,
        LowerError::CodeToC { .. } => codes::CODE_TO_C,
        LowerError::Variadic { .. } => codes::VARIADIC_TAKES_WHAT_C_DOES_NOT_PASS,
        LowerError::DeclaredAsValue { .. } => codes::C_FUNCTION_AS_A_VALUE,
        LowerError::FloatToC { .. } => codes::FLOAT_TO_C,
        LowerError::VectorToC { .. } => codes::VECTOR_TO_C,
        LowerError::TooDeep { .. } => codes::TERM_TOO_DEEP,
        // A generic body that reads a binder no argument of class `0` erases
        // is one the checker should have refused: a defect, not the
        // program's fault (`lang.md` 5).
        LowerError::ErasedBinder { .. } | LowerError::Internal { .. } => codes::INTERNAL_ERROR,
    }
}

/// LUS9003 for a type that the checker's `layout` and the backend lay out
/// apart (`lang.md` section 5): no proof may speak of another layout than
/// the one that runs, so nothing is built.
pub(crate) fn layouts_apart(run: &Elaboration, main: Loc, ty: TermId) -> Diagnostic {
    let ty = term(run, ty);
    let what = "the checker and the backend give a type two layouts";
    Diagnostic::new(
        codes::INTERNAL_ERROR,
        main,
        format!("the compiler found its own data wrong: {what}: `{ty}`"),
    )
    .with_data("what", Data::str(what))
    .with_data("type", Data::str(ty))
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
/// layout. `ty` is the type, and `on` the value it is stuck on or what runs
/// in its length, as the lowering wrote them.
fn no_layout_message(
    run: &Elaboration,
    global_name: &dyn Fn(GlobalId) -> String,
    ty: &str,
    on: &str,
    why: &NoLayout,
) -> String {
    match why {
        NoLayout::StuckOnErased(_) => {
            format!("`{ty}` has no layout here: it is stuck on `{on}`, an erased value")
        }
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
                "the type holds a value of `{name}` in a runtime field not behind a `Ref`, \
                 or holds it again at a larger type"
            )
        }
        NoLayout::UnknownExtern(id) => format!(
            "the backend has no layout for the extern type `{}`: its table does not have it",
            global_name(*id)
        ),
        NoLayout::NoSize => {
            "the type has no size, so a value of it occupies no place in memory".to_string()
        }
        NoLayout::LengthRuns(_) => format!("`{ty}` has no layout here: `{on}` runs; allocate it"),
        NoLayout::SizeRuns(_) => format!(
            "`{ty}` has no size here: `{on}` runs; multiply the size of an element by `{on}`"
        ),
        NoLayout::BareStr => "`Str` has no size of its own: hold it behind a `Ref`".to_string(),
        NoLayout::TooLarge => {
            "the type takes `2^64` bytes or more, so no cell of it ends below `2^64`".to_string()
        }
    }
}

/// The C type of a symbol as `(params) -> result`. A struct or a variant is
/// written by its number: the program that would name it was not made.
fn c_signature((params, result): &(Vec<CType>, Option<CType>), variadic: bool) -> String {
    let mut params: Vec<String> = params.iter().map(|ctype| c_type(*ctype)).collect();
    if variadic {
        params.push("...".to_string());
    }
    match result {
        Some(result) => format!("({}) -> {}", params.join(", "), c_type(*result)),
        None => format!("({})", params.join(", ")),
    }
}

/// One C type, as the text form of the runtime IR writes a leaf.
fn c_type(ctype: CType) -> String {
    match ctype {
        CType::Int => "int".to_string(),
        CType::ConstPtr => "const ptr".to_string(),
        CType::Struct(id) => format!("struct ?{}", id.index()),
        CType::Signed(ty) => format!("signed {}", c_type(CType::Leaf(ty))),
        CType::Leaf(Ty::I64) => "i64".to_string(),
        CType::Leaf(Ty::I32) => "i32".to_string(),
        CType::Leaf(Ty::I16) => "i16".to_string(),
        CType::Leaf(Ty::I8) => "i8".to_string(),
        CType::Leaf(Ty::F32) => "f32".to_string(),
        CType::Leaf(Ty::F64) => "f64".to_string(),
        CType::Leaf(Ty::Vector(vector)) => vector.text(),
        CType::Leaf(Ty::Byte) => "byte".to_string(),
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
    /// has in scope left empty. `Bit` is a `* type`, so `flip` runs
    /// (`lang.md` 1.2 and 2.4).
    const BIT: &str = "\
pub Bit = * type { pub off, pub on };
pub flip = function (b: Bit) -> Bit {
    match b {
        .off { .on }
        .on { .off }
    }
};
";

    /// A directory of its own with `text` in `a.lus`, beside an empty
    /// `prelude` and `machine`, so that it is the root `std`.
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

    /// The session of a directory `written` made: the directory is the root
    /// `std` and the one input (`lang.md` 2.9).
    fn session_in(dir: &std::path::Path) -> Session {
        let path = dir.to_string_lossy().into_owned();
        crate::session_of(
            &[("std".to_string(), path.clone())],
            &[path],
            crate::build::default_target(),
        )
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
    fn the_kernel_runs_only_on_a_run_with_no_error_and_then_on_every_global() {
        // `wrong` fails in phase 2 and `unused` is refused by the count of the
        // uses, so the run compiles nothing and the kernel says nothing
        // (`lang.md` section 8), whatever `flip` is.
        let text = format!(
            "{BIT}pub wrong = function (b: Bit) -> Bit {{ flip }};\n\
             pub unused = function (b: 1 Bit) -> Bit {{ .off }};\n"
        );
        let dir = written("kernel-with-errors", &text);
        let session = session_in(&dir);
        let mut run = lus_elab::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        let found: Vec<Code> = session
            .diagnostics()
            .iter()
            .chain(run.diagnostics())
            .chain(&passes)
            .map(|diag| diag.code)
            .collect();
        assert_eq!(found, [codes::TYPE_MISMATCH, codes::USAGE_DOES_NOT_MATCH]);
        let pipeline = crate::pipeline::Pipeline::stopped();
        assert!(crate::kernel(&session, &mut run, &passes, pipeline).is_empty());
        let _ = std::fs::remove_dir_all(&dir);

        // With no error, every global of the run goes to the kernel, which
        // accepts them.
        let text = format!("{BIT}pub twice = function (b: Bit) -> Bit {{ flip(b = flip(b)) }};\n");
        let dir = written("kernel-clean", &text);
        let session = session_in(&dir);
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
        let pipeline = crate::pipeline::Pipeline::stopped();
        assert!(crate::kernel(&session, &mut run, &passes, pipeline).is_empty());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_refusal_of_the_kernel_names_the_definition_and_asks_for_the_file() {
        let dir = written("kernel-refusal", BIT);
        let session = session_in(&dir);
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

    /// A limit of the kernel is a limit of the compiler: LUS9002 at the
    /// definition, with no note that asks for the file.
    #[test]
    fn a_limit_of_the_kernel_is_a_limit_and_no_bug() {
        let dir = written("kernel-limit", BIT);
        let session = session_in(&dir);
        let mut run = lus_elab::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        assert!(run.diagnostics().is_empty() && passes.is_empty());
        let flip = global_named(&run, "flip");
        let names = crate::build::qualified_names(&session, &run);
        let refusal = Refusal {
            origin: Origin::CHECKER,
            global: flip,
            why: Why::Limit,
        };
        let made = kernel_refusal(&session, &run, &names, &refusal);
        assert_eq!(made.code, codes::TERM_TOO_DEEP);
        assert_eq!(made.message, KERNEL_LIMIT);
        assert_eq!(made.data, vec![("definition", Data::str(names(flip)))]);
        let text = session.sources.text(made.loc.file);
        assert_eq!(text.get(made.loc.span.range()), Some("flip"));
        assert!(made.notes.is_empty());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_length_that_runs_a_stuck_type_and_a_bare_string_say_what_to_do() {
        let dir = written("no-layout", BIT);
        let session = session_in(&dir);
        let mut run = lus_elab::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        assert!(run.diagnostics().is_empty() && passes.is_empty());
        let names = crate::build::qualified_names(&session, &run);
        let flip = global_named(&run, "flip");
        let ty = run
            .ctx()
            .cx()
            .signature()
            .global(flip)
            .map(|decl| decl.ty)
            .unwrap_or_else(|| panic!("no type of `flip`"));
        let main = run.ctx().definition_loc();
        let length = LowerError::NoLayout {
            origin: Origin::CHECKER,
            ty,
            why: NoLayout::LengthRuns(ty),
            ty_text: "Array(u64, nat(count))".to_string(),
            why_text: Some("count".to_string()),
        };
        let made = diagnostic(&run, main, &names, &length);
        assert_eq!(made.code, codes::RUNTIME_BINDER_HAS_NO_LAYOUT);
        assert_eq!(
            made.message,
            "`Array(u64, nat(count))` has no layout here: `count` runs; allocate it"
        );
        assert_eq!(
            made.data,
            vec![
                ("type", Data::str("Array(u64, nat(count))")),
                ("length", Data::str("count")),
            ]
        );
        let stuck = LowerError::NoLayout {
            origin: Origin::CHECKER,
            ty,
            why: NoLayout::StuckOnErased(ty),
            ty_text: "Slot(n)".to_string(),
            why_text: Some("n".to_string()),
        };
        let made = diagnostic(&run, main, &names, &stuck);
        assert_eq!(
            made.message,
            "`Slot(n)` has no layout here: it is stuck on `n`, an erased value"
        );
        assert_eq!(made.data.get(1), Some(&("stuck_on", Data::str("n"))));
        let bare = LowerError::NoLayout {
            origin: Origin::CHECKER,
            ty,
            why: NoLayout::BareStr,
            ty_text: "Str".to_string(),
            why_text: None,
        };
        let made = diagnostic(&run, main, &names, &bare);
        assert_eq!(made.code, codes::RUNTIME_BINDER_HAS_NO_LAYOUT);
        assert!(made.message.contains("behind a `Ref`"), "{}", made.message);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_wrong_main_says_the_type_it_has_to_have() {
        use lus_backend::lower::instance::MAIN_TYPE;

        let dir = written("wrong-main", BIT);
        let session = session_in(&dir);
        let mut run = lus_elab::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        assert!(run.diagnostics().is_empty() && passes.is_empty());
        let names = crate::build::qualified_names(&session, &run);
        let flip = global_named(&run, "flip");
        let found = run
            .ctx()
            .cx()
            .signature()
            .global(flip)
            .map(|decl| decl.ty)
            .unwrap_or_else(|| panic!("no type of `flip`"));
        let main = run.ctx().definition_loc();
        let expected = MAIN_TYPE;
        let wrong = LowerError::WrongMain {
            origin: Origin::CHECKER,
            found,
            found_text: "function (b: Bit) -> Bit".to_string(),
            expected,
        };
        let made = diagnostic(&run, main, &names, &wrong);
        assert_eq!(made.code, codes::MAIN_HAS_THE_WRONG_TYPE);
        assert_eq!(
            made.data,
            vec![
                ("type", Data::str("function (b: Bit) -> Bit")),
                ("expected", Data::str(expected)),
            ]
        );
        let none = no_main(main.file, expected);
        assert_eq!(none.code, codes::MAIN_HAS_THE_WRONG_TYPE);
        assert_eq!(none.data, vec![("expected", Data::str(expected))]);
        assert_eq!(
            MAIN_TYPE,
            "function (host: Host(.Nil)) -> (host: Host(_)), or -> Exited, or -> Result((host: Host(_)), Exited)"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn each_error_of_the_lowering_has_its_code() {
        use lus_backend::lower::instance::MAIN_TYPE;
        use lus_backend::lower::{Instance, InstanceArg};

        let term = TermId::new(0);
        let instance = Instance {
            global: GlobalId::new(0),
            args: vec![InstanceArg::Plain],
        };
        let at = Origin(1);
        let cases = [
            (
                LowerError::NoLayout {
                    origin: at,
                    ty: term,
                    why: NoLayout::TypeInAField,
                    ty_text: "T".to_string(),
                    why_text: None,
                },
                codes::RUNTIME_BINDER_HAS_NO_LAYOUT,
            ),
            (
                LowerError::PolymorphicRecursion {
                    call: at,
                    building: instance.clone(),
                    asked: instance.clone(),
                    building_text: String::new(),
                    asked_text: String::new(),
                },
                codes::DEFINITION_CALLS_ITSELF_AT_A_LARGER_TYPE,
            ),
            (
                LowerError::GrowingChain {
                    call: at,
                    first: instance.clone(),
                    asked: instance,
                    first_text: String::new(),
                    asked_text: String::new(),
                },
                codes::DEFINITION_CALLS_ITSELF_AT_A_LARGER_TYPE,
            ),
            (
                LowerError::WrongMain {
                    origin: at,
                    found: term,
                    found_text: String::new(),
                    expected: MAIN_TYPE,
                },
                codes::MAIN_HAS_THE_WRONG_TYPE,
            ),
            (
                LowerError::SymbolHasTwoTypes {
                    origin: at,
                    declared: GlobalId::new(0),
                    symbol: "puts".to_string(),
                    first: (vec![CType::Leaf(Ty::Ptr)], Some(CType::Int)),
                    second: (vec![CType::Leaf(Ty::Ptr)], None),
                    variadic: [false, false],
                },
                codes::EXTERN_SYMBOL_HAS_TWO_C_TYPES,
            ),
            (
                LowerError::ErasedAtInstance {
                    origin: at,
                    definition: GlobalId::new(0),
                    argument: "Lt(0, 1)".to_string(),
                    binder: "T".to_string(),
                    used: ErasedUse::Read,
                },
                codes::ERASED_AT_AN_INSTANCE,
            ),
            (
                LowerError::ArrayToC {
                    origin: at,
                    declared: GlobalId::new(0),
                },
                codes::ARRAY_TO_C_BY_VALUE,
            ),
            (
                LowerError::CodeToC {
                    origin: at,
                    declared: GlobalId::new(0),
                },
                codes::CODE_TO_C,
            ),
            (
                LowerError::Variadic {
                    origin: at,
                    declared: GlobalId::new(0),
                    wrong: VariadicWrong::NoFixed,
                },
                codes::VARIADIC_TAKES_WHAT_C_DOES_NOT_PASS,
            ),
            (
                LowerError::DeclaredAsValue {
                    origin: at,
                    declared: GlobalId::new(0),
                },
                codes::C_FUNCTION_AS_A_VALUE,
            ),
            (
                LowerError::FloatToC {
                    origin: at,
                    declared: GlobalId::new(0),
                },
                codes::FLOAT_TO_C,
            ),
            (
                LowerError::VectorToC {
                    origin: at,
                    declared: GlobalId::new(0),
                },
                codes::VECTOR_TO_C,
            ),
            (LowerError::TooDeep { origin: at }, codes::TERM_TOO_DEEP),
            (
                LowerError::ErasedBinder {
                    origin: at,
                    used: ErasedUse::Read,
                },
                codes::INTERNAL_ERROR,
            ),
            (
                LowerError::Internal {
                    origin: Origin::CHECKER,
                    what: "test",
                },
                codes::INTERNAL_ERROR,
            ),
        ];
        for (error, code) in cases {
            assert_eq!(code_of(&error), code, "{error:?}");
        }
    }

    #[test]
    fn a_c_signature_is_written_as_the_text_form_writes_a_symbol() {
        let first = (vec![CType::Leaf(Ty::Ptr)], Some(CType::Int));
        assert_eq!(c_signature(&first, false), "(ptr) -> int");
        let reader = (vec![CType::ConstPtr], Some(CType::Int));
        assert_eq!(c_signature(&reader, false), "(const ptr) -> int");
        assert_ne!(c_signature(&reader, false), c_signature(&first, false));
        assert_eq!(c_signature(&first, true), "(ptr, ...) -> int");
        let second = (
            vec![
                CType::Leaf(Ty::I64),
                CType::Leaf(Ty::Code),
                CType::Struct(LayoutId::new(2)),
                CType::Leaf(Ty::Variant(VariantId::new(1))),
            ],
            None,
        );
        assert_eq!(
            c_signature(&second, false),
            "(i64, code, struct ?2, variant ?1)"
        );
    }

    /// The kernel keeps its own list of the declared types of the backend's
    /// table (`lang.md` section 5), and checks LUS6009 again from it. Over
    /// every declaration of the library the two say the same, and every
    /// entry of the kernel's list that the library declares is a type the
    /// backend's table holds. An entry the library defines, as it defines
    /// `u64`, is no declared type: it unfolds to its value, whose layout is
    /// asked instead (`lang.md` 2.2).
    #[test]
    fn the_kernel_and_the_backend_hold_the_same_declared_types() {
        lus_testkit::with_big_stack(|| {
            let std = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../std");
            let path = std.to_string_lossy().into_owned();
            let session = crate::session_of(
                &[("std".to_string(), path.clone())],
                &[path],
                crate::build::default_target(),
            );
            let run = lus_elab::elaborate(&session);
            let cx = run.ctx().cx();
            let signature = cx.signature();
            let names = crate::build::qualified_names(&session, &run);
            let mut declared = 0;
            for index in 0..signature.global_count() {
                let id = GlobalId::new(index);
                if signature.global(id).map(|decl| decl.kind) != Some(GlobalKind::Extern) {
                    continue;
                }
                declared += 1;
                assert_eq!(
                    lus_kernel::size::laid_out(signature, id),
                    lus_backend::lower::leaves::in_table(cx, id),
                    "{}",
                    names(id)
                );
            }
            assert!(declared > 0);
        });
    }

    /// Runs `check` on the signature of the real `std/`, elaborated as its
    /// own root and input.
    fn with_the_library(check: impl FnOnce(&lus_core::signature::Signature) + Send) {
        lus_testkit::with_big_stack(|| {
            let std = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../std");
            let path = std.to_string_lossy().into_owned();
            let session = crate::session_of(
                &[("std".to_string(), path.clone())],
                &[path],
                crate::build::default_target(),
            );
            let run = lus_elab::elaborate(&session);
            check(run.ctx().cx().signature());
        });
    }

    #[test]
    fn every_name_of_the_table_of_the_library_is_declared_by_std() {
        with_the_library(|signature| {
            let missing: Vec<_> = lus_core::library::Known::ALL
                .iter()
                .filter(|known| signature.builtins().found(**known).is_none())
                .map(|known| format!("{}.{}", known.module(), known.name()))
                .collect();
            assert!(missing.is_empty(), "std/ declares none of {missing:?}");
        });
    }

    #[test]
    fn every_row_of_the_table_of_externs_names_an_extern_std_declares() {
        with_the_library(|signature| {
            for (known, row) in lus_backend::lower::externs::Row::table() {
                let kind = signature
                    .builtins()
                    .global(known)
                    .and_then(|id| signature.global(id))
                    .map(|decl| decl.kind);
                assert_eq!(
                    kind,
                    Some(GlobalKind::Extern),
                    "{row:?}: {}.{} is no extern of std/",
                    known.module(),
                    known.name()
                );
            }
        });
    }
}
