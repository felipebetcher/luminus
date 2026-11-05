//! What a declaration may assume (`lang.md` 2.2), and `constant` at the head
//! of a result (`lang.md` 2.15), from source.

use crate::elab_lib;
use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The prelude: `Unit` and `Empty` as the library writes them.
const PRELUDE: &str = "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
     public Unit = ghost type { public Unit };\n\
     public Empty = type { };\n";

/// The machine: `u64`.
const MACHINE: &str = crate::machine!();

/// The names of the library a test writes bare.
const NAMES: &str = "(Natural, Unit, Empty) = std.prelude;\n(u64) = std.machine;\n";

/// The codes of the errors of one file over the library, and their text.
fn run(text: &str) -> (Vec<String>, String) {
    let main = format!("{NAMES}{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("main.lus", &main),
    ]);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    let codes = diagnostics
        .iter()
        .map(|diag| diag.code.to_string())
        .collect();
    let text = diagnostics
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect::<Vec<String>>()
        .join("\n");
    (codes, text)
}

/// One run that has to pass.
fn passes(text: &str) {
    let (codes, shown) = run(text);
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
}

/// One run that gives one error of that code, and its text.
fn fails(code: &str, text: &str) -> String {
    let (codes, shown) = run(text);
    assert_eq!(codes, vec![code.to_string()], "{shown}");
    shown
}

/// A declared function whose result is `Empty` says that its binders never
/// hold together: it is how two tokens that exclude each other are stated,
/// and `match never_both() { }` ends a path where both are in scope.
#[test]
fn a_declared_function_whose_result_is_empty_is_accepted() {
    passes(
        "external Red: tracked Type;\n\
         external Green: tracked Type;\n\
         external never_both: tracked function (red: Red, green: Green) -> Empty;\n\
         external never: function (x: u64) -> Empty;\n\
         ends = tracked function (red: Red, green: Green) -> (red) {\n\
         \x20   match never_both() { }\n\
         };\n",
    );
}

/// A declared value of type `Empty` is always false, and it is refused,
/// under a name that unfolds to `Empty` too.
#[test]
fn a_declared_value_of_type_empty_is_refused() {
    let text = fails("LUS2031", "external impossible: Empty;\n");
    assert!(text.contains("always false"), "{text}");
    fails(
        "LUS2031",
        "Never = function (x: u64) -> Type { Empty };\n\
         external hidden: Never(4);\n",
    );
}

/// `constant` at the head of a result stands on a type of any class: a
/// function the checker runs that has nothing to give is written `-> constant
/// Unit`, declared or defined.
#[test]
fn const_at_the_head_of_a_result_stands_on_a_type_of_class_zero() {
    passes(
        "external note: function (x: constant u64) -> constant Unit;\n\
         quiet = function (x: constant u64) -> constant Unit { .Unit };\n\
         silent = function (x: constant u64) -> constant Unit { };\n\
         same = function (n: constant Natural) -> constant Natural { n };\n",
    );
}

/// `constant` on a term of class `ghost` is still an error: the term is the
/// checker's by its class (`lang.md` 2.15).
#[test]
fn const_on_a_term_of_class_zero_says_nothing() {
    fails(
        "LUS2018",
        "pick = function (n: Natural) -> Natural { constant n };\n",
    );
}
