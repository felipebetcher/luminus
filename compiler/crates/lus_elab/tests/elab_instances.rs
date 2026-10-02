//! A default on an implicit binder (`lang.md` 2.3), from source.
//!
//! Every test runs over one small library, the module `std.tokens`, whose
//! `fence` takes and gives what its order says: each of its four binders
//! and fields is a `match` on the order whose branches differ, so each
//! writes `tracked`.

mod elab_lib;

use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The prelude: `Unit` is a fact, as the library writes it.
const PRELUDE: &str = "pub Nat = type { pub Zero, pub Succ(pred: Self) };\n\
     pub Unit = 0 type { pub Unit };\n";

/// The machine: `u64` and one value of it.
const MACHINE: &str = "pub extern u64: * Type;\npub extern one: u64;\n";

/// The library. `Token` is a token and `Fact` a fact. `Pending(P)` and
/// `Released(Q)` are tokens over a type that is not in the program.
/// `fence(.Left)` takes a `Pending(P)` and gives a `P`; `fence(.Right)`
/// takes a `Q` and gives a `Released(Q)`. `bounded` takes a `Mask` whose
/// bound has a default.
const TOKENS: &str = "(Unit, Nat) = std.prelude;\n\
     pub extern Token: tracked Type;\n\
     pub extern Fact: 0 Type;\n\
     pub Side = 0 type { pub Left, pub Right };\n\
     pub extern Pending: function (P: tracked Type) -> tracked Type;\n\
     pub extern Released: function (Q: tracked Type) -> tracked Type;\n\
     pub extern Mask: function (bound: Nat) -> tracked Type;\n\
     pub extern fence: function (\n\
     \x20   order: const Side,\n\
     \x20   P: tracked Type = Unit,\n\
     \x20   Q: tracked Type = Unit,\n\
     \x20   pending: tracked match order { .Left { Pending(P) } .Right { Unit } },\n\
     \x20   held: tracked match order { .Left { Unit } .Right { Q } },\n\
     ) -> (\n\
     \x20   got: tracked match order { .Left { P } .Right { Unit } },\n\
     \x20   released: tracked match order { .Left { Unit } .Right { Released(Q) } },\n\
     );\n\
     pub extern drop: tracked function (Q: tracked Type, gone: Released(Q));\n\
     pub extern bounded: tracked function (bound: Nat = .Zero, mask: Mask(bound)) -> (mask);\n\
     pub extern free: tracked function (bound: Nat = .Zero) -> (mask: Mask(bound));\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Unit, Nat) = std.prelude;\n\
     (u64) = std.machine;\n\
     (Token, Fact, Side, Pending, Released, Mask, fence, drop, bounded, free) = std.tokens;\n";

/// The codes of the errors of one file over the library, the ones of the
/// elaborator and then the ones of the passes over the core, and their text.
fn run(text: &str) -> (Vec<String>, String) {
    let main = format!("{NAMES}{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/tokens.lus", TOKENS),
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

// ---- a default on an implicit binder ------------------------------------------

/// The library elaborates: a binder declared `0` of a counted callee takes
/// a default.
#[test]
fn the_library_elaborates() {
    passes("");
}

/// Unification comes first (`lang.md` 2.3): a token the search finds fixes
/// the binder, and its default is not put in.
#[test]
fn a_token_found_fixes_a_binder_before_its_default() {
    passes(
        "bound = tracked function (n: Nat, mask: Mask(n)) -> (mask) {\n\
         \x20   bounded();\n\
         };\n",
    );
}

/// Where nothing fixes the binder the call gets the default: `free()` gives
/// a `Mask(.Zero)`.
#[test]
fn a_binder_that_nothing_fixes_takes_its_default() {
    passes(
        "zero = tracked function () -> (mask: Mask(.Zero)) {\n\
         \x20   free();\n\
         };\n",
    );
    fails(
        "LUS4018",
        "other = tracked function (n: Nat) -> (mask: Mask(.Succ(n))) {\n\
         \x20   free();\n\
         };\n",
    );
}
