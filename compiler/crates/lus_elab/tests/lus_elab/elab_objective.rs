//! A hole of type `Objective(P)` (`lang.md` 3.8), from source: it is
//! decided by looking at `P`, a fact in scope answers for what the rules do
//! not decide, and LUS3007 names the token that is not objective and where
//! it stands.

use crate::elab_lib;
use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The prelude, with `Objective` as the library declares it.
const PRELUDE: &str = "pub Unit = 0 type { pub Unit };\n\
     pub extern Objective: function (P: tracked Type) -> 0 Type;\n";

/// The machine: `u64`.
const MACHINE: &str = crate::machine!();

/// A token that is not objective, a fact of one thread, a fact of none, the
/// stamp, and `share`, which owes that what it takes is objective.
const ATOMIC: &str = "pub extern View: 0 Type;\n\
     pub extern Token: tracked Type;\n\
     pub extern In: function (v: View) -> 0 Type;\n\
     pub extern ViewLe: function (a: View, b: View) -> 0 Type;\n\
     pub extern At: function (P: tracked Type, v: View) -> tracked Type;\n\
     pub Pair = tracked type (v: View) {\n\
     \x20   Pair(le: ViewLe(v, v), inner: At(Token, v)),\n\
     };\n\
     pub Holds = tracked type (v: View) {\n\
     \x20   Holds(le: ViewLe(v, v), inner: Token),\n\
     };\n\
     pub extern share: tracked function (P: tracked Type, objective: Objective(P), held: P)\n\
     \x20   -> (held: P);\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Objective) = std.prelude;\n\
     (u64) = std.machine;\n\
     (View, Token, In, ViewLe, At, Pair, Holds, share) = std.atomic;\n";

/// The codes of the errors of one file over the library, and their text.
fn run(text: &str) -> (Vec<String>, String) {
    let main = format!("{NAMES}{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/atomic.lus", ATOMIC),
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

/// A token under a stamp is objective, and so is a `type` whose fields all
/// are: the call leaves `objective` out and the checker decides it.
#[test]
fn a_hole_of_objective_is_decided_by_looking_at_the_type() {
    passes(
        "stamped = tracked function (v: View, held: At(Token, v)) -> (held: At(Token, v)) {\n\
         \x20   share(held = held)\n\
         };\n\
         fields = tracked function (v: View, held: Pair(v)) -> (held: Pair(v)) {\n\
         \x20   share(held = held)\n\
         };\n\
         written = tracked function (v: View, held: Pair(v)) -> (held: Pair(v)) {\n\
         \x20   known: Objective(Pair(v)) = _;\n\
         \x20   share(held = held)\n\
         };\n",
    );
}

/// A token that is not objective fails the hole, and the error names it.
#[test]
fn a_token_that_is_not_objective_fails_the_hole() {
    let text = fails(
        "LUS3007",
        "bare = tracked function (held: Token) -> (held: Token) {\n\
         \x20   share(held = held)\n\
         };\n",
    );
    assert!(text.contains("holds: atomic.Token"), "{text}");
    assert!(text.contains("put it under `At`"), "{text}");
}

/// The error says where the token stands in the type.
#[test]
fn the_error_says_where_the_token_stands() {
    let text = fails(
        "LUS3007",
        "inside = tracked function (v: View, held: Holds(v)) -> (held: Holds(v)) {\n\
         \x20   share(held = held)\n\
         };\n",
    );
    assert!(text.contains("type: atomic.Holds(v)"), "{text}");
    assert!(text.contains("holds: atomic.Token"), "{text}");
    assert!(text.contains("field: inner"), "{text}");
}

/// A fact of one thread is not objective either.
#[test]
fn a_fact_of_one_thread_fails_the_hole() {
    let text = fails(
        "LUS3007",
        "seen = tracked function (v: View, saw: In(v)) -> (held: In(v)) {\n\
         \x20   share(held = saw)\n\
         };\n",
    );
    assert!(text.contains("holds: atomic.In(v)"), "{text}");
}

/// A type variable is not decided: the fact `Objective(P)` in scope answers
/// for it, where it stands in the type too.
#[test]
fn a_type_variable_needs_the_fact_in_scope() {
    let text = fails(
        "LUS3007",
        "open = tracked function (P: tracked Type, held: P) -> (held: P) {\n\
         \x20   share(held = held)\n\
         };\n",
    );
    assert!(text.contains("objective: not decided"), "{text}");
    assert!(text.contains("holds: P"), "{text}");
    passes(
        "closed = tracked function (P: tracked Type, known: Objective(P), held: P) -> (held: P) {\n\
         \x20   share(held = held)\n\
         };\n\
         under = tracked function (P: tracked Type, known: Objective(P), v: View,\n\
         \x20   held: (first: P, second: At(Token, v))) -> (held: (first: P, second: At(Token, v))) {\n\
         \x20   share(held = held)\n\
         };\n",
    );
}
