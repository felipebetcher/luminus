//! A hole of type `Lt(depth(P), level)` (`lang.md` 3.6), from source: it
//! is decided as one `Lt(bound, level)` for each bound that `P` reaches, a
//! part that nothing computes is an atom, and LUS3006 names the `Mask` that
//! is reached and where.

mod elab_lib;

use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The prelude: the numbers, their order, and `depth` as the library
/// declares it.
const PRELUDE: &str = "pub Nat = type { pub Zero, pub Succ(pred: Self) };\n\
     pub Unit = 0 type { pub Unit };\n\
     pub Le = type (m: Nat, n: Nat) {\n\
     \x20   pub LeRefl: Self(m, m),\n\
     \x20   pub LeStep(k: Nat, rest: Self(m, k)): Self(m, .Succ(k)),\n\
     };\n\
     pub Lt = function (m: Nat, n: Nat) -> Type { Le(.Succ(m), n) };\n\
     pub extern depth: function (P: Type) -> Nat;\n";

/// The machine: `u64`.
const MACHINE: &str = "pub extern u64: * Type;\n";

/// The masks, the fact of an invariant, a former over a type, and two
/// functions that owe that a level is above the depth of a content.
const INVARIANT: &str = "pub extern ThreadId: 0 Type;\n\
     pub extern Token: tracked Type;\n\
     pub extern Mask: function (thread: ThreadId, bound: Nat) -> tracked Type;\n\
     pub extern Invariant: function (P: tracked Type, level: Nat) -> 0 Type;\n\
     pub extern Wrap: function (P: tracked Type) -> tracked Type;\n\
     pub Both = tracked type (t: ThreadId) {\n\
     \x20   Both(token: Token, mask: Mask(t, 2)),\n\
     };\n\
     pub extern keep: tracked function (P: tracked Type, level: Nat, deep: Lt(depth(P), level),\n\
     \x20   held: P) -> (held: P);\n\
     pub extern make: tracked function (P: function (n: Nat) -> tracked Type, level: Nat,\n\
     \x20   deep: function (n: Nat) -> Lt(depth(P(n)), level), token: Token) -> (token: Token);\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Nat, Le, Lt, depth) = std.prelude;\n\
     (u64) = std.machine;\n\
     (ThreadId, Token, Mask, Invariant, Wrap, Both, keep, make) = std.invariant;\n";

/// The codes of the errors of one file over the library, and their text.
fn run(text: &str) -> (Vec<String>, String) {
    let main = format!("{NAMES}{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/invariant.lus", INVARIANT),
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

/// A type that reaches no `Mask` has depth `0`, a `Mask` reaches its
/// bound, a former reaches what its parameter reaches, and a `type` what
/// its fields reach.
#[test]
fn a_level_above_every_bound_is_decided() {
    passes(
        "none = tracked function (held: Token) -> (held: Token) {\n\
         \x20   keep(level = 1, held = held)\n\
         };\n\
         mask = tracked function (t: ThreadId, held: Mask(t, 2)) -> (held: Mask(t, 2)) {\n\
         \x20   keep(level = 3, held = held)\n\
         };\n\
         former = tracked function (t: ThreadId, held: Wrap(Mask(t, 2))) -> (held: Wrap(Mask(t, 2))) {\n\
         \x20   keep(level = 3, held = held)\n\
         };\n\
         fields = tracked function (t: ThreadId, held: Both(t)) -> (held: Both(t)) {\n\
         \x20   keep(level = 3, held = held)\n\
         };\n\
         bound = tracked function (t: ThreadId, n: Nat, held: Mask(t, n)) -> (held: Mask(t, n)) {\n\
         \x20   keep(level = .Succ(n), held = held)\n\
         };\n",
    );
}

/// A `Mask` whose bound is the level, or above it, fails the hole: the
/// error names it and the field it stands in.
#[test]
fn a_mask_at_the_level_fails_the_hole() {
    let text = fails(
        "LUS3006",
        "bad = tracked function (t: ThreadId, held: Both(t)) -> (held: Both(t)) {\n\
         \x20   keep(level = 2, held = held)\n\
         };\n",
    );
    assert!(text.contains("type: Both(t)"), "{text}");
    assert!(text.contains("level: 2"), "{text}");
    assert!(text.contains("reaches: Mask(t, 2)"), "{text}");
    assert!(text.contains("field: mask"), "{text}");
}

/// The level of an invariant is above `0` even when its content reaches no
/// `Mask`.
#[test]
fn a_level_of_zero_fails_the_hole() {
    let text = fails(
        "LUS3006",
        "bad = tracked function (held: Token) -> (held: Token) {\n\
         \x20   keep(level = 0, held = held)\n\
         };\n",
    );
    assert!(text.contains("reaches no `Mask`"), "{text}");
}

/// An `Invariant` reaches nothing, whatever its content reaches.
#[test]
fn the_fact_of_an_invariant_reaches_nothing() {
    passes(
        "fact = tracked function (t: ThreadId, held: Invariant(Mask(t, 9), 9))\n\
         \x20   -> (held: Invariant(Mask(t, 9), 9)) {\n\
         \x20   keep(level = 1, held = held)\n\
         };\n",
    );
}

/// On a type variable `depth(P)` is an atom, so a generic declaration takes
/// the fact, and a former over the variable reaches what the variable does.
#[test]
fn a_type_variable_is_an_atom() {
    fails(
        "LUS3001",
        "open = tracked function (P: tracked Type, n: Nat, held: P) -> (held: P) {\n\
         \x20   keep(level = n, held = held)\n\
         };\n",
    );
    let text = fails(
        "LUS3006",
        "under = tracked function (P: tracked Type, n: Nat, held: Wrap(P)) -> (held: Wrap(P)) {\n\
         \x20   keep(level = n, held = held)\n\
         };\n",
    );
    assert!(text.contains("reaches: P"), "{text}");
    passes(
        "closed = tracked function (P: tracked Type, n: Nat, deep: Lt(depth(P), n), held: P)\n\
         \x20   -> (held: P) {\n\
         \x20   keep(level = n, held = held)\n\
         };\n\
         under = tracked function (P: tracked Type, n: Nat, deep: Lt(depth(P), n), held: Wrap(P))\n\
         \x20   -> (held: Wrap(P)) {\n\
         \x20   keep(level = n, held = held)\n\
         };\n",
    );
}

/// A content that is a family over a name owes it at every name: the hole
/// is decided under the parameter.
#[test]
fn a_family_is_decided_under_its_parameter() {
    passes(
        "family = tracked function (t: ThreadId, token: Token) -> (token: Token) {\n\
         \x20   make(P = function (n) { Mask(t, 2) }, level = 3, token = token)\n\
         };\n",
    );
    let text = fails(
        "LUS3006",
        "family = tracked function (t: ThreadId, token: Token) -> (token: Token) {\n\
         \x20   make(P = function (n) { Mask(t, n) }, level = 3, token = token)\n\
         };\n",
    );
    assert!(text.contains("reaches: Mask(t, n)"), "{text}");
}
