//! A hole of type `Lt(depth(P), level)` (`lang.md` 3.6), from source: it
//! is decided as one `Lt(bound, level)` for each bound that `P` reaches, a
//! part that nothing computes is an atom, and LUS3006 names the `Mask` that
//! is reached and where.

use crate::elab_lib;
use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The prelude: the numbers, their order, and `depth` as the library
/// declares it.
const PRELUDE: &str = "pub Nat = type { pub Zero, pub Succ(pred: Self) };\n\
     pub Unit = ghost type { pub Unit };\n\
     pub Le = type (m: Nat, n: Nat) {\n\
     \x20   pub LeRefl: Self(m, m),\n\
     \x20   pub LeStep(k: Nat, rest: Self(m, k)): Self(m, .Succ(k)),\n\
     };\n\
     pub Lt = function (m: Nat, n: Nat) -> Type { Le(.Succ(m), n) };\n\
     pub extern depth: function (P: Type) -> Nat;\n";

/// The machine: `u64`.
const MACHINE: &str = crate::machine!();

/// A trade, which records a bound as a `Mask` does and is what a field
/// holds of the two: a `Mask` is never stored (`lang.md` 4.8).
const TRADE: &str =
    "pub extern Trade: function (Give: Type, Get: Type, bound: Nat) -> tracked Type;\n";

/// The masks, the fact of an invariant, a former over a type, and two
/// functions that owe that a level is above the depth of a content.
const INVARIANT: &str = "(Trade) = std.trade;\n\
     pub extern ThreadId: ghost Type;\n\
     pub extern Token: tracked Type;\n\
     pub Bound = ghost type { pub Top, pub At(level: Nat) };\n\
     pub extern Mask: function (thread: ThreadId, bound: Bound) -> tracked Type;\n\
     pub extern Invariant: function (P: tracked Type, level: Nat) -> ghost Type;\n\
     pub extern Wrap: function (P: tracked Type) -> tracked Type;\n\
     pub Both = tracked type (t: ThreadId) {\n\
     \x20   Both(token: Token, trade: Trade(Nat, Nat, 2)),\n\
     };\n\
     pub extern keep: tracked function (P: tracked Type, level: Nat, deep: Lt(depth(P), level),\n\
     \x20   held: P) -> (held: P);\n\
     pub extern make: tracked function (P: function (n: Nat) -> tracked Type, level: Nat,\n\
     \x20   deep: function (n: Nat) -> Lt(depth(P(n)), level), token: Token) -> (token: Token);\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Nat, Le, Lt, depth) = std.prelude;\n\
     (u64) = std.machine;\n\
     (ThreadId, Token, Bound, Mask, Invariant, Wrap, Both, keep, make) = std.invariant;\n";

/// The codes of the errors of one file over the library, and their text.
fn run(text: &str) -> (Vec<String>, String) {
    run_under(NAMES, text)
}

/// The same, of a file that starts with `names`.
fn run_under(names: &str, text: &str) -> (Vec<String>, String) {
    let main = format!("{names}{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/trade.lus", TRADE),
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

/// A type that reaches no `Mask` has depth `ghost`, a `Mask` reaches its
/// bound, a former reaches what its parameter reaches, and a `type` what
/// its fields reach.
#[test]
fn a_level_above_every_bound_is_decided() {
    passes(
        "none = tracked function (held: Token) -> (held: Token) {\n\
         \x20   keep(level = 1, held = held)\n\
         };\n\
         mask = tracked function (t: ThreadId, held: Mask(t, .At(2))) -> (held: Mask(t, .At(2))) {\n\
         \x20   keep(level = 3, held = held)\n\
         };\n\
         former = tracked function (t: ThreadId, held: Wrap(Mask(t, .At(2)))) -> (held: Wrap(Mask(t, .At(2)))) {\n\
         \x20   keep(level = 3, held = held)\n\
         };\n\
         fields = tracked function (t: ThreadId, held: Both(t)) -> (held: Both(t)) {\n\
         \x20   keep(level = 3, held = held)\n\
         };\n\
         bound = tracked function (t: ThreadId, n: Nat, held: Mask(t, .At(n))) -> (held: Mask(t, .At(n))) {\n\
         \x20   keep(level = .Succ(n), held = held)\n\
         };\n",
    );
}

/// A bound that is the level, or above it, fails the hole: the error names
/// what records it and the field it stands in.
#[test]
fn a_bound_at_the_level_fails_the_hole() {
    let text = fails(
        "LUS3006",
        "bad = tracked function (t: ThreadId, held: Both(t)) -> (held: Both(t)) {\n\
         \x20   keep(level = 2, held = held)\n\
         };\n",
    );
    assert!(text.contains("type: Both(t)"), "{text}");
    assert!(text.contains("level: 2"), "{text}");
    assert!(
        text.contains("reaches: std.trade.Trade(Nat, Nat, 2)"),
        "{text}"
    );
    assert!(text.contains("field: trade"), "{text}");
}

/// The level of an invariant is above `ghost` even when its content reaches no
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
        "fact = tracked function (t: ThreadId, held: Invariant(Mask(t, .At(9)), 9))\n\
         \x20   -> (held: Invariant(Mask(t, .At(9)), 9)) {\n\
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
         \x20   make(P = function (n) { Mask(t, .At(2)) }, level = 3, token = token)\n\
         };\n",
    );
    let text = fails(
        "LUS3006",
        "family = tracked function (t: ThreadId, token: Token) -> (token: Token) {\n\
         \x20   make(P = function (n) { Mask(t, .At(n)) }, level = 3, token = token)\n\
         };\n",
    );
    assert!(text.contains("reaches: Mask(t, At(n))"), "{text}");
}

/// A `Mask` at `.Top` is above every level, and so is one whose bound is
/// not computed: each reaches `depth` of itself, and no level is decided
/// above it (`lang.md` 3.6).
#[test]
fn a_mask_at_the_top_is_below_no_level() {
    let text = fails(
        "LUS3006",
        "top = tracked function (t: ThreadId, held: (m: Mask(t, .Top))) -> (held: (m: Mask(t, .Top))) {\n\
         \x20   keep(level = 9, held = held)\n\
         };\n",
    );
    assert!(text.contains("reaches: Mask(t, Top)"), "{text}");
    fails(
        "LUS3006",
        "any = tracked function (t: ThreadId, b: Bound, held: (m: Mask(t, b))) -> (held: (m: Mask(t, b))) {\n\
         \x20   keep(level = 9, held = held)\n\
         };\n",
    );
}

/// Four `type`s that hold themselves: at the same parameters, at other
/// parameters that come back, at parameters that never do, and one whose
/// `Trade` has the bound a field gives.
const HELD: &str = "(Nat, Le, Lt, depth) = std.prelude;\n\
     (ThreadId, Token, Mask, keep) = std.invariant;\n\
     (Trade) = std.trade;\n\
     Chain = tracked type (t: ThreadId, n: Nat) {\n\
     \x20   Halt,\n\
     \x20   Step(m: Trade(Nat, Nat, n), other: Self(t, n)),\n\
     };\n\
     Far = tracked type (t: ThreadId, n: Nat) {\n\
     \x20   Halt,\n\
     \x20   Step(m: Trade(Nat, Nat, n), other: Self(t, 9)),\n\
     };\n\
     Grows = tracked type (t: ThreadId, n: Nat) {\n\
     \x20   Halt,\n\
     \x20   Step(m: Trade(Nat, Nat, n), other: Self(t, .Succ(n))),\n\
     };\n\
     Given = tracked type (t: ThreadId, n: Nat) {\n\
     \x20   Halt,\n\
     \x20   Step(k: Nat, m: Trade(Nat, Nat, k), other: Self(t, n)),\n\
     };\n";

/// The codes of one file over the library that declares those `type`s.
fn held(text: &str) -> (Vec<String>, String) {
    run_under(HELD, text)
}

/// `Self` at all the same parameters reaches nothing more than the type
/// already reaches (`lang.md` 3.6): the one bound of `Chain(t, 3)` is 3.
#[test]
fn a_type_that_holds_itself_at_the_same_parameters_reaches_nothing_more() {
    let (codes, shown) = held(
        "above = tracked function (t: ThreadId, held: Chain(t, 3)) -> (held: Chain(t, 3)) {\n\
         \x20   keep(level = 4, held = held)\n\
         };\n",
    );
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
    let (codes, shown) = held(
        "at = tracked function (t: ThreadId, held: Chain(t, 3)) -> (held: Chain(t, 3)) {\n\
         \x20   keep(level = 3, held = held)\n\
         };\n",
    );
    assert_eq!(codes, vec!["LUS3006".to_string()], "{shown}");
}

/// The former at other parameters reaches what it reaches there: `Far(t,
/// 3)` holds a `Far(t, 9)`, which holds a `Trade` of bound 9, so its bounds are 3
/// and 9. A level between the two is refused, with the `Trade` and the fields
/// that lead to it.
#[test]
fn a_type_that_holds_itself_at_other_parameters_reaches_what_it_reaches_there() {
    let (codes, shown) = held(
        "above = tracked function (t: ThreadId, held: Far(t, 3)) -> (held: Far(t, 3)) {\n\
         \x20   keep(level = 10, held = held)\n\
         };\n",
    );
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
    for level in [4, 9] {
        let (codes, shown) = held(&format!(
            "between = tracked function (t: ThreadId, held: Far(t, 3)) -> (held: Far(t, 3)) {{\n\
             \x20   keep(level = {level}, held = held)\n\
             }};\n"
        ));
        assert_eq!(codes, vec!["LUS3006".to_string()], "{shown}");
        assert!(shown.contains("`Trade(Nat, Nat, 9)`"), "{shown}");
        assert!(shown.contains("`other.m`"), "{shown}");
    }
    let (codes, shown) = held(
        "first = tracked function (t: ThreadId, held: Far(t, 3)) -> (held: Far(t, 3)) {\n\
         \x20   keep(level = 3, held = held)\n\
         };\n",
    );
    assert_eq!(codes, vec!["LUS3006".to_string()], "{shown}");
    assert!(shown.contains("`Trade(Nat, Nat, 3)`"), "{shown}");
}

/// A reach that does not end stops at a limit, and the hole is not decided
/// (`lang.md` 3.6): no level is above every bound of `Grows(t, 3)`.
#[test]
fn a_reach_that_does_not_end_is_not_decided() {
    let (codes, shown) = held(
        "never = tracked function (t: ThreadId, held: Grows(t, 3)) -> (held: Grows(t, 3)) {\n\
         \x20   keep(level = 1000, held = held)\n\
         };\n",
    );
    assert_eq!(codes, vec!["LUS9002".to_string()], "{shown}");
}

/// A bound that is a binder inside the type is never below a level
/// (`lang.md` 3.6): nothing in the scope of the hole compares it.
#[test]
fn a_bound_that_a_field_gives_is_below_no_level() {
    let (codes, shown) = held(
        "given = tracked function (t: ThreadId, held: Given(t, 3)) -> (held: Given(t, 3)) {\n\
         \x20   keep(level = 1000, held = held)\n\
         };\n",
    );
    assert_eq!(codes, vec!["LUS3006".to_string()], "{shown}");
    assert!(shown.contains("whose bound a field gives"), "{shown}");
}

// ---- `depth` in any goal of 3.1 ---------------------------------------------

/// `depth(P)` is computed wherever it stands in a goal of 3.1 (`lang.md`
/// 3.6): the largest bound `P` reaches, and `ghost` where it reaches none, from
/// above and from below.
#[test]
fn depth_is_computed_in_any_goal_of_arithmetic() {
    passes(
        "one = function (t: ThreadId) -> Le(3, depth(Mask(t, .At(3)))) { _ };\n\
         none = function () -> Le(depth(Token), 0) { _ };\n\
         most = function (t: ThreadId) -> Le(depth((a: Mask(t, .At(2)), b: Mask(t, .At(5)))), 5) { _ };\n\
         least = function (t: ThreadId) -> Le(5, depth((a: Mask(t, .At(2)), b: Mask(t, .At(5))))) { _ };\n\
         either = function (t: ThreadId, k: Nat, m: Nat)\n\
         \x20   -> Le(k, depth((a: Mask(t, .At(k)), b: Mask(t, .At(m))))) { _ };\n\
         below = function (t: ThreadId, k: Nat, m: Nat, small: Le(k, 4), smaller: Le(m, 4))\n\
         \x20   -> Le(depth((a: Mask(t, .At(k)), b: Mask(t, .At(m)))), 4) { _ };\n",
    );
}

/// The larger of two bounds is no more than what the hypotheses say of
/// each: with nothing said of `m`, `depth` of a pair that holds `Mask(t, .At(m))`
/// is not below 4.
#[test]
fn the_depth_of_two_bounds_is_their_larger() {
    fails(
        "LUS3001",
        "open = function (t: ThreadId, k: Nat, m: Nat, small: Le(k, 4))\n\
         \x20   -> Le(depth((a: Mask(t, .At(k)), b: Mask(t, .At(m)))), 4) { _ };\n",
    );
}

/// On a type variable `depth(P)` is an atom, as it is in `Lt(depth(P),
/// level)`.
#[test]
fn depth_of_a_type_variable_is_an_atom_in_any_goal() {
    fails(
        "LUS3001",
        "open = function (P: tracked Type) -> Le(depth(P), 0) { _ };\n",
    );
    passes("same = function (P: tracked Type) -> Le(depth(P), depth(P)) { _ };\n");
}
