//! A mark on a type of a class not known, read at each instance (`lang.md`
//! 1.2), a binder whose type is `Unit` at a call, and a default on an
//! implicit binder (`lang.md` 2.3), from source.
//!
//! Every test runs over one small library, the module `std.tokens`, whose
//! `fence` takes and gives what its order says: each of its four binders
//! and fields is a `match` on the order whose branches differ, so each
//! writes `tracked`.

use crate::elab_lib;
use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The prelude: `Unit` is a fact, as the library writes it.
const PRELUDE: &str = "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
     public Unit = ghost type { public Unit };\n";

/// The machine: `u64` and one value of it.
const MACHINE: &str = crate::machine!("public one: u64 = 1;\n");

/// The library. `Token` is a token and `Fact` a fact. `Pending(P)` and
/// `Released(Q)` are tokens over a type that is not in the program.
/// `fence(.Left)` takes a `Pending(P)` and gives a `P`; `fence(.Right)`
/// takes a `Q` and gives a `Released(Q)`. `bounded` takes a `Mask` whose
/// bound has a default.
const TOKENS: &str = "(Unit, Natural) = std.prelude;\n\
     public external Token: tracked Type;\n\
     public external Fact: ghost Type;\n\
     public Side = ghost type { public Left, public Right };\n\
     public external Pending: function (P: tracked Type) -> tracked Type;\n\
     public external Released: function (Q: tracked Type) -> tracked Type;\n\
     public external Mask: function (bound: Natural) -> tracked Type;\n\
     public external fence: function (\n\
     \x20   order: constant Side,\n\
     \x20   P: tracked Type = Unit,\n\
     \x20   Q: tracked Type = Unit,\n\
     \x20   pending: tracked match order { .Left { Pending(P) } .Right { Unit } },\n\
     \x20   held: tracked match order { .Left { Unit } .Right { Q } },\n\
     ) -> (\n\
     \x20   got: tracked match order { .Left { P } .Right { Unit } },\n\
     \x20   released: tracked match order { .Left { Unit } .Right { Released(Q) } },\n\
     );\n\
     public external drop: tracked function (Q: tracked Type, gone: Released(Q));\n\
     public external bounded: tracked function (bound: Natural = .Zero, mask: Mask(bound)) -> (mask);\n\
     public external fresh: tracked function (bound: Natural = .Zero) -> (mask: Mask(bound));\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Unit, Natural) = std.prelude;\n\
     (u64) = std.machine;\n\
     (Token, Fact, Side, Pending, Released, Mask, fence, drop, bounded, fresh) = std.tokens;\n";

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

// ---- a binder whose type is `Unit` at the call ---------------------------------

/// `fence(.Left)` takes a `Pending(P)` and gives a `P`. `held` is `Unit`
/// there, so the call leaves it out and the checker builds it; `released`
/// is `Unit` there, so the pattern leaves it out and nothing comes into
/// scope (`lang.md` 2.3).
#[test]
fn a_binder_and_a_field_of_type_unit_at_the_call_are_left_out() {
    passes(
        "acquire = function (waiting: Pending(Token)) -> (got: Token) {\n\
         \x20   (got = out) = fence(order = .Left, pending = waiting);\n\
         \x20   (got = out)\n\
         };\n\
         release = function (mine: Token) -> (released: Released(Token)) {\n\
         \x20   (released = out) = fence(order = .Right, held = mine);\n\
         \x20   (released = out)\n\
         };\n",
    );
}

/// The field that is no `Unit` there is a token: left in scope with no
/// use, it is the usage error of `lang.md` 1.1.
#[test]
fn the_field_that_is_a_token_at_the_call_is_counted() {
    let text = fails(
        "LUS4001",
        "leak = function (waiting: Pending(Token), x: u64) -> u64 {\n\
         \x20   (got = out) = fence(order = .Left, pending = waiting);\n\
         \x20   x\n\
         };\n",
    );
    assert!(text.contains("out"), "{text}");
}

/// Where the type at the instance is of class `ghost`, the binder holds a fact
/// and nothing is counted (`lang.md` 1.2): the `got` of a `Pending(Fact)`
/// is a `Fact`, which nothing has to use, and a `Fact` given for `held` is
/// only mentioned.
#[test]
fn a_tracked_binder_holds_a_fact_where_its_type_is_of_class_zero() {
    passes(
        "quiet = function (waiting: Pending(Fact), x: u64) -> u64 {\n\
         \x20   (got = seen) = fence(order = .Left, pending = waiting);\n\
         \x20   x\n\
         };\n\
         publish = function (known: Fact) -> (released: Released(Fact)) {\n\
         \x20   (released = out) = fence(order = .Right, held = known);\n\
         \x20   (released = out)\n\
         };\n",
    );
}

/// In a generic body the type counts as `linear`, and the binder is held as its
/// mark says: a `Q` given for `held` is used by the call.
#[test]
fn a_tracked_binder_counts_in_a_generic_body() {
    passes(
        "release = function (Q: tracked Type, mine: tracked Q) -> (released: Released(Q)) {\n\
         \x20   (released = out) = fence(order = .Right, held = mine);\n\
         \x20   (released = out)\n\
         };\n",
    );
    let text = fails(
        "LUS4001",
        "twice = function (Q: tracked Type, mine: tracked Q) -> (released: Released(Q)) {\n\
         \x20   (released = first) = fence(order = .Right, held = mine);\n\
         \x20   (released = out) = fence(order = .Right, held = mine);\n\
         \x20   drop(gone = first);\n\
         \x20   (released = out)\n\
         };\n",
    );
    assert!(text.contains("mine"), "{text}");
}

// ---- the marks on a type of a class not known -----------------------------------

/// `tracked` and `linear` are accepted on a type whose class a sort only says
/// what it counts as, and are errors on a type whose class is known
/// (`lang.md` 1.2).
#[test]
fn a_mark_is_accepted_on_a_type_that_only_counts_as_its_class() {
    passes(
        "external keep: tracked function (Q: tracked Type, mine: tracked Q) -> (mine);\n\
         external once: function (T: linear Type, x: linear T) -> T;\n",
    );
    fails(
        "LUS2018",
        "external keep: tracked function (mine: tracked Token) -> (mine);\n",
    );
    fails(
        "LUS2018",
        "external keep: tracked function (known: tracked Fact) -> Fact;\n",
    );
}

// ---- a default on an implicit binder ------------------------------------------

/// Unification comes first (`lang.md` 2.3): the `Pending` that is given
/// fixes `P`, whose default is not put in, and no type of the call mentions
/// `Q`, which takes its default.
#[test]
fn a_default_is_what_the_call_gets_where_nothing_fixes_the_binder() {
    passes(
        "acquire = function (P: tracked Type, waiting: Pending(P)) -> (got: P) {\n\
         \x20   (got = out) = fence(order = .Left, pending = waiting);\n\
         \x20   (got = out)\n\
         };\n",
    );
}

/// A token the search finds fixes the binder too: the default comes after
/// the search.
#[test]
fn a_token_found_fixes_a_binder_before_its_default() {
    passes(
        "found = function (P: tracked Type, waiting: Pending(P)) -> (got: P) {\n\
         \x20   (got = out) = fence(order = .Left);\n\
         \x20   (got = out)\n\
         };\n\
         bound = tracked function (n: Natural, mask: Mask(n)) -> (mask) {\n\
         \x20   bounded();\n\
         };\n",
    );
}

/// Of an erased callee too: the expected type fixes `k`, and its default is
/// not put in. Where nothing fixes it, the call gets the default.
#[test]
fn the_expected_type_fixes_a_binder_of_an_erased_callee_before_its_default() {
    let key = "Key = type (k: Natural) { Key };\n\
               make = function (k: Natural = .Zero) -> Key(k) { .Key };\n";
    passes(&format!(
        "{key}one = function () -> Key(.Successor(.Zero)) {{\n\
         \x20   make()\n\
         }};\n"
    ));
    passes(&format!(
        "{key}zero = function () -> Key(.Zero) {{\n\
         \x20   made = make();\n\
         \x20   made\n\
         }};\n"
    ));
}

/// A binder of an erased callee that a later binder's type names is
/// implicit, with a default or without (`lang.md` 2.3): a call leaves it
/// out, and the argument written in the place of the next binder fixes it
/// before its default is looked at.
#[test]
fn an_implicit_binder_with_a_default_is_left_out_and_found() {
    passes(
        "Key = type (k: Natural) { Key };\n\
         Tag = type (k: Natural = .Zero, key: Key(k)) { Tag };\n\
         one = function (mine: Key(.Successor(.Zero)), t: Tag(mine)) -> Tag(mine) {\n\
         \x20   t\n\
         };\n\
         given = function (mine: Key(.Successor(.Zero)), t: Tag(mine, k = .Successor(.Zero))) -> Tag(mine) {\n\
         \x20   t\n\
         };\n",
    );
}

/// The same of an erased function: `n` is left out, and `x` fixes it at one
/// before its default, zero, is looked at, so the call computes to one.
#[test]
fn an_implicit_binder_with_a_default_of_an_erased_function_is_found() {
    passes(
        "Box = ghost type (n: Natural) { Box };\n\
         count = function (n: Natural = .Zero, b: Box(n)) -> Natural { n };\n\
         left_out = function (x: Box(.Successor(.Zero))) -> Box(count(x)) { x };\n\
         written = function (x: Box(.Successor(.Zero))) -> Box(count(x, n = .Successor(.Zero))) { x };\n",
    );
}

/// A binder with a default that a later binder names under a defined
/// function, `n` in `Held(n)`, is positional (`lang.md` 2.3). Once a call
/// leaves it out, every later binder is written by name, and the defaulted
/// entries that are written come after the positional ones.
#[test]
fn a_positional_binder_after_a_default_left_out_is_written_by_name() {
    let pick = "Box = ghost type (n: Natural) { Box };\n\
                Held = function (n: Natural) -> Type { Box(n) };\n\
                pick = function (n: Natural = .Zero, m: Natural, ok: Held(n)) -> Natural { m };\n";
    passes(&format!(
        "{pick}left_out = function (h: Box(.Zero)) -> Natural {{ pick(m = .Zero, ok = h) }};\n\
         in_place = function (h: Box(.Successor(.Zero))) -> Natural {{ pick(.Successor(.Zero), .Zero, h) }};\n\
         by_name = function (h: Box(.Successor(.Zero))) -> Natural {{\n\
         \x20   pick(m = .Zero, ok = h, n = .Successor(.Zero))\n\
         }};\n"
    ));
    fails(
        "LUS2020",
        &format!(
            "{pick}early = function (h: Box(.Zero)) -> Natural {{ pick(n = .Zero, m = .Zero, ok = h) }};\n"
        ),
    );
    fails(
        "LUS2020",
        &format!(
            "{pick}kept = function (h: Box(.Zero)) -> Natural {{ pick(.Zero, m = .Zero, ok = h) }};\n"
        ),
    );
}

/// Where nothing fixes the binder the call gets the default: `fresh()` gives
/// a `Mask(.Zero)`.
#[test]
fn a_binder_that_nothing_fixes_takes_its_default() {
    passes(
        "zero = tracked function () -> (mask: Mask(.Zero)) {\n\
         \x20   fresh();\n\
         };\n",
    );
    fails(
        "LUS4018",
        "other = tracked function (n: Natural) -> (mask: Mask(.Successor(n))) {\n\
         \x20   fresh();\n\
         };\n",
    );
}
