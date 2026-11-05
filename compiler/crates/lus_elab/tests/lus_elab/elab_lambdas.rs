//! What a lambda mentions of the enclosing scope (`lang.md` 2.5), from
//! source: a lambda that runs captures erased variables only, a lambda
//! where an erased value is expected only mentions the variables of the
//! scope, and no lambda captures a fact that is not objective (`lang.md`
//! 3.8).

use crate::elab_lib;
use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The prelude, with `Objective` as the library declares it.
const PRELUDE: &str = "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
     public Unit = ghost type { public Unit };\n\
     public Equal = type (T: Type = _, left: T, right: T) {\n\
     \x20   public Reflexivity: Self(left, left),\n\
     };\n\
     public external Objective: function (P: Type) -> ghost Type;\n";

/// The machine: `u64` and a sum.
const MACHINE: &str = crate::machine!(
    "\
     public external natural_sum: function (a: u64, b: u64) -> u64;\n"
);

/// The views of the library: `In(v)` says what its thread has seen, so it
/// is not objective; `ViewLessOrEqual` is a fact of no thread; `At(Q, v)` is `Q` as
/// a thread that has seen `v` holds it, and `at_step` works under a stamp.
const ATOMIC: &str = "public external View: ghost Type;\n\
     public external Token: tracked Type;\n\
     public external Fact: ghost Type;\n\
     public external In: function (v: View) -> ghost Type;\n\
     public external ViewLe: function (a: View, b: View) -> ghost Type;\n\
     public external At: function (P: tracked Type, v: View) -> tracked Type;\n\
     public external at_elimination: tracked function (Q: tracked Type, v: View, saw: In(v), kept: At(Q, v))\n\
     \x20   -> (held: Q);\n\
     public external at_step: tracked function (\n\
     \x20   Q: tracked Type,\n\
     \x20   R: tracked Type,\n\
     \x20   v: View,\n\
     \x20   w: View,\n\
     \x20   held: At(At(Q, v), w),\n\
     \x20   step: tracked function (held: At(Q, v)) -> (given: R),\n\
     ) -> (given: At(R, w));\n\
     public external Inside: function (at: u64, n: Natural) -> tracked Type;\n\
     public external family: tracked function (F: function (n: Natural) -> tracked Type) -> Fact;\n\
     public external apply: function (f: ghost function (v: u64) -> u64, a: u64) -> u64;\n\
     public external run: function (f: function (v: u64) -> u64, a: u64) -> u64;\n\
     public external lemma: tracked function (v: View, f: function (n: Natural) -> In(v)) -> Fact;\n\
     (Objective) = std.prelude;\n\
     public Sealed = ghost type (S: ghost Type) { Sealed(empty: S, plain: Objective(S)) };\n\
     public Open = ghost type (S: ghost Type) { public Open(empty: S, plain: Objective(S)) };\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Natural, Equal, Objective) = std.prelude;\n\
     (u64, natural_sum) = std.machine;\n\
     (View, Token, Fact, In, ViewLe, At, at_elimination, at_step) = std.atomic;\n\
     (Inside, family, apply, run, lemma, Sealed, Open) = std.atomic;\n";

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

// ---- a lambda where an erased value is expected -------------------------------

/// A lambda that is a family of types only mentions the variables of the
/// enclosing scope, of any class: `x` runs, and it is mentioned as it is in
/// any type.
#[test]
fn a_lambda_that_is_a_family_mentions_a_variable_that_runs() {
    passes(
        "typed = function (x: u64) -> u64 {\n\
         \x20   seen = family(F = function (n) { Inside(x, n) });\n\
         \x20   x\n\
         };\n",
    );
}

/// A lambda given for a binder held at `ghost` whose type is a function type
/// that runs is erased too, and LUS4004 is not for it.
#[test]
fn a_lambda_for_a_binder_held_at_zero_mentions_a_variable_that_runs() {
    passes(
        "erased = function (x: u64, y: u64) -> u64 {\n\
         \x20   apply(a = y, f = function (v) { natural_sum(a = v, b = x) })\n\
         };\n",
    );
}

/// The same lambda where it runs captures `x`: LUS4004.
#[test]
fn a_lambda_that_runs_captures_no_variable_that_runs() {
    let text = fails(
        "LUS4004",
        "real = function (x: u64, y: u64) -> u64 {\n\
         \x20   run(f = function (v) { natural_sum(a = v, b = x) }, a = y)\n\
         };\n",
    );
    assert!(text.contains("variable: x"), "{text}");
}

// ---- what no lambda captures ----------------------------------------------------

/// `step` of `at_step` runs under the view of its stamp, which need not be
/// above `v`: with `seen: In(v)` captured it would give an `At(Token, w)`
/// that says nothing of the writes of `v`.
#[test]
fn a_lambda_for_a_tracked_function_type_captures_no_fact_of_its_thread() {
    let text = fails(
        "LUS4028",
        "bad = tracked function (v: View, w: View, seen: In(v), stamped: At(At(Token, v), w))\n\
         \x20   -> (given: At(Token, w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       (held = out) = at_elimination(saw = seen, kept = inner);\n\
         \x20       (given = out)\n\
         \x20   });\n\
         };\n",
    );
    assert!(text.contains("variable: seen"), "{text}");
    assert!(text.contains("main.lus:8:"), "{text}");
}

/// An erased lambda captures none either.
#[test]
fn an_erased_lambda_captures_no_fact_of_its_thread() {
    let text = fails(
        "LUS4028",
        "bad = tracked function (v: View, seen: In(v)) -> Fact {\n\
         \x20   lemma(f = function (n) { seen })\n\
         };\n",
    );
    assert!(text.contains("variable: seen"), "{text}");
    assert!(text.contains("part: In"), "{text}");
}

/// A local function is a function value too, and captures none.
#[test]
fn a_local_function_captures_no_fact_of_its_thread() {
    let text = fails(
        "LUS4028",
        "bad = tracked function (v: View, seen: In(v)) -> Fact {\n\
         \x20   inner = function (n: Natural) -> In(v) { seen };\n\
         \x20   lemma(f = inner)\n\
         };\n",
    );
    assert!(text.contains("variable: seen"), "{text}");
}

/// The error shows the part of the type that is not objective, and the
/// field it stands in.
#[test]
fn the_error_shows_the_part_that_is_not_objective() {
    let text = fails(
        "LUS4028",
        "bad = tracked function (v: View, both: (less_or_equal: ViewLe(v, v), saw: In(v))) -> Fact {\n\
         \x20   lemma(f = function (n) { both.saw })\n\
         };\n",
    );
    assert!(text.contains("variable: both"), "{text}");
    assert!(text.contains("part: In"), "{text}");
    assert!(text.contains("field: saw"), "{text}");
}

/// A fact that is objective is captured: a `ViewLessOrEqual` and any other declared
/// type of class `ghost` are the same for every thread.
#[test]
fn a_lambda_captures_a_fact_that_is_objective() {
    passes(
        "fine = tracked function (v: View, w: View, less_or_equal: ViewLe(v, w), known: Fact,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       shown: ViewLe(v, w) = less_or_equal;\n\
         \x20       also: Fact = known;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
}

/// Where `Objective` is not decided for the type of the variable, a type
/// variable of sort `ghost Type`, the capture needs the fact `Objective(P)` in
/// scope.
#[test]
fn a_capture_of_a_type_that_is_not_decided_needs_the_fact_in_scope() {
    let text = fails(
        "LUS4028",
        "open = tracked function (P: ghost Type, v: View, w: View, p: P,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       again: P = p;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
    assert!(text.contains("variable: p"), "{text}");
    assert!(text.contains("objective: not decided"), "{text}");
    passes(
        "closed = tracked function (P: ghost Type, objective: Objective(P), v: View, w: View, p: P,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       again: P = p;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
}

/// A fact `Objective(P)` that a record in scope holds in a field is in
/// scope, as one a variable holds is (`lang.md` 3.8): a generic record
/// carries the fact of its own parameter, and a lambda captures a value of
/// that type wherever the record is.
#[test]
fn a_fact_in_a_field_of_a_record_in_scope_allows_the_capture() {
    passes(
        "Law = ghost type (S: ghost Type) { public Law(empty: S, plain: Objective(S)) };\n\
         closed = tracked function (S: ghost Type, law: Law(S), v: View, w: View, p: S,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       again: S = p;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
    passes(
        "Law = ghost type (S: ghost Type) { public Law(empty: S, plain: Objective(S)) };\n\
         nested = tracked function (S: ghost Type, both: (law: Law(S), less_or_equal: Fact), v: View, w: View,\n\
         \x20   p: S, stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       again: S = p;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
}

/// The field says it of one type: a record that holds the fact of another
/// type, or no fact, leaves the capture not decided.
#[test]
fn a_field_of_another_type_does_not_allow_the_capture() {
    let text = fails(
        "LUS4028",
        "Law = ghost type (S: ghost Type) { public Law(empty: S, plain: Objective(S)) };\n\
         open = tracked function (S: ghost Type, P: ghost Type, law: Law(S), v: View, w: View, p: P,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       again: P = p;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
    assert!(text.contains("variable: p"), "{text}");
    assert!(text.contains("objective: not decided"), "{text}");
    let text = fails(
        "LUS4028",
        "Bare = ghost type (S: ghost Type) { public Bare(empty: S) };\n\
         open = tracked function (S: ghost Type, bare: Bare(S), v: View, w: View, p: S,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       again: S = p;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
    assert!(text.contains("variable: p"), "{text}");
}

/// A fact is read through the field of a record only where the constructor
/// of the record is visible, by the path rule of `lang.md` 2.10: `Sealed` of
/// another module keeps its `plain` to itself, and `Open` gives it.
#[test]
fn a_fact_in_a_field_is_read_only_where_its_constructor_is_visible() {
    let text = fails(
        "LUS4028",
        "sealed = tracked function (S: ghost Type, law: Sealed(S), v: View, w: View, p: S,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       again: S = p;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
    assert!(text.contains("variable: p"), "{text}");
    passes(
        "open = tracked function (S: ghost Type, law: Open(S), v: View, w: View, p: S,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       again: S = p;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
}

// ---- what a hole inside a lambda mentions ---------------------------------------

/// A hole that the checker decides inside a lambda mentions what its goal
/// and the hypotheses it read mention, and nothing else of the scope
/// (`lang.md` 2.5): `seen` is in scope where the hole stands, the hole does
/// not read it, and the lambda does not capture it.
#[test]
fn a_decided_hole_inside_a_lambda_does_not_capture_the_scope() {
    passes(
        "external flip: tracked function (a: Natural, b: Natural, same: b == a) -> Fact;\n\
         fine = tracked function (v: View, w: View, a: Natural, b: Natural, known: a == b,\n\
         \x20   seen: In(v), stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       shown = flip(a = a, b = b);\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
}

/// A path names its field and not all of the variable (`lang.md` 2.10): a
/// lambda that names `pair.n` captures a `Natural`, and one that names
/// `pair.seen` captures the `In`.
#[test]
fn a_lambda_that_names_a_field_of_a_local_captures_that_field() {
    let lambda = |field: &str| {
        format!(
            "open = tracked function (v: View, w: View, pair: (n: Natural, seen: In(v)),\n\
             \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {{\n\
             \x20   at_step(held = stamped, step = function (held = inner) {{\n\
             \x20       same: pair.{field} == pair.{field} = .Reflexivity;\n\
             \x20       (given = inner)\n\
             \x20   }});\n\
             }};\n"
        )
    };
    passes(&lambda("n"));
    let text = fails("LUS4028", &lambda("seen"));
    assert!(text.contains("variable: pair"), "{text}");
    assert!(text.contains("field: seen"), "{text}");
}

/// A hole whose goal names `pair.n` mentions that field, as the path
/// written in the lambda does, and not all of `pair`, which holds an `In`.
#[test]
fn a_hole_in_a_lambda_that_names_a_field_of_a_local_mentions_that_field() {
    passes(
        "external proves: tracked function (x: Natural, f: function (y: Natural) -> x == x) -> Fact;\n\
         open = tracked function (v: View, pair: (n: Natural, seen: In(v))) -> Fact {\n\
         \x20   proves(x = pair.n, f = function (y) { _ })\n\
         };\n",
    );
}

// ---- a lambda whose binders a token of the call fixes ---------------------------

/// A lambda for a tracked function type whose type still holds an unknown
/// is checked after the tokens of its call are found (`lang.md` 2.3): the
/// call leaves `kept` out, the token found fixes `P`, and the body builds
/// its result from the fields of the binder it did not name.
#[test]
fn a_lambda_is_checked_after_the_token_that_fixes_its_binders() {
    passes(
        "external Other: tracked Type;\n\
         external under: tracked function (\n\
         \x20   P: tracked Type,\n\
         \x20   Q: tracked Type,\n\
         \x20   v: View,\n\
         \x20   kept: At(P, v),\n\
         \x20   step: tracked function (held: P) -> (got: Q),\n\
         ) -> (kept: At(Q, v));\n\
         fine = tracked function (v: View, both: At((a: Token, b: Other), v))\n\
         \x20   -> (kept: At((b: Other, a: Token), v)) {\n\
         \x20   under(Q = (b: Other, a: Token), step = function () { });\n\
         };\n",
    );
}

// ---- a variable of a type that 3.8 does not decide, or not objective -----------

/// A call may give `T: Type` an `In`, so a variable of type `T` is read as a
/// fact (`lang.md` 2.5): its capture needs `Objective(T)` in scope.
#[test]
fn a_capture_of_a_variable_of_a_class_not_known_needs_the_fact_in_scope() {
    let text = fails(
        "LUS4028",
        "open = tracked function (T: Type, head: ghost T, v: View, w: View,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       same: head == head = .Reflexivity;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
    assert!(text.contains("variable: head"), "{text}");
    assert!(text.contains("objective: not decided"), "{text}");
    passes(
        "closed = tracked function (T: Type, objective: Objective(T), head: ghost T, v: View, w: View,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       same: head == head = .Reflexivity;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
}

/// A type of any class is read by `Objective` (`lang.md` 2.5): a variable
/// of `T: free Type` may be `(n: u64, seen: In(v))` at a call, so its capture
/// needs `Objective(T)` in scope.
#[test]
fn a_capture_of_a_variable_of_a_type_that_runs_needs_the_fact_in_scope() {
    let text = fails(
        "LUS4028",
        "copied = tracked function (T: free Type, head: ghost T, v: View, w: View,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       same: head == head = .Reflexivity;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
    assert!(text.contains("variable: head"), "{text}");
    passes(
        "copied = tracked function (T: free Type, objective: Objective(T), head: ghost T, v: View,\n\
         \x20   w: View, stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       same: head == head = .Reflexivity;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
}

/// A tuple of class `free` that holds an `In`, and a tuple of a token and an
/// `In`, are not objective, whatever their class (`lang.md` 2.5).
#[test]
fn a_tuple_that_holds_a_fact_of_its_thread_is_not_captured_whatever_its_class() {
    for ty in ["(n: u64, seen: In(v))", "(t: Token, x: In(v))"] {
        let text = fails(
            "LUS4028",
            &format!(
                "open = tracked function (v: View, w: View, both: ghost {ty},\n\
                 \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {{\n\
                 \x20   at_step(held = stamped, step = function (held = inner) {{\n\
                 \x20       same: both == both = .Reflexivity;\n\
                 \x20       (given = inner)\n\
                 \x20   }});\n\
                 }};\n"
            ),
        );
        assert!(text.contains("variable: both"), "{text}");
        assert!(text.contains("objective: no"), "{text}");
    }
}

/// A call at a known type decides the fact as a hole: the caller of a
/// generic definition that owes `Objective(T)` writes nothing.
#[test]
fn a_call_at_a_known_type_writes_no_fact_of_objective() {
    passes(
        "copied = tracked function (T: free Type, objective: Objective(T), head: ghost T, v: View,\n\
         \x20   w: View, stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       same: head == head = .Reflexivity;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n\
         caller = tracked function (n: ghost u64, v: View, w: View, stamped: At(At(Token, v), w))\n\
         \x20   -> (given: At(At(Token, v), w)) {\n\
         \x20   copied(T = u64, head = n, stamped = stamped);\n\
         };\n",
    );
}

/// `tracked Type` holds the types of class `ghost` too, so a variable of
/// `T: tracked Type` may be a fact (`lang.md` 2.5): its capture needs
/// `Objective(T)` in scope.
#[test]
fn a_capture_of_a_variable_of_a_tracked_sort_needs_the_fact_in_scope() {
    let text = fails(
        "LUS4028",
        "open = tracked function (T: tracked Type, head: ghost T, v: View, w: View,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       same: head == head = .Reflexivity;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
    assert!(text.contains("variable: head"), "{text}");
    passes(
        "closed = tracked function (T: tracked Type, objective: Objective(T), head: ghost T,\n\
         \x20   v: View, w: View, stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       same: head == head = .Reflexivity;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
}

/// The same for `T: linear Type`: no sort exempts a type variable.
#[test]
fn a_capture_of_a_variable_of_a_sort_in_the_program_needs_the_fact_in_scope() {
    let text = fails(
        "LUS4028",
        "held = tracked function (T: linear Type, head: ghost T, v: View, w: View,\n\
         \x20   stamped: At(At(Token, v), w)) -> (given: At(At(Token, v), w)) {\n\
         \x20   at_step(held = stamped, step = function (held = inner) {\n\
         \x20       same: head == head = .Reflexivity;\n\
         \x20       (given = inner)\n\
         \x20   });\n\
         };\n",
    );
    assert!(text.contains("variable: head"), "{text}");
}

// ---- a lambda in an erased function ---------------------------------------------

/// An erased function may give a function value, so a lambda in it captures
/// no fact that is not objective (`lang.md` 2.5): `leak` would give `In(v)`
/// to any thread that holds its result.
#[test]
fn a_lambda_in_an_erased_function_captures_no_fact_of_its_thread() {
    let text = fails(
        "LUS4028",
        "leak = function (v: View = _, seen: In(v)) -> (f: function (n: Natural) -> In(v)) {\n\
         \x20   (f = function (n) { seen })\n\
         };\n",
    );
    assert!(text.contains("variable: seen"), "{text}");
}

/// A field that a branch of an erased function binds is in scope as a
/// binder of the function is: its capture is read by its type.
#[test]
fn a_lambda_in_an_erased_function_captures_no_field_of_a_class_not_known() {
    let text = fails(
        "LUS4028",
        "Box = ghost type (T: Type) { public Box(item: T) };\n\
         inside = function (T: Type = _, b: Box(T) = _) -> b == b {\n\
         \x20   match b {\n\
         \x20       .Box(item) {\n\
         \x20           f = function (n: Natural) -> item == item { .Reflexivity };\n\
         \x20           .Reflexivity\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
    assert!(text.contains("variable: item"), "{text}");
    passes(
        "Box = ghost type (T: Type) { public Box(item: T) };\n\
         inside = function (T: Type = _, objective: Objective(T), b: Box(T) = _) -> b == b {\n\
         \x20   match b {\n\
         \x20       .Box(item) {\n\
         \x20           f = function (n: Natural) -> item == item { .Reflexivity };\n\
         \x20           .Reflexivity\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
}

// ---- a mention in the type of a binder ------------------------------------------

/// A capture is any mention in the term of a lambda (`lang.md` 2.5): the type
/// of a binder of the lambda mentions `seen` as its body would.
#[test]
fn a_lambda_whose_binder_type_mentions_a_fact_of_its_thread_captures_it() {
    let text = fails(
        "LUS4028",
        "binder = function (v: View = _, seen: In(v) = _) -> (f: function (p: seen == seen) -> Unit) {\n\
         \x20   (f = function (p: seen == seen) { .Unit })\n\
         };\n",
    );
    assert!(text.contains("variable: seen"), "{text}");
}

/// A local function is read the same way: the type of its binder mentions
/// `seen`.
#[test]
fn a_local_function_whose_binder_type_mentions_a_fact_of_its_thread_captures_it() {
    let text = fails(
        "LUS4028",
        "local = tracked function (v: View, seen: In(v)) {\n\
         \x20   inner = function (p: seen == seen) -> Unit { .Unit };\n\
         };\n",
    );
    assert!(text.contains("variable: seen"), "{text}");
}

/// A binder type over a variable whose type 3.8 does not decide needs the
/// fact in scope, as a mention in the body does.
#[test]
fn a_binder_type_over_a_type_variable_needs_the_fact_in_scope() {
    let text = fails(
        "LUS4028",
        "open = function (T: Type = _, x: T = _) -> (f: function (p: x == x) -> Unit) {\n\
         \x20   (f = function (p: x == x) { .Unit })\n\
         };\n",
    );
    assert!(text.contains("variable: x"), "{text}");
    passes(
        "closed = function (T: Type = _, objective: Objective(T), x: T = _)\n\
         \x20   -> (f: function (p: x == x) -> Unit) {\n\
         \x20   (f = function (p: x == x) { .Unit })\n\
         };\n",
    );
}

// ---- a tuple type over a type variable ------------------------------------------

/// Two tuple types are the same when their fields have the same types in
/// the same order (`lang.md` 2.13). A field of a type variable is read at
/// each instance (`lang.md` 1.2): where `Q` is a fact, `(left: P, right: Q)`
/// is the tuple type that writes the fact, whose field is left out.
#[test]
fn a_tuple_type_over_a_type_variable_is_the_tuple_type_of_its_instance() {
    passes(
        "external apart: tracked function (\n\
         \x20   P: tracked Type,\n\
         \x20   Q: tracked Type,\n\
         \x20   v: View,\n\
         \x20   kept: At((left: P, right: Q), v),\n\
         ) -> (left: At(P, v), right: At(Q, v));\n\
         fine = tracked function (v: View, told: At((left: Token, right: Fact), v))\n\
         \x20   -> (left: At(Token, v), right: At(Fact, v)) {\n\
         \x20   apart(kept = told);\n\
         };\n",
    );
}

// ---- a token held at `ghost` ----------------------------------------------------------

/// What a lambda captures is held at `ghost`, and a token held at `ghost` is no
/// resource and gives no fact (`lang.md` 2.5): a record that holds a token
/// is captured, and one that holds a fact beside it is not.
#[test]
fn a_captured_token_is_held_at_zero_and_a_captured_fact_is_not_objective() {
    passes(
        "Holder = tracked type { public Holder(n: u64, token: Token) };\n\
         token = function (h: ghost Holder = _) -> (f: function (p: h == h) -> Unit) {\n\
         \x20   (f = function (p: h == h) { .Unit })\n\
         };\n",
    );
    let text = fails(
        "LUS4028",
        "Mixed = tracked type (v: View) { public Mixed(token: Token, seen: In(v)) };\n\
         fact = function (v: View = _, m: ghost Mixed(v) = _) -> (f: function (p: m == m) -> Unit) {\n\
         \x20   (f = function (p: m == m) { .Unit })\n\
         };\n",
    );
    assert!(text.contains("variable: m"), "{text}");
}
