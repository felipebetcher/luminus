//! Holes that stay open under the decided-proof rules (`lang.md` 3): which
//! types `OpenHoles` takes, what it leaves behind, and what a reader is told
//! about each one.
//!
//! The prelude of these tests states the goal forms the way the real one
//! does: `Le` and `Eq` are `type` definitions, `Lt` and `Not` are functions
//! and `NoSize` is an `axiom`, so each one is found by a different head.

mod elab_lib;

use elab_lib::{Out, files};

/// A prelude with the goal forms of `lang.md` section 3, as `prelude.lus`
/// writes them.
const GOALS: &str = "\
pub axiom Nat: Type;
pub axiom Unit: Type;
pub Empty = type { };
pub Not = function (P: Type) -> Type {
    function (proof: P) -> Empty;
};
pub Eq = type Eq(T: Type, left: T, right: T) {
    pub refl: Eq(T, left, left);
};
pub Le = type Le(m: Nat, n: Nat) {
    pub le_refl: Le(m, m);
};
pub Lt = function (m: Nat, n: Nat) -> Type {
    Le(m, n);
};
pub axiom NoSize: function (T: Type) -> Type;
";

/// One file of the caller's own against that prelude.
fn run(text: &str) -> Out {
    files(&[("lib/prelude.lus", GOALS), ("main.lus", text)])
}

/// A lemma that takes a proof of `goal`, and a definition that calls it with
/// a hole. The hole stands in an erased argument, which is where a proof
/// stands (`lang.md` 3.1). The two numbers are marked `*`, so that every
/// argument is positional whatever the goal mentions.
fn with_goal(goal: &str) -> Out {
    run(&format!(
        "\
pub lemma = function (* a: Nat, * b: Nat, proof: {goal}) -> Nat {{ a; }};
pub use_it = function (* a: Nat, * b: Nat) -> Nat {{
    lemma(a, b, _);
}};
"
    ))
}

// ---- which types are taken --------------------------------------------------

#[test]
fn a_hole_of_le_is_left_open_and_reported_as_arithmetic() {
    let out = with_goal("Le(a, b)");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.goals(), vec!["Le(a, b)"]);
    assert_eq!(out.hole_codes(), vec!["LUS3001"]);
}

#[test]
fn a_hole_of_lt_is_arithmetic_although_lt_is_a_definition() {
    let out = with_goal("Lt(a, b)");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.hole_codes(), vec!["LUS3001"]);
}

#[test]
fn a_hole_of_eq_is_reported_as_an_equality() {
    let out = with_goal("Eq(Nat, a, b)");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.goals(), vec!["Eq(Nat, a, b)"]);
    assert_eq!(out.hole_codes(), vec!["LUS3002"]);
}

#[test]
fn a_hole_of_not_takes_the_kind_of_what_it_denies() {
    let arithmetic = with_goal("Not(Le(a, b))");
    assert_eq!(arithmetic.codes(), Vec::<String>::new());
    assert_eq!(arithmetic.hole_codes(), vec!["LUS3001"]);
    let equality = with_goal("Not(Eq(Nat, a, b))");
    assert_eq!(equality.codes(), Vec::<String>::new());
    assert_eq!(equality.hole_codes(), vec!["LUS3002"]);
}

#[test]
fn a_hole_of_no_size_is_arithmetic() {
    let out = with_goal("NoSize(Nat)");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.hole_codes(), vec!["LUS3001"]);
}

#[test]
fn a_hole_whose_type_is_no_goal_form_stays_cannot_infer() {
    let out = with_goal("Unit");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert!(out.open_holes.is_empty(), "{:?}", out.goals());
}

#[test]
fn a_hole_of_a_type_the_prelude_does_not_name_stays_cannot_infer() {
    // `Below` has the shape of a proposition and is not one of the names of
    // `lang.md` section 3, so nothing decides it.
    let out = run("\
pub Below = type Below(m: Nat, n: Nat) { pub here: Below(m, m); };
pub lemma = function (* a: Nat, * b: Nat, proof: Below(a, b)) -> Nat { a; };
pub use_it = function (* a: Nat, * b: Nat) -> Nat {
    lemma(a, b, _);
};
");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert!(out.open_holes.is_empty());
}

#[test]
fn a_hole_of_a_function_type_to_a_goal_form_is_decided_under_its_parameters() {
    // `flat: function (b: Nat) -> Le(a, b)` is one proof for every `b`, so it
    // is decided under its parameter (`lang.md` section 3). What the hole has
    // to prove is the type as it was written, the parameter included: a goal
    // of `Le(a, b)` alone would speak of a `b` that stands nowhere.
    let out = run("\
pub lemma = function (* a: Nat, flat: function (b: Nat) -> Le(a, b)) -> Nat { a; };
pub use_it = function (* a: Nat, known: Le(a, a)) -> Nat {
    lemma(a, _);
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.goals(), vec!["function (b: Nat) -> Le(a, b)"]);
    assert_eq!(out.hole_codes(), vec!["LUS3001"]);
    // The hypotheses are the locals of the place the `_` was written, and the
    // parameter of the written type is no local of that place.
    let hypotheses: Vec<Vec<String>> = out
        .open_holes
        .iter()
        .map(|hole| hole.hypotheses.clone())
        .collect();
    assert_eq!(hypotheses, vec![vec!["known: Le(a, a)".to_string()]]);
}

#[test]
fn a_hole_of_a_function_type_to_no_goal_form_is_still_an_unknown() {
    // The result is a plain type, so nothing of section 3 decides it and the
    // definition reports the unknown it really has.
    let out = run("\
pub lemma = function (make: function (b: Nat) -> Nat) -> Nat { make(zero); };
pub use_it = function () -> Nat {
    lemma(_);
};
");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert!(out.open_holes.is_empty());
}

// ---- what is reported -------------------------------------------------------

#[test]
fn an_open_hole_lists_the_hypotheses_in_scope_by_name_and_type() {
    let out = run("\
pub lemma = function (* a: Nat, * b: Nat, proof: Le(a, b)) -> Nat { a; };
pub use_it = function (* a: Nat, * b: Nat, known: Le(a, b), other: Nat) -> Nat {
    lemma(a, b, _);
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let hypotheses: Vec<Vec<String>> = out
        .open_holes
        .iter()
        .map(|hole| hole.hypotheses.clone())
        .collect();
    // Only the binders whose own type is a goal form are hypotheses, and each
    // one is written under the binders before it.
    assert_eq!(hypotheses, vec![vec!["known: Le(a, b)".to_string()]]);
}

#[test]
fn an_open_hole_points_at_the_hole_and_not_at_the_call() {
    let text = "\
pub lemma = function (* a: Nat, * b: Nat, proof: Le(a, b)) -> Nat { a; };
pub use_it = function (* a: Nat, * b: Nat) -> Nat {
    lemma(a, b, _);
};
";
    let out = run(text);
    let Some(hole) = out.open_holes.first() else {
        panic!("no hole was left open");
    };
    // The `_` is one byte, and the call is the whole statement.
    assert_eq!(hole.loc.span.len(), 1, "the error covers the `_`");
}

#[test]
fn a_decided_hole_prints_as_a_hole_in_the_core() {
    let out = with_goal("Le(a, b)");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump.contains("lemma(a, b, _)"),
        "the dump does not write the hole back: {}",
        out.dump
    );
}

// ---- two holes of one goal ---------------------------------------------------

#[test]
fn two_holes_of_one_goal_are_convertible() {
    // Each definition leaves a hole of its own open, so the two calls of
    // `lemma` differ only in which decided hole stands in them. They are one
    // proof (`lang.md` 3.1), so `refl` checks.
    let out = run("\
pub axiom lemma: function (* a: Nat, * b: Nat, proof: Le(a, b)) -> Nat;
pub first = function (* a: Nat, * b: Nat) -> Nat { lemma(a, b, _); };
pub second = function (* a: Nat, * b: Nat) -> Nat { lemma(a, b, _); };
pub same = function (* a: Nat, * b: Nat) -> Eq(Nat, first(a, b), second(a, b)) {
    refl;
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.open_holes.len(), 2, "{:?}", out.goals());
}

// ---- nothing to decide -------------------------------------------------------

#[test]
fn a_program_with_no_hole_leaves_none_open() {
    let out = run("pub axiom free: Nat;\npub n: Nat = free;\n");
    assert!(out.open_holes.is_empty());
}
