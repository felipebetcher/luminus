//! The context, the names, the expressions with no
//! inductive type, plain blocks, and the top level.
//!
//! The section for unresolved metavariables at the end holds the tests that need a
//! metavariable to be solved. They are gated on `elab_lib::SOLVES`, which the
//! incomplete unifier makes false.

mod elab_lib;

use std::path::PathBuf;

use elab_lib::{Out, SOLVES, files, main};
use lus_core::ids::{Lvl, Mark as CoreMark, Origin};
use lus_core::print::PrintOptions;
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::{Elim, Value};
use lus_elab::ctx::Ctx;
use lus_elab::function::Mentions;
use lus_syntax::ast::{Ast, Binder, Expr, ExprId, Stmt};
use lus_syntax::intern::{Interner, Symbol};

// ---- `Type` and the levels --------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_type_is_a_sort_and_takes_a_level_above_it() {
    let out = main("pub axiom T: Type;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "axiom T : Type\n");
}

#[test]
#[ignore = "LATER: E2"]
fn a_type_in_a_type_makes_a_cycle_of_levels_impossible() {
    // `Type` at one level is a value of `Type` at a higher one, and the two
    // are apart, so nothing here is a cycle.
    let out = main("pub axiom T: Type;\npub axiom U: T;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn the_levels_of_a_type_and_of_its_own_type_are_apart() {
    // `Type` makes two levels and one `<` edge between them, and nothing
    // closes a cycle.
    let out = files(&[("lib/prelude.lus", ""), ("main.lus", "pub x = Type;\n")]);
    assert_eq!(out.codes(), Vec::<String>::new());
    // `Type` makes the level it stands for and the one above it, and the `<`
    // between them is an edge.
    assert!(out.levels.0 >= 2, "levels: {:?}", out.levels);
    assert!(out.levels.1 >= 1, "edges: {:?}", out.levels);
}

#[test]
fn levels_that_need_each_other_around_a_cycle_are_an_error() {
    // `Y` asks for the type of `X`, which is `Type` one level above the one
    // `X` stands for, and the value is `X` itself.
    let out = files(&[
        ("lib/prelude.lus", ""),
        ("main.lus", "pub X = Type;\npub Y: X = X;\n"),
    ]);
    assert_eq!(out.codes(), vec!["LUS2006"]);
    assert_eq!(out.field("definitions"), vec!["X", "Y"]);
    assert!(!out.only().notes.is_empty());
}

// ---- holes ------------------------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_hole_that_nothing_fills_is_cannot_infer() {
    let out = main("pub axiom T: Type;\npub f: T = _;\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    // The error points at the hole, not at the name of the definition.
    let span = out.only().loc.span;
    assert_eq!(span.len(), 1, "the error covers `_`");
    assert_eq!(out.holes, 1, "the place of the hole is kept");
}

#[test]
#[ignore = "LATER: E2"]
fn an_unknown_is_numbered_from_the_first_one_of_its_definition() {
    // Each definition counts its own unknowns, so `?0` is the first one of
    // the definition it stands in and not the first one of the run: what a
    // reader sees does not move when a definition before it is edited.
    let out = main("pub axiom T: Type;\npub one: T = _;\npub two: T = _;\n");
    assert_eq!(out.codes(), vec!["LUS2002", "LUS2002"]);
    let unknowns: Vec<Vec<String>> = out
        .diagnostics
        .iter()
        .map(|diag| elab_lib::field(diag, "unknown"))
        .collect();
    assert_eq!(unknowns, vec![vec!["?0"], vec!["?0"]]);
}

// ---- numbers ----------------------------------------------------------------

#[test]
fn a_number_against_nat_is_a_nat() {
    let out = main("pub n: Nat = 3;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = 3\n");
}

#[test]
fn a_number_against_u64_is_a_machine_integer() {
    let out = main("pub n: u64 = 3;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : u64\nn = 3\n");
}

#[test]
fn a_u64_literal_that_does_not_fit_is_an_error() {
    let out = main("pub n: u64 = 18446744073709551616;\n");
    assert_eq!(out.codes(), vec!["LUS2015"]);
    assert_eq!(out.field("literal"), vec!["18446744073709551616"]);
    // One less fits.
    let ok = main("pub n: u64 = 18446744073709551615;\n");
    assert_eq!(ok.codes(), Vec::<String>::new());
}

/// The three forms that take their type from where they are used, each with
/// a type that is written and does not fit, and each with none.
const FORMS_WITH_NO_TYPE: [(&str, &str, &str); 3] = [
    (
        "3",
        "a number",
        "a literal takes its type from where it is used",
    ),
    (
        "function (a) { a; }",
        "a function",
        "a lambda takes its type from where it is used",
    ),
    (
        "(one, one)",
        "a tuple",
        "a tuple takes its type from where it is used",
    ),
];

#[test]
#[ignore = "LATER: E2"]
fn a_form_with_no_type_of_its_own_against_a_type_of_another_kind_is_a_mismatch() {
    // The type is written, so "cannot infer" would send the writer to add a
    // type that is there: it is a mismatch, with what was found as a word.
    for (form, found, _) in FORMS_WITH_NO_TYPE {
        let out = main(&format!("pub axiom one: Nat;\npub bad: Unit = {form};\n"));
        assert_eq!(out.codes(), vec!["LUS2001"], "for {form}");
        assert_eq!(out.field("expected"), vec!["Unit"], "for {form}");
        assert_eq!(out.field("found"), vec![found], "for {form}");
    }
}

#[test]
#[ignore = "LATER: E2"]
fn a_form_with_no_type_of_its_own_and_no_type_to_go_by_cannot_be_inferred() {
    // The expected type is an unknown, or there is none at all: the type is
    // not known yet, which is what LUS2002 says.
    for (form, _, reason) in FORMS_WITH_NO_TYPE {
        let hole = main(&format!("pub axiom one: Nat;\npub bad: _ = {form};\n"));
        assert_eq!(hole.codes(), vec!["LUS2002"], "for {form}");
        assert_eq!(hole.field("reason"), vec![reason], "for {form}");
        let none = main(&format!("pub axiom one: Nat;\npub bad = {form};\n"));
        assert_eq!(none.codes(), vec!["LUS2002"], "for {form}");
        assert_eq!(none.field("reason"), vec![reason], "for {form}");
    }
}

#[test]
fn a_number_with_no_type_at_all_cannot_be_inferred() {
    let out = main("pub n = 3;\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
}

// ---- function types ---------------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_function_type_with_dependent_binders_elaborates() {
    let out = main(
        "pub axiom Vec: function (T: Type, n: Nat) -> Type;\n\
         pub axiom head: function (T: Type, n: Nat, 1 v: Vec(T, n)) -> T;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "axiom Vec : function (T: Type, n: Nat) -> Type\n\
         axiom head : function (T: Type, n: Nat, 1 v: Vec(T, n)) -> T\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_type_that_is_no_type_is_a_mismatch() {
    let out = main("pub n: Nat = 3;\npub axiom bad: n;\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["Type"]);
    assert_eq!(out.field("found"), vec!["Nat"]);
}

#[test]
fn an_axiom_whose_type_is_no_type_is_a_mismatch() {
    let out = main("pub n: Nat = 3;\npub extern bad: n;\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

// ---- which binders are implicit ---------------------------------------------

/// One binder list and one result, parsed from the text of a signature.
fn flags(text: &str) -> Vec<bool> {
    let (ast, binders, result) = signature(text);
    lus_elab::function::implicit_binders(&ast, &binders, Some(result), Mentions::Bare)
}

/// The same for the fields of a tuple type, which are mentioned through its
/// self name and never bare (`lang.md` 2.13).
fn tuple_flags(text: &str) -> Vec<bool> {
    let (ast, binders, self_name) = tuple_signature(text);
    lus_elab::function::implicit_binders(&ast, &binders, None, Mentions::SelfName(self_name))
}

/// Parses `tuple ...` and gives its fields and its self name.
fn tuple_signature(text: &str) -> (Ast, Vec<Binder>, Option<Symbol>) {
    let (ast, value) = one_definition(&format!("f = {text};\n"));
    let Expr::TupleType(binders) = *ast.expr(value) else {
        panic!("not a tuple type");
    };
    let binders = ast.binders(binders).to_vec();
    (ast, binders, None)
}

/// Builds `function (binders) -> result` by hand: the tree of one signature.
fn signature(text: &str) -> (Ast, Vec<Binder>, ExprId) {
    let (ast, value) = one_definition(&format!("f = function {text};\n"));
    let Expr::Function(id) = *ast.expr(value) else {
        panic!("not a function");
    };
    let data = *ast.function(id).expect("the function");
    let binders = ast.binders(data.params).to_vec();
    (ast, binders, data.result.expect("a result type"))
}

/// Parses one file that holds one definition and gives its tree and its value.
fn one_definition(source: &str) -> (Ast, ExprId) {
    let mut interner = Interner::new();
    let file = lus_diag::span::FileId::new(0);
    let (ast, diagnostics) = lus_syntax::parser::parse(file, source, &mut interner);
    assert!(diagnostics.is_empty(), "{:?}", diagnostics.first());
    let stmt = ast.stmt_list(ast.top)[0];
    let Stmt::Def {
        value: Some(value), ..
    } = *ast.stmt(stmt)
    else {
        panic!("not a definition");
    };
    (ast, value)
}

#[test]
#[ignore = "LATER: E2"]
fn an_erased_binder_a_later_type_mentions_is_implicit() {
    assert_eq!(flags("(T: Type, 1 x: T) -> T"), vec![true, false]);
}

#[test]
fn an_erased_binder_that_nothing_mentions_stays_explicit() {
    assert_eq!(flags("(T: Type, p: T) -> Nat"), vec![true, false]);
    assert_eq!(flags("(p: Nat) -> Nat"), vec![false]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_binder_that_is_not_erased_is_never_implicit() {
    assert_eq!(flags("(1 T: Type, x: T) -> Nat"), vec![false, false]);
}

#[test]
fn a_binder_of_the_same_name_hides_the_one_above_it() {
    assert_eq!(
        flags("(T: Type, T: Type, x: T) -> Nat"),
        vec![false, true, false]
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_binder_the_result_mentions_is_implicit() {
    assert_eq!(flags("(T: Type, 1 x: Nat) -> T"), vec![true, false]);
}

#[test]
#[ignore = "LATER: E2"]
fn an_inner_binder_of_a_lambda_hides_the_name() {
    assert_eq!(
        flags("(T: Type, 1 f: function (T) { T; }) -> Nat"),
        vec![false, false]
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_field_of_a_tuple_type_is_implicit_through_the_self_name() {
    // `lang.md` 2.13: a `0` field that a later field mentions through the
    // self name is implicit.
    assert_eq!(
        tuple_flags("out (len: Nat, 1 items: Vec(Nat, out.len))"),
        vec![true, false]
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_bare_name_in_a_tuple_type_is_no_field_of_it() {
    // The fields are not in scope bare, so `len` here is some other name and
    // the field stays explicit.
    assert_eq!(
        tuple_flags("out (len: Nat, 1 items: Vec(Nat, len))"),
        vec![false, false]
    );
    // With no self name nothing can mention a field at all.
    assert_eq!(
        tuple_flags("(len: Nat, 1 items: Vec(Nat, len))"),
        vec![false, false]
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_binder_of_the_self_name_hides_it_in_a_tuple_type() {
    assert_eq!(
        tuple_flags("out (len: Nat, 1 f: function (out: Nat) -> Vec(Nat, out.len))"),
        vec![false, false]
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_field_that_is_not_erased_is_never_implicit() {
    assert_eq!(
        tuple_flags("out (1 len: Nat, 1 items: Vec(Nat, out.len))"),
        vec![false, false]
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_type_former_has_no_implicit_parameter() {
    // The flags are read off the text; the rule that clears them is in
    // `signature`, so this is the dump of a real run.
    let out = main("pub axiom Fam: function (T: Type, n: Nat) -> Type;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "axiom Fam : function (T: Type, n: Nat) -> Type\n");
}

// ---- calls ------------------------------------------------------------------

/// A prelude with a few things to call.
const CALLS: &str = "pub axiom Nat: Type;\n\
     pub axiom Vec: function (T: Type, n: Nat) -> Type;\n\
     pub axiom one: Nat;\n\
     pub axiom id: function (T: Type, 1 x: T) -> T;\n\
     pub axiom twice: function (1 a: Nat, 1 b: Nat) -> Nat;\n";

fn with_calls(text: &str) -> Out {
    files(&[("lib/prelude.lus", CALLS), ("main.lus", text)])
}

#[test]
#[ignore = "LATER: E2"]
fn a_call_with_every_argument_given_elaborates() {
    let out = with_calls("pub n: Nat = twice(one, one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = twice(one, one)\n");
}

#[test]
#[ignore = "LATER: E2"]
fn an_implicit_argument_given_by_name_is_checked_first() {
    // `T` is named, so the positional argument is checked against `Nat` and
    // not against an unknown. It is the shape of `cast` in `lang.md` 2.3,
    // with a name where the lambda would be.
    let out = with_calls("pub n: Nat = id(one, T: Nat);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = id(Nat, one)\n");
}

#[test]
#[ignore = "LATER: E2"]
fn an_implicit_argument_given_twice_is_an_error() {
    let out = with_calls("pub n: Nat = id(one, T: Nat, T: Nat);\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["T"]);
    // LUS2009 shows the implicit parameters, whichever of the two ways it
    // was raised (`lang.md` section 8).
    assert_eq!(out.field("implicit"), vec!["T"]);
}

#[test]
#[ignore = "LATER: E2"]
fn an_argument_by_a_name_that_is_no_implicit_binder_is_an_error() {
    let out = with_calls("pub n: Nat = id(one, U: Nat);\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("implicit"), vec!["T"]);
}

#[test]
#[ignore = "LATER: E2"]
fn too_few_arguments_is_an_error() {
    let out = with_calls("pub n: Nat = twice(one);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a", "b"]);
    assert_eq!(out.field("found"), vec!["1"]);
}

#[test]
#[ignore = "LATER: E2"]
fn too_many_arguments_is_an_error() {
    let out = with_calls("pub n: Nat = twice(one, one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("found"), vec!["3"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_call_of_something_that_is_no_function_is_an_error() {
    let out = with_calls("pub n: Nat = one(one);\n");
    assert_eq!(out.codes(), vec!["LUS2010"]);
    assert_eq!(out.field("type"), vec!["Nat"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_result_type_that_cannot_be_is_reported_at_the_call() {
    // Neither side has an unknown, so no argument could repair it.
    let out = with_calls("pub axiom T: Type;\npub n: T = twice(one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["T"]);
    assert_eq!(out.field("found"), vec!["Nat"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_call_and_a_lambda_raise_the_same_two_errors() {
    // `lambda.rs` uses the two of `call.rs`, so each reads the same and
    // carries the same data, with the words of the place it comes from.
    let count = with_calls("pub n: Nat = twice(one);\n");
    assert_eq!(
        count.messages(),
        vec!["this call takes 2 arguments and got 1"]
    );
    assert_eq!(count.field("parameters"), vec!["a", "b"]);
    let lambda = with_calls("pub f: function (1 a: Nat) -> Nat = function (a, b) { a; };\n");
    assert_eq!(
        lambda.messages(),
        vec!["this lambda takes 1 parameter and got 2"]
    );
    assert_eq!(lambda.field("parameters"), vec!["a"]);
    assert_eq!(lambda.field("found"), vec!["2"]);

    let named = with_calls("pub n: Nat = id(one, U: Nat);\n");
    assert_eq!(
        named.messages(),
        vec!["`U` is no implicit parameter of what is called"]
    );
    assert_eq!(named.field("implicit"), vec!["T"]);
    let bound = with_calls("pub f: function (T: Type, 1 a: T) -> T = function (U: a) { a; };\n");
    assert_eq!(
        bound.messages(),
        vec!["`U` is no implicit parameter of this type"]
    );
    assert_eq!(bound.field("implicit"), vec!["T"]);
}

// ---- the order of a call ---------------------------------------------------

/// A prelude whose call order is read on. It writes its types itself, so a run
/// over it puts nothing in the context first.
const ORDER: &str = "\
pub Nat = type Nat { pub zero; pub succ(* pred: Nat); };
pub Eq = type Eq(T: Type, left: T, right: T) { pub refl: Eq(T, left, left); };
pub List = type List(T: Type) { pub nil; pub cons(* head: T, * tail: List(T)); };
pub Boxed = type Boxed(n: Nat) { pub boxed; };
pub axiom cong: function (T: Type, U: Type, f: function (1 x: T) -> U,
    a: T, b: T, 1 e: Eq(T, a, b)) -> Eq(U, f(a), f(b));
pub axiom cast: function (Family: function (1 n: Nat) -> Type, from: Nat, to: Nat,
    1 e: Eq(Nat, from, to), 1 x: Family(from)) -> Family(to);
pub axiom id: function (T: Type, 1 x: T) -> T;
";

/// A run over [`ORDER`] with nothing put in the context before it, as
/// `elab_inductive.rs` does, so that the prelude may write `type`.
fn with_order(text: &str) -> (Vec<String>, Vec<String>, String) {
    with_prelude(ORDER, text)
}

/// The same over a prelude of the caller's own.
fn with_prelude(prelude: &str, text: &str) -> (Vec<String>, Vec<String>, String) {
    let session = elab_lib::session(&[("lib/prelude.lus", prelude), ("main.lus", text)]);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| diag.code.to_string())
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = lus_elab::top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => lus_elab::dump::print_module(&mut run, module),
        None => String::new(),
    };
    let codes = run
        .diagnostics()
        .iter()
        .map(|diag| diag.code.to_string())
        .collect();
    let messages = run
        .diagnostics()
        .iter()
        .map(|diag| diag.message.clone())
        .collect();
    (codes, messages, dump)
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_by_name_knows_what_the_expected_type_fixed() {
    // The result type of `f` is `U`, and only the expected
    // type of the whole call fixes it. The body of the lambda is a bare
    // constructor, which needs that type to be known, so this
    // passes only when the named argument is checked after the other arguments
    // (`lang.md` 2.3).
    let (codes, messages, dump) = with_order(
        "pub axiom head: Nat;\n\
         pub axiom xs: List(Nat);\n\
         pub axiom ys: List(Nat);\n\
         pub axiom same: Eq(List(Nat), xs, ys);\n\
         pub both: Eq(List(Nat), cons(head, xs), cons(head, ys))\n\
         \x20   = cong(same, f: function (x) { cons(head, x); });\n",
    );
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("both : Eq("), "{dump}");
}

#[test]
#[ignore = "LATER: E2"]
fn an_argument_by_name_is_known_when_a_positional_one_is_compared() {
    // The `cast` of `lang.md` 2.3: `Family` is given by name, and the type of
    // the positional argument `x` is `Family(from)`, so the named one has to
    // be known before step 4.
    let (codes, messages, _) = with_order(
        "pub axiom same_zero: Eq(Nat, zero, zero);\n\
         pub axiom a_box: Boxed(zero);\n\
         pub moved: Boxed(zero)\n\
         \x20   = cast(same_zero, a_box, Family: function (n) { Boxed(n); });\n",
    );
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
}

#[test]
#[ignore = "LATER: E2"]
fn an_argument_by_name_that_is_wrong_for_its_binder_is_a_mismatch() {
    let (codes, messages, _) = with_order("pub axiom n: Nat;\npub bad: Nat = id(n, T: n);\n");
    assert_eq!(codes, vec!["LUS2001"]);
    assert_eq!(messages, vec!["expected `Type`, found `Nat`"]);
}

// ---- an argument that would have to guess waits ----------------------------

/// A prelude with a constructor name that two types share, and a function
/// whose implicit `item` is typed by its implicit `T`, as `length_replicate`
/// of the library is.
const GUESS: &str = "\
pub Nat = type Nat { pub zero; pub succ(* pred: Nat); };
pub Colour = type Colour { pub red; pub blue; };
pub Flag = type Flag { pub red; pub green; };
pub Held = type Held(T: Type, it: T) { pub holding; };
pub Copyable = type Copyable(T: Type) { pub copyable; };
pub Fraction = type Fraction { pub half; pub whole; };
pub half = function (1 n: Nat) -> Nat { n; };
pub axiom keep: function (T: Type, item: T, 1 count: Nat) -> Held(T, item);
pub axiom of_two: function (T: Type, 1 value: T, 1 how: Copyable(T)) -> Nat;
pub axiom nat_copy: Copyable(Nat);
";

fn with_guess(text: &str) -> (Vec<String>, Vec<String>, String) {
    with_prelude(GUESS, text)
}

#[test]
#[ignore = "LATER: E2"]
fn the_order_of_the_arguments_by_name_does_not_decide_whether_a_call_checks() {
    // `red` is a constructor of two types, so it needs `T` to be known; `T` is
    // given by name after it. This is `vec.lus:294`.
    let (codes, messages, dump) = with_guess("pub a = keep(zero, item: red, T: Colour);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    // The other order is the same program, and the term keeps the order of
    // the binders either way.
    let (swapped, messages, other) = with_guess("pub a = keep(zero, T: Colour, item: red);\n");
    assert_eq!(swapped, Vec::<String>::new(), "{messages:?}");
    assert_eq!(dump, other);
    assert!(dump.contains("keep(Colour, red, zero)"), "{dump}");
}

#[test]
#[ignore = "LATER: E2"]
fn a_number_and_a_lambda_by_name_wait_for_the_argument_that_types_them() {
    let (codes, messages, dump) = with_guess("pub a = keep(zero, item: 3, T: Nat);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("keep(Nat, 3, zero)"), "{dump}");
    let (codes, messages, dump) = with_guess(
        "pub a = keep(zero, item: function (x) { x; },\n\
         \x20   T: function (1 x: Nat) -> Nat);\n",
    );
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("function (1 x: Nat) { x; }"), "{dump}");
}

#[test]
#[ignore = "LATER: E2"]
fn a_positional_argument_waits_for_a_later_positional_one() {
    // `3` has no type of its own and its binder is the implicit `T`, which
    // only the second positional argument fixes.
    let (codes, messages, dump) = with_guess("pub a: Nat = of_two(3, nat_copy);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("of_two(Nat, 3, nat_copy)"), "{dump}");
}

#[test]
#[ignore = "LATER: E2"]
fn an_argument_whose_type_stays_unknown_gives_what_it_gave_before() {
    // Nothing fixes `T`, so the wait changes nothing: the answers from the
    // application rules (`lang.md` 2.3) stay the same at the argument.
    let (codes, messages, _) = with_guess("pub a = keep(zero, item: 3);\n");
    assert_eq!(codes, vec!["LUS2002"], "{messages:?}");
    let (codes, messages, _) = with_guess("pub a = keep(zero, item: red);\n");
    assert_eq!(codes, vec!["LUS2004"], "{messages:?}");
}

#[test]
#[ignore = "LATER: E2"]
fn a_name_that_is_a_constructor_and_a_definition_waits_for_the_type() {
    // `half` of `lang.md` 2.3: a constructor of `Fraction` and a function of
    // the prelude. The application rules choose the constructor where the type
    // is known and the definition where it is not, so the call has to know the
    // type before it reads the name, whichever order the arguments came in.
    let (codes, messages, dump) = with_guess("pub a = keep(zero, item: half, T: Fraction);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("keep(Fraction, half, zero)"), "{dump}");
    let (swapped, messages, other) = with_guess("pub a = keep(zero, T: Fraction, item: half);\n");
    assert_eq!(swapped, Vec::<String>::new(), "{messages:?}");
    assert_eq!(dump, other);
    // With nothing to fix `T`, the ordinary path reads the definition, as it
    // does today.
    let (codes, messages, dump) = with_guess("pub c = keep(zero, item: half);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(
        dump.contains("keep(function (1 n: Nat) -> Nat, half, zero)"),
        "{dump}"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_name_that_is_no_constructor_never_waits() {
    // `nat_copy` is an item, so it is read as that whatever its place asks
    // for, and it is checked in the order it was written.
    let (codes, messages, dump) = with_guess("pub a = keep(zero, item: nat_copy);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("nat_copy"), "{dump}");
}

// ---- what an error shows ----------------------------------------------------

/// A prelude whose functions have bodies, so that a call of one is a glued
/// value and an error has something it could wrongly unfold.
const SHOW: &str = "\
pub Nat = type Nat { pub zero; pub succ(* pred: Nat); };
pub List = type List(T: Type) { pub nil; pub cons(* head: T, * tail: List(T)); };
pub Eq = type Eq(T: Type, left: T, right: T) { pub refl: Eq(T, left, left); };
pub Colour = type Colour { pub red; pub blue; };
pub Flag = type Flag { pub red; pub green; };
pub add = function add(* a: Nat, * b: Nat) -> Nat {
    match a {
        zero => b,
        succ(a1) => succ(add(a1, b)),
    };
};
pub length = function length(T: Type, * items: List(T)) -> Nat {
    match items {
        nil => zero,
        cons(head, tail) => succ(length(tail)),
    };
};
pub append = function append(T: Type, * left: List(T), * right: List(T)) -> List(T) {
    match left {
        nil => right,
        cons(head, tail) => cons(head, append(tail, right)),
    };
};
pub one = function (* n: Nat) -> Nat { n; };
pub other = function (* n: Nat) -> Nat { succ(n); };
";

fn with_show(text: &str) -> (Vec<String>, Vec<String>, String) {
    with_prelude(SHOW, text)
}

/// The errors of a run over [`SHOW`], with their data.
fn errors_of_show(text: &str) -> Vec<lus_diag::diagnostic::Diagnostic> {
    let session = elab_lib::session(&[("lib/prelude.lus", SHOW), ("main.lus", text)]);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| diag.code.to_string())
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let run = lus_elab::top::elaborate(&session);
    run.diagnostics().to_vec()
}

#[test]
#[ignore = "LATER: E2"]
fn a_constructor_of_one_type_says_that_the_type_is_missing_and_not_that_it_is_ambiguous() {
    // `succ` is a constructor of `Nat` alone, so "more than one type" was
    // false. What is missing is the type of the place.
    let (codes, messages, _) = with_show("pub bad = succ(zero);\n");
    assert_eq!(codes, vec!["LUS2004"]);
    assert_eq!(
        messages,
        vec!["`succ` is a constructor of `Nat`, and nothing here says which type is expected"]
    );
    let found = errors_of_show("pub bad = succ(zero);\n");
    let only = &found[0];
    assert_eq!(elab_lib::field(only, "types"), vec!["Nat"]);
    assert_eq!(
        only.notes.first().map(|note| note.message.as_str()),
        Some("declare the type of the binding, or give the argument by name")
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_constructor_of_two_types_still_says_more_than_one() {
    let (codes, messages, _) = with_show("pub bad = red;\n");
    assert_eq!(codes, vec!["LUS2004"]);
    assert_eq!(
        messages,
        vec!["`red` is a constructor of more than one type here"]
    );
    let found = errors_of_show("pub bad = red;\n");
    let only = &found[0];
    assert_eq!(elab_lib::field(only, "types"), vec!["Colour", "Flag"]);
    assert_eq!(only.notes.len(), 1, "both forms say what to write");
}

#[test]
#[ignore = "LATER: E2"]
fn cannot_infer_shows_the_type_of_the_hole_and_not_the_type_of_the_unknown() {
    // The unknown is a function of the six parameters; the hole is a `Nat`.
    let found = errors_of_show(
        "pub bad = function (1 a: Nat, 1 b: Nat, 1 c: Nat,\n\
         \x20   1 d: Nat, 1 e: Nat, 1 f: Nat) -> Nat {\n\
         \x20   add(a, _);\n\
         };\n",
    );
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0].code.to_string(), "LUS2002");
    assert_eq!(elab_lib::field(&found[0], "type"), vec!["Nat"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_mismatch_shows_the_two_types_as_they_stood() {
    // A stuck call is its own normal form. Before, forcing took one step of
    // delta and the error showed the `match` of the callee.
    let found = errors_of_show(
        "pub bad = function (T: Type, x: List(T), y: List(T))\n\
         \x20   -> Eq(Nat, length(append(x, y)), add(length(y), length(x))) {\n\
         \x20   refl;\n\
         };\n",
    );
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0].code.to_string(), "LUS2001");
    let expected = elab_lib::field(&found[0], "expected").join(" ");
    let seen = elab_lib::field(&found[0], "found").join(" ");
    let both = format!("{expected} {seen}");
    assert!(both.contains("add(length(y), length(x))"), "{both}");
    assert!(both.contains("length(append(x, y))"), "{both}");
    assert!(!both.contains("match"), "no body of a callee: {both}");
}

#[test]
#[ignore = "LATER: E2"]
fn a_difference_under_a_binder_is_written_under_that_binder() {
    // `one` is `n` and `other` is `succ(n)`, so the two sides differ under
    // the binder of the lambda.
    let found = errors_of_show("pub bad: Eq(function (* n: Nat) -> Nat, one, other) = refl;\n");
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0].code.to_string(), "LUS2001");
    let difference = elab_lib::field(&found[0], "difference");
    // The two types of the mismatch are the whole `Eq(..)`, because section
    // 3.4 compares them as one former at arguments that differ, so the path
    // names the argument first and then the place inside it.
    assert!(
        difference
            .iter()
            .any(|entry| entry == "at=argument 2, the result"),
        "{difference:?}"
    );
    // `expected` is what the declared type asks for, which is the body of
    // `other`; `found` is what `refl` gives, which is the body of `one`.
    assert!(
        difference.contains(&"expected=succ(n)".to_string()),
        "{difference:?}"
    );
    assert!(
        difference.contains(&"found=n".to_string()),
        "{difference:?}"
    );
}

// ---- blocks -----------------------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_block_binds_a_name_and_gives_its_last_statement() {
    let out = with_calls("pub n: Nat = { x = one; twice(x, x); };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = { x: Nat = one; twice(x, x); }\n");
}

#[test]
#[ignore = "LATER: E2"]
fn a_binding_with_a_declared_type_checks_its_value_against_it() {
    let out = with_calls("pub n: Nat = { x: Nat = one; x; };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = { x: Nat = one; x; }\n");
}

#[test]
#[ignore = "LATER: E2"]
fn a_binding_whose_value_is_no_such_type_is_a_mismatch() {
    let out = with_calls("pub axiom T: Type;\npub n: Nat = { x: T = one; one; };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
#[ignore = "LATER: E2"]
fn an_expression_statement_that_is_not_the_last_is_a_binding_with_no_name() {
    let out = with_calls("pub n: Nat = { one; one; };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = { _: Nat = one; one; }\n");
}

#[test]
#[ignore = "LATER: E2"]
fn a_block_that_ends_with_a_binding_has_no_value() {
    let out = with_calls("pub n: Nat = { x = one; };\n");
    assert_eq!(out.codes(), vec!["LUS2012"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_block_with_no_statement_has_no_value() {
    let out = with_calls("pub n: Nat = { };\n");
    assert_eq!(out.codes(), vec!["LUS2012"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_name_bound_again_hides_the_one_before_it() {
    let out = with_calls(
        "pub axiom T: Type;\n\
         pub axiom other: T;\n\
         pub n: T = { x = one; x = other; x; };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // Each binding is a `Let`, and the printer writes one pair of braces for
    // each; the inner `x` hides the outer one, which the printer tells apart.
    assert_eq!(
        out.dump,
        "axiom T : Type\naxiom other : T\nn : T\nn = { x: Nat = one; { x'1: T = other; x'1; }; }\n"
    );
}

// ---- names ------------------------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_local_is_found_before_a_global() {
    let out = with_calls("pub n: Nat = { one: Nat = twice(one, one); one; };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Nat\nn = { one: Nat = twice(one, one); one; }\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_name_that_is_not_in_scope_offers_the_closest_ones() {
    let out = with_calls("pub n: Nat = ones;\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["ones"]);
    assert_eq!(out.field("closest"), vec!["one"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_name_of_another_module_is_reached_through_its_path() {
    let out = files(&[
        ("other.lus", "pub axiom there: Nat;\n"),
        ("main.lus", "import other;\npub n: Nat = other.there;\n"),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = there\n");
}

#[test]
#[ignore = "LATER: E2"]
fn a_name_of_another_module_that_is_not_pub_is_an_error() {
    let out = files(&[
        ("other.lus", "axiom hidden: Nat;\n"),
        ("main.lus", "import other;\npub n: Nat = other.hidden;\n"),
    ]);
    assert_eq!(out.codes(), vec!["LUS1005"]);
    assert_eq!(out.field("module"), vec!["other"]);
    assert_eq!(out.only().notes.len(), 1);
}

#[test]
#[ignore = "LATER: E2"]
fn a_name_that_another_module_has_not_offers_its_closest_names() {
    let out = files(&[
        ("other.lus", "pub axiom there: Nat;\n"),
        ("main.lus", "import other;\npub n: Nat = other.here;\n"),
    ]);
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("closest"), vec!["there"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_bare_module_name_is_no_value() {
    let out = files(&[
        ("other.lus", "pub axiom there: Nat;\n"),
        ("main.lus", "import other;\npub n: Nat = other;\n"),
    ]);
    assert_eq!(out.codes(), vec!["LUS1008"]);
    assert_eq!(out.only().notes.len(), 1);
}

// ---- the top level ----------------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_forward_declaration_gives_the_definition_its_type() {
    let out = with_calls("pub n: Nat;\npub n = one;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = one\n");
}

#[test]
#[ignore = "LATER: E2"]
fn a_definition_that_failed_keeps_its_declared_type() {
    let out = with_calls(
        "pub axiom T: Type;\n\
         pub bad: Nat = missing;\n\
         pub good: Nat = twice(bad, one);\n",
    );
    // Only the first definition fails; the one that mentions it is checked.
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert!(out.not_checked.is_empty());
    assert_eq!(
        out.dump,
        "axiom T : Type\nbad : Nat\ngood : Nat\ngood = twice(bad, one)\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_definition_with_no_type_that_failed_is_absent() {
    let out = with_calls(
        "pub bad = missing;\n\
         pub good: Nat = twice(bad, one);\n",
    );
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(
        out.not_checked,
        vec![("good".to_string(), "bad".to_string())]
    );
    // `bad` left no type, so it is absent; `good` keeps the type it declared.
    assert_eq!(out.dump, "good : Nat\n");
}

#[test]
#[ignore = "LATER: E2"]
fn a_definition_may_call_itself_through_its_self_name() {
    let out = with_calls(
        "pub twice_more = function again(1 a: Nat, 1 b: Nat) -> Nat {\n\
         \x20   again(a, b);\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "twice_more : function (1 a: Nat, 1 b: Nat) -> Nat\n\
         twice_more = function (1 a: Nat, 1 b: Nat) { twice_more(a, b); }\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_self_name_with_a_declared_type_is_the_definition() {
    let out = with_calls(
        "pub f: function (1 a: Nat) -> Nat;\n\
         pub f = function f(1 a: Nat) -> Nat { f(a); };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (1 a: Nat) -> Nat\nf = function (1 a: Nat) { f(a); }\n"
    );
}

// ---- forms not yet implemented ---------------------------------------------

// A `type` definition, a tuple type, a `match` and a binding that takes a
// value apart were stubs here, and so were an operator and a string literal.
// All of them are elaborated now: `elab_inductive.rs`, `elab_forms.rs`,
// `elab_match.rs` and `elab_operators.rs` have the tests of the forms.

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_and_a_tuple_take_their_type_from_where_they_are_used() {
    let out = with_calls("pub n = function (x) { x; };\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(
        out.field("reason"),
        vec!["a lambda takes its type from where it is used"]
    );
    let out = with_calls("pub n = (one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
}

// A lambda against a function type and a local function were stubs here. Both
// are implemented; `elab_forms.rs` has the tests of the two forms.

#[test]
fn a_constructor_of_the_expected_type_is_the_constructor() {
    // The expected type selects the constructor; this used to be a stub.
    let out = main("pub n: Nat = zero;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = zero\n");
    // A definition with no self name is not in scope in its own body.
    let out = main("pub n: Nat = succ(n);\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
}

#[test]
fn a_constructor_with_no_expected_type_is_ambiguous() {
    // The decided constructor lookup rules (`lang.md` 2.3) leave no type to
    // tell the constructors apart in `infer`.
    let out = main("pub n = zero;\n");
    assert_eq!(out.codes(), vec!["LUS2004"]);
    assert_eq!(out.field("types"), vec!["Nat"]);
}

#[test]
fn a_constructor_of_another_type_is_a_mismatch_and_no_unknown_name() {
    // The decided constructor lookup rules (`lang.md` 2.3) reject this in
    // `check` against a type that has no such constructor.
    let out = main("pub x: Nat = unit;\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["Nat"]);
    assert_eq!(out.field("types"), vec!["Unit"]);
}

// ---- the same input twice ---------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn the_same_input_gives_the_same_text() {
    let text = "pub axiom Vec: function (T: Type, n: Nat) -> Type;\n\
                pub n: Nat = 3;\n\
                pub bad: Nat = missing;\n";
    let first = main(text);
    let second = main(text);
    assert_eq!(first.dump, second.dump);
    assert_eq!(first.codes(), second.codes());
    assert_eq!(first.messages(), second.messages());
}

// ---- snapshots --------------------------------------------------------------

/// Where the snapshots of this file live.
fn snapshot_path(name: &str) -> PathBuf {
    lus_testkit::repo_root()
        .join("compiler/crates/lus_elab/tests/snapshots/elab")
        .join(format!("{name}.txt"))
}

#[test]
#[ignore = "LATER: E2"]
fn the_dump_of_a_small_file_is_pinned() {
    let out = with_calls(
        "pub axiom Vec: function (T: Type, n: Nat) -> Type;\n\
         pub axiom empty: function (T: Type) -> Vec(T, one);\n\
         pub first: function (T: Type, 1 v: Vec(T, one)) -> T;\n\
         pub first = function first(T: Type, 1 v: Vec(T, one)) -> T {\n\
         \x20   first(v, T: T);\n\
         };\n\
         pub n: Nat = { x: Nat = twice(one, one); twice(x, one); };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    lus_testkit::snapshot(&snapshot_path("small"), &out.dump);
}

// ---- metavariables ----------------------------------------------------------

#[test]
fn a_meta_is_a_function_of_every_bound_local_a_match_defined_ones_too() {
    // `n` is a parameter, `p` mentions it, and `k` is
    // bound after `p`. A `match` makes `n` equal to `succ(k)`. A meta made
    // here is a function of all three, so the type of `p` is written under a
    // binder that is there, and nothing is out of scope.
    let session = elab_lib::session(&[("main.lus", "")]);
    let mut ctx = Ctx::new(&session);
    let level = ctx.fresh_level();
    let sort = Value::Sort(level, lus_core::term::SortClass::Any);
    let name_n = ctx.made_name("n");
    let n = ctx.push_bound(None, name_n, sort.clone(), Some(CoreMark::Many));
    // `p: n`, a type that mentions the local before it.
    let name_p = ctx.made_name("p");
    ctx.push_bound(None, name_p, Value::var(n), Some(CoreMark::Many));
    let name_k = ctx.made_name("k");
    let k = ctx.push_bound(None, name_k, sort.clone(), Some(CoreMark::Many));
    // What the branch for `succ(k)` learns: `n` is a value that mentions `k`,
    // which is bound after `p`.
    ctx.cx_mut().push_def(n, Value::var(k));

    let Ok((term, value)) = ctx.fresh_meta(&sort, Origin::CHECKER) else {
        panic!("the meta is made");
    };
    let Value::Flex(meta, spine) = &value else {
        panic!("a meta stands for itself");
    };
    let Some(Elim::App(args)) = spine.first() else {
        panic!("it is applied to the locals");
    };
    assert_eq!(args.len(), 3, "every `Bound` local is an argument");
    // Its type is one `Pi` over the three, and it is closed: quoting it under
    // no binder is what says so.
    let ty = ctx.cx().metas().ty(*meta).cloned().expect("the type");
    let Value::Pi(closure, _) = &ty else {
        panic!("the type of a meta with arguments is a `Pi`");
    };
    assert_eq!(ctx.cx().store().telescope_len(closure.telescope), 3);
    let written = quote(ctx.cx_mut(), Lvl(0), &ty, QuoteMode::Folded).expect("a closed type");
    assert_eq!(
        ctx.print_with(written, &[], PrintOptions::verbose()),
        "function (* n: Type, * p: n, * k: Type) -> Type"
    );
    // The term is the meta applied to the three variables.
    let names = ctx.names();
    assert_eq!(
        ctx.print_with(term, &names, PrintOptions::verbose()),
        "?0(n, p, k)"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn an_implicit_is_fixed_by_a_later_positional_argument() {
    // `T` is implicit and only the second positional argument says what it
    // is. Step 4 checks the arguments left to right and makes each one equal
    // to the metavariable that stood for it, so the first argument is settled
    // before `T` is known and the call still comes out whole.
    let out = with_calls(
        "pub axiom later: function (T: Type, 1 n: Nat, 1 x: T) -> Nat;\n\
         pub n: Nat = later(one, one);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "axiom later : function (T: Type, 1 n: Nat, 1 x: T) -> Nat\n\
         n : Nat\nn = later(Nat, one, one)\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn an_equation_that_only_waits_is_cannot_infer_with_that_equation() {
    // `cong` takes `f` implicitly, and `?f(x)(x)` is no pattern: the context
    // of the metavariable already holds `x`, so applying it to `x` repeats a
    // variable. The equation waits to the end, which is not a mismatch: it is
    // LUS2002 for the unknown, with the equations that wait on it
    // (`lang.md` 2.3). A call of `cong` names `f`.
    let out = with_calls(
        "pub axiom Eq: function (T: Type, a: T, b: T) -> Type;\n\
         pub axiom h: function (1 x: Nat) -> Nat;\n\
         pub axiom same: function (1 y: Nat) -> Eq(Nat, y, y);\n\
         pub axiom cong: function (T: Type, U: Type, f: function (1 z: T) -> U,\n\
         \x20   1 a: T, 1 b: T, 1 e: Eq(T, a, b)) -> Eq(U, f(a), f(b));\n\
         pub g = function g(1 x: Nat) -> Eq(Nat, h(x), h(x)) {\n\
         \x20   cong(x, x, same(x));\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2002"]);
    // The type of the unknown itself, under the locals it is a function of.
    assert_eq!(out.field("type"), vec!["function (1 z: Nat) -> Nat"]);
    let waiting = out.field("waiting");
    assert_eq!(waiting.len(), 2, "one for each side of the equality");
    for equation in &waiting {
        // The unknown is applied to the context and then to the
        // argument, so `x` comes twice and no rule can solve it.
        assert!(equation.ends_with("(x)(x)` = `h(x)`"), "{equation}");
    }
    assert!(!out.only().notes.is_empty(), "each equation has its place");
}

#[test]
#[ignore = "LATER: E2"]
fn a_runtime_hole_under_no_definition_is_still_solved() {
    // `Ctx::fresh_meta` announces every `Runtime` meta to the unifier, which
    // then solves it under the definitions that were in force here. There is
    // none, so the hole is solved as any other.
    let out = with_calls(
        "pub axiom Eq: function (T: Type, a: T, b: T) -> Type;\n\
         pub axiom same: function (1 y: Nat) -> Eq(Nat, y, y);\n\
         pub axiom uses: function (1 a: Nat, 1 e: Eq(Nat, a, one)) -> Nat;\n\
         pub n: Nat = uses(_, same(one));\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.holes, 1);
    assert!(out.dump.contains("uses(one, same(one))"), "{}", out.dump);
}

#[test]
#[ignore = "LATER: E2"]
fn a_hole_in_a_declared_type_is_solved_by_the_body_and_written_back() {
    // The declared type is zonked when the definition ends, so no
    // stored type holds a metavariable.
    let out = with_calls(
        "pub axiom mk: function (T: Type, 1 x: T) -> Vec(T, one);\n\
         pub v: Vec(_, one) = mk(one);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(out.dump.contains("v : Vec(Nat, one)"), "{}", out.dump);
    assert!(out.types_are_clean, "a stored type holds a metavariable");
}

// ---- unresolved metavariables ----------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_hole_that_the_expected_type_fills_is_solved() {
    if !SOLVES {
        return;
    }
    // The hole stands for the implicit argument, and the expected type of the
    // call fixes it.
    let out = with_calls("pub n: Nat = id(one, T: _);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = id(Nat, one)\n");
    assert_eq!(out.holes, 1);
}

#[test]
#[ignore = "LATER: E2"]
fn an_implicit_argument_is_inferred_from_a_positional_one() {
    if !SOLVES {
        return;
    }
    let out = with_calls("pub n: Nat = id(one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = id(Nat, one)\n");
}

#[test]
#[ignore = "LATER: E2"]
fn what_the_expected_type_fixes_is_known_when_the_arguments_are_checked() {
    if !SOLVES {
        return;
    }
    // Step 3 makes the result type of `id` equal to `Nat`, which decides its
    // implicit parameter. So the hole in the argument is a hole of type `Nat`
    // and not of an unknown one.
    let out = with_calls("pub n: Nat = id(_);\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(out.field("type"), vec!["Nat"]);
}

#[test]
#[ignore = "LATER: E2"]
fn an_implicit_argument_that_nothing_fixes_is_cannot_infer() {
    if !SOLVES {
        return;
    }
    // `T` is implicit because `p` mentions it, and neither the hole nor the
    // result type says what it is.
    let out = with_calls(
        "pub axiom Fam: function (T: Type) -> Type;\n\
         pub axiom weird: function (T: Type, p: Fam(T), 1 n: Nat) -> Nat;\n\
         pub n: Nat = weird(_, one);\n",
    );
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(out.field("type"), vec!["Type"]);
}

#[test]
#[ignore = "LATER: E2"]
fn the_signature_of_a_test_is_read_from_the_parser() {
    let (ast, binders, result) = signature("(T: Type, 1 x: T) -> T");
    assert_eq!(binders.len(), 2);
    // A mark before `Type` is the class of the sort, never a mark of the
    // binder.
    assert!(
        lus_elab::function::read_prefix(&ast, binders[0].ty)
            .mark
            .is_none()
    );
    assert!(matches!(ast.expr(result), Expr::Name(_)));
}

// ---- an equation that waits on a call ---------------------------------------

/// A prelude with `Eq`, and a machine module whose `nat` reads a `u64` as a
/// `Nat`, so that `nat(1)` is the number `1` (`lang.md` 2.11).
const WITH_NAT: &str = "\
pub axiom Nat: Type;
pub axiom Unit: Type;
pub Eq = type Eq(T: Type, left: T, right: T) {
    pub refl: Eq(T, left, left);
};
";

/// The machine module of those runs.
const MACHINE_NAT: &str = "\
pub extern u64: Type;
pub axiom nat: function (x: u64) -> Nat;
";

/// A value whose count is an implicit `u64`: the equation about the count
/// stands before the argument that says what the count is, which is the shape
/// a cell of a counted resource has.
const A_COUNT: &str = "\
pub axiom Holder: function (n: u64) -> Type;
pub axiom one: Holder(1);
pub axiom two: Holder(2);
pub axiom cell: function (n: u64, ok: Eq(Nat, nat(n), 1), h: Holder(n)) -> Unit;
";

/// One file over that prelude and that machine.
fn with_nat_of_u64(text: &str) -> Out {
    files(&[
        ("lib/prelude.lus", WITH_NAT),
        ("lib/machine.lus", MACHINE_NAT),
        ("main.lus", text),
    ])
}

#[test]
#[ignore = "LATER: E2"]
fn an_equation_on_a_call_of_an_axiom_waits_until_its_argument_is_known() {
    // `nat` is an `axiom`, so nothing unfolds `nat(?n)`: what it is turns on
    // its argument alone. The equation waits, the next argument says the
    // count is 1, and `nat(1)` is `1` (`lang.md` 2.11).
    let out = with_nat_of_u64(&format!("{A_COUNT}pub held: Unit = cell(refl, one);\n"));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}

#[test]
#[ignore = "LATER: E2"]
fn such_an_equation_is_a_mismatch_once_its_argument_is_known() {
    // The wait hides nothing: with the count known the call is what it is.
    let out = with_nat_of_u64(&format!("{A_COUNT}pub held: Unit = cell(refl, two);\n"));
    assert_eq!(out.codes(), vec!["LUS2001"], "{:?}", out.messages());
    assert_eq!(out.field("expected"), vec!["1"]);
    assert_eq!(out.field("found"), vec!["2"]);
}

// ---- two types that print the same ------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_mismatch_never_shows_one_text_twice() {
    // A call leaves its implicit arguments out, as the source writes it, so
    // both sides read `tag(refl)`. An error that shows one text twice tells a
    // reader nothing, so both are written out with everything they hold.
    let found = errors_of_show(
        "\
pub axiom tag: function (n: Nat, ok: Eq(Nat, n, n)) -> Nat;
pub axiom Holds: function (m: Nat) -> Type;
pub axiom at_zero: Holds(tag(n: zero, refl));
pub at_one: Holds(tag(n: succ(zero), refl)) = at_zero;
",
    );
    let Some(only) = found.first() else {
        panic!("the two types differ and nothing was reported");
    };
    assert_eq!(only.code.to_string(), "LUS2001", "{}", only.message);
    let expected = elab_lib::field(only, "expected");
    let shown = elab_lib::field(only, "found");
    assert_ne!(expected, shown, "the error shows one text twice");
}

// ---- a rule of `lang.md` 2.11 under a `match` -------------------------------

/// A prelude where `add` and `half` are the functions of `lang.md` 2.11: each
/// is a `match` on its argument, so a call of one on `nat(?n)` is a `match`
/// that is stuck until `?n` is known. `Nat` is the inductive type the run puts
/// behind the `axiom`, so `zero` and `succ` are its constructors.
const WITH_ARITHMETIC: &str = "\
pub axiom Nat: Type;
pub axiom Unit: Type;
pub add = function add(* a: Nat, * b: Nat) -> Nat {
    match a {
        zero => b,
        succ(a1) => succ(add(a1, b)),
    };
};
pub half = function half(* n: Nat) -> Nat {
    match n {
        zero => zero,
        succ(n1) => match n1 {
            zero => zero,
            succ(n2) => succ(half(n2)),
        },
    };
};
pub Eq = type Eq(T: Type, left: T, right: T) {
    pub refl: Eq(T, left, left);
};
";

/// One file over that prelude, with `nat` of the module `machine`.
fn with_arithmetic(text: &str) -> Out {
    files(&[
        ("lib/prelude.lus", WITH_ARITHMETIC),
        ("lib/machine.lus", MACHINE_NAT),
        ("main.lus", text),
    ])
}

#[test]
#[ignore = "LATER: E2"]
fn a_rule_of_the_language_fires_under_the_match_that_waited_on_it() {
    // The first argument makes the equation `half(nat(?n)) = 1`, which waits
    // on the `match` of `half`, stuck on `nat(?n)`. The second says `?n` is
    // `2`, and `half(nat(2))` is `1` (`lang.md` 2.11): the `match` that waited
    // runs on the number the rule gives.
    let out = with_arithmetic(
        "\
pub want = function (n: u64, p: Eq(Nat, half(nat(n)), 1), m: Eq(u64, n, 2)) -> Nat { 0; };
pub ok = function () -> Nat { want(refl, refl); };
",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}

#[test]
#[ignore = "LATER: E2"]
fn the_same_holds_for_a_call_that_stands_under_the_match() {
    // `add(nat(?n), 1)` is the `match` of `add` on `nat(?n)`, and its `succ`
    // branch is a call of `add` again: the whole chain runs once `?n` is `1`.
    let out = with_arithmetic(
        "\
pub want = function (n: u64, p: Eq(Nat, add(nat(n), 1), 2), m: Eq(u64, n, 1)) -> Nat { 0; };
pub ok = function () -> Nat { want(refl, refl); };
",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}
