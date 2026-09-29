//! The context, the names, the expressions with no
//! inductive type, plain blocks, and the top level.
//!
//! The section for unresolved metavariables at the end holds the tests that need a
//! metavariable to be solved. They are gated on `elab_lib::SOLVES`, which the
//! incomplete unifier makes false.

mod elab_lib;

use std::path::PathBuf;

use elab_lib::{Out, SOLVES, files, main};
use lus_core::ids::{Ix, Lvl, Mark as CoreMark, Origin, PlaceId, TermId};
use lus_core::print::PrintOptions;
use lus_core::quote::{QuoteMode, quote};
use lus_core::term::{Binder as CoreBinder, Place, Term, Written};
use lus_core::value::{Elim, Value};
use lus_elab::ctx::Ctx;
use lus_syntax::ast::{Ast, Binder, Expr, ExprId, Stmt};
use lus_syntax::intern::{Interner, Symbol};

// ---- `Type` and the levels --------------------------------------------------

#[test]
fn a_type_is_a_sort_and_takes_a_level_above_it() {
    let out = main("pub extern T: 0 Type;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "extern T : 0 Type\n");
}

#[test]
fn a_type_in_a_type_makes_a_cycle_of_levels_impossible() {
    // `Type` at one level is a value of `Type` at a higher one, and the two
    // are apart, so nothing here is a cycle.
    let out = main("pub extern T: 0 Type;\npub extern U: T;\n");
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
fn a_hole_that_nothing_fills_is_cannot_infer() {
    let out = main("pub extern T: 0 Type;\npub f: T = _;\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    // The error points at the hole, not at the name of the definition.
    let span = out.only().loc.span;
    assert_eq!(span.len(), 1, "the error covers `_`");
    assert_eq!(out.holes, 1, "the place of the hole is kept");
}

#[test]
fn an_unknown_is_numbered_from_the_first_one_of_its_definition() {
    // Each definition counts its own unknowns, so `?0` is the first one of
    // the definition it stands in and not the first one of the run: what a
    // reader sees does not move when a definition before it is edited.
    let out = main("pub extern T: 0 Type;\npub one: T = _;\npub two: T = _;\n");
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
        "function (a) { a }",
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
fn a_form_with_no_type_of_its_own_against_a_type_of_another_kind_is_a_mismatch() {
    // The type is written, so "cannot infer" would send the writer to add a
    // type that is there: it is a mismatch, with what was found as a word.
    for (form, found, _) in FORMS_WITH_NO_TYPE {
        let out = main(&format!("pub extern one: Nat;\npub bad: Unit = {form};\n"));
        assert_eq!(out.codes(), vec!["LUS2001"], "for {form}");
        assert_eq!(out.field("expected"), vec!["Unit"], "for {form}");
        assert_eq!(out.field("found"), vec![found], "for {form}");
    }
}

#[test]
fn a_form_with_no_type_of_its_own_and_no_type_to_go_by_cannot_be_inferred() {
    // The expected type is an unknown, or there is none at all: the type is
    // not known yet, which is what LUS2002 says.
    for (form, _, reason) in FORMS_WITH_NO_TYPE {
        let hole = main(&format!("pub extern one: Nat;\npub bad: _ = {form};\n"));
        assert_eq!(hole.codes(), vec!["LUS2002"], "for {form}");
        assert_eq!(hole.field("reason"), vec![reason], "for {form}");
        let none = main(&format!("pub extern one: Nat;\npub bad = {form};\n"));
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
fn a_function_type_with_dependent_binders_elaborates() {
    let out = main(
        "pub extern Vec: function (T: Type, n: Nat) -> 1 Type;\n\
         pub extern head: function (T: Type, n: Nat, v: Vec(T, n)) -> T;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "extern Vec : function (T: Type, n: Nat) -> 1 Type\n\
         roles Vec(T positional, n positional)\n\
         extern head : function (T: Type, n: Nat, v: Vec(T, n)) -> T\n\
         roles head(T implicit, n implicit, v named)\n"
    );
}

#[test]
fn a_type_that_is_no_type_is_a_mismatch() {
    let out = main("pub n: Nat = 3;\npub extern bad: n;\n");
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
    lus_elab::function::implicit_binders(&ast, &binders, Some(result))
}

/// The same for the fields of a tuple type, which a later field mentions
/// bare (`lang.md` 2.13).
fn tuple_flags(text: &str) -> Vec<bool> {
    let (ast, binders, _) = tuple_signature(text);
    lus_elab::function::implicit_binders(&ast, &binders, None)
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
fn an_erased_binder_a_later_type_mentions_is_implicit() {
    assert_eq!(flags("(T: Type, x: T) -> T"), vec![true, false]);
}

#[test]
fn an_erased_binder_that_nothing_mentions_stays_explicit() {
    assert_eq!(flags("(T: Type, p: T) -> Nat"), vec![true, false]);
    assert_eq!(flags("(p: Nat) -> Nat"), vec![false]);
}

#[test]
fn a_binder_that_is_not_erased_is_never_implicit() {
    assert_eq!(flags("(n: u64, x: Fam(n)) -> Nat"), vec![false, false]);
}

#[test]
fn a_binder_of_the_same_name_hides_the_one_above_it() {
    assert_eq!(
        flags("(T: Type, T: Type, x: T) -> Nat"),
        vec![false, true, false]
    );
}

#[test]
fn a_binder_the_result_mentions_is_implicit() {
    assert_eq!(flags("(T: Type, x: Nat) -> T"), vec![true, false]);
}

#[test]
fn an_inner_binder_of_a_lambda_hides_the_name() {
    assert_eq!(
        flags("(T: Type, f: function (T) { T }) -> Nat"),
        vec![false, false]
    );
}

#[test]
fn a_field_of_a_tuple_type_a_later_field_mentions_bare_is_implicit() {
    // `lang.md` 2.13: a later field mentions an earlier one bare, as a
    // parameter mentions an earlier parameter, and an erased field so
    // mentioned is implicit.
    assert_eq!(
        tuple_flags("(len: 0 u64, items: Vec(Nat, len))"),
        vec![true, false]
    );
}

#[test]
fn a_field_that_is_not_erased_is_never_implicit() {
    assert_eq!(
        tuple_flags("(len: u64, items: Vec(Nat, len))"),
        vec![false, false]
    );
}

/// A checked term, added to the store of the context.
fn add(ctx: &mut Ctx, term: Term) -> TermId {
    ctx.cx_mut().store_mut().add(term, Origin::CHECKER)
}

/// A place, added to the store of the context.
fn add_place(ctx: &mut Ctx, place: Place) -> PlaceId {
    ctx.cx_mut().store_mut().add_place(place)
}

/// Which binders of a telescope of checked terms a later type or the result
/// finds, where `build` gives the type of each binder and the results, built
/// under the binders before each one.
fn findable_in(
    count: usize,
    build: impl FnOnce(&mut Ctx) -> (Vec<TermId>, Vec<TermId>),
) -> Vec<bool> {
    let session = elab_lib::session(&[("main.lus", "")]);
    let mut ctx = Ctx::new(&session);
    let (types, results) = build(&mut ctx);
    assert_eq!(types.len(), count);
    let binders: Vec<CoreBinder> = types
        .into_iter()
        .map(|ty| {
            let name = ctx.made_name("b");
            CoreBinder::new(name, ty, Written::None, false)
        })
        .collect();
    lus_elab::roles::findable(&ctx, &binders, &results)
}

#[test]
fn a_binder_that_occurs_in_an_array_type_is_implicit() {
    // `(T, n, xs: [T; n])`: the element type and the length are both taken
    // apart by unification. `(T, n, xs: [u64; 3])` mentions neither.
    let found = findable_in(3, |ctx| {
        let t = add(ctx, Term::Var(Ix(1)));
        let n = add(ctx, Term::Var(Ix(0)));
        let array = add(ctx, Term::Array(t, n));
        let sort = add(ctx, Term::U64(0));
        (vec![sort, sort, array], Vec::new())
    });
    assert_eq!(found, vec![true, true, false]);
    let found = findable_in(3, |ctx| {
        let sort = add(ctx, Term::U64(0));
        let elem = add(ctx, Term::U64(1));
        let three = ctx.cx_mut().store_mut().add_nat(3u64.into());
        let len = add(ctx, Term::Nat(three));
        let array = add(ctx, Term::Array(elem, len));
        (vec![sort, sort, array], Vec::new())
    });
    assert_eq!(found, vec![false, false, false]);
}

#[test]
fn a_binder_that_occurs_in_the_result_array_is_implicit() {
    // `(n) -> [u64; n]`: the results stand under every binder.
    let found = findable_in(1, |ctx| {
        let sort = add(ctx, Term::U64(0));
        let elem = add(ctx, Term::U64(1));
        let n = add(ctx, Term::Var(Ix(0)));
        let array = add(ctx, Term::Array(elem, n));
        (vec![sort], vec![array])
    });
    assert_eq!(found, vec![true]);
}

#[test]
fn a_binder_that_occurs_in_a_lend_type_is_implicit() {
    // `(T, w, r: ref T at w)` and `(T, w, r: mut T at w)`: the type and the
    // cell of a lend are both taken apart by unification. A lend of a path
    // finds its base and every index on the way: `(p, i, r: ref u64 at
    // p[i])`.
    for mutable in [false, true] {
        let found = findable_in(3, |ctx| {
            let sort = add(ctx, Term::U64(0));
            let t = add(ctx, Term::Var(Ix(1)));
            let w = add_place(ctx, Place::Cell(Ix(0)));
            let lend = if mutable {
                Term::Mut(t, w)
            } else {
                Term::Ref(t, w)
            };
            let lend = add(ctx, lend);
            (vec![sort, sort, lend], Vec::new())
        });
        assert_eq!(found, vec![true, true, false], "mutable: {mutable}");

        let found = findable_in(3, |ctx| {
            let sort = add(ctx, Term::U64(0));
            let elem = add(ctx, Term::U64(1));
            let base = add_place(ctx, Place::Cell(Ix(1)));
            let pointee = add_place(ctx, Place::Val(base));
            let i = add(ctx, Term::Var(Ix(0)));
            let at = add_place(ctx, Place::Index(pointee, i));
            let lend = if mutable {
                Term::Mut(elem, at)
            } else {
                Term::Ref(elem, at)
            };
            let lend = add(ctx, lend);
            (vec![sort, sort, lend], Vec::new())
        });
        assert_eq!(found, vec![true, true, false], "mutable: {mutable}");
    }
}

#[test]
fn a_binder_that_occurs_only_in_a_place_of_a_lend_is_implicit() {
    // `(w, r: ref u64 at w) -> Nat`: only the cell mentions `w`.
    let found = findable_in(2, |ctx| {
        let sort = add(ctx, Term::U64(0));
        let elem = add(ctx, Term::U64(1));
        let w = add_place(ctx, Place::Abstract(Ix(0)));
        let lend = add(ctx, Term::Ref(elem, w));
        (vec![sort, lend], Vec::new())
    });
    assert_eq!(found, vec![true, false]);
}

#[test]
fn a_type_former_has_no_implicit_parameter() {
    // The flags are read off the text; the rule that clears them is in
    // `signature`, so this is the dump of a real run.
    let out = main("pub extern Fam: function (T: Type, n: Nat) -> 0 Type;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "extern Fam : function (T: Type, n: Nat) -> 0 Type\nroles Fam(T positional, n positional)\n"
    );
}

// ---- calls ------------------------------------------------------------------

/// A prelude with a few things to call.
const CALLS: &str = "pub extern Nat: 0 Type;\n\
     pub extern Unit: * Type;\n\
     pub extern Vec: function (T: Type, n: Nat) -> 0 Type;\n\
     pub extern one: Nat;\n\
     pub extern id: function (T: Type, x: T) -> T;\n\
     pub extern idz: 0 function (T: Type, x: T) -> T;\n\
     pub extern twice: function (a: Nat, b: Nat) -> Nat;\n";

fn with_calls(text: &str) -> Out {
    files(&[("lib/prelude.lus", CALLS), ("main.lus", text)])
}

#[test]
fn a_call_with_every_argument_given_elaborates() {
    let out = with_calls("pub n: Nat = twice(one, one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = twice(one, one)\n");
}

#[test]
fn an_implicit_argument_given_by_name_is_checked_first() {
    // `T` is named, so the positional argument is checked against `Nat` and
    // not against an unknown. It is the shape of `cast` in `lang.md` 2.3,
    // with a name where the lambda would be.
    let out = with_calls("pub n: Nat = id(x = one, T = Nat);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = id(Nat, one)\n");
}

#[test]
fn an_implicit_argument_given_twice_is_an_error() {
    let out = with_calls("pub n: Nat = id(x = one, T = Nat, T = Nat);\n");
    // An entry given twice is not written as the callee asks (`lang.md`
    // section 8, LUS2020), and the error names the entry.
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert_eq!(out.field("entry"), vec!["T"]);
    assert_eq!(out.field("implicit"), vec!["T"]);
}

#[test]
fn an_argument_by_a_name_that_is_no_implicit_binder_is_an_error() {
    let out = with_calls("pub n: Nat = id(x = one, U = Nat);\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    // LUS2009 shows the binders of what is called (`lang.md` section 8).
    assert_eq!(out.field("name"), vec!["U"]);
    assert_eq!(out.field("binders"), vec!["T", "x"]);
}

#[test]
fn too_few_arguments_is_an_error() {
    let out = with_calls("pub n: Nat = twice(one);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a", "b"]);
    assert_eq!(out.field("found"), vec!["1"]);
}

#[test]
fn too_many_arguments_is_an_error() {
    let out = with_calls("pub n: Nat = twice(one, one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("found"), vec!["3"]);
}

#[test]
fn a_call_of_something_that_is_no_function_is_an_error() {
    let out = with_calls("pub n: Nat = one(one);\n");
    assert_eq!(out.codes(), vec!["LUS2010"]);
    assert_eq!(out.field("type"), vec!["Nat"]);
}

#[test]
fn a_result_type_that_cannot_be_is_reported_at_the_call() {
    // Neither side has an unknown, so no argument could repair it.
    let out = with_calls("pub extern T: 0 Type;\npub n: T = twice(one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["T"]);
    assert_eq!(out.field("found"), vec!["Nat"]);
}

#[test]
fn a_call_and_a_lambda_raise_the_same_two_errors() {
    // `lambda.rs` uses the two of `call.rs`, so each reads the same and
    // carries the same data, with the words of the place it comes from.
    let count = with_calls("pub n: Nat = twice(one);\n");
    assert_eq!(
        count.messages(),
        vec!["this call takes 2 arguments and got 1"]
    );
    assert_eq!(count.field("parameters"), vec!["a", "b"]);
    let lambda = with_calls("pub f: function (a: Nat) -> Nat = function (a, b) { a };\n");
    assert_eq!(
        lambda.messages(),
        vec!["this lambda takes 1 parameter and got 2"]
    );
    assert_eq!(lambda.field("parameters"), vec!["a"]);
    assert_eq!(lambda.field("found"), vec!["2"]);

    let named = with_calls("pub n: Nat = id(x = one, U = Nat);\n");
    assert_eq!(named.messages(), vec!["`U` is not a binder of `id`"]);
    assert_eq!(named.field("binders"), vec!["T", "x"]);
    let bound = with_calls("pub f: function (T: Type, a: T) -> T = function (a, U = u) { a };\n");
    assert_eq!(
        bound.messages(),
        vec!["`U` is not a binder this lambda may bind by name"]
    );
    assert_eq!(bound.field("binders"), vec!["T"]);
}

// ---- the order of a call ---------------------------------------------------

/// A prelude whose call order is read on. It writes its types itself, so a run
/// over it puts nothing in the context first.
const ORDER: &str = "\
pub Nat = type { pub Zero, pub Succ(pred: Self) };
pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };
pub List = 0 type (T: Type) { pub Nil, pub Cons(head: T, tail: Self(T)) };
pub Boxed = * type (n: Nat) { pub Boxed };
pub extern cong: function (T: Type, U: Type, f: function (x: T) -> U,
    a: T, b: T, e: Eq(a, b)) -> Eq(f(x = a), f(x = b));
pub extern cast: function (Family: function (n: Nat) -> * Type, from: Nat, to: Nat,
    e: Eq(from, to), x: Family(from)) -> Family(to);
pub extern id: function (T: Type, x: T) -> T;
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
fn a_lambda_before_the_argument_that_types_it_knows_what_the_expected_type_fixed() {
    // The result type of `f` is `U`, and only the expected
    // type of the whole call fixes it. The body of the lambda is a bare
    // constructor, which needs that type to be known, so this
    // passes only when the lambda is checked after the other arguments
    // (`lang.md` 2.3).
    let (codes, messages, dump) = with_order(
        "pub extern head: Nat;\n\
         pub extern xs: List(Nat);\n\
         pub extern ys: List(Nat);\n\
         pub extern same: Eq(xs, ys);\n\
         pub both: Eq(.Cons(head, xs), .Cons(head, ys), T = List(Nat))\n\
         \x20   = cong(function (x) { .Cons(head, x) }, same);\n",
    );
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("both : Eq("), "{dump}");
}

#[test]
fn an_argument_by_name_is_known_when_a_positional_one_is_compared() {
    // The `cast` of `lang.md` 2.3: `Family` is given by name, and the type of
    // the named argument `x` is `Family(from)`, so the implicit one has to
    // be known before `x` is compared.
    let (codes, messages, _) = with_order(
        "pub extern same_zero: Eq(.Zero, .Zero, T = Nat);\n\
         pub moved = function (a_box: Boxed(.Zero)) -> Boxed(.Zero) {\n\
         \x20   cast(x = a_box, Family = function (n) { Boxed(n) }, e = same_zero)\n\
         };\n",
    );
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
}

#[test]
fn an_argument_by_name_that_is_wrong_for_its_binder_is_a_mismatch() {
    let (codes, messages, _) = with_order("pub extern n: Nat;\npub bad: Nat = id(x = n, T = n);\n");
    assert_eq!(codes, vec!["LUS2001"]);
    assert_eq!(messages, vec!["expected `Type`, found `Nat`"]);
}

// ---- an argument that would have to guess waits ----------------------------

/// A prelude with a constructor name that two types share, and a function
/// whose implicit `item` is typed by its implicit `T`, as `length_replicate`
/// of the library is.
const GUESS: &str = "\
pub Nat = type { pub Zero, pub Succ(pred: Self) };
pub Colour = * type { pub Red, pub Blue };
pub Flag = * type { pub Red, pub Green };
pub Held = type (T: Type, it: T) { pub Holding };
pub Copyable = type (T: Type) { pub Copyable };
pub extern keep: function (T: Type, item: T, count: Nat) -> Held(item);
pub extern keep_as: function (T: Type, item: T, how: Copyable(T)) -> Held(item);
pub extern of_two: function (T: Type, value: T, how: Copyable(T)) -> Nat;
pub extern nat_copy: Copyable(Nat);
pub extern step_copy: Copyable(function (x: Nat) -> Nat);
";

fn with_guess(text: &str) -> (Vec<String>, Vec<String>, String) {
    with_prelude(GUESS, text)
}

#[test]
fn a_constructor_by_name_is_checked_once_the_type_before_it_is_known() {
    // `.Red` is a constructor of two types, so it needs `T` to be known; `T`
    // is written by name before it, as the order of the declaration asks
    // (`lang.md` 2.3). This is `vec.lus:294`.
    let (codes, messages, dump) = with_guess("pub a = keep(.Zero, T = Colour, item = .Red);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("keep(Colour, Red, Zero)"), "{dump}");
    // The other order is an entry that is not written as the callee asks.
    let (swapped, messages, _) = with_guess("pub a = keep(.Zero, item = .Red, T = Colour);\n");
    assert_eq!(swapped, vec!["LUS2020"], "{messages:?}");
}

#[test]
fn a_number_and_a_lambda_by_name_wait_for_the_argument_that_types_them() {
    // `item` is written by name and checked before the positional `how`,
    // which is the one that says what `T` is.
    let (codes, messages, dump) = with_guess("pub a = keep_as(nat_copy, item = 3);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("keep_as(Nat, 3, nat_copy)"), "{dump}");
    let (codes, messages, dump) =
        with_guess("pub a = keep_as(step_copy, item = function (x) { x });\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("function (x: Nat) { x; }"), "{dump}");
}

#[test]
fn a_positional_argument_waits_for_a_later_positional_one() {
    // `3` has no type of its own and its binder is the implicit `T`, which
    // only the second positional argument fixes.
    let (codes, messages, dump) = with_guess("pub a: Nat = of_two(3, nat_copy);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("of_two(Nat, 3, nat_copy)"), "{dump}");
}

#[test]
fn an_argument_whose_type_stays_unknown_gives_what_it_gave_before() {
    // Nothing fixes `T`, so the wait changes nothing: the answers from the
    // application rules (`lang.md` 2.3) stay the same at the argument.
    let (codes, messages, _) = with_guess("pub a = keep(.Zero, item = 3);\n");
    assert_eq!(codes, vec!["LUS2002"], "{messages:?}");
    let (codes, messages, _) = with_guess("pub a = keep(.Zero, item = .Red);\n");
    assert_eq!(codes, vec!["LUS2025"], "{messages:?}");
}

#[test]
fn a_name_that_is_no_constructor_never_waits() {
    // `nat_copy` is an item, so it is read as that whatever its place asks
    // for, and it is checked in the order it was written.
    let (codes, messages, dump) = with_guess("pub a = keep(.Zero, item = nat_copy);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("nat_copy"), "{dump}");
}

// ---- what an error shows ----------------------------------------------------

/// A prelude whose functions have bodies, so that a call of one is a glued
/// value and an error has something it could wrongly unfold.
const SHOW: &str = "\
pub Nat = type { pub Zero, pub Succ(pred: Self) };
pub List = 0 type (T: Type) { pub Nil, pub Cons(head: T, tail: Self(T)) };
pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };
pub Colour = * type { pub Red, pub Blue };
pub Flag = * type { pub Red, pub Green };
pub add = function (a: Nat, b: Nat) -> Nat {
    match a {
        .Zero { b }
        .Succ(a1) { .Succ(self(a1, b)) }
    }
};
pub length = function (T: Type, items: List(T)) -> Nat {
    match items {
        .Nil { .Zero }
        .Cons(_, tail) { .Succ(self(tail)) }
    }
};
pub append = function (T: Type, left: List(T), right: List(T)) -> List(T) {
    match left {
        .Nil { right }
        .Cons(head, tail) { .Cons(head, self(tail, right)) }
    }
};
pub one = function (n: Nat) -> Nat { n };
pub other = function (n: Nat) -> Nat { .Succ(n) };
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
fn a_constructor_with_nothing_to_give_its_type_names_the_type_it_is_of() {
    // `.Succ` is a constructor of `Nat` alone, and what is missing is the
    // type of the place (`lang.md` 2.3).
    let (codes, _, _) = with_show("pub bad = .Succ(.Zero);\n");
    assert_eq!(codes, vec!["LUS2025"]);
    let found = errors_of_show("pub bad = .Succ(.Zero);\n");
    let only = &found[0];
    assert_eq!(elab_lib::field(only, "types"), vec!["Nat"]);
}

#[test]
fn a_constructor_of_two_types_with_nothing_to_give_its_type_names_both() {
    let (codes, _, _) = with_show("pub bad = .Red;\n");
    assert_eq!(codes, vec!["LUS2025"]);
    let found = errors_of_show("pub bad = .Red;\n");
    let only = &found[0];
    assert_eq!(elab_lib::field(only, "types"), vec!["Colour", "Flag"]);
}

#[test]
fn cannot_infer_shows_the_type_of_the_hole_and_not_the_type_of_the_unknown() {
    // The unknown is a function of the six parameters; the hole is a `Nat`.
    let found = errors_of_show(
        "pub bad = function (a: Nat, b: Nat, c: Nat,\n\
         \x20   d: Nat, e: Nat, f: Nat) -> Nat {\n\
         \x20   add(a, _)\n\
         };\n",
    );
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0].code.to_string(), "LUS2002");
    assert_eq!(elab_lib::field(&found[0], "type"), vec!["Nat"]);
}

#[test]
fn a_mismatch_shows_the_two_types_as_they_stood() {
    // A stuck call is its own normal form. Before, forcing took one step of
    // delta and the error showed the `match` of the callee.
    let found = errors_of_show(
        "pub bad = function (T: Type, x: List(T), y: List(T))\n\
         \x20   -> Eq(length(append(x, y)), add(length(y), length(x))) {\n\
         \x20   .Refl\n\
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
fn a_difference_under_a_binder_is_written_under_that_binder() {
    // `one` is `n` and `other` is `.Succ(n)`, so the two sides differ under
    // the binder of the lambda.
    let found = errors_of_show("pub bad: Eq(one, other) = .Refl;\n");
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
        difference.contains(&"expected=Succ(n)".to_string()),
        "{difference:?}"
    );
    assert!(
        difference.contains(&"found=n".to_string()),
        "{difference:?}"
    );
}

// ---- blocks -----------------------------------------------------------------

/// A prelude that writes its `Unit`, the type of what gives no value, so that
/// the run knows it by its name (`lang.md` 2.7).
const WITH_UNIT: &str = "\
pub Nat = type { pub Zero, pub Succ(pred: Self) };
pub Unit = * type { pub Unit };
pub extern one: Nat;
";

#[test]
fn a_block_binds_a_name_and_gives_its_last_statement() {
    let out = with_calls("pub n: Nat = { x = one; twice(x, x) };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = { x: Nat = one; twice(x, x); }\n");
}

#[test]
fn a_binding_with_a_declared_type_checks_its_value_against_it() {
    let out = with_calls("pub n: Nat = { x: Nat = one; x };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = { x: Nat = one; x; }\n");
}

#[test]
fn a_binding_whose_value_is_no_such_type_is_a_mismatch() {
    let out = with_calls("pub extern T: 0 Type;\npub n: Nat = { x: T = one; one };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn an_expression_statement_that_is_not_the_last_is_a_binding_with_no_name() {
    let out = with_calls("pub n: Nat = { one; one };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = { _: Nat = one; one; }\n");
}

#[test]
fn a_block_that_ends_with_a_binding_has_no_value() {
    let (codes, messages, _) = with_prelude(WITH_UNIT, "pub n: Nat = { x = one; };\n");
    assert_eq!(codes, vec!["LUS2012"], "{messages:?}");
}

#[test]
fn a_block_with_no_statement_has_no_value() {
    let (codes, messages, _) = with_prelude(WITH_UNIT, "pub n: Nat = { };\n");
    assert_eq!(codes, vec!["LUS2012"], "{messages:?}");
}

#[test]
fn a_name_bound_again_hides_the_one_before_it() {
    let out = with_calls(
        "pub extern T: 0 Type;\n\
         pub extern other: T;\n\
         pub n: T = { x = one; x = other; x };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // Each binding is a `Let`, and the printer writes one pair of braces for
    // each; the inner `x` hides the outer one, which the printer tells apart.
    assert_eq!(
        out.dump,
        "extern T : 0 Type\nextern other : T\nn : T\nn = { x: Nat = one; { x'1: T = other; x'1; }; }\n"
    );
}

// ---- names ------------------------------------------------------------------

#[test]
fn a_local_is_found_before_a_global() {
    let out = with_calls("pub n: Nat = { one: Nat = twice(one, one); one };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Nat\nn = { one: Nat = twice(one, one); one; }\n"
    );
}

#[test]
fn a_name_that_is_not_in_scope_offers_the_closest_ones() {
    let out = with_calls("pub n: Nat = ones;\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["ones"]);
    assert_eq!(out.field("closest"), vec!["one"]);
}

#[test]
fn a_name_of_another_module_is_reached_through_its_path() {
    let out = files(&[
        ("lib/other.lus", "pub extern there: Nat;\n"),
        ("main.lus", "pub n: Nat = std.other.there;\n"),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = there\n");
}

#[test]
fn a_name_of_another_module_that_is_not_pub_is_an_error() {
    let out = files(&[
        ("lib/other.lus", "extern hidden: Nat;\n"),
        ("main.lus", "pub n: Nat = std.other.hidden;\n"),
    ]);
    assert_eq!(out.codes(), vec!["LUS1005"]);
    assert_eq!(out.field("module"), vec!["std.other"]);
    assert_eq!(out.only().notes.len(), 1);
}

#[test]
fn a_name_that_another_module_has_not_offers_its_closest_names() {
    let out = files(&[
        ("lib/other.lus", "pub extern there: Nat;\n"),
        ("main.lus", "pub n: Nat = std.other.here;\n"),
    ]);
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("closest"), vec!["there"]);
}

// ---- the top level ----------------------------------------------------------

#[test]
fn a_forward_declaration_gives_the_definition_its_type() {
    let out = with_calls("pub n: Nat;\npub n = one;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = one\n");
}

#[test]
fn a_definition_that_failed_keeps_its_declared_type() {
    let out = with_calls(
        "pub extern T: 0 Type;\n\
         pub bad: Nat = missing;\n\
         pub good: Nat = twice(bad, one);\n",
    );
    // Only the first definition fails; the one that mentions it is checked.
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert!(out.not_checked.is_empty());
    assert_eq!(
        out.dump,
        "extern T : 0 Type\nbad : Nat\ngood : Nat\ngood = twice(bad, one)\n"
    );
}

#[test]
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
fn a_definition_may_call_itself_through_its_self_name() {
    let out = with_calls(
        "pub twice_more = function (a: Nat, b: Nat) -> Nat {\n\
         \x20   self(a, b)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "twice_more : function (a: Nat, b: Nat) -> Nat\n\
         roles twice_more(a positional, b positional)\n\
         twice_more = function (a: Nat, b: Nat) { twice_more(a, b); }\n"
    );
}

#[test]
fn a_self_name_with_a_declared_type_is_the_definition() {
    let out = with_calls(
        "pub f: function (a: Nat) -> Nat;\n\
         pub f = function (a: Nat) -> Nat { f(a) };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (a: Nat) -> Nat\nroles f(a positional)\nf = function (a: Nat) { f(a); }\n"
    );
}

// ---- forms not yet implemented ---------------------------------------------

// A `type` definition, a tuple type, a `match` and a binding that takes a
// value apart were stubs here, and so were an operator and a string literal.
// All of them are elaborated now: `elab_inductive.rs`, `elab_forms.rs`,
// `elab_match.rs` and `elab_operators.rs` have the tests of the forms.

#[test]
fn a_lambda_and_a_tuple_take_their_type_from_where_they_are_used() {
    let out = with_calls("pub n = function (x) { x };\n");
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
    // The expected type selects the constructor (`lang.md` 2.3).
    let out = main("pub n: Nat = .zero;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = zero\n");
    // A definition with no self name is not in scope in its own body.
    let out = main("pub n: Nat = .succ(n);\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
    // A bare name is never a constructor.
    let out = main("pub n: Nat = zero;\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
}

#[test]
fn a_constructor_with_no_expected_type_has_nothing_to_give_its_type() {
    // Nothing gives `.zero` its type in `infer` (`lang.md` 2.3).
    let out = main("pub n = .zero;\n");
    assert_eq!(out.codes(), vec!["LUS2025"]);
    assert_eq!(out.field("types"), vec!["Nat"]);
}

#[test]
fn a_constructor_of_another_type_is_unknown_in_the_expected_type() {
    // `.name` is looked up in the expected type only (`lang.md` 2.3).
    let out = main("pub x: Nat = .unit;\n");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert_eq!(out.field("expected"), vec!["Nat"]);
    assert_eq!(out.field("constructors"), vec!["zero", "succ"]);
}

// ---- the same input twice ---------------------------------------------------

#[test]
fn the_same_input_gives_the_same_text() {
    let text = "pub extern Vec: function (T: Type, n: Nat) -> 0 Type;\n\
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
fn the_dump_of_a_small_file_is_pinned() {
    let out = with_calls(
        "pub extern Vec: function (T: Type, n: Nat) -> 1 Type;\n\
         pub extern empty: function (T: Type) -> Vec(T, one);\n\
         pub first: function (T: Type, v: Vec(T, one)) -> T;\n\
         pub first = function (T: Type, v: Vec(T, one)) -> T {\n\
         \x20   first(v, T = T)\n\
         };\n\
         pub n: Nat = { x: Nat = twice(one, one); twice(x, one) };\n",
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
        "function (n: Type, p: n, k: Type) -> Type"
    );
    // The term is the meta applied to the three variables.
    let names = ctx.names();
    assert_eq!(
        ctx.print_with(term, &names, PrintOptions::verbose()),
        "?0(n, p, k)"
    );
}

#[test]
fn an_implicit_is_fixed_by_a_later_positional_argument() {
    // `T` is implicit and only the second positional argument says what it
    // is. Step 4 checks the arguments left to right and makes each one equal
    // to the metavariable that stood for it, so the first argument is settled
    // before `T` is known and the call still comes out whole.
    let out = with_calls(
        "pub extern later: function (T: Type, n: Nat, x: T) -> Nat;\n\
         pub n: Nat = later(one, one);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "extern later : function (T: Type, n: Nat, x: T) -> Nat\n\
         roles later(T implicit, n positional, x positional)\n\
         n : Nat\nn = later(Nat, one, one)\n"
    );
}

#[test]
#[ignore = "waits for LUS2002 to list the equation of each side of an `Eq` (lang.md 2.3)"]
fn an_equation_that_only_waits_is_cannot_infer_with_that_equation() {
    // `Eq` is a `type`, so an equation between two of its instances is one
    // equation for each argument; a declared function would not be taken
    // apart, since two calls of it may be equal on different arguments.
    // `cong` is given `_` for `f`, and `?f(x)(x)` is no pattern: the context
    // of the metavariable already holds `x`, so applying it to `x` repeats a
    // variable. The equation waits to the end, which is not a mismatch: it is
    // LUS2002 for the unknown, with the equations that wait on it
    // (`lang.md` 2.3). A call of `cong` writes `f`.
    let out = with_calls(
        "pub Eq = 0 type (T: Type, a: T, b: T) { };\n\
         pub extern h: function (x: Nat) -> Nat;\n\
         pub extern same: function (y: Nat) -> Eq(y, y);\n\
         pub extern cong: function (T: Type, U: Type, f: function (z: T) -> U,\n\
         \x20   a: T, b: T, e: Eq(a, b)) -> Eq(f(z = a), f(z = b));\n\
         pub g = function (x: Nat) -> Eq(h(x), h(x)) {\n\
         \x20   cong(_, same(y = x))\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2002"]);
    // The type of the unknown itself, under the locals it is a function of.
    assert_eq!(out.field("type"), vec!["function (z: Nat) -> Nat"]);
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
fn a_runtime_hole_under_no_definition_is_still_solved() {
    // `Ctx::fresh_meta` announces every `Runtime` meta to the unifier, which
    // then solves it under the definitions that were in force here. There is
    // none, so the hole is solved as any other.
    let out = with_calls(
        "pub extern Eq: function (T: Type, a: T, b: T) -> 0 Type;\n\
         pub same_nat = function (n: Nat) -> Nat { n };\n\
         pub extern same: function (y: Nat) -> Eq(y, y);\n\
         pub extern uses: function (a: Nat, e: Eq(same_nat(a), one)) -> Nat;\n\
         pub n: Nat = uses(_, same(y = one));\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.holes, 1);
    assert!(out.dump.contains("uses(one, same(one))"), "{}", out.dump);
}

#[test]
fn a_hole_in_a_declared_type_is_solved_by_the_body_and_written_back() {
    // The declared type is zonked when the definition ends, so no
    // stored type holds a metavariable.
    let out = with_calls(
        "pub extern mk: function (T: Type, x: T) -> Vec(T, one);\n\
         pub v: Vec(_, one) = mk(one);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(out.dump.contains("v : Vec(Nat, one)"), "{}", out.dump);
    assert!(out.types_are_clean, "a stored type holds a metavariable");
}

// ---- unresolved metavariables ----------------------------------------------

#[test]
fn an_implicit_argument_is_inferred_from_a_positional_one() {
    if !SOLVES {
        return;
    }
    let out = with_calls("pub n: Nat = id(x = one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = id(Nat, one)\n");
}

#[test]
fn what_the_expected_type_fixes_is_known_when_the_arguments_are_checked() {
    if !SOLVES {
        return;
    }
    // Step 3 makes the result type of `idz` equal to `Nat`, which decides its
    // implicit parameter. So the hole in the argument is a hole of type `Nat`
    // and not of an unknown one.
    let out = with_calls("pub n: Nat = idz(_);\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(out.field("type"), vec!["Nat"]);
}

#[test]
fn an_implicit_argument_that_nothing_fixes_is_cannot_infer() {
    if !SOLVES {
        return;
    }
    // `T` is implicit because `p` mentions it, and neither the hole nor the
    // result type says what it is.
    let out = with_calls(
        "pub extern Fam: function (T: Type) -> 0 Type;\n\
         pub extern weird: function (T: Type, p: Fam(T), n: Nat) -> Nat;\n\
         pub n: Nat = weird(_, one);\n",
    );
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(out.field("type"), vec!["Type"]);
}

#[test]
fn the_signature_of_a_test_is_read_from_the_parser() {
    let (ast, binders, result) = signature("(T: 1 Type, x: T) -> T");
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
pub extern Nat: 0 Type;
pub extern Unit: * Type;
pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };
";

/// The machine module of those runs.
const MACHINE_NAT: &str = "\
pub extern u64: * Type;
pub extern nat: function (x: u64) -> Nat;
";

/// A value whose count is an implicit `u64`: the equation about the count
/// stands before the argument that says what the count is, which is the shape
/// a cell of a counted resource has.
const A_COUNT: &str = "\
pub extern Holder: function (n: u64) -> 0 Type;
pub extern one: Holder(1);
pub extern two: Holder(2);
pub extern cell: function (n: u64, ok: Eq(nat(n), 1), h: Holder(n)) -> Nat;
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
fn an_equation_on_a_call_of_an_axiom_waits_until_its_argument_is_known() {
    // `nat` is an `extern`, so nothing unfolds `nat(?n)`: what it is turns on
    // its argument alone. The equation waits, the next argument says the
    // count is 1, and `nat(1)` is `1` (`lang.md` 2.11).
    let out = with_nat_of_u64(&format!("{A_COUNT}pub held: Nat = cell(.Refl, one);\n"));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}

#[test]
fn such_an_equation_is_a_mismatch_once_its_argument_is_known() {
    // The wait hides nothing: with the count known the call is what it is.
    let out = with_nat_of_u64(&format!("{A_COUNT}pub held: Nat = cell(.Refl, two);\n"));
    assert_eq!(out.codes(), vec!["LUS2001"], "{:?}", out.messages());
    assert_eq!(out.field("expected"), vec!["1"]);
    assert_eq!(out.field("found"), vec!["2"]);
}

// ---- two types that print the same ------------------------------------------

#[test]
fn a_mismatch_never_shows_one_text_twice() {
    // A call leaves its implicit arguments out, as the source writes it, so
    // both sides read `tag(refl)`. An error that shows one text twice tells a
    // reader nothing, so both are written out with everything they hold.
    let found = errors_of_show(
        "\
pub extern tag: function (n: Nat, ok: Eq(n, n)) -> Nat;
pub extern Holds: function (m: Nat) -> 0 Type;
pub extern at_zero: Holds(tag(.Refl, n = .Zero));
pub at_one: Holds(tag(.Refl, n = .Succ(.Zero))) = at_zero;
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
/// behind the `extern`, so `zero` and `succ` are its constructors.
const WITH_ARITHMETIC: &str = "\
pub extern Nat: 0 Type;
pub extern Unit: * Type;
pub add = function (a: Nat, b: Nat) -> Nat {
    match a {
        .zero { b }
        .succ(a1) { .succ(self(a1, b)) }
    }
};
pub half = function (n: Nat) -> Nat {
    match n {
        .zero { .zero }
        .succ(n1) {
            match n1 {
                .zero { .zero }
                .succ(n2) { .succ(self(n2)) }
            }
        }
    }
};
pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };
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
fn a_rule_of_the_language_fires_under_the_match_that_waited_on_it() {
    // The first argument makes the equation `half(nat(?n)) = 1`, which waits
    // on the `match` of `half`, stuck on `nat(?n)`. The second says `?n` is
    // `2`, and `half(nat(2))` is `1` (`lang.md` 2.11): the `match` that waited
    // runs on the number the rule gives.
    let out = with_arithmetic(
        "\
pub want = function (n: u64, p: Eq(half(nat(n)), 1), m: Eq(n, 2)) -> Nat { 0 };
pub ok = function () -> Nat { want(.Refl, .Refl) };
",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}

#[test]
fn the_same_holds_for_a_call_that_stands_under_the_match() {
    // `add(nat(?n), 1)` is the `match` of `add` on `nat(?n)`, and its `succ`
    // branch is a call of `add` again: the whole chain runs once `?n` is `1`.
    let out = with_arithmetic(
        "\
pub want = function (n: u64, p: Eq(add(nat(n), 1), 2), m: Eq(n, 1)) -> Nat { 0 };
pub ok = function () -> Nat { want(.Refl, .Refl) };
",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}
