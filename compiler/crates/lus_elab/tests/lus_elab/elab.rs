//! The context, the names, the expressions with no
//! inductive type, plain blocks, and the top level.
//!
//! The section for unresolved metavariables at the end holds the tests that need a
//! metavariable to be solved. They are gated on `elab_lib::SOLVES`, which the
//! incomplete unifier makes false.

use crate::elab_lib;
use std::path::PathBuf;

use elab_lib::{Out, SOLVES, files, main};
use lus_core::ids::{Ix, Lvl, Mark as CoreMark, Origin, TermId};
use lus_core::integer::IntegerType;
use lus_core::print::PrintOptions;
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::term::{Binder as CoreBinder, Term, Written};
use lus_core::value::Value;
use lus_elab::ctx::Ctx;
use lus_syntax::ast::{Ast, Binder, Expr, ExprId, Stmt};
use lus_syntax::intern::{Interner, Symbol};

// ---- `Type` and the levels --------------------------------------------------

#[test]
fn a_type_is_a_sort_and_takes_a_level_above_it() {
    let out = main("public external T: ghost Type;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "external T : ghost Type\n");
}

#[test]
fn a_type_in_a_type_makes_a_cycle_of_levels_impossible() {
    // `Type` at one level is a value of `Type` at a higher one, and the two
    // are apart, so nothing here is a cycle.
    let out = main("public external T: ghost Type;\npublic external U: T;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn the_levels_of_a_type_and_of_its_own_type_are_apart() {
    // `Type` makes two levels and one `<` edge between them, and nothing
    // closes a cycle.
    let out = files(&[("lib/prelude.lus", ""), ("main.lus", "public x = Type;\n")]);
    assert_eq!(out.codes(), Vec::<String>::new());
    // `Type` makes the level it stands for and the one above it, and the `<`
    // between them is an edge.
    assert!(out.levels.0 >= 2, "levels: {:?}", out.levels);
    assert!(out.levels.1 >= 1, "edges: {:?}", out.levels);
}

#[test]
fn a_definition_is_at_two_levels_in_one_statement() {
    // `Y` asks for the type of `X`, which is `Type` one level above the one
    // `X` stands for, and the value is `X` itself. Each mention is a copy of
    // `X` at levels of its own (`lang.md` 1.4), so the two levels are two.
    let out = files(&[
        ("lib/prelude.lus", ""),
        ("main.lus", "public X = Type;\npublic Y: X = X;\n"),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_definition_made_of_copies_is_copied_with_them() {
    // `Z` is `Type` at one level as a value of `Type` at the level above, and
    // `W` gives `Z` as a value of `Z`: a copy of `Z` copies the copies of `X`
    // it holds, so the two mentions are again two levels.
    let out = files(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "public X = Type;\npublic Z: X = X;\npublic W: Z = Z;\n",
        ),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn levels_that_need_each_other_around_a_cycle_are_an_error() {
    // `Big` is one local, so a value of `Big` that is `Big` asks a level to
    // be below itself, whatever copies of `X` stand around it.
    let out = files(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "public X = Type;\npublic Y = { Big = X; same: Big = Big; same };\n",
        ),
    ]);
    assert_eq!(out.codes(), vec!["LUS2006"]);
    assert_eq!(out.field("definitions"), vec!["Y"]);
    assert!(!out.only().notes.is_empty());
}

// ---- holes ------------------------------------------------------------------

#[test]
fn a_hole_that_nothing_fills_is_cannot_infer() {
    let out = main("public external T: ghost Type;\npublic f: T = _;\n");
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
    let out = main("public external T: ghost Type;\npublic one: T = _;\npublic two: T = _;\n");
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
    let out = main("public n: Natural = 3;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = 3\n");
}

#[test]
fn a_number_against_u64_is_a_machine_integer() {
    let out = main("public n: u64 = 3;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : u64\nn = 3\n");
}

#[test]
fn a_u64_literal_that_does_not_fit_is_an_error() {
    let out = main("public n: u64 = 18446744073709551616;\n");
    assert_eq!(out.codes(), vec!["LUS2015"]);
    assert_eq!(out.field("literal"), vec!["18446744073709551616"]);
    // One less fits.
    let ok = main("public n: u64 = 18446744073709551615;\n");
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
        "a tuple takes its type from where it is used, or makes it from its fields when each is named: write `name = value`",
    ),
];

#[test]
fn a_form_with_no_type_of_its_own_against_a_type_of_another_kind_is_a_mismatch() {
    // The type is written, so "cannot infer" would send the writer to add a
    // type that is there: it is a mismatch, with what was found as a word.
    for (form, found, _) in FORMS_WITH_NO_TYPE {
        let out = main(&format!(
            "public external one: Natural;\npublic bad: Unit = {form};\n"
        ));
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
        let hole = main(&format!(
            "public external one: Natural;\npublic bad: _ = {form};\n"
        ));
        assert_eq!(hole.codes(), vec!["LUS2002"], "for {form}");
        assert_eq!(hole.field("reason"), vec![reason], "for {form}");
        let none = main(&format!(
            "public external one: Natural;\npublic bad = {form};\n"
        ));
        assert_eq!(none.codes(), vec!["LUS2002"], "for {form}");
        assert_eq!(none.field("reason"), vec![reason], "for {form}");
    }
}

// ---- function types ---------------------------------------------------------

#[test]
fn a_function_type_with_dependent_binders_elaborates() {
    let out = main(
        "public external ArrayList: function (T: Type, n: Natural) -> linear Type;\n\
         public external head: function (T: Type, n: Natural, v: ArrayList(T, n)) -> T;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "external ArrayList : function (T: Type, n: Natural) -> linear Type\n\
         roles ArrayList(T positional, n positional)\n\
         external head : function (T: Type, n: Natural, v: ArrayList(T, n)) -> T\n\
         roles head(T implicit, n implicit, v named)\n"
    );
}

#[test]
fn a_type_that_is_no_type_is_a_mismatch() {
    let out = main("public n: Natural = 3;\npublic external bad: n;\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["Type"]);
    assert_eq!(out.field("found"), vec!["Natural"]);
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
    assert_eq!(flags("(T: Type, p: T) -> Natural"), vec![true, false]);
    assert_eq!(flags("(p: Natural) -> Natural"), vec![false]);
}

#[test]
fn a_binder_that_is_not_erased_is_never_implicit() {
    assert_eq!(flags("(n: u64, x: Fam(n)) -> Natural"), vec![false, false]);
}

#[test]
fn a_binder_of_the_same_name_hides_the_one_above_it() {
    assert_eq!(
        flags("(T: Type, T: Type, x: T) -> Natural"),
        vec![false, true, false]
    );
}

#[test]
fn a_binder_the_result_mentions_is_implicit() {
    assert_eq!(flags("(T: Type, x: Natural) -> T"), vec![true, false]);
}

#[test]
fn an_inner_binder_of_a_lambda_hides_the_name() {
    assert_eq!(
        flags("(T: Type, f: function (T) { T }) -> Natural"),
        vec![false, false]
    );
}

#[test]
fn a_field_of_a_tuple_type_a_later_field_mentions_bare_is_implicit() {
    // `lang.md` 2.13: a later field mentions an earlier one bare, as a
    // parameter mentions an earlier parameter, and an erased field so
    // mentioned is implicit.
    assert_eq!(
        tuple_flags("(count: ghost u64, items: ArrayList(Natural, count))"),
        vec![true, false]
    );
}

#[test]
fn a_field_that_is_not_erased_is_never_implicit() {
    assert_eq!(
        tuple_flags("(count: u64, items: ArrayList(Natural, count))"),
        vec![false, false]
    );
}

/// A checked term, added to the store of the context.
fn add(ctx: &mut Ctx, term: Term) -> TermId {
    ctx.cx_mut().store_mut().add(term, Origin::CHECKER)
}

/// Which binders of a telescope of checked terms a later type or the result
/// finds, where `build` gives the type of each binder and the results, built
/// under the binders before each one.
fn findable_in(
    count: usize,
    build: impl FnOnce(&mut Ctx<'_, '_>) -> (Vec<TermId>, Vec<TermId>),
) -> Vec<bool> {
    let region = Region::new();
    let session = elab_lib::session(&[("main.lus", "")]);
    let mut ctx = Ctx::new(&session, &region);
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
        let sort = add(ctx, Term::Integer(IntegerType::U64, 0));
        (vec![sort, sort, array], Vec::new())
    });
    assert_eq!(found, vec![true, true, false]);
    let found = findable_in(3, |ctx| {
        let sort = add(ctx, Term::Integer(IntegerType::U64, 0));
        let elem = add(ctx, Term::Integer(IntegerType::U64, 1));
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
        let sort = add(ctx, Term::Integer(IntegerType::U64, 0));
        let elem = add(ctx, Term::Integer(IntegerType::U64, 1));
        let n = add(ctx, Term::Var(Ix(0)));
        let array = add(ctx, Term::Array(elem, n));
        (vec![sort], vec![array])
    });
    assert_eq!(found, vec![true]);
}

// ---- calls ------------------------------------------------------------------

/// A prelude with a few things to call.
const CALLS: &str = "public external Natural: ghost Type;\n\
     public external Unit: free Type;\n\
     public external ArrayList: function (T: Type, n: Natural) -> ghost Type;\n\
     public external one: Natural;\n\
     public external id: function (T: Type, x: T) -> T;\n\
     public external idz: ghost function (T: Type, x: T) -> T;\n\
     public external twice: function (a: Natural, b: Natural) -> Natural;\n";

fn with_calls(text: &str) -> Out {
    files(&[("lib/prelude.lus", CALLS), ("main.lus", text)])
}

#[test]
fn a_call_with_every_argument_given_elaborates() {
    let out = with_calls("public n: Natural = twice(one, one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = twice(one, one)\n");
}

#[test]
fn an_implicit_argument_given_by_name_is_checked_first() {
    // `T` is named, so the positional argument is checked against `Natural` and
    // not against an unknown. It is the shape of `cast` in `lang.md` 2.3,
    // with a name where the lambda would be.
    let out = with_calls("public n: Natural = id(x = one, T = Natural);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = id(Natural, one)\n");
}

#[test]
fn an_implicit_argument_given_twice_is_an_error() {
    let out = with_calls("public n: Natural = id(x = one, T = Natural, T = Natural);\n");
    // An entry given twice is not written as the callee asks (`lang.md`
    // section 8, LUS2020), and the error names the entry.
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert_eq!(out.field("entry"), vec!["T"]);
    assert_eq!(out.field("implicit"), vec!["T"]);
}

#[test]
fn an_argument_by_a_name_that_is_no_implicit_binder_is_an_error() {
    let out = with_calls("public n: Natural = id(x = one, U = Natural);\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    // LUS2009 shows the binders of what is called (`lang.md` section 8).
    assert_eq!(out.field("name"), vec!["U"]);
    assert_eq!(out.field("binders"), vec!["T", "x"]);
}

#[test]
fn too_few_arguments_is_an_error() {
    let out = with_calls("public n: Natural = twice(one);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a", "b"]);
    assert_eq!(out.field("found"), vec!["1"]);
}

#[test]
fn too_many_arguments_is_an_error() {
    let out = with_calls("public n: Natural = twice(one, one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("found"), vec!["3"]);
}

#[test]
fn a_call_of_something_that_is_no_function_is_an_error() {
    let out = with_calls("public n: Natural = one(one);\n");
    assert_eq!(out.codes(), vec!["LUS2010"]);
    assert_eq!(out.field("type"), vec!["Natural"]);
}

#[test]
fn a_result_type_that_cannot_be_is_reported_at_the_call() {
    // Neither side has an unknown, so no argument could repair it.
    let out = with_calls("public external T: ghost Type;\npublic n: T = twice(one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["T"]);
    assert_eq!(out.field("found"), vec!["Natural"]);
}

#[test]
fn a_call_and_a_lambda_raise_the_same_two_errors() {
    // `lambda.rs` uses the two of `call.rs`, so each reads the same and
    // carries the same data, with the words of the place it comes from.
    let count = with_calls("public n: Natural = twice(one);\n");
    assert_eq!(
        count.messages(),
        vec!["this call takes 2 arguments and got 1"]
    );
    assert_eq!(count.field("parameters"), vec!["a", "b"]);
    let lambda =
        with_calls("public f: function (a: Natural) -> Natural = function (a, b) { a };\n");
    assert_eq!(
        lambda.messages(),
        vec!["this lambda takes 1 parameter and got 2"]
    );
    assert_eq!(lambda.field("parameters"), vec!["a"]);
    assert_eq!(lambda.field("found"), vec!["2"]);

    let named = with_calls("public n: Natural = id(x = one, U = Natural);\n");
    assert_eq!(named.messages(), vec!["`U` is not a binder of `id`"]);
    assert_eq!(named.field("binders"), vec!["T", "x"]);
    let bound =
        with_calls("public f: function (T: Type, a: T) -> T = function (a, U = u) { a };\n");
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
public Natural = type { public Zero, public Successor(predecessor: Self) };
public Equal = type (T: Type, left: T, right: T) { public Reflexivity: Self(left, left) };
public List = ghost type (T: Type) { public Nil, public Prepend(head: T, tail: Self(T)) };
public Boxed = free type (n: Natural) { public Boxed };
public external cong: function (T: Type, U: Type, f: function (x: T) -> U,
    a: T, b: T, e: a == b) -> f(x = a) == f(x = b);
public external cast: function (Family: function (n: Natural) -> free Type, from: Natural, to: Natural,
    e: from == to, x: Family(from)) -> Family(to);
public external id: function (T: Type, x: T) -> T;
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
        "public external head: Natural;\n\
         public external xs: List(Natural);\n\
         public external ys: List(Natural);\n\
         public external same: xs == ys;\n\
         public both: Equal(.Prepend(head, xs), .Prepend(head, ys), T = List(Natural))\n\
         \x20   = cong(function (x) { .Prepend(head, x) }, same);\n",
    );
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("both : Equal("), "{dump}");
}

#[test]
fn an_argument_by_name_is_known_when_a_positional_one_is_compared() {
    // The `cast` of `lang.md` 2.3: `Family` is given by name, and the type of
    // the named argument `x` is `Family(from)`, so the implicit one has to
    // be known before `x` is compared.
    let (codes, messages, _) = with_order(
        "public external same_zero: Equal(.Zero, .Zero, T = Natural);\n\
         public moved = function (a_box: Boxed(.Zero)) -> Boxed(.Zero) {\n\
         \x20   cast(x = a_box, Family = function (n) { Boxed(n) }, e = same_zero)\n\
         };\n",
    );
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
}

#[test]
fn an_argument_by_name_that_is_wrong_for_its_binder_is_a_mismatch() {
    let (codes, messages, _) =
        with_order("public external n: Natural;\npublic bad: Natural = id(x = n, T = n);\n");
    assert_eq!(codes, vec!["LUS2001"]);
    assert_eq!(messages, vec!["expected `Type`, found `Natural`"]);
}

// ---- an argument that would have to guess waits ----------------------------

/// A prelude with a constructor name that two types share, and a function
/// whose implicit `item` is typed by its implicit `T`, as `length_of_replicate_is_count`
/// of the library is.
const GUESS: &str = "\
public Natural = type { public Zero, public Successor(predecessor: Self) };
public Colour = free type { public Red, public Blue };
public Flag = free type { public Red, public Green };
public Held = type (T: Type, it: T) { public Holding };
public Copyable = type (T: Type) { public Copyable };
public external keep: function (T: Type, item: T, count: Natural) -> Held(item);
public external keep_as: function (T: Type, item: T, how: Copyable(T)) -> Held(item);
public external of_two: function (T: Type, value: T, how: Copyable(T)) -> Natural;
public external nat_copy: Copyable(Natural);
public external step_copy: Copyable(function (x: Natural) -> Natural);
";

fn with_guess(text: &str) -> (Vec<String>, Vec<String>, String) {
    with_prelude(GUESS, text)
}

#[test]
fn a_constructor_by_name_is_checked_once_the_type_before_it_is_known() {
    // `.Red` is a constructor of two types, so it needs `T` to be known; `T`
    // is written by name before it, as the order of the declaration asks
    // (`lang.md` 2.3). This is `array_list.lus:294`.
    let (codes, messages, dump) = with_guess("public a = keep(.Zero, T = Colour, item = .Red);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("keep(Colour, Red, Zero)"), "{dump}");
    // The other order is an entry that is not written as the callee asks.
    let (swapped, messages, _) = with_guess("public a = keep(.Zero, item = .Red, T = Colour);\n");
    assert_eq!(swapped, vec!["LUS2020"], "{messages:?}");
}

#[test]
fn a_number_and_a_lambda_by_name_wait_for_the_argument_that_types_them() {
    // `item` is written by name and checked before the positional `how`,
    // which is the one that says what `T` is.
    let (codes, messages, dump) = with_guess("public a = keep_as(nat_copy, item = 3);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("keep_as(Natural, 3, nat_copy)"), "{dump}");
    let (codes, messages, dump) =
        with_guess("public a = keep_as(step_copy, item = function (x) { x });\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("function (x: Natural) { x; }"), "{dump}");
}

#[test]
fn a_positional_argument_waits_for_a_later_positional_one() {
    // `3` has no type of its own and its binder is the implicit `T`, which
    // only the second positional argument fixes.
    let (codes, messages, dump) = with_guess("public a: Natural = of_two(3, nat_copy);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("of_two(Natural, 3, nat_copy)"), "{dump}");
}

#[test]
fn an_argument_whose_type_stays_unknown_gives_what_it_gave_before() {
    // Nothing fixes `T`, so the wait changes nothing: the answers from the
    // application rules (`lang.md` 2.3) stay the same at the argument.
    let (codes, messages, _) = with_guess("public a = keep(.Zero, item = 3);\n");
    assert_eq!(codes, vec!["LUS2002"], "{messages:?}");
    let (codes, messages, _) = with_guess("public a = keep(.Zero, item = .Red);\n");
    assert_eq!(codes, vec!["LUS2025"], "{messages:?}");
}

#[test]
fn a_name_that_is_no_constructor_never_waits() {
    // `nat_copy` is an item, so it is read as that whatever its place asks
    // for, and it is checked in the order it was written.
    let (codes, messages, dump) = with_guess("public a = keep(.Zero, item = nat_copy);\n");
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("nat_copy"), "{dump}");
}

// ---- what an error shows ----------------------------------------------------

/// A prelude whose functions have bodies, so that a call of one is a glued
/// value and an error has something it could wrongly unfold.
const SHOW: &str = "\
public Natural = type { public Zero, public Successor(predecessor: Self) };
public List = ghost type (T: Type) { public Nil, public Prepend(head: T, tail: Self(T)) };
public Equal = type (T: Type, left: T, right: T) { public Reflexivity: Self(left, left) };
public Colour = free type { public Red, public Blue };
public Flag = free type { public Red, public Green };
public natural_sum = function (a: Natural, b: Natural) -> Natural {
    match a {
        .Zero { b }
        .Successor(a1) { .Successor(self(a1, b)) }
    }
};
public length = function (T: Type, items: List(T)) -> Natural {
    match items {
        .Nil { .Zero }
        .Prepend(_, tail) { .Successor(self(tail)) }
    }
};
public append = function (T: Type, left: List(T), right: List(T)) -> List(T) {
    match left {
        .Nil { right }
        .Prepend(head, tail) { .Prepend(head, self(tail, right)) }
    }
};
public one = function (n: Natural) -> Natural { n };
public other = function (n: Natural) -> Natural { .Successor(n) };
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
    // `.Successor` is a constructor of `Natural` alone, and what is missing is the
    // type of the place (`lang.md` 2.3).
    let (codes, _, _) = with_show("public bad = .Successor(.Zero);\n");
    assert_eq!(codes, vec!["LUS2025"]);
    let found = errors_of_show("public bad = .Successor(.Zero);\n");
    let only = &found[0];
    assert_eq!(elab_lib::field(only, "types"), vec!["Natural"]);
}

#[test]
fn a_constructor_of_two_types_with_nothing_to_give_its_type_names_both() {
    let (codes, _, _) = with_show("public bad = .Red;\n");
    assert_eq!(codes, vec!["LUS2025"]);
    let found = errors_of_show("public bad = .Red;\n");
    let only = &found[0];
    assert_eq!(elab_lib::field(only, "types"), vec!["Colour", "Flag"]);
}

#[test]
fn cannot_infer_shows_the_type_of_the_hole_and_not_the_type_of_the_unknown() {
    // The unknown is a function of the six parameters; the hole is a `Natural`.
    let found = errors_of_show(
        "public bad = function (a: Natural, b: Natural, c: Natural,\n\
         \x20   d: Natural, e: Natural, f: Natural) -> Natural {\n\
         \x20   a + _\n\
         };\n",
    );
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0].code.to_string(), "LUS2002");
    assert_eq!(elab_lib::field(&found[0], "type"), vec!["Natural"]);
}

#[test]
fn a_mismatch_shows_the_two_types_as_they_stood() {
    // A stuck call is its own normal form. Before, forcing took one step of
    // delta and the error showed the `match` of the callee.
    let found = errors_of_show(
        "public bad = function (T: Type, x: List(T), y: List(T))\n\
         \x20   -> length(append(x, y)) == length(y) + length(x) {\n\
         \x20   .Reflexivity\n\
         };\n",
    );
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0].code.to_string(), "LUS2001");
    let expected = elab_lib::field(&found[0], "expected").join(" ");
    let seen = elab_lib::field(&found[0], "found").join(" ");
    let both = format!("{expected} {seen}");
    assert!(both.contains("length(y) + length(x)"), "{both}");
    assert!(both.contains("length(append(x, y))"), "{both}");
    assert!(!both.contains("match"), "no body of a callee: {both}");
}

#[test]
fn a_difference_under_a_binder_is_written_under_that_binder() {
    // `one` is `n` and `other` is `.Successor(n)`, so the two sides differ under
    // the binder of the lambda.
    let found = errors_of_show("public bad: one == other = .Reflexivity;\n");
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0].code.to_string(), "LUS2001");
    let difference = elab_lib::field(&found[0], "difference");
    // The two types of the mismatch are the whole `Equal(..)`, because section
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
        difference.contains(&"expected=Successor(n)".to_string()),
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
public Natural = type { public Zero, public Successor(predecessor: Self) };
public Unit = free type { public Unit };
public external one: Natural;
";

#[test]
fn a_block_binds_a_name_and_gives_its_last_statement() {
    let out = with_calls("public n: Natural = { x = one; twice(x, x) };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Natural\nn = { x: Natural = one; twice(x, x); }\n"
    );
}

#[test]
fn a_binding_with_a_declared_type_checks_its_value_against_it() {
    let out = with_calls("public n: Natural = { x: Natural = one; x };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = { x: Natural = one; x; }\n");
}

#[test]
fn a_binding_whose_value_is_no_such_type_is_a_mismatch() {
    let out =
        with_calls("public external T: ghost Type;\npublic n: Natural = { x: T = one; one };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn an_expression_statement_that_is_not_the_last_is_a_binding_with_no_name() {
    let out = with_calls("public n: Natural = { one; one };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = { _: Natural = one; one; }\n");
}

#[test]
fn a_block_that_ends_with_a_binding_has_no_value() {
    let (codes, messages, _) = with_prelude(WITH_UNIT, "public n: Natural = { x = one; };\n");
    assert_eq!(codes, vec!["LUS2012"], "{messages:?}");
}

#[test]
fn a_block_with_no_statement_has_no_value() {
    let (codes, messages, _) = with_prelude(WITH_UNIT, "public n: Natural = { };\n");
    assert_eq!(codes, vec!["LUS2012"], "{messages:?}");
}

#[test]
fn a_name_bound_again_is_already_there() {
    // There is no shadowing: a change is a write (`lang.md` 2.7).
    let out = with_calls(
        "public external T: ghost Type;\n\
         public external other: T;\n\
         public n: T = { x = one; x = other; x };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2032".to_string()]);
    assert_eq!(
        out.diagnostics[0].message,
        "`x` already exists: write `mutable x = e`"
    );
}

// ---- names ------------------------------------------------------------------

#[test]
fn a_local_is_found_before_a_global() {
    let out = with_calls("public n: Natural = { one: Natural = twice(one, one); one };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Natural\nn = { one: Natural = twice(one, one); one; }\n"
    );
}

#[test]
fn a_name_that_is_not_in_scope_offers_the_closest_ones() {
    let out = with_calls("public n: Natural = ones;\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["ones"]);
    assert_eq!(out.field("closest"), vec!["one"]);
}

#[test]
fn a_name_of_another_module_is_reached_through_its_path() {
    let out = files(&[
        ("lib/other.lus", "public external there: Natural;\n"),
        ("main.lus", "public n: Natural = std.other.there;\n"),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = there\n");
}

#[test]
fn a_name_of_another_module_that_is_not_pub_is_an_error() {
    let out = files(&[
        ("lib/other.lus", "external hidden: Natural;\n"),
        ("main.lus", "public n: Natural = std.other.hidden;\n"),
    ]);
    assert_eq!(out.codes(), vec!["LUS1005"]);
    assert_eq!(out.field("module"), vec!["std.other"]);
    assert_eq!(out.only().notes.len(), 1);
}

#[test]
fn a_name_that_another_module_has_not_offers_its_closest_names() {
    let out = files(&[
        ("lib/other.lus", "public external there: Natural;\n"),
        ("main.lus", "public n: Natural = std.other.here;\n"),
    ]);
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("closest"), vec!["there"]);
}

// ---- the top level ----------------------------------------------------------

#[test]
fn a_forward_declaration_gives_the_definition_its_type() {
    let out = with_calls("public n: Natural;\npublic n = one;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = one\n");
}

#[test]
fn a_definition_that_failed_keeps_its_declared_type() {
    let out = with_calls(
        "public external T: ghost Type;\n\
         public bad: Natural = missing;\n\
         public good: Natural = twice(bad, one);\n",
    );
    // Only the first definition fails; the one that mentions it is checked.
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert!(out.not_checked.is_empty());
    assert_eq!(
        out.dump,
        "external T : ghost Type\nbad : Natural\ngood : Natural\ngood = twice(bad, one)\n"
    );
}

#[test]
fn a_definition_with_no_type_that_failed_is_absent() {
    let out = with_calls(
        "public bad = missing;\n\
         public good: Natural = twice(bad, one);\n",
    );
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(
        out.not_checked,
        vec![("good".to_string(), "bad".to_string())]
    );
    // `bad` left no type, so it is absent; `good` keeps the type it declared.
    assert_eq!(out.dump, "good : Natural\n");
}

#[test]
fn a_definition_may_call_itself_through_its_self_name() {
    let out = with_calls(
        "public twice_more = function (a: Natural, b: Natural) -> Natural {\n\
         \x20   self(a, b)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "twice_more : function (a: Natural, b: Natural) -> Natural\n\
         roles twice_more(a positional, b positional)\n\
         twice_more = function (a: Natural, b: Natural) { twice_more(a, b); }\n"
    );
}

#[test]
fn a_self_name_with_a_declared_type_is_the_definition() {
    let out = with_calls(
        "public f: function (a: Natural) -> Natural;\n\
         public f = function (a: Natural) -> Natural { f(a) };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (a: Natural) -> Natural\nroles f(a positional)\nf = function (a: Natural) { f(a); }\n"
    );
}

// ---- constructors by the expected type --------------------------------------

#[test]
fn a_constructor_of_the_expected_type_is_the_constructor() {
    // The expected type selects the constructor (`lang.md` 2.3).
    let out = main("public n: Natural = .zero;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = zero\n");
    // A definition with no self name is not in scope in its own body.
    let out = main("public n: Natural = .successor(n);\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
    // A bare name is never a constructor.
    let out = main("public n: Natural = zero;\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
}

#[test]
fn a_constructor_with_no_expected_type_has_nothing_to_give_its_type() {
    // Nothing gives `.zero` its type in `infer` (`lang.md` 2.3).
    let out = main("public n = .zero;\n");
    assert_eq!(out.codes(), vec!["LUS2025"]);
    assert_eq!(out.field("types"), vec!["Natural"]);
}

#[test]
fn a_constructor_of_another_type_is_unknown_in_the_expected_type() {
    // `.name` is looked up in the expected type only (`lang.md` 2.3).
    let out = main("public x: Natural = .unit;\n");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert_eq!(out.field("expected"), vec!["Natural"]);
    assert_eq!(out.field("constructors"), vec!["zero", "successor"]);
}

// ---- the same input twice ---------------------------------------------------

#[test]
fn the_same_input_gives_the_same_text() {
    let text = "public external ArrayList: function (T: Type, n: Natural) -> ghost Type;\n\
                public n: Natural = 3;\n\
                public bad: Natural = missing;\n";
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
        "public external ArrayList: function (T: Type, n: Natural) -> linear Type;\n\
         public external empty: function (T: Type) -> ArrayList(T, one);\n\
         public first: function (T: Type, v: ArrayList(T, one)) -> T;\n\
         public first = function (T: Type, v: ArrayList(T, one)) -> T {\n\
         \x20   first(v, T = T)\n\
         };\n\
         public n: Natural = { x: Natural = twice(one, one); twice(x, one) };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    lus_testkit::snapshot(&snapshot_path("small"), &out.dump);
}

// ---- metavariables ----------------------------------------------------------

#[test]
fn a_meta_is_a_function_of_every_bound_local_a_match_defined_ones_too() {
    // `n` is a parameter, `p` mentions it, and `k` is
    // bound after `p`. A `match` makes `n` equal to `successor(k)`. A meta made
    // here reads all three as its scope, so the type of `p` is written under
    // a binder that is there, and nothing is out of scope.
    let region = Region::new();
    let session = elab_lib::session(&[("main.lus", "")]);
    let mut ctx = Ctx::new(&session, &region);
    let level = ctx.fresh_level();
    let sort = Value::Sort(level, lus_core::term::SortClass::Any);
    let name_n = ctx.made_name("n");
    let n = ctx.push_bound(None, name_n, sort, Some(CoreMark::Many));
    // `p: n`, a type that mentions the local before it.
    let name_p = ctx.made_name("p");
    ctx.push_bound(None, name_p, Value::var(n), Some(CoreMark::Many));
    let name_k = ctx.made_name("k");
    let k = ctx.push_bound(None, name_k, sort, Some(CoreMark::Many));
    // What the branch for `successor(k)` learns: `n` is a value that mentions `k`,
    // which is bound after `p`.
    ctx.cx_mut().push_def(n, Value::var(k));

    let Ok((term, value)) = ctx.fresh_meta(&sort, Origin::CHECKER) else {
        panic!("the meta is made");
    };
    let Value::Flex(meta, spine) = &value else {
        panic!("a meta stands for itself");
    };
    assert!(spine.is_empty(), "it reads its own scope");
    assert_eq!(
        ctx.cx().metas().kept(*meta).len(),
        3,
        "every `Bound` local is a level a solution may name"
    );
    // Its type as a closed type is one `Pi` over the three, and it is
    // closed: quoting it under no binder is what says so.
    let ty = lus_core::meta::closed_type(ctx.cx_mut(), *meta).expect("the type");
    let Value::Pi(closure, _) = &ty else {
        panic!("the type of a meta with arguments is a `Pi`");
    };
    assert_eq!(ctx.cx().store().telescope_len(closure.telescope), 3);
    let written = quote(ctx.cx_mut(), Lvl(0), &ty, QuoteMode::Folded).expect("a closed type");
    assert_eq!(
        ctx.print_with(written, &[], PrintOptions::verbose()),
        "function (n: Type, p: n, k: Type) -> Type"
    );
    // The term is the meta alone: its scope is the three variables.
    let names = ctx.names();
    assert_eq!(ctx.print_with(term, &names, PrintOptions::verbose()), "?0");
}

#[test]
fn an_implicit_is_fixed_by_a_later_positional_argument() {
    // `T` is implicit and only the second positional argument says what it
    // is. Step 4 checks the arguments left to right and makes each one equal
    // to the metavariable that stood for it, so the first argument is settled
    // before `T` is known and the call still comes out whole.
    let out = with_calls(
        "public external later: function (T: Type, n: Natural, x: T) -> Natural;\n\
         public n: Natural = later(one, one);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "external later : function (T: Type, n: Natural, x: T) -> Natural\n\
         roles later(T implicit, n positional, x positional)\n\
         n : Natural\nn = later(Natural, one, one)\n"
    );
}

#[test]
fn an_equation_that_only_waits_is_cannot_infer_with_that_equation() {
    // `Equal` is a `type`, so an equation between two of its instances is one
    // equation for each argument; a declared function would not be taken
    // apart, since two calls of it may be equal on different arguments.
    // `congruence` is given `_` for `f`, and `?f(x)` is no pattern: the scope of
    // the metavariable already holds `x`, so applying it to `x` repeats a
    // variable. The equation waits to the end, which is not a mismatch: it is
    // LUS2002 for the unknown, with the equations that wait on it
    // (`lang.md` 2.3). A call of `congruence` writes `f`.
    let out = with_calls(
        "public Equal = ghost type (T: Type, a: T, b: T) { };\n\
         public external h: function (x: Natural) -> Natural;\n\
         public external same: function (y: Natural) -> Equal(y, y);\n\
         public external cong: function (T: Type, U: Type, f: function (z: T) -> U,\n\
         \x20   a: T, b: T, e: Equal(a, b)) -> Equal(f(z = a), f(z = b));\n\
         public g = function (x: Natural) -> Equal(h(x), h(x)) {\n\
         \x20   cong(_, same(y = x))\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2002"]);
    // The type of the unknown itself, under the locals it is a function of.
    assert_eq!(out.field("type"), vec!["function (z: Natural) -> Natural"]);
    let waiting = out.field("waiting");
    assert_eq!(waiting.len(), 2, "one for each side of the equality");
    for equation in &waiting {
        // The unknown reads `x` in its scope and is then applied to it, so
        // `x` comes twice and no rule can solve it.
        assert!(equation.ends_with("(x)` = `h(x)`"), "{equation}");
    }
    assert!(!out.only().notes.is_empty(), "each equation has its place");
}

#[test]
fn a_runtime_hole_under_no_definition_is_still_solved() {
    // `Ctx::fresh_meta` announces every `Runtime` meta to the unifier, which
    // then solves it under the definitions that were in force here. There is
    // none, so the hole is solved as any other.
    let out = with_calls(
        "public external Equal: function (T: Type, a: T, b: T) -> ghost Type;\n\
         public same_nat = function (n: Natural) -> Natural { n };\n\
         public external same: function (y: Natural) -> Equal(y, y);\n\
         public external uses: function (a: Natural, e: Equal(same_nat(a), one)) -> Natural;\n\
         public n: Natural = uses(_, same(y = one));\n",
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
        "public external mk: function (T: Type, x: T) -> ArrayList(T, one);\n\
         public v: ArrayList(_, one) = mk(one);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump.contains("v : ArrayList(Natural, one)"),
        "{}",
        out.dump
    );
    assert!(out.types_are_clean, "a stored type holds a metavariable");
}

// ---- unresolved metavariables ----------------------------------------------

#[test]
fn an_implicit_argument_is_inferred_from_a_positional_one() {
    if !SOLVES {
        return;
    }
    let out = with_calls("public n: Natural = id(x = one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = id(Natural, one)\n");
}

#[test]
fn what_the_expected_type_fixes_is_known_when_the_arguments_are_checked() {
    if !SOLVES {
        return;
    }
    // Step 3 makes the result type of `idz` equal to `Natural`, which decides its
    // implicit parameter. So the hole in the argument is a hole of type `Natural`
    // and not of an unknown one.
    let out = with_calls("public n: Natural = idz(_);\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(out.field("type"), vec!["Natural"]);
}

#[test]
fn an_implicit_argument_that_nothing_fixes_is_cannot_infer() {
    if !SOLVES {
        return;
    }
    // `T` is implicit because `p` mentions it, and neither the hole nor the
    // result type says what it is.
    let out = with_calls(
        "public external Fam: function (T: Type) -> ghost Type;\n\
         public external weird: function (T: Type, p: Fam(T), n: Natural) -> Natural;\n\
         public n: Natural = weird(_, one);\n",
    );
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(out.field("type"), vec!["Type"]);
}

#[test]
fn the_signature_of_a_test_is_read_from_the_parser() {
    let (ast, binders, result) = signature("(T: linear Type, x: T) -> T");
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

/// A prelude with `Equal`, and a machine module whose `natural` reads a `u64` as a
/// `Natural`, so that `natural(1)` is the number `1` (`lang.md` 2.11).
const WITH_NAT: &str = "\
public external Natural: ghost Type;
public external Unit: free Type;
public Equal = type (T: Type, left: T, right: T) { public Reflexivity: Self(left, left) };
";

/// The machine module of those runs.
const MACHINE_NAT: &str = crate::machine!(
    "\
public external natural: function (width: Width, x: MachineInteger(.Unsigned, width)) -> Natural;
"
);

/// A value whose count is an implicit `u64`: the equation about the count
/// stands before the argument that says what the count is, which is the shape
/// a cell of a counted resource has.
const A_COUNT: &str = "\
public external Holder: function (n: u64) -> ghost Type;
public external one: Holder(1);
public external two: Holder(2);
public external cell: function (n: u64, ok: natural(n) == 1, h: Holder(n)) -> Natural;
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
    // `natural` is an `external`, so nothing unfolds `natural(?n)`: what it is turns on
    // its argument alone. The equation waits, the next argument says the
    // count is 1, and `natural(1)` is `1` (`lang.md` 2.11).
    let out = with_nat_of_u64(&format!(
        "{A_COUNT}public held: Natural = cell(.Reflexivity, one);\n"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}

#[test]
fn such_an_equation_is_a_mismatch_once_its_argument_is_known() {
    // The wait hides nothing: with the count known the call is what it is.
    let out = with_nat_of_u64(&format!(
        "{A_COUNT}public held: Natural = cell(.Reflexivity, two);\n"
    ));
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
public external tag: function (n: Natural, ok: n == n) -> Natural;
public external Holds: function (m: Natural) -> ghost Type;
public external at_zero: Holds(tag(.Reflexivity, n = .Zero));
public at_one: Holds(tag(.Reflexivity, n = .Successor(.Zero))) = at_zero;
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

/// A prelude where `natural_sum` and `half` are the functions of `lang.md` 2.11: each
/// is a `match` on its argument, so a call of one on `natural(?n)` is a `match`
/// that is stuck until `?n` is known. `Natural` is the inductive type the run puts
/// behind the `external`, so `zero` and `successor` are its constructors.
const WITH_ARITHMETIC: &str = "\
public external Natural: ghost Type;
public external Unit: free Type;
public natural_sum = function (a: Natural, b: Natural) -> Natural {
    match a {
        .zero { b }
        .successor(a1) { .successor(self(a1, b)) }
    }
};
public half = function (n: Natural) -> Natural {
    match n {
        .zero { .zero }
        .successor(n1) {
            match n1 {
                .zero { .zero }
                .successor(n2) { .successor(self(n2)) }
            }
        }
    }
};
public Equal = type (T: Type, left: T, right: T) { public Reflexivity: Self(left, left) };
";

/// One file over that prelude, with `natural` of the module `machine`.
fn with_arithmetic(text: &str) -> Out {
    files(&[
        ("lib/prelude.lus", WITH_ARITHMETIC),
        ("lib/machine.lus", MACHINE_NAT),
        ("main.lus", text),
    ])
}

#[test]
fn a_rule_of_the_language_fires_under_the_match_that_waited_on_it() {
    // The first argument makes the equation `half(natural(?n)) = 1`, which waits
    // on the `match` of `half`, stuck on `natural(?n)`. The second says `?n` is
    // `2`, and `half(natural(2))` is `1` (`lang.md` 2.11): the `match` that waited
    // runs on the number the rule gives.
    let out = with_arithmetic(
        "\
public want = function (n: u64, p: half(n) == 1, m: n == 2) -> Natural { 0 };
public ok = function () -> Natural { want(.Reflexivity, .Reflexivity) };
",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}

#[test]
fn the_same_holds_for_a_call_that_stands_under_the_match() {
    // `natural_sum(natural(?n), 1)` is the `match` of `natural_sum` on `natural(?n)`, and its `successor`
    // branch is a call of `natural_sum` again: the whole chain runs once `?n` is `linear`.
    let out = with_arithmetic(
        "\
public want = function (n: u64, p: natural(n) + 1 == 2, m: n == 1) -> Natural { 0 };
public ok = function () -> Natural { want(.Reflexivity, .Reflexivity) };
",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}
