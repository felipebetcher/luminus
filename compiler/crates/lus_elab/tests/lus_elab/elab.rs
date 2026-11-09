//! The context, the names, the expressions with no
//! inductive type, plain blocks, and the top level.
//!
//! The section for unresolved metavariables at the end holds the tests that need a
//! metavariable to be solved. They are gated on `elab_lib::SOLVES`, which the
//! incomplete unifier makes false.

use crate::elab_lib;
use std::path::PathBuf;

use elab_lib::{Out, SOLVES, files, main};
use lus_core::print::PrintOptions;
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::value::Value;
use lus_elab::ctx::Ctx;
use lus_syntax::ast::{Ast, Binder, Expr, ExprId, Stmt};
use lus_syntax::intern::Interner;
use lus_term::ids::{Lvl, Mark as CoreMark, Origin};

// ---- `Type` and the levels --------------------------------------------------

#[test]
fn a_type_is_a_sort_and_takes_a_level_above_it() {
    let out = main(&lus_testkit::program!(
        "main/a_type_is_a_sort_and_takes_a_level_above_it"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "external T : ghost Type\n");
}

#[test]
fn a_type_in_a_type_makes_a_cycle_of_levels_impossible() {
    // `Type` at one level is a value of `Type` at a higher one, and the two
    // are apart, so nothing here is a cycle.
    let out = main(&lus_testkit::program!(
        "main/a_type_in_a_type_makes_a_cycle_of_levels_impossible"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn the_levels_of_a_type_and_of_its_own_type_are_apart() {
    // `Type` makes two levels and one `<` edge between them, and nothing
    // closes a cycle.
    let out = files(&lus_testkit::program_files!(
        "the_levels_of_a_type_and_of_its_own_type_are_apart"
    ));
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
    let out = files(&lus_testkit::program_files!(
        "a_definition_is_at_two_levels_in_one_statement"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_definition_made_of_copies_is_copied_with_them() {
    // `Z` is `Type` at one level as a value of `Type` at the level above, and
    // `W` gives `Z` as a value of `Z`: a copy of `Z` copies the copies of `X`
    // it holds, so the two mentions are again two levels.
    let out = files(&lus_testkit::program_files!(
        "a_definition_made_of_copies_is_copied_with_them"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn levels_that_need_each_other_around_a_cycle_are_an_error() {
    // `Big` is one local, so a value of `Big` that is `Big` asks a level to
    // be below itself, whatever copies of `X` stand around it.
    // The kernel finds the cycle in the constraints it derives for `Y`, and
    // the run reports it as the writer's error (`lang.md` 1.4).
    let out = files(&lus_testkit::program_files!(
        "levels_that_need_each_other_around_a_cycle_are_an_error"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.pass_codes(), vec!["LUS2006"]);
    let found = &out.passes[0];
    assert_eq!(elab_lib::field(found, "definitions"), vec!["Y"]);
    assert!(!found.notes.is_empty());
}

// ---- holes ------------------------------------------------------------------

#[test]
fn a_hole_that_nothing_fills_is_cannot_infer() {
    let out = main(&lus_testkit::program!(
        "main/a_hole_that_nothing_fills_is_cannot_infer"
    ));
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
    let out = main(&lus_testkit::program!(
        "main/an_unknown_is_numbered_from_the_first_one_of_its_definition"
    ));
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
    let out = main(&lus_testkit::program!("main/a_number_against_nat_is_a_nat"));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = 3\n");
}

#[test]
fn a_number_against_u64_is_a_fixed_integer() {
    let out = main(&lus_testkit::program!(
        "main/a_number_against_u64_is_a_fixed_integer"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : u64\nn = 3\n");
}

#[test]
fn a_u64_literal_that_does_not_fit_is_an_error() {
    let out = main(&lus_testkit::program!(
        "main/a_u64_literal_that_does_not_fit_is_an_error"
    ));
    assert_eq!(out.codes(), vec!["LUS2015"]);
    assert_eq!(out.field("literal"), vec!["18446744073709551616"]);
    // One less fits.
    let ok = main(&lus_testkit::program!(
        "main/a_u64_literal_that_does_not_fit_is_an_error_2"
    ));
    assert_eq!(ok.codes(), Vec::<String>::new());
}

/// The three forms that take their type from where they are used, a number,
/// a lambda and a tuple: in each case, the word for what was found and the
/// reason no type is known. Each case has a program where a type is written
/// and does not fit, and one where there is none.
const FORMS_WITH_NO_TYPE: [(&str, &str); 3] = [
    ("a number", "a literal takes its type from where it is used"),
    (
        "a function",
        "a lambda takes its type from where it is used",
    ),
    (
        "a tuple",
        "a tuple takes its type from where it is used, or makes it from its fields when each is named: write `name = value`",
    ),
];

#[test]
fn a_form_with_no_type_of_its_own_against_a_type_of_another_kind_is_a_mismatch() {
    // The type is written, so "cannot infer" would send the writer to add a
    // type that is there: it is a mismatch, with what was found as a word.
    for (case, (found, _)) in FORMS_WITH_NO_TYPE.into_iter().enumerate() {
        let name = format!(
            "main/a_form_with_no_type_of_its_own_against_a_type_of_another_kind_is_a_mismatch_case_{}",
            case + 1
        );
        let out = main(&lus_testkit::program!(&name));
        assert_eq!(out.codes(), vec!["LUS2001"], "for {name}");
        assert_eq!(out.field("expected"), vec!["Unit"], "for {name}");
        assert_eq!(out.field("found"), vec![found], "for {name}");
    }
}

#[test]
fn a_form_with_no_type_of_its_own_and_no_type_to_go_by_cannot_be_inferred() {
    // The expected type is an unknown, or there is none at all: the type is
    // not known yet, which is what LUS2002 says.
    for (case, (_, reason)) in FORMS_WITH_NO_TYPE.into_iter().enumerate() {
        let name = format!(
            "main/a_form_with_no_type_of_its_own_and_no_type_to_go_by_cannot_be_inferred_case_{}",
            case + 1
        );
        let hole = main(&lus_testkit::program!(&name));
        assert_eq!(hole.codes(), vec!["LUS2002"], "for {name}");
        assert_eq!(hole.field("reason"), vec![reason], "for {name}");
        let none = main(&lus_testkit::program!(&format!("{name}_2")));
        assert_eq!(none.codes(), vec!["LUS2002"], "for {name}_2");
        assert_eq!(none.field("reason"), vec![reason], "for {name}_2");
    }
}

// ---- function types ---------------------------------------------------------

#[test]
fn a_function_type_with_dependent_binders_elaborates() {
    let out = main(&lus_testkit::program!(
        "main/a_function_type_with_dependent_binders_elaborates"
    ));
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
    let out = main(&lus_testkit::program!(
        "main/a_type_that_is_no_type_is_a_mismatch"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["Type"]);
    assert_eq!(out.field("found"), vec!["Natural"]);
}

// ---- the text of a signature ------------------------------------------------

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

// ---- calls ------------------------------------------------------------------

/// One file over the library of this file's programs: a prelude with a few
/// things to call.
fn with_calls(text: &str) -> Out {
    files(&elab_lib::over(&lus_testkit::suite_dir!(), text))
}

#[test]
fn a_call_with_every_argument_given_elaborates() {
    let out = with_calls(&lus_testkit::program!(
        "a_call_with_every_argument_given_elaborates"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = twice(one, one)\n");
}

#[test]
fn an_implicit_argument_given_by_name_is_checked_first() {
    // `T` is named, so the positional argument is checked against `Natural` and
    // not against an unknown. It is the shape of `cast` in `lang.md` 2.3,
    // with a name where the lambda would be.
    let out = with_calls(&lus_testkit::program!(
        "an_implicit_argument_given_by_name_is_checked_first"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = id(Natural, one)\n");
}

#[test]
fn an_implicit_argument_given_twice_is_an_error() {
    let out = with_calls(&lus_testkit::program!(
        "an_implicit_argument_given_twice_is_an_error"
    ));
    // An entry given twice has no one meaning (`lang.md` section 8,
    // LUS2055), and the error names the entry.
    assert_eq!(out.codes(), vec!["LUS2055"]);
    assert_eq!(out.field("entry"), vec!["T"]);
    assert_eq!(out.field("implicit"), vec!["T"]);
}

#[test]
fn an_argument_by_a_name_that_is_no_implicit_binder_is_an_error() {
    let out = with_calls(&lus_testkit::program!(
        "an_argument_by_a_name_that_is_no_implicit_binder_is_an_error"
    ));
    assert_eq!(out.codes(), vec!["LUS2009"]);
    // LUS2009 shows the binders of what is called (`lang.md` section 8).
    assert_eq!(out.field("name"), vec!["U"]);
    assert_eq!(out.field("binders"), vec!["T", "x"]);
}

#[test]
fn too_few_arguments_is_an_error() {
    let out = with_calls(&lus_testkit::program!("too_few_arguments_is_an_error"));
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a", "b"]);
    assert_eq!(out.field("found"), vec!["1"]);
}

#[test]
fn too_many_arguments_is_an_error() {
    let out = with_calls(&lus_testkit::program!("too_many_arguments_is_an_error"));
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("found"), vec!["3"]);
}

#[test]
fn a_call_of_something_that_is_no_function_is_an_error() {
    let out = with_calls(&lus_testkit::program!(
        "a_call_of_something_that_is_no_function_is_an_error"
    ));
    assert_eq!(out.codes(), vec!["LUS2010"]);
    assert_eq!(out.field("type"), vec!["Natural"]);
}

#[test]
fn a_result_type_that_cannot_be_is_reported_at_the_call() {
    // Neither side has an unknown, so no argument could repair it.
    let out = with_calls(&lus_testkit::program!(
        "a_result_type_that_cannot_be_is_reported_at_the_call"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["T"]);
    assert_eq!(out.field("found"), vec!["Natural"]);
}

#[test]
fn a_call_and_a_lambda_raise_the_same_two_errors() {
    // `lambda.rs` uses the two of `call.rs`, so each reads the same and
    // carries the same data, with the words of the place it comes from.
    let count = with_calls(&lus_testkit::program!(
        "a_call_and_a_lambda_raise_the_same_two_errors"
    ));
    assert_eq!(
        count.messages(),
        vec!["this call takes 2 arguments and got 1"]
    );
    assert_eq!(count.field("parameters"), vec!["a", "b"]);
    let lambda = with_calls(&lus_testkit::program!(
        "a_call_and_a_lambda_raise_the_same_two_errors_2"
    ));
    assert_eq!(
        lambda.messages(),
        vec!["this lambda takes 1 parameter and got 2"]
    );
    assert_eq!(lambda.field("parameters"), vec!["a"]);
    assert_eq!(lambda.field("found"), vec!["2"]);

    let named = with_calls(&lus_testkit::program!(
        "a_call_and_a_lambda_raise_the_same_two_errors_3"
    ));
    assert_eq!(named.messages(), vec!["`U` is not a binder of `id`"]);
    assert_eq!(named.field("binders"), vec!["T", "x"]);
    let bound = with_calls(&lus_testkit::program!(
        "a_call_and_a_lambda_raise_the_same_two_errors_4"
    ));
    assert_eq!(
        bound.messages(),
        vec!["`U` is not a binder this lambda may bind by name"]
    );
    assert_eq!(bound.field("binders"), vec!["T"]);
}

// ---- the order of a call ---------------------------------------------------

/// A run over the prelude of `with_order/`, whose call order is read on. It
/// writes its types itself, so the run puts nothing in the context before
/// it, as `elab_inductive.rs` does.
fn with_order(text: &str) -> (Vec<String>, Vec<String>, String) {
    with_prelude("with_order", text)
}

/// The same over the library of the directory `dir` of this file's
/// programs.
fn with_prelude(dir: &str, text: &str) -> (Vec<String>, Vec<String>, String) {
    let session = elab_lib::session(&elab_lib::over(&lus_testkit::suite_dir!().join(dir), text));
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
    let (codes, messages, dump) = with_order(&lus_testkit::program!(
        "with_order/a_lambda_before_the_argument_that_types_it_knows_what_the_expected_type_fixed"
    ));
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("both : Equal("), "{dump}");
}

#[test]
fn an_argument_by_name_is_known_when_a_positional_one_is_compared() {
    // The `cast` of `lang.md` 2.3: `Family` is given by name, and the type of
    // the named argument `x` is `Family(from)`, so the implicit one has to
    // be known before `x` is compared.
    let (codes, messages, _) = with_order(&lus_testkit::program!(
        "with_order/an_argument_by_name_is_known_when_a_positional_one_is_compared"
    ));
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
}

#[test]
fn an_argument_by_name_that_is_wrong_for_its_binder_is_a_mismatch() {
    let (codes, messages, _) = with_order(&lus_testkit::program!(
        "with_order/an_argument_by_name_that_is_wrong_for_its_binder_is_a_mismatch"
    ));
    assert_eq!(codes, vec!["LUS2001"]);
    assert_eq!(messages, vec!["expected `Type`, found `Natural`"]);
}

// ---- an argument that would have to guess waits ----------------------------

/// A run over the prelude of `with_guess/`: a constructor name that two
/// types share, and a function whose implicit `item` is typed by its
/// implicit `T`, as `length_of_replicate_is_count` of the library is.
fn with_guess(text: &str) -> (Vec<String>, Vec<String>, String) {
    with_prelude("with_guess", text)
}

#[test]
fn a_constructor_by_name_is_checked_once_the_type_before_it_is_known() {
    // `.Red` is a constructor of two types, so it needs `T` to be known; `T`
    // is written by name before it, as the order of the declaration asks
    // (`lang.md` 2.3). This is `array_list.lus:294`.
    let (codes, messages, dump) = with_guess(&lus_testkit::program!(
        "with_guess/a_constructor_by_name_is_checked_once_the_type_before_it_is_known"
    ));
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("keep(Colour, Red, Zero)"), "{dump}");
    // The other order is an entry that is not written as the callee asks.
    let (swapped, messages, _) = with_guess(&lus_testkit::program!(
        "with_guess/a_constructor_by_name_is_checked_once_the_type_before_it_is_known_2"
    ));
    assert_eq!(swapped, vec!["LUS2020"], "{messages:?}");
}

#[test]
fn a_number_and_a_lambda_by_name_wait_for_the_argument_that_types_them() {
    // `item` is written by name and checked before the positional `how`,
    // which is the one that says what `T` is.
    let (codes, messages, dump) = with_guess(&lus_testkit::program!(
        "with_guess/a_number_and_a_lambda_by_name_wait_for_the_argument_that_types_them"
    ));
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("keep_as(Natural, 3, nat_copy)"), "{dump}");
    let (codes, messages, dump) = with_guess(&lus_testkit::program!(
        "with_guess/a_number_and_a_lambda_by_name_wait_for_the_argument_that_types_them_2"
    ));
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("function (x: Natural) { x; }"), "{dump}");
}

#[test]
fn a_positional_argument_waits_for_a_later_positional_one() {
    // `3` has no type of its own and its binder is the implicit `T`, which
    // only the second positional argument fixes.
    let (codes, messages, dump) = with_guess(&lus_testkit::program!(
        "with_guess/a_positional_argument_waits_for_a_later_positional_one"
    ));
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("of_two(Natural, 3, nat_copy)"), "{dump}");
}

#[test]
fn an_argument_whose_type_stays_unknown_gives_what_it_gave_before() {
    // Nothing fixes `T`, so the wait changes nothing: the answers from the
    // application rules (`lang.md` 2.3) stay the same at the argument.
    let (codes, messages, _) = with_guess(&lus_testkit::program!(
        "with_guess/an_argument_whose_type_stays_unknown_gives_what_it_gave_before"
    ));
    assert_eq!(codes, vec!["LUS2002"], "{messages:?}");
    let (codes, messages, _) = with_guess(&lus_testkit::program!(
        "with_guess/an_argument_whose_type_stays_unknown_gives_what_it_gave_before_2"
    ));
    assert_eq!(codes, vec!["LUS2025"], "{messages:?}");
}

#[test]
fn a_name_that_is_no_constructor_never_waits() {
    // `nat_copy` is an item, so it is read as that whatever its place asks
    // for, and it is checked in the order it was written.
    let (codes, messages, dump) = with_guess(&lus_testkit::program!(
        "with_guess/a_name_that_is_no_constructor_never_waits"
    ));
    assert_eq!(codes, Vec::<String>::new(), "{messages:?}");
    assert!(dump.contains("nat_copy"), "{dump}");
}

// ---- what an error shows ----------------------------------------------------

/// A run over the prelude of `with_show/`, whose functions have bodies, so
/// that a call of one is a glued value and an error has something it could
/// wrongly unfold.
fn with_show(text: &str) -> (Vec<String>, Vec<String>, String) {
    with_prelude("with_show", text)
}

/// The errors of a run over the library of `with_show/`, with their data.
fn errors_of_show(text: &str) -> Vec<lus_diag::diagnostic::Diagnostic> {
    let dir = lus_testkit::suite_dir!().join("with_show");
    let session = elab_lib::session(&elab_lib::over(&dir, text));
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
    let (codes, _, _) = with_show(&lus_testkit::program!(
        "with_show/a_constructor_with_nothing_to_give_its_type_names_the_type_it_is_of"
    ));
    assert_eq!(codes, vec!["LUS2025"]);
    let found = errors_of_show(&lus_testkit::program!(
        "with_show/a_constructor_with_nothing_to_give_its_type_names_the_type_it_is_of"
    ));
    let only = &found[0];
    assert_eq!(elab_lib::field(only, "types"), vec!["Natural"]);
}

#[test]
fn a_constructor_of_two_types_with_nothing_to_give_its_type_names_both() {
    let (codes, _, _) = with_show(&lus_testkit::program!(
        "with_show/a_constructor_of_two_types_with_nothing_to_give_its_type_names_both"
    ));
    assert_eq!(codes, vec!["LUS2025"]);
    let found = errors_of_show(&lus_testkit::program!(
        "with_show/a_constructor_of_two_types_with_nothing_to_give_its_type_names_both"
    ));
    let only = &found[0];
    assert_eq!(elab_lib::field(only, "types"), vec!["Colour", "Flag"]);
}

#[test]
fn cannot_infer_shows_the_type_of_the_hole_and_not_the_type_of_the_unknown() {
    // The unknown is a function of the six parameters; the hole is a `Natural`.
    let found = errors_of_show(&lus_testkit::program!(
        "with_show/cannot_infer_shows_the_type_of_the_hole_and_not_the_type_of_the_unknown"
    ));
    assert_eq!(found.len(), 1, "{found:#?}");
    assert_eq!(found[0].code.to_string(), "LUS2002");
    assert_eq!(elab_lib::field(&found[0], "type"), vec!["Natural"]);
}

#[test]
fn a_mismatch_shows_the_two_types_as_they_stood() {
    // A stuck call is its own normal form. Before, forcing took one step of
    // delta and the error showed the `match` of the callee.
    let found = errors_of_show(&lus_testkit::program!(
        "with_show/a_mismatch_shows_the_two_types_as_they_stood"
    ));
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
    let found = errors_of_show(&lus_testkit::program!(
        "with_show/a_difference_under_a_binder_is_written_under_that_binder"
    ));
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

#[test]
fn a_block_binds_a_name_and_gives_its_last_statement() {
    let out = with_calls(&lus_testkit::program!(
        "a_block_binds_a_name_and_gives_its_last_statement"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Natural\nn = { x: Natural = one; twice(x, x); }\n"
    );
}

#[test]
fn a_binding_with_a_declared_type_checks_its_value_against_it() {
    let out = with_calls(&lus_testkit::program!(
        "a_binding_with_a_declared_type_checks_its_value_against_it"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = { x: Natural = one; x; }\n");
}

#[test]
fn a_binding_whose_value_is_no_such_type_is_a_mismatch() {
    let out = with_calls(&lus_testkit::program!(
        "a_binding_whose_value_is_no_such_type_is_a_mismatch"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn an_expression_statement_that_is_not_the_last_is_a_binding_with_no_name() {
    let out = with_calls(&lus_testkit::program!(
        "an_expression_statement_that_is_not_the_last_is_a_binding_with_no_name"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = { _: Natural = one; one; }\n");
}

#[test]
fn a_block_that_ends_with_a_binding_has_no_value() {
    let (codes, messages, _) = with_prelude(
        "with_prelude",
        &lus_testkit::program!("with_prelude/a_block_that_ends_with_a_binding_has_no_value"),
    );
    assert_eq!(codes, vec!["LUS2012"], "{messages:?}");
}

#[test]
fn a_block_with_no_statement_has_no_value() {
    let (codes, messages, _) = with_prelude(
        "with_prelude",
        &lus_testkit::program!("with_prelude/a_block_with_no_statement_has_no_value"),
    );
    assert_eq!(codes, vec!["LUS2012"], "{messages:?}");
}

#[test]
fn a_name_bound_again_is_already_there() {
    // There is no shadowing: a change is a write (`lang.md` 2.7).
    let out = with_calls(&lus_testkit::program!(
        "a_name_bound_again_is_already_there"
    ));
    assert_eq!(out.codes(), vec!["LUS2032".to_string()]);
    assert_eq!(
        out.diagnostics[0].message,
        "`x` already exists: write `mutable x = e`"
    );
}

// ---- names ------------------------------------------------------------------

#[test]
fn a_local_is_found_before_a_global() {
    let out = with_calls(&lus_testkit::program!("a_local_is_found_before_a_global"));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Natural\nn = { one: Natural = twice(one, one); one; }\n"
    );
}

#[test]
fn a_name_that_is_not_in_scope_offers_the_closest_ones() {
    let out = with_calls(&lus_testkit::program!(
        "a_name_that_is_not_in_scope_offers_the_closest_ones"
    ));
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["ones"]);
    assert_eq!(out.field("closest"), vec!["one"]);
}

#[test]
fn a_name_of_another_module_is_reached_through_its_path() {
    let out = files(&lus_testkit::program_files!(
        "a_name_of_another_module_is_reached_through_its_path"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = there\n");
}

#[test]
fn a_name_of_another_module_that_is_not_pub_is_an_error() {
    let out = files(&lus_testkit::program_files!(
        "a_name_of_another_module_that_is_not_pub_is_an_error"
    ));
    assert_eq!(out.codes(), vec!["LUS1005"]);
    assert_eq!(out.field("module"), vec!["std.other"]);
    assert_eq!(out.only().notes.len(), 1);
}

#[test]
fn a_name_that_another_module_has_not_offers_its_closest_names() {
    let out = files(&lus_testkit::program_files!(
        "a_name_that_another_module_has_not_offers_its_closest_names"
    ));
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("closest"), vec!["there"]);
}

// ---- the top level ----------------------------------------------------------

#[test]
fn a_forward_declaration_gives_the_definition_its_type() {
    let out = with_calls(&lus_testkit::program!(
        "a_forward_declaration_gives_the_definition_its_type"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = one\n");
}

#[test]
fn a_definition_that_failed_keeps_its_declared_type() {
    let out = with_calls(&lus_testkit::program!(
        "a_definition_that_failed_keeps_its_declared_type"
    ));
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
    let out = with_calls(&lus_testkit::program!(
        "a_definition_with_no_type_that_failed_is_absent"
    ));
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
    let out = with_calls(&lus_testkit::program!(
        "a_definition_may_call_itself_through_its_self_name"
    ));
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
    let out = with_calls(&lus_testkit::program!(
        "a_self_name_with_a_declared_type_is_the_definition"
    ));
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
    let out = main(&lus_testkit::program!(
        "main/a_constructor_of_the_expected_type_is_the_constructor"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Natural\nn = zero\n");
    // A definition with no self name is not in scope in its own body.
    let out = main(&lus_testkit::program!(
        "main/a_constructor_of_the_expected_type_is_the_constructor_2"
    ));
    assert_eq!(out.codes(), vec!["LUS1004"]);
    // A bare name is never a constructor.
    let out = main(&lus_testkit::program!(
        "main/a_constructor_of_the_expected_type_is_the_constructor_3"
    ));
    assert_eq!(out.codes(), vec!["LUS1004"]);
}

#[test]
fn a_constructor_with_no_expected_type_has_nothing_to_give_its_type() {
    // Nothing gives `.zero` its type in `infer` (`lang.md` 2.3).
    let out = main(&lus_testkit::program!(
        "main/a_constructor_with_no_expected_type_has_nothing_to_give_its_type"
    ));
    assert_eq!(out.codes(), vec!["LUS2025"]);
    assert_eq!(out.field("types"), vec!["Natural"]);
}

#[test]
fn a_constructor_of_another_type_is_unknown_in_the_expected_type() {
    // `.name` is looked up in the expected type only (`lang.md` 2.3).
    let out = main(&lus_testkit::program!(
        "main/a_constructor_of_another_type_is_unknown_in_the_expected_type"
    ));
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert_eq!(out.field("expected"), vec!["Natural"]);
    assert_eq!(out.field("constructors"), vec!["zero", "successor"]);
}

// ---- the same input twice ---------------------------------------------------

#[test]
fn the_same_input_gives_the_same_text() {
    let text = &lus_testkit::program!("main/the_same_input_gives_the_same_text");
    let first = main(text);
    let second = main(text);
    assert_eq!(first.dump, second.dump);
    assert_eq!(first.codes(), second.codes());
    assert_eq!(first.messages(), second.messages());
}

// ---- snapshots --------------------------------------------------------------

/// Where the snapshots of this file live: beside its programs.
fn snapshot_path(name: &str) -> PathBuf {
    lus_testkit::suite_dir!().join(format!("{name}.txt"))
}

#[test]
fn the_dump_of_a_small_file_is_pinned() {
    let out = with_calls(&lus_testkit::program!("the_dump_of_a_small_file_is_pinned"));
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
    let session = elab_lib::session(&[(
        "main.lus",
        lus_testkit::program!(
            "main/a_meta_is_a_function_of_every_bound_local_a_match_defined_ones_too"
        ),
    )]);
    let mut ctx = Ctx::new(&session, &region);
    let level = ctx.fresh_level();
    let sort = Value::Sort(level, lus_term::term::SortClass::Any);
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
    let out = with_calls(&lus_testkit::program!(
        "an_implicit_is_fixed_by_a_later_positional_argument"
    ));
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
    let out = with_calls(&lus_testkit::program!(
        "an_equation_that_only_waits_is_cannot_infer_with_that_equation"
    ));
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
    // none, so the hole is solved as any other. `y` of `same` is found from
    // the type `uses` expects, `same_nat(a)`, so the call leaves it out
    // (`lang.md` 2.3).
    let out = with_calls(&lus_testkit::program!(
        "a_runtime_hole_under_no_definition_is_still_solved"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.holes, 1);
    assert!(
        out.dump.contains("uses(one, same(same_nat(one)))"),
        "{}",
        out.dump
    );
}

#[test]
fn a_hole_in_a_declared_type_is_solved_by_the_body_and_written_back() {
    // The declared type is zonked when the definition ends, so no
    // stored type holds a metavariable.
    let out = with_calls(&lus_testkit::program!(
        "a_hole_in_a_declared_type_is_solved_by_the_body_and_written_back"
    ));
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
    let out = with_calls(&lus_testkit::program!(
        "an_implicit_argument_is_inferred_from_a_positional_one"
    ));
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
    let out = with_calls(&lus_testkit::program!(
        "what_the_expected_type_fixes_is_known_when_the_arguments_are_checked"
    ));
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(out.field("type"), vec!["Natural"]);
}

#[test]
fn an_implicit_argument_that_nothing_fixes_is_cannot_infer() {
    if !SOLVES {
        return;
    }
    // `T` is declared `= _`, and neither the hole nor the result type says
    // what it is.
    let out = with_calls(&lus_testkit::program!(
        "an_implicit_argument_that_nothing_fixes_is_cannot_infer"
    ));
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

/// One file over the library of `with_nat_of_u64/`: a prelude with `Equal`,
/// and a fixed integers module whose `natural` reads a `u64` as a `Natural`, so
/// that `natural(1)` is the number `1` (`lang.md` 2.11).
fn with_nat_of_u64(text: &str) -> Out {
    let dir = lus_testkit::suite_dir!().join("with_nat_of_u64");
    files(&elab_lib::over(&dir, text))
}

#[test]
fn an_equation_on_a_call_of_an_axiom_waits_until_its_argument_is_known() {
    // `natural` is an `external`, so nothing unfolds `natural(?n)`: what it is turns on
    // its argument alone. The equation waits, the next argument says the
    // count is 1, and `natural(1)` is `1` (`lang.md` 2.11).
    let out = with_nat_of_u64(&lus_testkit::program!(
        "with_nat_of_u64/an_equation_on_a_call_of_an_axiom_waits_until_its_argument_is_known"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}

#[test]
fn such_an_equation_is_a_mismatch_once_its_argument_is_known() {
    // The wait hides nothing: with the count known the call is what it is.
    let out = with_nat_of_u64(&lus_testkit::program!(
        "with_nat_of_u64/such_an_equation_is_a_mismatch_once_its_argument_is_known"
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
    let found = errors_of_show(&lus_testkit::program!(
        "with_show/a_mismatch_never_shows_one_text_twice"
    ));
    let Some(only) = found.first() else {
        panic!("the two types differ and nothing was reported");
    };
    assert_eq!(only.code.to_string(), "LUS2001", "{}", only.message);
    let expected = elab_lib::field(only, "expected");
    let shown = elab_lib::field(only, "found");
    assert_ne!(expected, shown, "the error shows one text twice");
}

// ---- a rule of `lang.md` 2.11 under a `match` -------------------------------

/// One file over the library of `with_arithmetic/`: a prelude where
/// `natural_sum` and `half` are the functions of `lang.md` 2.11, each a
/// `match` on its argument, so a call of one on `natural(?n)` is a `match`
/// that is stuck until `?n` is known, and the fixed integers module of
/// `with_nat_of_u64/`. `Natural` is the inductive type the run puts behind
/// the `external`, so `zero` and `successor` are its constructors.
fn with_arithmetic(text: &str) -> Out {
    let dir = lus_testkit::suite_dir!().join("with_arithmetic");
    files(&elab_lib::over(&dir, text))
}

#[test]
fn a_rule_of_the_language_fires_under_the_match_that_waited_on_it() {
    // The first argument makes the equation `half(natural(?n)) = 1`, which waits
    // on the `match` of `half`, stuck on `natural(?n)`. The second says `?n` is
    // `2`, and `half(natural(2))` is `1` (`lang.md` 2.11): the `match` that waited
    // runs on the number the rule gives.
    let out = with_arithmetic(&lus_testkit::program!(
        "with_arithmetic/a_rule_of_the_language_fires_under_the_match_that_waited_on_it"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}

#[test]
fn the_same_holds_for_a_call_that_stands_under_the_match() {
    // `natural_sum(natural(?n), 1)` is the `match` of `natural_sum` on `natural(?n)`, and its `successor`
    // branch is a call of `natural_sum` again: the whole chain runs once `?n` is `linear`.
    let out = with_arithmetic(&lus_testkit::program!(
        "with_arithmetic/the_same_holds_for_a_call_that_stands_under_the_match"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}
