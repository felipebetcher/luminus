//! Tuple types, tuple values, field paths, lambdas and
//! local functions.
//!
//! Two sections at the end cover forms not needed by the earlier tests. One
//! covers `type` or `match` in the source. The other pins a rule of `lang.md`
//! 2.13 that `function::implicit_binders` does not read yet; the report of
//! this test module says why.

mod elab_lib;

use std::path::PathBuf;

use elab_lib::{Out, as_written, files, main};
use lus_core::ids::{Class, Ix, Mark, Name, Origin, TelescopeId, TermId, TypeConId};
use lus_core::signature::{CtorDecl, GlobalDecl, GlobalKind, TypeConDecl};
use lus_core::term::{Binder, PiClass, Range as CoreRange, Role, SortClass, Term, Unfold, Written};
use lus_elab::ctx::{CtorInfo, Ctx, TypeInfo};
use lus_elab::items::ItemRef;
use lus_elab::{dump, top};
use lus_syntax::intern::Symbol;

/// True when the source of a test may say `type` or `match`.
const ALL_SOURCE_FORMS_ARE_READ: bool = true;

/// True when a field of a tuple type that a later field names through the self
/// name is read as implicit (`lang.md` 2.13). `function::implicit_binders`
/// reads the self name now, so it is.
const TUPLE_SELF_FIELDS_ARE_IMPLICIT: bool = true;

/// A prelude with the few things the tests of this file call.
const FORMS: &str = "pub axiom Nat: Type;\n\
     pub axiom Unit: Type;\n\
     pub axiom Vec: function (T: Type, n: Nat) -> Type;\n\
     pub axiom one: Nat;\n\
     pub axiom id: function (T: Type, 1 x: T) -> T;\n\
     pub axiom twice: function (1 a: Nat, 1 b: Nat) -> Nat;\n\
     pub axiom apply: function (1 f: function (1 a: Nat) -> Nat, 1 a: Nat) -> Nat;\n\
     pub axiom lift: function (T: Type, 1 f: function (1 x: T) -> T, 1 x: T) -> T;\n\
     pub axiom pair: function (1 a: Nat) -> tuple (* first: Nat, * second: Nat);\n";

/// A run over [`FORMS`] and one file of the caller's own.
fn with_forms(text: &str) -> Out {
    files(&[("lib/prelude.lus", FORMS), ("main.lus", text)])
}

// ---- tuple types ------------------------------------------------------------

/// A prelude in the grammar of classes on types, as the library writes it,
/// for the tests of tuples and blocks.
const WRITTEN: &str = "pub Nat = type { pub Zero, pub Succ(pred: Self) };\n\
     pub Unit = * type { pub Unit };\n\
     pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };\n\
     pub extern Vec: function (T: 0 Type, n: Nat) -> 0 Type;\n\
     pub extern Heap: 1 Type;\n";

/// The machine of those tests: `u64` and one value of it.
const WRITTEN_MACHINE: &str = "pub extern u64: * Type;\npub extern one: u64;\n";

/// A run over [`WRITTEN`] and one file of the caller's own, with nothing
/// built by hand.
fn written(text: &str) -> Out {
    as_written(&[
        ("lib/prelude.lus", WRITTEN),
        ("lib/machine.lus", WRITTEN_MACHINE),
        ("main.lus", text),
    ])
}

#[test]
fn a_tuple_type_is_a_telescope() {
    let out = written("extern both: (first: u64, second: u64);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "extern both : (first: u64, second: u64)\n");
}

#[test]
fn a_later_field_names_an_earlier_one_bare() {
    // `lang.md` 2.13: a later field mentions an earlier one as a parameter
    // mentions an earlier parameter.
    let out = written("extern sized: 0 (len: Nat, items: Vec(Nat, len));\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "extern sized : 0 (len: Nat, items: Vec(Nat, len))\n"
    );
}

#[test]
fn a_field_hides_an_outer_name_to_the_end_of_the_tuple() {
    // The outer `len` is a `u64`, which `Vec` does not take: only the field
    // of type `Nat` fits there.
    let out = written(
        "extern len: u64;\n\
         extern sized: 0 (len: Nat, items: Vec(Nat, len));\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_field_names_only_the_fields_before_it() {
    let out = written("extern bad: 0 (items: Vec(Nat, len), len: Nat);\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["len"]);
}

#[test]
fn the_level_of_a_tuple_type_is_at_least_the_level_of_every_field() {
    // A field that is `Type` itself pushes the level of the whole up, and
    // nothing here closes a cycle.
    let out = written("extern holder: 0 (what: Type, value: Nat);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "extern holder : 0 (what: Type, value: Nat)\n");
}

#[test]
fn a_mark_before_a_tuple_type_is_zero_or_an_error() {
    // A tuple type has the class of its fields; `0` is the one other class
    // written before it (`lang.md` 2.13).
    for text in [
        "extern f: function (p: 1 (a: u64, b: u64)) -> u64;\n",
        "extern f: function (p: * (a: u64, b: u64)) -> u64;\n",
        "extern f: function (p: 1 (a: Heap, b: u64)) -> u64;\n",
        "X: 0 Type = 1 (a: u64, b: u64);\n",
        "X: 0 Type = * (a: u64, b: u64);\n",
    ] {
        let out = written(text);
        assert_eq!(out.codes(), vec!["LUS2018"], "{text}");
    }
    let out = written("extern f: function (p: 0 (a: u64, b: u64)) -> u64;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- tuple values -----------------------------------------------------------

#[test]
fn a_tuple_value_is_checked_against_the_telescope_of_its_type() {
    let out = written("pub both: (first: u64, second: u64) = (first = one, second = one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "both : (first: u64, second: u64)\nboth = (one, one)\n"
    );
}

#[test]
fn a_tuple_value_of_one_written_entry_leaves_the_found_fields_out() {
    // `lang.md` 2.13: `(got = x)` writes the runtime field and leaves out
    // the erased one, which the checker finds.
    let out = written(
        "pub f = function (x: u64, k: Nat) -> (got: u64, same: Eq(k, k)) {\n\
         \x20   (got = x)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump
            .contains("f = function (x: u64, k: Nat) { (x, _); }"),
        "{}",
        out.dump
    );
}

#[test]
fn a_tuple_value_that_leaves_out_a_runtime_field_is_an_error() {
    let out = written(
        "pub f = function (x: u64) -> (got: u64, other: u64) {\n\
         \x20   (got = x)\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2020"]);
}

#[test]
fn a_tuple_type_where_a_value_is_expected_is_an_error() {
    // Every entry is `name: type`, so the list is a tuple type whatever the
    // place asks for (`lang.md` 2.13).
    let out = written("pub bad: (first: u64, second: u64) = (first: u64, second: u64);\n");
    assert_eq!(out.codes(), vec!["LUS2023"]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple value writes a runtime field as `name = value`"]
    );
}

// ---- blocks -----------------------------------------------------------------

#[test]
fn a_function_with_no_arrow_has_the_result_unit() {
    let out = written("pub f = function (x: u64) { };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump.contains("f : function (x: u64) -> Unit"),
        "{}",
        out.dump
    );
}

#[test]
fn a_last_expression_with_a_value_where_none_is_expected_is_an_error() {
    let out = written("pub f = function (x: u64) { x };\n");
    assert_eq!(out.codes(), vec!["LUS2027"]);
    assert_eq!(out.field("found"), vec!["u64"]);
    // A literal has a value too, though it has no type of its own.
    let out = written("pub f = function (x: u64) { 3 };\n");
    assert_eq!(out.codes(), vec!["LUS2027"]);
}

#[test]
fn a_last_expression_with_no_value_needs_no_semicolon() {
    // `lang.md` 2.7: a call of a function with no `->`, and a `match` whose
    // branches have none, give the block no value.
    let out = written(
        "pub g = function (x: u64) { };\n\
         pub f = function (x: u64) { g(x) };\n\
         pub h = function (n: Nat) { match n { .Zero { } .Succ(p) { } } };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_block_that_ends_with_a_semicolon_where_a_value_is_expected_is_an_error() {
    let out = written("pub f = function (x: u64) -> u64 { x; };\n");
    assert_eq!(out.codes(), vec!["LUS2012"]);
    assert_eq!(out.field("expected"), vec!["u64"]);
    assert_eq!(
        out.field("fix"),
        vec!["drop the `;` of the last expression"]
    );
    let out = written("pub f = function (x: u64) -> u64 { y = x; };\n");
    assert_eq!(out.codes(), vec!["LUS2012"]);
    assert_eq!(
        out.field("fix"),
        vec!["add an expression after the binding"]
    );
}

#[test]
fn a_binding_of_a_call_with_no_value_is_an_error() {
    // `lang.md` 2.5: a call of a function with no `->` is a statement.
    let out = written(
        "pub g = function (x: u64) { };\n\
         pub f = function (x: u64) { y = g(x); };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2027"]);
    assert_eq!(
        out.messages(),
        vec!["this call has no value: write the call as a statement, `f(...);`"]
    );
}

#[test]
fn a_block_with_no_value_where_the_prelude_has_no_unit_names_it() {
    let out = as_written(&[
        ("lib/prelude.lus", "pub Nat = type { pub Zero };\n"),
        ("main.lus", "pub f = function (x: u64) { };\n"),
    ]);
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["Unit"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_tuple_value_may_stand_where_a_dependent_field_needs_it() {
    let out = with_forms(
        "pub axiom empty: Vec(Nat, one);\n\
         pub sized: tuple out (* len: Nat, 1 items: Vec(Nat, out.len)) = (one, empty);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "extern empty : Vec(Nat, one)\n\
         sized : tuple self (* len: Nat, 1 items: Vec(Nat, self.len))\n\
         sized = (one, empty)\n"
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn a_tuple_value_with_too_few_fields_is_an_error() {
    let out = with_forms("pub bad: tuple (* a: Nat, * b: Nat, * c: Nat) = (one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a", "b", "c"]);
    assert_eq!(out.field("found"), vec!["2"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_value_in_parentheses_is_no_tuple_of_one() {
    // `lang.md` 2.13: there is no tuple of one, so `(e)` is grouping and the
    // value is checked against the tuple type as it stands.
    let out = with_forms("pub bad: tuple (* first: Nat, * second: Nat) = (one);\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_tuple_value_with_too_many_fields_is_an_error() {
    let out = with_forms("pub bad: tuple (* first: Nat, * second: Nat) = (one, one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["first", "second"]);
    assert_eq!(out.field("found"), vec!["3"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_tuple_value_with_a_name_that_is_no_implicit_field_is_an_error() {
    let out = with_forms("pub bad: tuple (* first: Nat, * second: Nat) = (one, third: one);\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["third"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_tuple_value_against_a_type_of_another_kind_is_a_mismatch() {
    // The type is written and is no tuple type, so it is a mismatch and not
    // "cannot infer" when no expected type supplies the missing information.
    let out = with_forms("pub bad: Nat = (one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["Nat"]);
    assert_eq!(out.field("found"), vec!["a tuple"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_tuple_value_against_an_unknown_takes_its_type_from_nowhere() {
    let out = with_forms("pub bad: _ = (one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple takes its type from where it is used"]
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn a_tuple_value_with_no_type_at_all_cannot_be_inferred() {
    let out = with_forms("pub bad = (one, one);\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple takes its type from where it is used"]
    );
}

// ---- paths ------------------------------------------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn a_path_on_a_tuple_is_a_projection() {
    let out = with_forms(
        "pub both: tuple (* first: Nat, * second: Nat) = (one, one);\n\
         pub n: Nat = both.second;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump.ends_with("n : Nat\nn = both.second\n"),
        "{}",
        out.dump
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn the_type_of_a_later_field_stands_on_the_fields_before_it() {
    // `sized.items` is a `Vec(Nat, sized.len)`, which follows the rule for
    // the type of a field under the projections before it (`lang.md` 2.10).
    let out = with_forms(
        "pub axiom sized: tuple out (* len: Nat, 1 items: Vec(Nat, out.len));\n\
         pub v: Vec(Nat, sized.len) = sized.items;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump
            .ends_with("v : Vec(Nat, sized.len)\nv = sized.items\n"),
        "{}",
        out.dump
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn a_path_on_something_that_is_not_a_path_binds_it_first() {
    // The base of a `Proj` is always a path, so a call is bound by
    // a `Let` with no surface name first.
    let out = with_forms("pub n: Nat = pair(one).first;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Nat\n\
         n = { _: tuple (* first: Nat, * second: Nat) = pair(one); _.first; }\n"
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn a_path_on_a_type_with_two_constructors_is_no_field() {
    // `Nat` has `zero` and `succ`, so nothing is a field of it (`lang.md`
    // 2.10). `pred` is a field of `succ` and not of the type.
    let out = main("pub axiom n: Nat;\npub bad: Nat = n.pred;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("type"), vec!["Nat"]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
#[ignore = "LATER: E1a"]
fn a_path_on_a_function_is_no_field() {
    let out = with_forms("pub bad: Nat = twice.first;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(
        out.field("type"),
        vec!["function (1 a: Nat, 1 b: Nat) -> Nat"]
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn a_field_that_is_not_there_offers_the_names_that_are() {
    let out = with_forms(
        "pub both: tuple (* first: Nat, * second: Nat) = (one, one);\n\
         pub bad: Nat = both.frist;\n",
    );
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("name"), vec!["frist"]);
    // The closest name comes first and the rest follow in declaration order.
    assert_eq!(out.field("fields"), vec!["first", "second"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_field_that_is_near_nothing_still_lists_every_field() {
    let out = with_forms(
        "pub both: tuple (* first: Nat, * second: Nat) = (one, one);\n\
         pub bad: Nat = both.whatever;\n",
    );
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), vec!["first", "second"]);
}

// ---- lambdas ----------------------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_takes_the_types_of_its_parameters_from_the_expected_type() {
    let out = with_forms("pub f: function (1 a: Nat) -> Nat = function (a) { a; };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (1 a: Nat) -> Nat\nf = function (1 a: Nat) { a; }\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_may_name_its_parameters_as_it_likes() {
    let out = with_forms("pub f: function (1 a: Nat, 1 b: Nat) -> Nat = function (x, y) { y; };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (1 a: Nat, 1 b: Nat) -> Nat\n\
         f = function (1 x: Nat, 1 y: Nat) { y; }\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_parameter_written_as_a_wildcard_is_bound_with_no_name() {
    let out = with_forms("pub f: function (1 a: Nat, 1 b: Nat) -> Nat = function (_, y) { y; };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (1 a: Nat, 1 b: Nat) -> Nat\n\
         f = function (1 _: Nat, 1 y: Nat) { y; }\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_against_a_dependent_function_type_checks_its_body_under_the_binders() {
    let out = with_forms("pub f: function (T: Type, 1 x: T) -> T = function (x) { x; };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    // `T` is implicit and the lambda does not name it, so it is bound with the
    // name of the type (lang.md 2.4).
    assert_eq!(
        out.dump,
        "f : function (T: Type, 1 x: T) -> T\nf = function (T: Type, 1 x: T) { x; }\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_binds_an_implicit_parameter_by_name() {
    let out = with_forms("pub f: function (T: Type, 1 x: T) -> T = function (x, T: U) { x; };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (T: Type, 1 x: T) -> T\nf = function (U: Type, 1 x: U) { x; }\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_given_to_a_function_that_takes_a_function_is_checked_against_it() {
    let out = with_forms("pub n: Nat = apply(function (a) { twice(a, a); }, one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Nat\nn = apply(function (1 a: Nat) { twice(a, a); }, one)\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_given_to_a_function_whose_type_is_still_open_is_checked_once_it_is_fixed() {
    // `lift` has an implicit `T`, which the third argument fixes. The lambda
    // is checked after that, as required by application checking (lang.md 2.3).
    let out = with_forms("pub n: Nat = lift(function (x) { x; }, one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Nat\nn = lift(Nat, function (1 x: Nat) { x; }, one)\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_with_too_few_parameters_is_an_error() {
    let out = with_forms("pub bad: function (1 a: Nat, 1 b: Nat) -> Nat = function (a) { a; };\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a", "b"]);
    assert_eq!(out.field("found"), vec!["1"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_with_too_many_parameters_is_an_error() {
    let out = with_forms("pub bad: function (1 a: Nat) -> Nat = function (a, b) { a; };\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a"]);
    assert_eq!(out.field("found"), vec!["2"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_that_names_something_that_is_no_implicit_parameter_is_an_error() {
    let out = with_forms("pub bad: function (T: Type, 1 x: T) -> T = function (x, U: V) { x; };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["U"]);
    assert_eq!(out.field("implicit"), vec!["T"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_that_names_one_implicit_parameter_twice_is_an_error() {
    let out =
        with_forms("pub bad: function (T: Type, 1 x: T) -> T = function (x, T: U, T: W) { x; };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["T"]);
}

#[test]
#[ignore = "LATER: E2"]
fn the_name_of_a_parameter_is_read_before_the_count_of_the_plain_ones() {
    // LUS2009 comes before LUS2008.
    let out = with_forms("pub bad: function (1 a: Nat) -> Nat = function (a, b, U: W) { a; };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_against_an_unknown_takes_its_type_from_nowhere() {
    // The expected type is a metavariable that nothing has fixed, so there is
    // no telescope to match the parameters to. Nothing fixes it here: the
    // declared type is a hole, and the result type of the call is the
    // implicit parameter itself.
    let out = with_forms("pub bad: _ = id(function (x) { x; });\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(
        out.field("reason"),
        vec!["a lambda takes its type from where it is used"]
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_against_a_type_that_is_no_function_type_is_a_mismatch() {
    // Here the expected type of the call fixes the implicit parameter to
    // `Nat` before the argument is checked, so the type is known and a lambda
    // is not one of its values.
    let out = with_forms("pub n: Nat = id(function (x) { x; });\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["Nat"]);
    assert_eq!(out.field("found"), vec!["a function"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_lambda_with_no_expected_type_at_all_takes_its_type_from_nowhere() {
    let out = with_forms("pub bad = function (x) { x; };\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_parameter_that_is_a_pattern_opens_the_body_with_the_pattern_binding() {
    // `pattern::bind_pattern` is not implemented in this tree.
    let out = with_forms(
        "pub bad: function (1 p: tuple (* first: Nat, * second: Nat)) -> Nat\n\
         \x20   = function ((a, b)) { a; };\n",
    );
    if ALL_SOURCE_FORMS_ARE_READ {
        assert_eq!(out.codes(), Vec::<String>::new());
    } else {
        assert_eq!(out.codes(), vec!["LUS9001"]);
        assert_eq!(
            out.field("what"),
            vec!["a binding that takes a value apart"]
        );
    }
}

// ---- local functions --------------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_function_with_a_self_name_inside_a_definition_is_a_fix() {
    let out = with_forms("pub n: Nat = { f = function f(1 a: Nat) -> Nat { f(a); }; f(one); };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Nat\n\
         n = { f: function (1 a: Nat) -> Nat = function f(1 a: Nat) -> Nat { f(a); }; f(one); }\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_local_function_captures_a_variable_of_the_enclosing_function() {
    let out = with_forms(
        "pub outer: function (1 b: Nat) -> Nat;\n\
         pub outer = function outer(1 b: Nat) -> Nat {\n\
         \x20   inner = function inner(1 a: Nat) -> Nat { twice(a, b); };\n\
         \x20   inner(b);\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // `b` of the enclosing function is a free variable of the body of `inner`,
    // and the `Fix` carries it in the environment it was made in.
    assert_eq!(
        out.dump,
        "outer : function (1 b: Nat) -> Nat\n\
         outer = function (1 b: Nat) { { \
         inner: function (1 a: Nat) -> Nat = function inner(1 a: Nat) -> Nat { twice(a, b); }; \
         inner(b); }; }\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_local_function_may_be_called_where_it_is_written() {
    let out = with_forms("pub n: Nat = { f = function f(1 a: Nat) -> Nat { a; }; f(one); };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    // The binding is transparent, so the call unfolds to the argument.
    assert!(out.dump.contains("f(one)"), "{}", out.dump);
}

#[test]
#[ignore = "LATER: E2"]
fn a_local_function_that_is_not_unbounded_is_transparent() {
    // The declared type of `w` mentions a call of the local function, and it
    // only fits `empty` if that call unfolds. A `function` is never
    // `unbounded`, so the `Fix` is transparent (`lang.md` 2.8).
    let out = with_forms(
        "pub axiom empty: Vec(Nat, one);\n\
         pub v: Vec(Nat, one) = {\n\
         \x20   f = function f(1 a: Nat) -> Nat { a; };\n\
         \x20   w: Vec(Nat, f(one)) = empty;\n\
         \x20   w;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
#[ignore = "LATER: E2"]
fn a_local_function_may_stand_where_a_function_type_is_expected() {
    let out =
        with_forms("pub n: Nat = apply(function f(1 a: Nat) -> Nat { twice(a, a); }, one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Nat\n\
         n = apply(function f(1 a: Nat) -> Nat { twice(a, a); }, one)\n"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_local_function_whose_result_does_not_fit_is_a_mismatch() {
    let out = with_forms(
        "pub axiom T: Type;\n\
         pub n: Nat = { f = function f(1 a: Nat) -> T { a; }; one; };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
#[ignore = "LATER: E2"]
fn the_self_name_of_a_local_function_hides_a_parameter_of_that_name() {
    // The body of a `Fix` stands under the binders and then the function
    // so the self name is the innermost of the two. At the top
    // level the order is different, and this is the one
    // place where the two differ.
    // A `Nat` is no function, so `h(one)` only elaborates when `h` in the body
    // is the function and not the parameter.
    let out = with_forms("pub n: Nat = { h = function h(1 h: Nat) -> Nat { h(one); }; one; };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(out.dump.contains("{ h'1(one); }"), "{}", out.dump);
}

#[test]
#[ignore = "LATER: E2"]
fn the_self_name_of_a_local_function_is_not_a_value_outside_it() {
    let out = with_forms("pub n: Nat = { f = function f(1 a: Nat) -> Nat { a; }; f; };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

// ---- records, by hand -------------------------------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn a_path_on_a_value_of_a_type_with_one_constructor_is_a_projection() {
    let out = with_records("pub n: Nat = holder.count;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = holder.count\n");
}

#[test]
#[ignore = "LATER: E1a"]
fn the_type_of_a_field_of_a_record_stands_on_the_fields_before_it() {
    let out = with_records("pub p: Fam(sized.len) = sized.proof;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "p : Fam(sized.len)\np = sized.proof\n");
}

#[test]
#[ignore = "LATER: E1a"]
fn a_field_that_a_record_does_not_have_offers_the_ones_it_has() {
    let out = with_records("pub bad: Nat = holder.contents;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), vec!["content", "count"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_path_on_a_type_whose_constructor_refines_an_index_is_no_field() {
    // `only : Same(zero)` refines the index of `Same`, so a path is not
    // allowed on it (`lang.md` 2.10): such a value is taken apart with a
    // binding.
    let out = with_records("pub bad: Nat = same.got;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
#[ignore = "LATER: E1a"]
fn a_path_on_a_record_whose_constructor_is_not_visible_is_no_field() {
    // The constructor is not `pub`, and the path is written in another module
    // (`lang.md` 2.9 and 2.10).
    let out = with_records("pub bad: Nat = shut.inside;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

// ---- the same input twice ---------------------------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn the_same_input_gives_the_same_text() {
    let text = "pub axiom sized: tuple out (* len: Nat, 1 items: Vec(Nat, out.len));\n\
                pub v: Vec(Nat, sized.len) = sized.items;\n\
                pub f: function (1 a: Nat) -> Nat = function (a) { a; };\n\
                pub n: Nat = { g = function g(1 a: Nat) -> Nat { g(a); }; g(one); };\n\
                pub bad: Nat = sized.lens;\n";
    let first = with_forms(text);
    let second = with_forms(text);
    assert_eq!(first.dump, second.dump);
    assert_eq!(first.codes(), second.codes());
    assert_eq!(first.messages(), second.messages());
}

// ---- snapshots --------------------------------------------------------------

/// Where the snapshots of this file live.
fn snapshot_path(name: &str) -> PathBuf {
    lus_testkit::repo_root()
        .join("compiler/crates/lus_elab/tests/snapshots/elab_forms")
        .join(format!("{name}.txt"))
}

#[test]
#[ignore = "LATER: E1a"]
fn the_dump_of_every_form_is_pinned() {
    let out = with_forms(
        "pub axiom sized: tuple out (* len: Nat, 1 items: Vec(Nat, out.len));\n\
         pub both: tuple (* first: Nat, * second: Nat) = (one, one);\n\
         pub v: Vec(Nat, sized.len) = sized.items;\n\
         pub head: Nat = pair(one).first;\n\
         pub f: function (T: Type, 1 x: T) -> T = function (x) { x; };\n\
         pub n: Nat = { g = function g(1 a: Nat) -> Nat { g(a); }; g(one); };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    lus_testkit::snapshot(&snapshot_path("forms"), &out.dump);
}

// ---- what waits for the rule of `lang.md` 2.13 ------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn a_field_a_later_field_names_through_the_self_name_is_implicit() {
    if !TUPLE_SELF_FIELDS_ARE_IMPLICIT {
        // What the tree does today: no field of a tuple type is implicit, so
        // every one of them is written.
        let out = with_forms(
            "pub axiom empty: Vec(Nat, one);\n\
             pub sized: tuple out (len: Nat, 1 items: Vec(Nat, out.len)) = (one, empty);\n",
        );
        assert_eq!(out.codes(), Vec::<String>::new());
        return;
    }
    // `len` is erased and a later field names it, so it is inferred from the
    // field that mentions it (`lang.md` 2.13).
    let out = with_forms(
        "pub axiom empty: Vec(Nat, one);\n\
         pub sized: tuple out (len: Nat, 1 items: Vec(Nat, out.len), 1 more: Nat)\n\
         \x20   = (empty, one);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // And it is bound by name when nothing fixes it.
    let named = with_forms(
        "pub axiom empty: Vec(Nat, one);\n\
         pub sized: tuple out (len: Nat, 1 items: Vec(Nat, out.len), 1 more: Nat)\n\
         \x20   = (empty, one, len: one);\n",
    );
    assert_eq!(named.codes(), Vec::<String>::new());
}

// ---- source-dependent forms -------------------------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn a_path_reaches_a_field_of_a_type_written_in_the_source() {
    if !ALL_SOURCE_FORMS_ARE_READ {
        return;
    }
    let out = with_forms(
        "pub Holder = type Holder { held(* content: Nat, * count: Nat); };\n\
         pub axiom it: Holder;\n\
         pub n: Nat = it.count;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- a prelude with records in it -------------------------------------------

/// The prelude of [`with_records`]. Every type former here is declared with
/// `axiom` and put behind that name by hand, as `elab_lib` does for `Nat`.
const RECORDS: &str = "pub axiom Nat: Type;\n\
     pub axiom Unit: Type;\n\
     pub axiom Fam: function (n: Nat) -> Type;\n\
     pub axiom Holder: Type;\n\
     pub axiom Sized: Type;\n\
     pub axiom Same: function (T: Type) -> Type;\n\
     pub axiom Shut: Type;\n\
     pub axiom holder: Holder;\n\
     pub axiom sized: Sized;\n\
     pub axiom same: Same(Nat);\n\
     pub axiom shut: Shut;\n";

/// A run whose prelude has the four record types a path is asked about:
/// `Holder` with two fields, `Sized` whose second field mentions the first,
/// `Same` whose one constructor refines an index, and `Shut` whose
/// constructor is not exported. This is how a type with one constructor
/// reaches a test of this file.
fn with_records(text: &str) -> Out {
    let mut session = elab_lib::session(&[("lib/prelude.lus", RECORDS), ("main.lus", text)]);
    let phase_one = session.diagnostics().to_vec();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let zero = session.interner.intern("zero");
    let succ = session.interner.intern("succ");
    let unit = session.interner.intern("unit");
    let names = Ctors {
        held: session.interner.intern("held"),
        made: session.interner.intern("made"),
        only: session.interner.intern("only"),
        hidden: session.interner.intern("hidden"),
    };
    let mut run = top::elaborate_with(&session, move |ctx| {
        elab_lib::with_nat(ctx, zero, succ);
        elab_lib::with_unit(ctx, unit);
        records(ctx, names);
    });
    let module = session.module_by_name("main");
    let dump = match module {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    let not_checked = run
        .not_checked()
        .iter()
        .map(|entry| (entry.name.clone(), entry.because.clone()))
        .collect();
    let open_holes = lus_elab::holes::reported(run.ctx_mut());
    let holes = run.ctx().hole_sites().len();
    let levels = (
        run.ctx().levels().level_count(),
        run.ctx().levels().edge_count(),
    );
    let diagnostics = run.diagnostics().to_vec();
    let passes = lus_elab::passes::run(&mut run);
    Out {
        diagnostics,
        passes,
        not_checked,
        dump,
        holes,
        open_holes,
        levels,
        types_are_clean: true,
    }
}

/// The names of the constructors [`records`] builds. Nothing of the source
/// writes them, so they go into the interner before the run.
#[derive(Clone, Copy)]
struct Ctors {
    held: Symbol,
    made: Symbol,
    only: Symbol,
    hidden: Symbol,
}

/// Puts the four record types of [`RECORDS`] behind their `axiom`.
fn records(ctx: &mut Ctx, names: Ctors) {
    let Some(module) = ctx.session().module_by_name("prelude") else {
        return;
    };
    let Some(nat) = item_named(ctx, "Nat").and_then(|item| ctx.global_of_item(item)) else {
        return;
    };
    let nat_ty = ctx.add(Term::Global(nat), Origin::CHECKER);
    let empty = ctx.cx_mut().store_mut().add_telescope(&[]);

    // `Fam(n: Nat)`: a family with no constructor, which is all a test needs
    // of it.
    let n = ctx.made_name("n");
    let params = telescope(ctx, &[(n, nat_ty)]);
    let fam = a_type_con(ctx, module, "Fam", params, empty, &[]);

    // `Holder`: two fields that depend on nothing.
    let content = ctx.made_name("content");
    let count = ctx.made_name("count");
    let fields = telescope(ctx, &[(content, nat_ty), (count, nat_ty)]);
    a_type_con(
        ctx,
        module,
        "Holder",
        empty,
        empty,
        &[(names.held, "held", fields, CoreRange::empty(), true)],
    );

    // `Sized`: the type of the second field mentions the first.
    let len = ctx.made_name("len");
    let proof = ctx.made_name("proof");
    let of_len = applied(ctx, fam, &[Ix(0)]);
    let fields = telescope(ctx, &[(len, nat_ty), (proof, of_len)]);
    a_type_con(
        ctx,
        module,
        "Sized",
        empty,
        empty,
        &[(names.made, "made", fields, CoreRange::empty(), true)],
    );

    // `Same(T)`: one constructor whose result refines the index, so no path is
    // allowed on a value of it (`lang.md` 2.10).
    let level = ctx.fresh_level();
    let sort = ctx.add(Term::Sort(level, SortClass::Any), Origin::CHECKER);
    let t = ctx.made_name("T");
    let indices = telescope(ctx, &[(t, sort)]);
    let got = ctx.made_name("got");
    let fields = telescope(ctx, &[(got, nat_ty)]);
    let refined = ctx.cx_mut().store_mut().add_terms(&[nat_ty]);
    a_type_con(
        ctx,
        module,
        "Same",
        empty,
        indices,
        &[(names.only, "only", fields, refined, true)],
    );

    // `Shut`: one constructor that is not exported.
    let inside = ctx.made_name("inside");
    let fields = telescope(ctx, &[(inside, nat_ty)]);
    a_type_con(
        ctx,
        module,
        "Shut",
        empty,
        empty,
        &[(names.hidden, "hidden", fields, CoreRange::empty(), false)],
    );
}

/// One inductive type, its constructors, and the global that the `axiom` of
/// the prelude declares for it. With parameters or indices the global is the
/// `Lam` over them that gives the type applied to them.
fn a_type_con(
    ctx: &mut Ctx,
    module: lus_elab::session::ModuleId,
    text: &str,
    params: TelescopeId,
    indices: TelescopeId,
    ctors: &[(Symbol, &str, TelescopeId, CoreRange<TermId>, bool)],
) -> TypeConId {
    let name = ctx.made_name(text);
    let level = ctx.fresh_level();
    let type_con = ctx.cx_mut().signature_mut().add_type_con(TypeConDecl {
        name,
        params,
        indices,
        level,
        class: None,
        ctors: Vec::new(),
    });
    let mut infos = Vec::new();
    for (sym, ctor_text, fields, result_indices, is_pub) in ctors {
        let name = ctx.made_name(ctor_text);
        let made = ctx.cx_mut().signature_mut().add_ctor(CtorDecl {
            name,
            type_con,
            fields: *fields,
            result_indices: *result_indices,
            number: 0,
        });
        if let Ok(ctor) = made {
            infos.push(CtorInfo {
                sym: *sym,
                ctor,
                is_pub: *is_pub,
            });
        }
    }
    let over = ctx.cx().store().telescope_len(params) + ctx.cx().store().telescope_len(indices);
    let arguments: Vec<Ix> = (0..over)
        .map(|at| Ix(over.saturating_sub(at + 1)))
        .collect();
    let applied_to = applied(ctx, type_con, &arguments);
    let above = ctx.fresh_level();
    let sort = ctx.add(Term::Sort(above, SortClass::Any), Origin::CHECKER);
    let (ty, body) = if over == 0 {
        (sort, applied_to)
    } else {
        let all = joined(ctx, params, indices);
        (
            ctx.add(Term::Pi(all, sort, PiClass::Computed), Origin::CHECKER),
            ctx.add(Term::Lam(all, applied_to), Origin::CHECKER),
        )
    };
    if let Some(item) = item_named(ctx, text) {
        ctx.declare_global(
            Some(item),
            GlobalDecl {
                name,
                ty,
                body: Some(body),
                unfold: Unfold::Transparent,
                kind: GlobalKind::Def,
            },
        );
        ctx.declare_type(
            type_con,
            Some(item),
            TypeInfo {
                module,
                is_pub: true,
                ctors: infos,
            },
        );
    }
    type_con
}

/// A telescope of `*` binders, each type under the ones before it.
fn telescope(ctx: &mut Ctx, binders: &[(Name, TermId)]) -> TelescopeId {
    let made: Vec<Binder> = binders
        .iter()
        .map(|(name, ty)| Binder::new(*name, *ty, Written::from_mark(Mark::Many), false))
        .collect();
    ctx.cx_mut().store_mut().add_telescope(&made)
}

/// The binders of two telescopes, one after the other.
fn joined(ctx: &mut Ctx, first: TelescopeId, second: TelescopeId) -> TelescopeId {
    let mut all = ctx.cx().store().telescope(first).unwrap_or(&[]).to_vec();
    all.extend(ctx.cx().store().telescope(second).unwrap_or(&[]).iter());
    ctx.cx_mut().store_mut().add_telescope(&all)
}

/// A type former applied to the variables at those indices, or bare when there
/// are none.
fn applied(ctx: &mut Ctx, type_con: TypeConId, arguments: &[Ix]) -> TermId {
    let head = ctx.add(Term::TypeCon(type_con), Origin::CHECKER);
    if arguments.is_empty() {
        return head;
    }
    let terms: Vec<TermId> = arguments
        .iter()
        .map(|ix| ctx.add(Term::Var(*ix), Origin::CHECKER))
        .collect();
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    ctx.add(Term::App(head, range), Origin::CHECKER)
}

/// The item of that name in the `prelude` of a test.
fn item_named(ctx: &Ctx, text: &str) -> Option<ItemRef> {
    let session = ctx.session();
    let module = session.module_by_name("prelude")?;
    let index = session
        .items(module)
        .iter()
        .position(|item| session.interner.get(item.name.sym) == text)?;
    Some(ItemRef {
        module,
        index: u32::try_from(index).ok()?,
    })
}

// ---- prefixes, classes and roles --------------------------------------------

/// A prelude in the grammar of classes on types: `Nat` and `Eq` are of class
/// `0`, `Box` has the class of what it holds, `Heap` is a token.
const CLASSES: &str = "pub Nat = type { pub Zero, pub Succ(pred: Self) };\n\
     pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };\n\
     pub Box = type (T: Type) { pub Box(value: T) };\n\
     pub extern Heap: 1 Type;\n\
     pub extern Region: 0 Type;\n";

/// The memory module of a test: a pointer and the static region.
const MEMORY: &str = "pub extern Ptr: function (T: 1 Type, id: Region) -> 1 Type;\n\
     pub extern static: Region;\n";

/// What one run over [`CLASSES`] left: the code and the message of each
/// error, the roles of `main.lus`, and its dump.
struct Classes {
    errors: Vec<(String, String)>,
    roles: String,
    dump: String,
}

impl Classes {
    fn codes(&self) -> Vec<String> {
        self.errors.iter().map(|(code, _)| code.clone()).collect()
    }
}

/// Elaborates `main.lus` over [`CLASSES`] and the files given, with no
/// stand-in behind any name.
fn classes_with(extra: &[(&str, &str)], text: &str) -> Classes {
    let mut all = vec![("lib/prelude.lus", CLASSES), ("main.lus", text)];
    all.extend_from_slice(extra);
    let session = elab_lib::session(&all);
    assert!(session.diagnostics().is_empty(), "phase 1 failed");
    let mut run = top::elaborate(&session);
    let errors = run
        .diagnostics()
        .iter()
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect();
    let Some(module) = session.module_by_name("main") else {
        panic!("no main module");
    };
    let roles = lus_elab::roles::print_roles(&run, module);
    let dump = dump::print_module(&mut run, module);
    Classes {
        errors,
        roles,
        dump,
    }
}

fn classes(text: &str) -> Classes {
    classes_with(&[], text)
}

/// The one error code of a run, or `None` when it has none.
fn code_of(text: &str) -> Option<String> {
    let out = classes(text);
    assert!(out.errors.len() <= 1, "{text}: {:?}", out.errors);
    out.codes().into_iter().next()
}

/// The roles of the binders of the type of the first binder of each
/// definition of `main.lus`, with the class a tuple type carries, for a
/// binder whose type is a function type or a tuple type.
fn inner_roles(text: &str) -> Vec<(Option<Class>, Vec<Role>)> {
    let session = elab_lib::session(&[("lib/prelude.lus", CLASSES), ("main.lus", text)]);
    let run = top::elaborate(&session);
    let ctx = run.ctx();
    run.definitions()
        .iter()
        .filter_map(|defined| {
            let decl = ctx.cx().signature().global(defined.global)?;
            let Some(Term::Pi(outer, _, _)) = ctx.cx().store().term(decl.ty) else {
                return None;
            };
            let binder = ctx.cx().store().telescope(outer)?.first().copied()?;
            let (inner, class) = match ctx.cx().store().term(binder.ty)? {
                Term::Pi(inner, _, _) => (inner, None),
                Term::TupleTy(inner, class) => (inner, class),
                _ => return None,
            };
            let roles = ctx
                .cx()
                .store()
                .telescope(inner)?
                .iter()
                .map(|one| one.role)
                .collect();
            Some((class, roles))
        })
        .collect()
}

#[test]
fn a_runtime_function_names_its_runtime_binders_and_leaves_out_the_erased_ones() {
    let out =
        classes("extern f: function (T: Type, x: T, n: Nat, h: Heap, k: u64, g: 0 u64) -> u64;\n");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(
        out.roles,
        "f(T implicit, x named, n implicit, h named, k named, g implicit)\n"
    );
}

#[test]
fn an_erased_function_takes_its_binders_by_position_but_the_ones_found_later() {
    let out = classes("extern sym: function (a: Nat, b: Nat, e: Eq(a, b)) -> Eq(b, a);\n");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(out.roles, "sym(a implicit, b implicit, e positional)\n");
}

#[test]
fn an_occurrence_under_a_defined_function_is_not_found() {
    let out = classes(
        "Id = function (n: Nat) -> Nat { n };\n\
         extern g: function (m: Nat, n: Nat, p: Eq(Id(n), m)) -> Eq(m, m);\n",
    );
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert!(
        out.roles
            .ends_with("g(m implicit, n positional, p positional)\n"),
        "{}",
        out.roles
    );
}

#[test]
fn a_zero_function_is_an_erased_callee_whatever_its_result() {
    let out = classes("extern h: 0 function (x: u64) -> u64;\n");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(out.roles, "h(x positional)\n");
    assert!(out.dump.starts_with("extern h : "), "{}", out.dump);
}

#[test]
fn a_key_is_left_out_by_a_runtime_callee() {
    let out = classes("extern f: function (n: const u64, x: u64) -> u64;\n");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(out.roles, "f(n implicit, x named)\n");
    assert!(out.dump.contains("n: const u64"), "{}", out.dump);
}

#[test]
fn a_function_type_written_as_a_parameter_has_roles_of_its_own() {
    let text = "extern fold: function (f: function (acc: u64, n: Nat) -> u64) -> u64;\n";
    let out = classes(text);
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(out.roles, "fold(f named)\n");
    assert_eq!(
        inner_roles(text),
        vec![(None, vec![Role::Named, Role::Implicit])]
    );
}

#[test]
fn a_default_on_a_binder_a_call_leaves_out_is_kept() {
    let out = classes(
        "extern f: function (n: Nat = .Zero, x: u64) -> u64;\n\
         extern g: function (n: Nat = .Zero) -> Nat;\n",
    );
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(out.roles, "f(n defaulted, x named)\ng(n defaulted)\n");
    assert!(out.dump.contains("n: Nat = Zero"), "{}", out.dump);
}

#[test]
fn a_default_is_inferred_and_not_checked_against_the_binder() {
    // The binder's type mentions `id`, which each call gives, so the default
    // is checked at the call, at its instance.
    let out = classes(
        "extern heap: Region;\n\
         extern Pool: function (id: Region) -> 0 Type;\n\
         extern malloc: Pool(heap);\n\
         extern f: function (id: Region, p: Pool(id) = malloc) -> Nat;\n",
    );
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert!(
        out.roles.ends_with("f(id implicit, p defaulted)\n"),
        "{}",
        out.roles
    );
}

#[test]
fn a_default_on_a_binder_a_call_writes_is_an_error() {
    let out = classes("extern f: function (x: u64 = 3) -> u64;\n");
    assert_eq!(out.codes(), vec!["LUS2022"]);
    assert_eq!(
        out.errors.first().map(|(_, message)| message.as_str()),
        Some("`u64` runs; a value that runs is written at the call")
    );
}

#[test]
fn a_tuple_type_is_a_callee_by_its_class() {
    let text = "extern t: function (p: (a: u64, n: Nat)) -> u64;\n\
                extern z: function (p: 0 (a: u64, b: u64)) -> Nat;\n";
    let out = classes(text);
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(
        inner_roles(text),
        vec![
            (None, vec![Role::Named, Role::Implicit]),
            (Some(Class::Zero), vec![Role::Positional, Role::Positional]),
        ]
    );
}

#[test]
fn a_mark_that_does_not_fit_its_type_is_an_error() {
    for text in [
        "extern f: function (h: 1 Heap) -> Nat;\n",
        "extern f: function (x: * u64) -> Nat;\n",
        "extern f: function (h: * Heap) -> Nat;\n",
        "extern f: function (n: 1 Nat) -> Nat;\n",
        "extern f: function (b: Box(0 u64)) -> Nat;\n",
        "extern f: function (x: u64) -> 0 u64;\n",
        "extern f: 1 function (x: u64) -> u64;\n",
        "extern f: * function (x: u64) -> u64;\n",
        "extern f: function (n: 0 const u64) -> Nat;\n",
        "extern f: function (n: mut const u64) -> Nat;\n",
        "extern f: function (n: 1 ref u64) -> Nat;\n",
        "extern f: function (p: * (a: u64, b: u64)) -> Nat;\n",
    ] {
        assert_eq!(code_of(text), Some("LUS2018".to_string()), "{text}");
    }
}

#[test]
fn a_mark_that_fits_its_type_is_the_binders() {
    let out = classes("extern f: function (x: 1 u64, y: 0 Heap, T: * Type, z: 1 T) -> Nat;\n");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    // The function is erased, and a binder any call leaves out is implicit.
    assert_eq!(
        out.roles,
        "f(x positional, y positional, T implicit, z positional)\n"
    );
    assert!(out.dump.contains("x: 1 u64"), "{}", out.dump);
}

#[test]
fn a_key_on_a_type_that_holds_a_pointer_is_an_error() {
    for ty in [
        "std.memory.Ptr(u64, heap)",
        "Box(std.memory.Ptr(u64, heap))",
    ] {
        let source = format!("extern heap: Region;\nextern f: function (p: const {ty}) -> Nat;\n");
        let out = classes_with(&[("lib/memory.lus", MEMORY)], &source);
        assert_eq!(out.codes(), vec!["LUS2018"], "{ty}");
    }
}

#[test]
fn a_declaration_writes_the_class_of_what_it_declares() {
    assert_eq!(code_of("extern X: Type;\n"), Some("LUS2017".to_string()));
    assert_eq!(
        code_of("extern F: function (T: Type) -> Type;\n"),
        Some("LUS2017".to_string())
    );
    assert_eq!(code_of("extern F: function (T: Type) -> 0 Type;\n"), None);
    assert_eq!(code_of("extern X: * Type;\n"), None);
}

#[test]
fn a_declared_value_is_read_by_the_class_of_its_type() {
    let out = classes("extern r: Region;\nextern k: u64;\n");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(out.dump, "extern r : Region\nextern k : u64\n");
    assert_eq!(code_of("extern h: Heap;\n"), Some("LUS2031".to_string()));
}

#[test]
fn a_class_argument_is_checked_at_the_call() {
    let text = "extern F: function (T: * Type) -> 0 Type;\n\
                extern G: function (T: 0 Type) -> 0 Type;\n";
    for (call, code) in [
        ("F(u64)", None),
        ("F(Heap)", Some("LUS2019")),
        ("F(Nat)", Some("LUS2019")),
        ("G(Nat)", None),
        ("G(u64)", Some("LUS2019")),
    ] {
        let source = format!("{text}x: 0 Type = {call};\n");
        assert_eq!(code_of(&source).as_deref(), code, "{call}");
    }
}

#[test]
fn a_static_pointer_holds_a_copyable_type() {
    for (ty, code) in [
        ("std.memory.Ptr(u64, std.memory.static)", None),
        ("std.memory.Ptr(Heap, std.memory.static)", Some("LUS2019")),
        ("std.memory.Ptr(Heap, heap)", None),
    ] {
        let source = format!("extern heap: Region;\nx: 0 Type = {ty};\n");
        let out = classes_with(&[("lib/memory.lus", MEMORY)], &source);
        assert_eq!(out.codes().first().map(String::as_str), code, "{ty}");
    }
}

// ---- calls on the roles of the callee -----------------------------------------

/// Functions whose calls the tests below write, over [`WRITTEN`].
const CALLEES: &str = "pub f = function (a: u64, b: u64) -> u64 { a };\n\
     pub h = function (T: Type, a: T) -> T { a };\n\
     pub k = function (T: Type, n: u64) -> u64 { n };\n\
     pub e = function (a: Nat, b: Nat) -> Eq(a, a) { .Refl };\n";

/// A run of [`CALLEES`] and one more definition, which writes the call.
fn called(text: &str) -> Out {
    written(&format!("{CALLEES}{text}"))
}

/// The one error of a run, with its code and its message.
fn one_error(out: &Out) -> (String, String) {
    assert_eq!(out.codes().len(), 1, "{:?}", out.messages());
    (out.codes()[0].clone(), out.messages()[0].clone())
}

#[test]
fn a_runtime_callee_takes_its_named_binders_by_name_or_as_puns() {
    let out = called("pub g = function (a: u64, x: u64) -> u64 { f(a, b = x) };\n");
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}

#[test]
fn a_named_binder_left_out_is_missing() {
    let (code, message) = one_error(&called("pub g = function (x: u64) -> u64 { f(a = x) };\n"));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("missing `b = ...`"), "{message}");
}

#[test]
fn a_name_given_its_own_variable_is_written_as_the_name() {
    let (code, message) = one_error(&called(
        "pub g = function (a: u64, b: u64) -> u64 { f(a = a, b) };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("write `a`"), "{message}");
}

#[test]
fn named_entries_come_in_the_order_of_the_declaration() {
    let (code, message) = one_error(&called(
        "pub g = function (a: u64, b: u64) -> u64 { f(b, a) };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("`a` comes before `b`"), "{message}");
}

#[test]
fn a_runtime_callee_takes_no_entry_by_position() {
    let (code, message) = one_error(&called(
        "pub g = function (x: u64) -> u64 { f(x, b = x) };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(
        message.contains("`f` takes its arguments by name: write `a = x`"),
        "{message}"
    );
}

#[test]
fn an_erased_entry_comes_after_the_named_ones() {
    let (code, message) = one_error(&called(
        "pub g = function (x: u64) -> u64 { h(T = u64, a = x) };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(
        message.contains("`T` is erased; write it after `a`"),
        "{message}"
    );
}

#[test]
fn a_hole_for_an_erased_entry_of_a_runtime_callee_is_left_out() {
    let (code, message) = one_error(&called(
        "pub g = function (x: u64) -> u64 { h(a = x, T = _) };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("leave it out"), "{message}");
}

#[test]
fn a_hole_for_a_named_entry_shows_the_value_to_write() {
    let (code, _) = one_error(&called(
        "pub g = function (x: u64) -> u64 { f(a = _, b = x) };\n",
    ));
    assert_eq!(code, "LUS2021");
}

#[test]
fn a_name_that_is_no_binder_lists_the_binders() {
    let out = called("pub g = function (x: u64) -> u64 { f(a = x, c = x) };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("binders"), vec!["a", "b"]);
}

#[test]
fn an_erased_callee_takes_its_positional_binders_by_position() {
    let out = called("pub g = function (m: Nat) -> Eq(m, m) { e(m) };\n");
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    let (code, message) = one_error(&called(
        "pub g = function (m: Nat) -> Eq(m, m) { e(b = m) };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(
        message.contains("takes its arguments by position"),
        "{message}"
    );
}

#[test]
fn a_constructor_with_every_entry_left_out_is_written_bare() {
    let (code, message) = one_error(&written("pub r: Eq(one, one) = .Refl();\n"));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("write `.Refl`"), "{message}");
}

#[test]
fn an_implicit_binder_nothing_fixes_names_the_binder() {
    let (code, message) = one_error(&called("pub g: u64 = k(n = one);\n"));
    assert_eq!(code, "LUS2002");
    assert!(
        message.contains("cannot infer `T`; write `T = ...`"),
        "{message}"
    );
}

#[test]
fn a_default_is_put_in_and_checked_at_the_call() {
    let fits = called(
        "pub d = function (n: u64, m: 0 Nat = .Zero) -> u64 { n };\n\
         pub g: u64 = d(n = one);\n",
    );
    assert_eq!(fits.codes(), Vec::<String>::new(), "{:?}", fits.messages());
    let (code, message) = one_error(&called(
        "pub d = function (T: Type, x: 0 T = one) -> Unit { .Unit };\n\
         pub g: Unit = d(T = Nat);\n",
    ));
    assert_eq!(code, "LUS2022");
    assert!(message.contains("the default of `x`"), "{message}");
}

#[test]
fn a_loop_names_its_runtime_states_and_finds_its_erased_ones() {
    let out = written(
        "pub g = function (n: u64) -> u64 {\n\
         \x20   loop (i: u64 = n, m: 0 Nat = .Zero) unbounded { self(i, m = m) }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    let (code, message) = one_error(&written(
        "pub g = function (n: u64) -> u64 {\n\
         \x20   loop (i: u64 = n) unbounded { self(i = i) }\n\
         };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("write `i`"), "{message}");
    let (code, message) = one_error(&written(
        "pub g = function (n: u64) -> u64 {\n\
         \x20   loop (i: u64 = n, m: 0 Nat = .Zero) unbounded { self(i, m) }\n\
         };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("`m` is erased"), "{message}");
}

#[test]
fn a_many_mark_on_a_state_is_an_error() {
    let (code, _) = one_error(&written(
        "pub g = function (n: u64) -> u64 {\n\
         \x20   loop (i: * u64 = n) unbounded { self(i) }\n\
         };\n",
    ));
    assert_eq!(code, "LUS2018");
}
