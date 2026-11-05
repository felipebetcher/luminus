//! Tuple types, tuple values, field paths, lambdas, local functions, and the
//! prefixes, classes and roles of binders.

use crate::elab_lib;
use elab_lib::{Out, as_written};
use lus_core::ids::{Class, TypeConId};
use lus_core::term::{Role, Term};
use lus_elab::{dump, top};

/// Declared functions the tests of lambdas and local functions call. They
/// stand in the machine, beside `u64`.
const FORMS: &str = "public external id: function (T: free Type, x: T) -> T;\n\
     public external twice: function (a: u64, b: u64) -> u64;\n\
     public external apply: function (f: function (a: u64) -> u64, a: u64) -> u64;\n\
     public external lift: function (T: free Type, f: function (x: T) -> T, x: T) -> T;\n\
     public external pair: function (a: u64) -> (first: u64, second: u64);\n";

/// A run over [`WRITTEN`], with [`FORMS`] in the machine, and one file of the
/// caller's own.
fn forms(text: &str) -> Out {
    let machine = format!("{WRITTEN_MACHINE}{FORMS}");
    as_written(&[
        ("lib/prelude.lus", WRITTEN),
        ("lib/machine.lus", &machine),
        ("main.lus", text),
    ])
}

// ---- tuple types ------------------------------------------------------------

/// A prelude in the grammar of classes on types, as the library writes it,
/// for the tests of tuples and blocks.
const WRITTEN: &str = "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
     public Unit = free type { public Unit };\n\
     public Equal = type (T: Type = _, left: T, right: T) { public Reflexivity: Self(left, left) };\n\
     public external ArrayList: function (T: ghost Type, n: Natural) -> ghost Type;\n\
     public external Heap: linear Type;\n";

/// The machine of those tests: `u64` and one value of it.
const WRITTEN_MACHINE: &str = crate::machine!("public one: u64 = 1;\n");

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
    let out = written("external both: function () -> (first: u64, second: u64);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump.lines().next(),
        Some("external both : function () -> (first: u64, second: u64)")
    );
}

#[test]
fn a_later_field_names_an_earlier_one_bare() {
    // `lang.md` 2.13: a later field mentions an earlier one as a parameter
    // mentions an earlier parameter.
    let out =
        written("external sized: ghost (count: Natural = _, items: ArrayList(Natural, count));\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "external sized : ghost (count: Natural, items: ArrayList(Natural, count))\n"
    );
}

#[test]
fn a_field_hides_an_outer_name_to_the_end_of_the_tuple() {
    // The outer `count` is a `u64`, which `ArrayList` does not take: only the field
    // of type `Natural` fits there.
    let out = written(
        "count: u64 = one;\n\
         external sized: ghost (count: Natural = _, items: ArrayList(Natural, count));\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_field_names_only_the_fields_before_it() {
    let out = written("external bad: ghost (items: ArrayList(Natural, count), count: Natural);\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["count"]);
}

#[test]
fn the_level_of_a_tuple_type_is_at_least_the_level_of_every_field() {
    // A field that is `Type` itself pushes the level of the whole up, and
    // nothing here closes a cycle.
    let out = written("external holder: ghost (what: Type, value: Natural);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "external holder : ghost (what: Type, value: Natural)\n"
    );
}

#[test]
fn a_mark_before_a_tuple_type_is_zero_or_an_error() {
    // A tuple type has the class of its fields; `ghost` is the one other class
    // written before it (`lang.md` 2.13).
    for text in [
        "external f: function (p: linear (a: u64, b: u64)) -> u64;\n",
        "external f: function (p: free (a: u64, b: u64)) -> u64;\n",
        "external f: function (p: linear (a: Heap, b: u64)) -> u64;\n",
        "X: ghost Type = linear (a: u64, b: u64);\n",
        "X: ghost Type = free (a: u64, b: u64);\n",
    ] {
        let out = written(text);
        assert_eq!(out.codes(), vec!["LUS2018"], "{text}");
    }
    let out = written("external f: function (p: ghost (a: u64, b: u64)) -> u64;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- tuple values -----------------------------------------------------------

#[test]
fn a_tuple_value_is_checked_against_the_telescope_of_its_type() {
    let out = written("public both: (first: u64, second: u64) = (first = one, second = one);\n");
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
        "public f = function (x: u64, k: Natural) -> (got: u64, same: k == k) {\n\
         \x20   (got = x)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump
            .contains("f = function (x: u64, k: Natural) { (x, _); }"),
        "{}",
        out.dump
    );
}

#[test]
fn a_tuple_value_that_leaves_out_a_runtime_field_is_an_error() {
    let out = written(
        "public f = function (x: u64) -> (got: u64, other: u64) {\n\
         \x20   (got = x)\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2020"]);
}

#[test]
fn a_tuple_type_where_a_value_is_expected_is_an_error() {
    // Every entry is `name: type`, so the list is a tuple type whatever the
    // place asks for (`lang.md` 2.13).
    let out = written("public bad: (first: u64, second: u64) = (first: u64, second: u64);\n");
    assert_eq!(out.codes(), vec!["LUS2023"]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple value writes a field as `name = value`"]
    );
}

#[test]
fn a_tuple_value_where_a_type_is_expected_is_an_error() {
    // A tuple type names its fields, so `(u64, u64)` where a type is asked
    // is a tuple value (`lang.md` 2.13).
    let out =
        written("public f = function (x: u64) -> u64 { p: (u64, u64) = (a = x, b = x); x };\n");
    assert_eq!(out.codes(), vec!["LUS2036"]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple type names its fields: `(a: u64, b: u64)`"]
    );
}

// ---- blocks -----------------------------------------------------------------

#[test]
fn a_function_with_no_arrow_has_the_result_unit() {
    let out = written("public f = function (x: u64) { };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump.contains("f : function (x: u64) -> Unit"),
        "{}",
        out.dump
    );
}

#[test]
fn a_last_expression_with_a_value_where_none_is_expected_is_an_error() {
    let out = written("public f = function (x: u64) { x };\n");
    assert_eq!(out.codes(), vec!["LUS2027"]);
    assert_eq!(out.field("found"), vec!["u64"]);
    // A literal has a value too, though it has no type of its own.
    let out = written("public f = function (x: u64) { 3 };\n");
    assert_eq!(out.codes(), vec!["LUS2027"]);
}

#[test]
fn a_last_expression_with_no_value_needs_no_semicolon() {
    // `lang.md` 2.7: a call of a function with no `->`, and a `match` whose
    // branches have none, give the block no value.
    let out = written(
        "public g = function (x: u64) { };\n\
         public f = function (x: u64) { g(x) };\n\
         public h = function (n: Natural) { match n { .Zero { } .Successor(p) { } } };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_block_that_ends_with_a_semicolon_where_a_value_is_expected_is_an_error() {
    let out = written("public f = function (x: u64) -> u64 { x; };\n");
    assert_eq!(out.codes(), vec!["LUS2012"]);
    assert_eq!(out.field("expected"), vec!["u64"]);
    assert_eq!(
        out.field("fix"),
        vec!["drop the `;` of the last expression"]
    );
    let out = written("public f = function (x: u64) -> u64 { y = x; };\n");
    assert_eq!(out.codes(), vec!["LUS2012"]);
    assert_eq!(
        out.field("fix"),
        vec!["natural_sum an expression after the binding"]
    );
}

#[test]
fn a_binding_of_a_call_with_no_value_is_an_error() {
    // `lang.md` 2.5: a call of a function with no `->` is a statement.
    let out = written(
        "public g = function (x: u64) { };\n\
         public f = function (x: u64) { y = g(x); };\n",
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
        (
            "lib/prelude.lus",
            "public Natural = type { public Zero };\n",
        ),
        ("main.lus", "public f = function (x: u64) { };\n"),
    ]);
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["Unit"]);
}

#[test]
fn a_tuple_value_may_stand_where_a_dependent_field_needs_it() {
    let out =
        written("public sized: (got: u64, same: got == one) = (got = one, same = .Reflexivity);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "sized : (got: u64, same: Equal(u64, got, one))\nsized = (one, Reflexivity(u64, one))\n"
    );
}

#[test]
fn a_tuple_value_with_too_few_fields_is_an_error() {
    let out = written("public bad: ghost (a: Natural, b: Natural, c: Natural) = (.Zero, .Zero);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a", "b", "c"]);
    assert_eq!(out.field("found"), vec!["2"]);
}

#[test]
fn a_value_in_braces_is_no_tuple_of_one() {
    // `lang.md` 2.1: a tuple of one field is written by name, and `{ e }` groups, so the
    // value is checked against the tuple type as it stands.
    let out = written("public bad: (first: u64, second: u64) = { one };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn a_tuple_value_with_too_many_fields_is_an_error() {
    let out =
        written("public bad: ghost (first: Natural, second: Natural) = (.Zero, .Zero, .Zero);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["first", "second"]);
    assert_eq!(out.field("found"), vec!["3"]);
}

#[test]
fn a_tuple_value_with_a_name_that_is_no_field_is_an_error() {
    let out = written(
        "public bad: (first: u64, second: u64) = (first = one, second = one, third = one);\n",
    );
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["third"]);
}

#[test]
fn a_tuple_value_against_a_type_of_another_kind_is_a_mismatch() {
    // The type is written and is no tuple type, so it is a mismatch and not
    // "cannot infer" when no expected type supplies the missing information.
    let out = written("public bad: u64 = (first = one, second = one);\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["u64"]);
    assert_eq!(out.field("found"), vec!["a tuple"]);
}

#[test]
fn a_tuple_value_against_an_unknown_makes_its_type_from_its_named_fields() {
    // With no type to take, a tuple whose fields are named makes its own
    // (`lang.md` 2.13).
    let out = written("public made: _ = (first = one, second = one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump.contains("made : (first: u64, second: u64)"),
        "{}",
        out.dump
    );
}

#[test]
fn a_tuple_value_with_no_type_at_all_makes_its_type_from_its_named_fields() {
    let out = written("public made = (first = one, second = one);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump.contains("made : (first: u64, second: u64)"),
        "{}",
        out.dump
    );
}

#[test]
fn a_tuple_value_of_a_global_held_bare_cannot_be_inferred() {
    // A bare name names its field only where it is a local (`lang.md` 2.13).
    let out = written("public bad = (one, second = one);\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
}

// ---- paths ------------------------------------------------------------------

#[test]
fn a_path_on_a_tuple_is_a_projection() {
    let out = written(
        "public both: (first: u64, second: u64) = (first = one, second = one);\n\
         public n: u64 = both.second;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump.ends_with("n : u64\nn = both.second\n"),
        "{}",
        out.dump
    );
}

#[test]
fn the_type_of_a_later_field_stands_on_the_fields_before_it() {
    // `sized.items` is a `ArrayList(Natural, sized.count)`, which follows the rule for
    // the type of a field under the projections before it (`lang.md` 2.10).
    let out = written(
        "public external sized: ghost (count: Natural = _, items: ArrayList(Natural, count));\n\
         public v: ArrayList(Natural, sized.count) = sized.items;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump
            .ends_with("v : ArrayList(Natural, sized.count)\nv = sized.items\n"),
        "{}",
        out.dump
    );
}

#[test]
fn a_path_on_something_that_is_not_a_path_binds_it_first() {
    // The base of a `Proj` is always a path, so a call is bound by
    // a `Let` with no surface name first.
    let out = forms("public f = function (a: u64) -> u64 { pair(a).first };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (a: u64) -> u64\n\
         roles f(a named)\n\
         f = function (a: u64) { { _: (first: u64, second: u64) = pair(a); _.first; }; }\n"
    );
}

#[test]
fn a_path_on_a_type_with_two_constructors_is_no_field() {
    // `Natural` has `Zero` and `Successor`, so nothing is a field of it (`lang.md`
    // 2.10). `predecessor` is a field of `Successor` and not of the type.
    let out = written("external n: Natural;\npublic bad: Natural = n.predecessor;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("type"), vec!["Natural"]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
fn a_path_on_a_function_is_no_field() {
    let out = forms("public bad: u64 = twice.first;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("type"), vec!["function (a: u64, b: u64) -> u64"]);
}

#[test]
fn a_field_that_is_not_there_offers_the_names_that_are() {
    let out = written(
        "public both: (first: u64, second: u64) = (first = one, second = one);\n\
         public bad: u64 = both.frist;\n",
    );
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("name"), vec!["frist"]);
    // The closest name comes first and the rest follow in declaration order.
    assert_eq!(out.field("fields"), vec!["first", "second"]);
}

#[test]
fn a_field_that_is_near_nothing_still_lists_every_field() {
    let out = written(
        "public both: (first: u64, second: u64) = (first = one, second = one);\n\
         public bad: u64 = both.whatever;\n",
    );
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), vec!["first", "second"]);
}

// ---- lambdas ----------------------------------------------------------------

#[test]
fn a_lambda_takes_the_types_of_its_parameters_from_the_expected_type() {
    let out = forms("public f: function (a: u64) -> u64 = function (a) { a };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (a: u64) -> u64\nroles f(a named)\nf = function (a: u64) { a; }\n"
    );
}

#[test]
fn a_lambda_may_name_its_parameters_as_it_likes() {
    // The body reads the names the lambda wrote; the binders keep the names
    // of the type, so that a call through the lambda is written as a call
    // through its type (`lang.md` 2.3).
    let out = forms("public f: function (a: u64, b: u64) -> u64 = function (x, y) { y };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (a: u64, b: u64) -> u64\n\
         roles f(a named, b named)\n\
         f = function (a: u64, b: u64) { b; }\n"
    );
}

#[test]
fn a_parameter_written_as_a_wildcard_is_bound_with_no_name() {
    let out = forms("public f: function (a: u64, b: u64) -> u64 = function (_, y) { y };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (a: u64, b: u64) -> u64\n\
         roles f(a named, b named)\n\
         f = function (a: u64, b: u64) { b; }\n"
    );
}

#[test]
fn a_lambda_against_a_dependent_function_type_checks_its_body_under_the_binders() {
    let out = forms("public f: function (T: free Type, x: T) -> T = function (x) { x };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    // `T` is implicit and the lambda does not name it, so it is bound with the
    // name of the type (lang.md 2.3).
    assert_eq!(
        out.dump,
        "f : function (T: free Type, x: T) -> T\n\
         roles f(T implicit, x named)\n\
         f = function (T: free Type, x: T) { x; }\n"
    );
}

#[test]
fn a_lambda_binds_an_implicit_parameter_by_name() {
    let out = forms(
        "public f: function (T: free Type, x: T) -> T = function (y, T = U) { z: U = y; z };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (T: free Type, x: T) -> T\n\
         roles f(T implicit, x named)\n\
         f = function (T: free Type, x: T) { { z: T = x; z; }; }\n"
    );
}

#[test]
fn a_lambda_given_to_a_function_that_takes_a_function_is_checked_against_it() {
    let out = forms(
        "public g = function (a: u64) -> u64 { apply(f = function (a) { twice(a, b = a) }, a) };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "g : function (a: u64) -> u64\n\
         roles g(a named)\n\
         g = function (a: u64) { apply(function (a'1: u64) { twice(a'1, a'1); }, a); }\n"
    );
}

#[test]
fn a_lambda_given_to_a_function_whose_type_is_still_open_is_checked_once_it_is_fixed() {
    // `lift` has an implicit `T`, which the argument `x` fixes. The lambda
    // is checked after that, as required by application checking (lang.md 2.3).
    let out = forms("public g = function (x: u64) -> u64 { lift(f = function (x) { x }, x) };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "g : function (x: u64) -> u64\n\
         roles g(x named)\n\
         g = function (x: u64) { lift(u64, function (x'1: u64) { x'1; }, x); }\n"
    );
}

/// An entry given twice is LUS2020 wherever it is written, as at a call
/// (`lang.md` 2.3 and section 8).
#[test]
fn a_pattern_that_takes_a_field_twice_is_an_error() {
    let out = forms(
        "P = type { P(a: u64, b: u64) };\n\
         public f = function (p: P) -> u64 { .P(a = x, a = y) = p; x };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert_eq!(out.field("entry"), vec!["a"]);
}

#[test]
fn a_lambda_with_too_few_parameters_is_an_error() {
    let out = forms("public bad: function (a: u64, b: u64) -> u64 = function (a) { a };\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a", "b"]);
    assert_eq!(out.field("found"), vec!["1"]);
}

#[test]
fn a_lambda_that_names_something_that_is_no_implicit_parameter_is_an_error() {
    let out =
        forms("public bad: function (T: free Type, x: T) -> T = function (x, U = V) { x };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["U"]);
    assert_eq!(out.field("binders"), vec!["T"]);
    // A binder the list takes by its place is never bound by name.
    let out = forms("public bad: function (T: free Type, x: T) -> T = function (x = y) { y };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["x"]);
}

#[test]
fn a_lambda_that_names_one_implicit_parameter_twice_is_an_error() {
    let out = forms(
        "public bad: function (T: free Type, x: T) -> T = function (x, T = U, T = W) { x };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert_eq!(out.field("entry"), vec!["T"]);
}

#[test]
fn the_name_of_a_parameter_is_read_before_the_count_of_the_plain_ones() {
    // LUS2009 comes before LUS2008.
    let out = forms("public bad: function (a: u64) -> u64 = function (a, b, U = W) { a };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
}

#[test]
fn a_lambda_against_an_unknown_takes_its_type_from_nowhere() {
    // The expected type is a metavariable that nothing has fixed, so there is
    // no telescope to match the parameters to. Nothing fixes it here: the
    // declared type is a hole, and the result type of the call is the
    // implicit parameter itself.
    let out = forms("public bad: _ = id(x = function (x) { x });\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(
        out.field("reason"),
        vec!["a lambda takes its type from where it is used"]
    );
}

#[test]
fn a_lambda_against_a_type_that_is_no_function_type_is_a_mismatch() {
    // Here the expected type of the call fixes the implicit parameter to
    // `u64` before the argument is checked, so the type is known and a lambda
    // is not one of its values.
    let out = forms("public g = function (y: u64) -> u64 { id(x = function (x) { x }) };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["u64"]);
    assert_eq!(out.field("found"), vec!["a function"]);
}

#[test]
fn a_lambda_with_no_expected_type_at_all_takes_its_type_from_nowhere() {
    let out = forms("public bad = function (x) { x };\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
}

#[test]
fn a_parameter_that_is_a_pattern_opens_the_body_with_the_pattern_binding() {
    let out = forms(
        "public f: function (p: (first: u64, second: u64)) -> u64\n\
         \x20   = function ((first = a, second = b)) { a };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- local functions --------------------------------------------------------

#[test]
fn a_function_with_a_label_inside_a_definition_is_a_fix() {
    let out = forms(
        "public g = function (a: u64) -> u64 {\n\
         \x20   f = function f(a: u64) -> u64 { f(a) };\n\
         \x20   f(a)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "g : function (a: u64) -> u64\n\
         roles g(a named)\n\
         g = function (a: u64) { { f: function (a'1: u64) -> u64 = function f(a'1: u64) -> u64 { f(a'1); }; f(a); }; }\n"
    );
}

#[test]
fn a_local_function_captures_an_erased_variable_of_the_enclosing_function() {
    // `T` of the enclosing function is a free variable of the type of
    // `inner`. It is erased, so the capture is allowed (`lang.md` 4.5).
    let out = forms(
        "public outer = function (T: free Type, a: T) -> T {\n\
         \x20   inner = function (a: T) -> T { a };\n\
         \x20   inner(a)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_local_function_that_is_not_unbounded_is_transparent() {
    // The declared type of `w` mentions a call of the local function, and it
    // only fits `empty` if that call unfolds. A `function` is never
    // `unbounded`, so the `Fix` is transparent (`lang.md` 2.8).
    let out = forms(
        "public external k: Natural;\n\
         public external empty: ArrayList(Natural, k);\n\
         public v: ArrayList(Natural, k) = {\n\
         \x20   f = function (a: Natural) -> Natural { a };\n\
         \x20   w: ArrayList(Natural, f(k)) = empty;\n\
         \x20   w\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_local_function_may_stand_where_a_function_type_is_expected() {
    let out = forms(
        "public g = function (x: u64) -> u64 {\n\
         \x20   apply(f = function (a: u64) -> u64 { twice(a, b = a) }, a = x)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // A function with a declared type that never names itself has nothing
    // to recurse on, so it is the same value as a lambda (`lang.md` 2.5).
    assert!(
        out.dump
            .contains("apply(function (a: u64) { twice(a, a); }, x)"),
        "{}",
        out.dump
    );
}

#[test]
fn a_local_function_whose_result_does_not_fit_is_a_mismatch() {
    let out = forms(
        "external T: free Type;\n\
         public g = function (x: u64) -> u64 {\n\
         \x20   f = function (a: u64) -> T { a };\n\
         \x20   x\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn the_label_of_a_local_function_hides_a_parameter_of_that_name() {
    // The body of a `Fix` stands under the binders and then the function
    // so the label is the innermost of the two. At the top
    // level the order is different, and this is the one
    // place where the two differ.
    // A `u64` is no function, so `h(h = x)` only elaborates when `h` in the
    // body is the function and not the parameter.
    let out = forms(
        "public g = function (x: u64) -> u64 {\n\
         \x20   h = function h(h: u64) -> u64 { h(h = x) };\n\
         \x20   x\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

/// A local function that calls itself keeps the mark written before
/// `function`: `ghost function` is an erased callee, which takes its binders by
/// position, at its own call and at the call of `self` (`lang.md` 2.3 and
/// 2.5).
#[test]
fn a_local_function_that_calls_itself_keeps_its_mark() {
    let out = forms(
        "public g = function (n: Natural) -> u64 {\n\
         \x20   pick = ghost function (m: Natural) -> u64 {\n\
         \x20       match m { .Zero { one } .Successor(k) { self(k) } }\n\
         \x20   };\n\
         \x20   same: pick(n) == pick(n) = .Reflexivity;\n\
         \x20   one\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.diagnostics);
}

#[test]
fn the_label_of_a_local_function_is_not_a_value_outside_it() {
    let out = forms(
        "public g = function (x: u64) -> u64 {\n\
         \x20   f = function h(a: u64) -> u64 { h(a) };\n\
         \x20   h(a = x)\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS1004"]);
}

// ---- records ----------------------------------------------------------------

#[test]
fn a_path_on_a_value_of_a_type_with_one_constructor_is_a_projection() {
    let out = records("public n: u64 = holder.count;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : u64\nn = holder.count\n");
}

#[test]
fn the_type_of_a_field_of_a_record_stands_on_the_fields_before_it() {
    let out = records("public p: Fam(sized.count) = sized.proof;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "p : Fam(sized.count)\np = sized.proof\n");
}

#[test]
fn a_field_that_a_record_does_not_have_offers_the_ones_it_has() {
    let out = records("public bad: u64 = holder.contents;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), vec!["content", "count"]);
}

#[test]
fn a_path_on_a_type_whose_constructor_refines_an_index_is_a_projection() {
    // `Only: Self(.Zero)` refines the index of `Same`, and a path reads its
    // field all the same: the type of `got` names no index (`lang.md` 2.10).
    let out = records("public n: u64 = same.got;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : u64\nn = same.got\n");
}

#[test]
fn a_field_that_a_type_whose_constructor_refines_an_index_does_not_have_offers_the_ones_it_has() {
    let out = records("public bad: u64 = same.lost;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), vec!["got"]);
}

#[test]
fn a_path_on_a_record_whose_constructor_is_not_visible_is_no_field() {
    // The constructor is not `public`, and the path is written in another module
    // (`lang.md` 2.9 and 2.10).
    let out = records("public bad: u64 = shut.inside;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

// ---- the same input twice ---------------------------------------------------

#[test]
fn the_same_input_gives_the_same_text() {
    let text = "public external sized: ghost (count: Natural = _, items: ArrayList(Natural, count));\n\
                public v: ArrayList(Natural, sized.count) = sized.items;\n\
                public f: function (a: u64) -> u64 = function (a) { a };\n\
                public g = function (a: u64) -> u64 { h = function h(a: u64) -> u64 { h(a) }; h(a) };\n\
                public bad: Natural = sized.lens;\n";
    let first = forms(text);
    let second = forms(text);
    assert_eq!(first.dump, second.dump);
    assert_eq!(first.codes(), second.codes());
    assert_eq!(first.messages(), second.messages());
}

// ---- the fields of a tuple that a later field names -------------------------

#[test]
fn a_field_with_a_default_is_left_out() {
    // `count` is declared `= _`, so the tuple leaves it out and the checker
    // finds it from the field that mentions it (`lang.md` 2.3 and 2.13).
    let out = written(
        "external k: Natural;\n\
         external empty: ArrayList(Natural, k);\n\
         public sized: ghost (count: Natural = _, items: ArrayList(Natural, count), more: Natural) = (empty, k);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // And it is written by name after the positional fields when nothing
    // fixes it.
    let named = written(
        "external k: Natural;\n\
         external empty: ArrayList(Natural, k);\n\
         public sized: ghost (count: Natural = _, items: ArrayList(Natural, count), more: Natural) = (empty, k, count = k);\n",
    );
    assert_eq!(named.codes(), Vec::<String>::new());
}

// ---- source-dependent forms -------------------------------------------------

#[test]
fn a_path_reaches_a_field_of_a_type_written_in_the_source() {
    let out = written(
        "public Holder = type { Held(content: u64, count: u64) };\n\
         it: Holder = .Held(content = one, count = one);\n\
         public n: u64 = it.count;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- a prelude with records in it -------------------------------------------

/// What [`records`] adds to the machine: four record types a path is asked
/// about. `Holder` has two fields, `Sized` has a second field that
/// mentions the first, `Same` has one constructor that refines an index, and
/// `Shut` has a constructor that is not exported.
const RECORDS: &str = "public external Fam: function (n: u64) -> ghost Type;\n\
     public Holder = type { public Held(content: u64, count: u64) };\n\
     public Sized = type { public Made(count: u64, proof: Fam(count)) };\n\
     public Same = type (n: Natural) { public Only(got: u64): Self(.Zero) };\n\
     public Shut = type { Hidden(inside: u64) };\n\
     public external fam: function (n: u64 = _) -> Fam(n);\n\
     public holder: Holder = .Held(content = one, count = one);\n\
     public sized: Sized = .Made(count = one, proof = fam());\n\
     public same: Same(.Zero) = .Only(got = one);\n\
     public shut: Shut = .Hidden(inside = one);\n";

/// A run over [`WRITTEN`], with [`RECORDS`] in the machine, and one file of
/// the caller's own.
fn records(text: &str) -> Out {
    let machine = format!("{WRITTEN_MACHINE}{RECORDS}");
    as_written(&[
        ("lib/prelude.lus", WRITTEN),
        ("lib/machine.lus", &machine),
        ("main.lus", text),
    ])
}

// ---- prefixes, classes and roles --------------------------------------------

/// A prelude in the grammar of classes on types: `Natural` and `Equal` are of class
/// `ghost`, `Box` has the class of what it holds, `Heap` is a token.
const CLASSES: &str = "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
     public Equal = type (T: Type = _, left: T, right: T) { public Reflexivity: Self(left, left) };\n\
     public Box = type (T: Type) { public Box(value: T) };\n\
     public external Heap: linear Type;\n\
     public external Region: ghost Type;\n";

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
    let out = classes(
        "external f: function (T: Type, x: T, n: Natural, h: Heap, k: u64, g: ghost u64) -> u64;\n",
    );
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(
        out.roles,
        "f(T implicit, x named, n implicit, h named, k named, g implicit)\n"
    );
}

#[test]
fn an_erased_function_takes_its_binders_by_position_but_the_ones_with_a_default() {
    let out = classes(
        "external sym: function (a: Natural = _, b: Natural = _, e: a == b) -> b == a;\n",
    );
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(out.roles, "sym(a implicit, b implicit, e positional)\n");
}

#[test]
fn a_binder_under_a_defined_function_is_positional() {
    let out = classes(
        "Id = function (n: Natural) -> Natural { n };\n\
         external g: function (m: Natural = _, n: Natural, p: Id(n) == m) -> m == m;\n",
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
    let out = classes("external h: ghost function (x: u64) -> u64;\n");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(out.roles, "h(x positional)\n");
    assert!(out.dump.starts_with("external h : "), "{}", out.dump);
}

#[test]
fn a_key_is_left_out_by_a_runtime_callee() {
    let out = classes("external f: function (n: constant u64, x: u64) -> u64;\n");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(out.roles, "f(n implicit, x named)\n");
    assert!(out.dump.contains("n: constant u64"), "{}", out.dump);
}

#[test]
fn a_function_type_written_as_a_parameter_has_roles_of_its_own() {
    let text =
        "external fold: function (f: function (accessible: u64, n: Natural) -> u64) -> u64;\n";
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
    // Of an erased callee a binder with a default is implicit: `g` returns a
    // `ghost` type (`lang.md` 2.3).
    let out = classes(
        "external f: function (n: Natural = .Zero, x: u64) -> u64;\n\
         external g: function (n: Natural = .Zero) -> Natural;\n",
    );
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(out.roles, "f(n defaulted, x named)\ng(n implicit)\n");
    assert!(out.dump.contains("n: Natural = Zero"), "{}", out.dump);
}

#[test]
fn a_default_is_inferred_and_not_checked_against_the_binder() {
    // The binder's type mentions `id`, which each call gives, so the default
    // is checked at the call, at its instance.
    let out = classes(
        "external heap: Region;\n\
         external Pool: function (id: Region) -> ghost Type;\n\
         external malloc: Pool(heap);\n\
         external f: function (id: Region = _, p: Pool(id) = malloc) -> Natural;\n",
    );
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert!(
        out.roles.ends_with("f(id implicit, p implicit)\n"),
        "{}",
        out.roles
    );
}

#[test]
fn a_default_on_a_binder_a_call_writes_is_an_error() {
    let out = classes("external f: function (x: u64 = 3) -> u64;\n");
    assert_eq!(out.codes(), vec!["LUS2022"]);
    assert_eq!(
        out.errors.first().map(|(_, message)| message.as_str()),
        Some("`u64` runs; a value that runs is written at the call")
    );
}

#[test]
fn a_tuple_type_is_a_callee_by_its_class() {
    let text = "external t: function (p: (a: u64, n: Natural)) -> u64;\n\
                external z: function (p: ghost (a: u64, b: u64)) -> Natural;\n";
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
        "external f: function (h: linear Heap) -> Natural;\n",
        "external f: function (x: free u64) -> Natural;\n",
        "external f: function (h: free Heap) -> Natural;\n",
        "external f: function (n: linear Natural) -> Natural;\n",
        "external f: function (b: Box(ghost u64)) -> Natural;\n",
        "external f: function (x: u64) -> ghost u64;\n",
        "external f: linear function (x: u64) -> u64;\n",
        "external f: free function (x: u64) -> u64;\n",
        "external f: function (n: ghost constant u64) -> Natural;\n",
        "external f: function (p: free (a: u64, b: u64)) -> Natural;\n",
        "external f: function (p: linear (a: u64, b: u64)) -> Natural;\n",
    ] {
        assert_eq!(code_of(text), Some("LUS2018".to_string()), "{text}");
    }
}

#[test]
fn a_mark_that_fits_its_type_is_the_binders() {
    let out = classes(
        "external f: function (x: linear u64, y: ghost Heap, T: free Type, z: linear T) -> Natural;\n",
    );
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    // `x` is declared used once, so the function runs (`lang.md` 1.2): its
    // binders in the program are named, and one any call leaves out is
    // implicit.
    assert_eq!(out.roles, "f(x named, y implicit, T implicit, z named)\n");
    assert!(out.dump.contains("x: linear u64"), "{}", out.dump);
}

#[test]
fn a_declaration_writes_the_class_of_what_it_declares() {
    assert_eq!(code_of("external X: Type;\n"), Some("LUS2017".to_string()));
    assert_eq!(
        code_of("external F: function (T: Type) -> Type;\n"),
        Some("LUS2017".to_string())
    );
    assert_eq!(
        code_of("external F: function (T: Type) -> ghost Type;\n"),
        None
    );
    assert_eq!(code_of("external X: free Type;\n"), None);
}

#[test]
fn a_declared_value_is_read_by_the_class_of_its_type() {
    let out = classes("external r: Region;\n");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert_eq!(out.dump, "external r : Region\n");
    assert_eq!(code_of("external h: Heap;\n"), Some("LUS2031".to_string()));
    // A declared value in the program is an address (`lang.md` 2.2).
    assert_eq!(code_of("external k: u64;\n"), Some("LUS2031".to_string()));
}

#[test]
fn a_class_argument_is_checked_at_the_call() {
    let text = "external F: function (T: free Type) -> ghost Type;\n\
                external G: function (T: ghost Type) -> ghost Type;\n";
    for (call, code) in [
        ("F(u64)", None),
        ("F(Heap)", Some("LUS2019")),
        ("F(Natural)", Some("LUS2019")),
        ("G(Natural)", None),
        ("G(u64)", Some("LUS2019")),
    ] {
        let source = format!("{text}x: ghost Type = {call};\n");
        assert_eq!(code_of(&source).as_deref(), code, "{call}");
    }
}

#[test]
fn a_binder_under_a_declared_function_is_positional() {
    // `x` and `y` have no default, so a call writes them by position
    // (`lang.md` 2.3), under `natural(x)`, under a function declared ahead
    // of its body and under a `ghost function` alike.
    let out = classes(
        "external natural: function (x: u64) -> Natural;\n\
         g: function (n: Natural) -> Natural;\n\
         external h: ghost function (n: Natural) -> Natural;\n\
         external f: function (x: u64, y: u64, e: natural(x) == natural(y)) -> Natural;\n\
         external k: function (x: Natural, y: Natural, e: g(x) == g(y)) -> Natural;\n\
         external m: function (x: Natural, y: Natural, e: h(x) == h(y)) -> Natural;\n\
         g = function (n: Natural) -> Natural { n };\n",
    );
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    for line in [
        "f(x positional, y positional, e positional)\n",
        "k(x positional, y positional, e positional)\n",
        "m(x positional, y positional, e positional)\n",
    ] {
        assert!(out.roles.contains(line), "{line}{}", out.roles);
    }
}

#[test]
fn a_binder_a_declared_former_takes_is_implicit_by_its_default() {
    let out = classes(
        "external F: function (n: Natural) -> ghost Type;\n\
         external f: function (a: Natural = _, e: F(a)) -> Natural;\n",
    );
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert!(
        out.roles.contains("f(a implicit, e positional)\n"),
        "{}",
        out.roles
    );
}

/// The roles of the binders of each function type written as a field of a
/// constructor of `main.lus`, in the order of the constructors and fields.
fn field_roles(text: &str) -> Vec<Vec<Role>> {
    let session = elab_lib::session(&[("lib/prelude.lus", CLASSES), ("main.lus", text)]);
    let run = top::elaborate(&session);
    assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
    let ctx = run.ctx();
    let Some(module) = session.module_by_name("main") else {
        panic!("no main module");
    };
    let mut found = Vec::new();
    for declared in run.declared().iter().filter(|one| one.module == module) {
        for index in declared.type_cons.0..declared.type_cons.1 {
            let Some(decl) = ctx.cx().signature().type_con(TypeConId::new(index)) else {
                continue;
            };
            for ctor in &decl.ctors {
                let Some(fields) = ctx
                    .cx()
                    .signature()
                    .ctor(*ctor)
                    .and_then(|one| ctx.cx().store().telescope(one.fields))
                else {
                    continue;
                };
                for field in fields {
                    if let Some(Term::Pi(inner, _, _)) = ctx.cx().store().term(field.ty)
                        && let Some(binders) = ctx.cx().store().telescope(inner)
                    {
                        found.push(binders.iter().map(|one| one.role).collect());
                    }
                }
            }
        }
    }
    found
}

#[test]
fn a_function_type_in_a_field_reads_the_class_of_its_own_type() {
    // `Self` has the class the type declares, or its structural class with
    // the recursive occurrence at `ghost` (`lang.md` 2.4): `A` is `ghost`, so its
    // function field is an erased callee, and `B` is `free` by its `u64`.
    assert_eq!(
        field_roles("A = type { A(f: function (x: u64) -> Self) };\n"),
        vec![vec![Role::Positional]]
    );
    assert_eq!(
        field_roles("B = type { B(n: u64, f: function (x: u64) -> Self) };\n"),
        vec![vec![Role::Named]]
    );
    assert_eq!(
        field_roles(
            "Acc = ghost type (T: Type = _, less: function (small: T, big: T) -> ghost Type, x: T) {\n\
             \x20   Acc(below: function (y: T = _, smaller: less(y, x)) -> Self(less, y))\n\
             };\n"
        ),
        vec![vec![Role::Implicit, Role::Positional]]
    );
    // A binder whose type is `Self` is read at that class too.
    assert_eq!(
        field_roles("C = ghost type { C(f: function (c: Self, x: u64) -> u64) };\n"),
        vec![vec![Role::Implicit, Role::Named]]
    );
}

#[test]
fn a_type_is_checked_by_class_wherever_a_sort_with_a_class_is_expected() {
    for (text, code) in [
        // A binding of a block.
        (
            "f = function (t: u64) -> u64 { X: ghost Type = Heap; t };\n",
            Some("LUS2019"),
        ),
        (
            "f = function (t: u64) -> u64 { X: ghost Type = Natural; t };\n",
            None,
        ),
        // A definition of the top level.
        ("X: free Type = Heap;\n", Some("LUS2019")),
        ("X: linear Type = u64;\n", None),
        // The body of a function against its result.
        (
            "F = function (n: u64) -> free Type { Heap };\n",
            Some("LUS2019"),
        ),
        (
            "G = function (T: Type) -> ghost Type { T };\n",
            Some("LUS2019"),
        ),
        ("H = function (T: Type) -> linear Type { T };\n", None),
        ("K = function (T: Type) -> Type { T };\n", None),
        // The field of a constructor.
        (
            "R = type { R(T: free Type) };\nr: R = .R(Heap);\n",
            Some("LUS2019"),
        ),
        ("R = type { R(T: free Type) };\nr: R = .R(u64);\n", None),
        // The body of a lambda against its expected result.
        (
            "rel = function (less: function (a: u64, b: u64) -> ghost Type, t: u64) -> u64 { t };\n\
             f = function (t: u64) -> u64 { rel(t, less = function (a, b) { Heap }) };\n",
            Some("LUS2019"),
        ),
    ] {
        assert_eq!(code_of(text).as_deref(), code, "{text}");
    }
}

#[test]
fn a_mark_on_a_binding_is_the_bindings() {
    let out = classes("f = function (x: u64) -> u64 { y: ghost u64 = x; z: linear u64 = x; z };\n");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert!(out.dump.contains("y: ghost u64 = x"), "{}", out.dump);
    assert!(out.dump.contains("z: linear u64 = x"), "{}", out.dump);
    for (text, code) in [
        (
            "f = function (x: u64) -> u64 { y: free u64 = x; x };\n",
            "LUS2018",
        ),
        (
            "f = function (x: u64) -> u64 { n: linear Natural = .Zero; x };\n",
            "LUS2018",
        ),
        (
            "f = function (x: u64) -> u64 { p: linear (a: u64, b: u64) = (a = x, b = x); x };\n",
            "LUS2018",
        ),
        ("k: free u64 = 3;\n", "LUS2018"),
        // A top-level value used once would be a fresh one at each mention.
        ("k: linear u64 = 3;\n", "LUS2031"),
    ] {
        assert_eq!(code_of(text).as_deref(), Some(code), "{text}");
    }
}

#[test]
fn a_default_on_a_binder_a_call_writes_is_that_error_before_its_type() {
    // `3` does not fit `T`, but the binder runs, and a default there is the
    // first error (`lang.md` 2.3).
    assert_eq!(
        code_of("external f: function (T: Type, x: T = 3) -> u64;\n").as_deref(),
        Some("LUS2022")
    );
    assert_eq!(
        code_of("R = type (T: Type) { R(x: T = 3) };\n").as_deref(),
        Some("LUS2022")
    );
}

#[test]
fn a_type_declared_ahead_names_itself() {
    // The global being defined is the recursive occurrence, not a `linear Type`
    // of its own.
    assert_eq!(
        code_of("T: linear Type;\nT = free type { A(x: Box(T)) };\n"),
        None
    );
    // And it is read at its structural class: `U` is `ghost`, which `linear Type`
    // does not hold.
    assert_eq!(
        code_of("U: linear Type;\nU = type { B(f: function (x: u64) -> U) };\n").as_deref(),
        Some("LUS2019")
    );
}

// ---- calls on the roles of the callee -----------------------------------------

/// Functions whose calls the tests below write, over [`WRITTEN`].
const CALLEES: &str = "public f = function (a: u64, b: u64) -> u64 { a };\n\
     public h = function (T: Type, a: T) -> T { a };\n\
     public k = function (T: Type, n: u64) -> u64 { n };\n\
     public e = function (a: Natural = _, b: Natural) -> a == a { .Reflexivity };\n";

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
    let out = called("public g = function (a: u64, x: u64) -> u64 { f(a, b = x) };\n");
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
}

#[test]
fn a_named_binder_left_out_is_missing() {
    let (code, message) = one_error(&called(
        "public g = function (x: u64) -> u64 { f(a = x) };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("missing `b = ...`"), "{message}");
}

#[test]
fn a_name_given_its_own_variable_is_written_as_the_name() {
    let (code, message) = one_error(&called(
        "public g = function (a: u64, b: u64) -> u64 { f(a = a, b) };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("write `a`"), "{message}");
}

#[test]
fn named_entries_come_in_the_order_of_the_declaration() {
    let (code, message) = one_error(&called(
        "public g = function (a: u64, b: u64) -> u64 { f(b, a) };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("`a` comes before `b`"), "{message}");
}

#[test]
fn a_runtime_callee_takes_no_entry_by_position() {
    let (code, message) = one_error(&called(
        "public g = function (x: u64) -> u64 { f(x, b = x) };\n",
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
        "public g = function (x: u64) -> u64 { h(T = u64, a = x) };\n",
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
        "public g = function (x: u64) -> u64 { h(a = x, T = _) };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("leave it out"), "{message}");
}

#[test]
fn a_hole_for_a_named_entry_shows_the_value_to_write() {
    let (code, _) = one_error(&called(
        "public g = function (x: u64) -> u64 { f(a = _, b = x) };\n",
    ));
    assert_eq!(code, "LUS2021");
}

/// A value given to a binder held at `ghost` stands in an erased position, and
/// so does each argument inside it: a `_` there is a hole, which the
/// equation after it decides (`lang.md` 1.3 rule 6, 2.3). The same `_` in a
/// value that runs is LUS2021.
#[test]
fn a_hole_inside_the_value_of_an_erased_binder_is_a_hole() {
    let pair = "public Pair = type { public Pair(a: u64, b: u64) };\n\
         public f = function (x: u64, v: ghost Pair, same: v == .Pair(a = one, b = one)) -> u64 { x };\n";
    let out = written(&format!(
        "{pair}public g = function (n: u64) -> u64 {{ f(x = n, v = .Pair(a = _, b = one), same = .Reflexivity) }};\n"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    let out = written(&format!(
        "{pair}public h = function (n: u64) -> Pair {{ .Pair(a = _, b = n) }};\n"
    ));
    assert_eq!(out.codes(), vec!["LUS2021"], "{:?}", out.messages());
}

#[test]
fn a_name_that_is_no_binder_lists_the_binders() {
    let out = called("public g = function (x: u64) -> u64 { f(a = x, c = x) };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("binders"), vec!["a", "b"]);
}

#[test]
fn an_erased_callee_takes_its_positional_binders_by_position() {
    let out = called("public g = function (m: Natural) -> m == m { e(m) };\n");
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    let (code, message) = one_error(&called(
        "public g = function (m: Natural) -> m == m { e(b = m) };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(
        message.contains("takes its arguments by position"),
        "{message}"
    );
}

#[test]
fn a_constructor_with_every_entry_left_out_is_written_bare() {
    let (code, message) = one_error(&written("public r: one == one = .Reflexivity();\n"));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("write `.Reflexivity`"), "{message}");
}

#[test]
fn an_implicit_binder_nothing_fixes_names_the_binder() {
    let (code, message) = one_error(&called("public g: u64 = k(n = one);\n"));
    assert_eq!(code, "LUS2002");
    assert!(
        message.contains("cannot infer `T`; write `T = ...`"),
        "{message}"
    );
}

#[test]
fn a_default_is_put_in_and_checked_at_the_call() {
    let fits = called(
        "public d = function (n: u64, m: Natural = .Zero) -> u64 { n };\n\
         public g: u64 = constant d(n = one);\n",
    );
    assert_eq!(fits.codes(), Vec::<String>::new(), "{:?}", fits.messages());
    let (code, message) = one_error(&called(
        "public d = function (T: Type, x: ghost T = one) -> Unit { .Unit };\n\
         public g: Unit = d(T = Natural);\n",
    ));
    assert_eq!(code, "LUS2022");
    assert!(message.contains("the default of `x`"), "{message}");
}

#[test]
fn a_loop_names_its_runtime_states_and_finds_its_erased_ones() {
    let out = written(
        "public g = function (n: u64) -> u64 {\n\
         \x20   loop (i: u64 = n, m: Natural = .Zero) unbounded { self(i, m = m) }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    let (code, message) = one_error(&written(
        "public g = function (n: u64) -> u64 {\n\
         \x20   loop (i: u64 = n) unbounded { self(i = i) }\n\
         };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("write `i`"), "{message}");
    let (code, message) = one_error(&written(
        "public g = function (n: u64) -> u64 {\n\
         \x20   loop (i: u64 = n, m: Natural = .Zero) unbounded { self(i, m) }\n\
         };\n",
    ));
    assert_eq!(code, "LUS2020");
    assert!(message.contains("`m` is erased"), "{message}");
}

#[test]
fn a_many_mark_on_a_state_is_an_error() {
    let (code, _) = one_error(&written(
        "public g = function (n: u64) -> u64 {\n\
         \x20   loop (i: free u64 = n) unbounded { self(i) }\n\
         };\n",
    ));
    assert_eq!(code, "LUS2018");
}
