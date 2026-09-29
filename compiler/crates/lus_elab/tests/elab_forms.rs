//! Tuple types, tuple values, field paths, lambdas, local functions, and the
//! prefixes, classes and roles of binders.

mod elab_lib;

use std::path::PathBuf;

use elab_lib::{Out, as_written, main};
use lus_core::ids::{Class, TypeConId};
use lus_core::term::{Role, Term};
use lus_elab::{dump, top};

/// Declared functions the tests of lambdas and local functions call. They
/// stand in the machine, beside `u64`.
const FORMS: &str = "pub extern id: function (T: * Type, x: T) -> T;\n\
     pub extern twice: function (a: u64, b: u64) -> u64;\n\
     pub extern apply: function (f: function (a: u64) -> u64, a: u64) -> u64;\n\
     pub extern lift: function (T: * Type, f: function (x: T) -> T, x: T) -> T;\n\
     pub extern pair: function (a: u64) -> (first: u64, second: u64);\n";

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
fn a_tuple_value_may_stand_where_a_dependent_field_needs_it() {
    let out = written("pub sized: (got: u64, same: Eq(got, one)) = (got = one, same = .Refl);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "sized : (got: u64, same: Eq(u64, got, one))\nsized = (one, Refl(u64, one))\n"
    );
}

#[test]
fn a_tuple_value_with_too_few_fields_is_an_error() {
    let out = written("pub bad: 0 (a: Nat, b: Nat, c: Nat) = (.Zero, .Zero);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a", "b", "c"]);
    assert_eq!(out.field("found"), vec!["2"]);
}

#[test]
fn a_value_in_braces_is_no_tuple_of_one() {
    // `lang.md` 2.1: a tuple of one field is written by name, and `{ e }` groups, so the
    // value is checked against the tuple type as it stands.
    let out = written("pub bad: (first: u64, second: u64) = { one };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn a_tuple_value_with_too_many_fields_is_an_error() {
    let out = written("pub bad: 0 (first: Nat, second: Nat) = (.Zero, .Zero, .Zero);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["first", "second"]);
    assert_eq!(out.field("found"), vec!["3"]);
}

#[test]
fn a_tuple_value_with_a_name_that_is_no_field_is_an_error() {
    let out =
        written("pub bad: (first: u64, second: u64) = (first = one, second = one, third = one);\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["third"]);
}

#[test]
fn a_tuple_value_against_a_type_of_another_kind_is_a_mismatch() {
    // The type is written and is no tuple type, so it is a mismatch and not
    // "cannot infer" when no expected type supplies the missing information.
    let out = written("pub bad: u64 = (first = one, second = one);\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["u64"]);
    assert_eq!(out.field("found"), vec!["a tuple"]);
}

#[test]
fn a_tuple_value_against_an_unknown_takes_its_type_from_nowhere() {
    let out = written("pub bad: _ = (first = one, second = one);\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple takes its type from where it is used"]
    );
}

#[test]
fn a_tuple_value_with_no_type_at_all_cannot_be_inferred() {
    let out = written("pub bad = (first = one, second = one);\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple takes its type from where it is used"]
    );
}

// ---- paths ------------------------------------------------------------------

#[test]
fn a_path_on_a_tuple_is_a_projection() {
    let out = written(
        "pub both: (first: u64, second: u64) = (first = one, second = one);\n\
         pub n: u64 = both.second;\n",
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
    // `sized.items` is a `Vec(Nat, sized.len)`, which follows the rule for
    // the type of a field under the projections before it (`lang.md` 2.10).
    let out = written(
        "pub extern sized: 0 (len: Nat, items: Vec(Nat, len));\n\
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
fn a_path_on_something_that_is_not_a_path_binds_it_first() {
    // The base of a `Proj` is always a path, so a call is bound by
    // a `Let` with no surface name first.
    let out = forms("pub f = function (a: u64) -> u64 { pair(a).first };\n");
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
    // `Nat` has `Zero` and `Succ`, so nothing is a field of it (`lang.md`
    // 2.10). `pred` is a field of `Succ` and not of the type.
    let out = written("extern n: Nat;\npub bad: Nat = n.pred;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("type"), vec!["Nat"]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
fn a_path_on_a_function_is_no_field() {
    let out = forms("pub bad: u64 = twice.first;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("type"), vec!["function (a: u64, b: u64) -> u64"]);
}

#[test]
fn a_field_that_is_not_there_offers_the_names_that_are() {
    let out = written(
        "pub both: (first: u64, second: u64) = (first = one, second = one);\n\
         pub bad: u64 = both.frist;\n",
    );
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("name"), vec!["frist"]);
    // The closest name comes first and the rest follow in declaration order.
    assert_eq!(out.field("fields"), vec!["first", "second"]);
}

#[test]
fn a_field_that_is_near_nothing_still_lists_every_field() {
    let out = written(
        "pub both: (first: u64, second: u64) = (first = one, second = one);\n\
         pub bad: u64 = both.whatever;\n",
    );
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), vec!["first", "second"]);
}

// ---- lambdas ----------------------------------------------------------------

#[test]
fn a_lambda_takes_the_types_of_its_parameters_from_the_expected_type() {
    let out = forms("pub f: function (a: u64) -> u64 = function (a) { a };\n");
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
    let out = forms("pub f: function (a: u64, b: u64) -> u64 = function (x, y) { y };\n");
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
    let out = forms("pub f: function (a: u64, b: u64) -> u64 = function (_, y) { y };\n");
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
    let out = forms("pub f: function (T: * Type, x: T) -> T = function (x) { x };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    // `T` is implicit and the lambda does not name it, so it is bound with the
    // name of the type (lang.md 2.3).
    assert_eq!(
        out.dump,
        "f : function (T: * Type, x: T) -> T\n\
         roles f(T implicit, x named)\n\
         f = function (T: * Type, x: T) { x; }\n"
    );
}

#[test]
fn a_lambda_binds_an_implicit_parameter_by_name() {
    let out =
        forms("pub f: function (T: * Type, x: T) -> T = function (y, T = U) { z: U = y; z };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : function (T: * Type, x: T) -> T\n\
         roles f(T implicit, x named)\n\
         f = function (T: * Type, x: T) { { z: T = x; z; }; }\n"
    );
}

#[test]
fn a_lambda_given_to_a_function_that_takes_a_function_is_checked_against_it() {
    let out = forms(
        "pub g = function (a: u64) -> u64 { apply(f = function (a) { twice(a, b = a) }, a) };\n",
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
    let out = forms("pub g = function (x: u64) -> u64 { lift(f = function (x) { x }, x) };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "g : function (x: u64) -> u64\n\
         roles g(x named)\n\
         g = function (x: u64) { lift(u64, function (x'1: u64) { x'1; }, x); }\n"
    );
}

#[test]
fn a_lambda_with_too_few_parameters_is_an_error() {
    let out = forms("pub bad: function (a: u64, b: u64) -> u64 = function (a) { a };\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a", "b"]);
    assert_eq!(out.field("found"), vec!["1"]);
}

#[test]
fn a_lambda_with_too_many_parameters_is_an_error() {
    let out = forms("pub bad: function (a: u64) -> u64 = function (a, b) { a };\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a"]);
    assert_eq!(out.field("found"), vec!["2"]);
}

#[test]
fn a_lambda_that_names_something_that_is_no_implicit_parameter_is_an_error() {
    let out = forms("pub bad: function (T: * Type, x: T) -> T = function (x, U = V) { x };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["U"]);
    assert_eq!(out.field("binders"), vec!["T"]);
    // A binder the list takes by its place is never bound by name.
    let out = forms("pub bad: function (T: * Type, x: T) -> T = function (x = y) { y };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["x"]);
}

#[test]
fn a_lambda_that_names_one_implicit_parameter_twice_is_an_error() {
    let out =
        forms("pub bad: function (T: * Type, x: T) -> T = function (x, T = U, T = W) { x };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["T"]);
}

#[test]
fn the_name_of_a_parameter_is_read_before_the_count_of_the_plain_ones() {
    // LUS2009 comes before LUS2008.
    let out = forms("pub bad: function (a: u64) -> u64 = function (a, b, U = W) { a };\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
}

#[test]
fn a_lambda_against_an_unknown_takes_its_type_from_nowhere() {
    // The expected type is a metavariable that nothing has fixed, so there is
    // no telescope to match the parameters to. Nothing fixes it here: the
    // declared type is a hole, and the result type of the call is the
    // implicit parameter itself.
    let out = forms("pub bad: _ = id(x = function (x) { x });\n");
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
    let out = forms("pub g = function (y: u64) -> u64 { id(x = function (x) { x }) };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["u64"]);
    assert_eq!(out.field("found"), vec!["a function"]);
}

#[test]
fn a_lambda_with_no_expected_type_at_all_takes_its_type_from_nowhere() {
    let out = forms("pub bad = function (x) { x };\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
}

#[test]
fn a_parameter_that_is_a_pattern_opens_the_body_with_the_pattern_binding() {
    let out = forms(
        "pub f: function (p: (first: u64, second: u64)) -> u64\n\
         \x20   = function ((first = a, second = b)) { a };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- local functions --------------------------------------------------------

#[test]
fn a_function_with_a_label_inside_a_definition_is_a_fix() {
    let out = forms(
        "pub g = function (a: u64) -> u64 {\n\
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
        "pub outer = function (T: * Type, a: T) -> T {\n\
         \x20   inner = function (a: T) -> T { a };\n\
         \x20   inner(a)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_local_function_may_be_called_where_it_is_written() {
    let out = forms(
        "pub g = function (a: u64) -> u64 {\n\
         \x20   f = function (a: u64) -> u64 { a };\n\
         \x20   f(a)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(out.dump.contains("f(a)"), "{}", out.dump);
}

#[test]
fn a_local_function_that_is_not_unbounded_is_transparent() {
    // The declared type of `w` mentions a call of the local function, and it
    // only fits `empty` if that call unfolds. A `function` is never
    // `unbounded`, so the `Fix` is transparent (`lang.md` 2.8).
    let out = forms(
        "pub extern k: Nat;\n\
         pub extern empty: Vec(Nat, k);\n\
         pub v: Vec(Nat, k) = {\n\
         \x20   f = function (a: Nat) -> Nat { a };\n\
         \x20   w: Vec(Nat, f(k)) = empty;\n\
         \x20   w\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_local_function_may_stand_where_a_function_type_is_expected() {
    let out = forms(
        "pub g = function (x: u64) -> u64 {\n\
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
        "extern T: * Type;\n\
         pub g = function (x: u64) -> u64 {\n\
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
        "pub g = function (x: u64) -> u64 {\n\
         \x20   h = function h(h: u64) -> u64 { h(h = x) };\n\
         \x20   x\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn the_label_of_a_local_function_is_not_a_value_outside_it() {
    let out = forms(
        "pub g = function (x: u64) -> u64 {\n\
         \x20   f = function h(a: u64) -> u64 { h(a) };\n\
         \x20   h(a = x)\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS1004"]);
}

// ---- records ----------------------------------------------------------------

#[test]
fn a_path_on_a_value_of_a_type_with_one_constructor_is_a_projection() {
    let out = records("pub n: u64 = holder.count;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : u64\nn = holder.count\n");
}

#[test]
fn the_type_of_a_field_of_a_record_stands_on_the_fields_before_it() {
    let out = records("pub p: Fam(sized.len) = sized.proof;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "p : Fam(sized.len)\np = sized.proof\n");
}

#[test]
fn a_field_that_a_record_does_not_have_offers_the_ones_it_has() {
    let out = records("pub bad: u64 = holder.contents;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), vec!["content", "count"]);
}

#[test]
fn a_path_on_a_type_whose_constructor_refines_an_index_is_no_field() {
    // `Only: Self(.Zero)` refines the index of `Same`, so a path is not
    // allowed on it (`lang.md` 2.10): such a value is taken apart with a
    // binding.
    let out = records("pub bad: u64 = same.got;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
fn a_path_on_a_record_whose_constructor_is_not_visible_is_no_field() {
    // The constructor is not `pub`, and the path is written in another module
    // (`lang.md` 2.9 and 2.10).
    let out = records("pub bad: u64 = shut.inside;\n");
    assert_eq!(out.codes(), vec!["LUS2011"]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

// ---- the same input twice ---------------------------------------------------

#[test]
fn the_same_input_gives_the_same_text() {
    let text = "pub extern sized: 0 (len: Nat, items: Vec(Nat, len));\n\
                pub v: Vec(Nat, sized.len) = sized.items;\n\
                pub f: function (a: u64) -> u64 = function (a) { a };\n\
                pub g = function (a: u64) -> u64 { h = function h(a: u64) -> u64 { h(a) }; h(a) };\n\
                pub bad: Nat = sized.lens;\n";
    let first = forms(text);
    let second = forms(text);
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
fn the_dump_of_every_form_is_pinned() {
    let out = forms(
        "pub extern sized: 0 (len: Nat, items: Vec(Nat, len));\n\
         pub both: (first: u64, second: u64) = (first = one, second = one);\n\
         pub v: Vec(Nat, sized.len) = sized.items;\n\
         pub head = function (a: u64) -> u64 { pair(a).first };\n\
         pub f: function (T: * Type, x: T) -> T = function (x) { x };\n\
         pub g = function (a: u64) -> u64 { h = function h(a: u64) -> u64 { h(a) }; h(a) };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    lus_testkit::snapshot(&snapshot_path("forms"), &out.dump);
}

// ---- the fields of a tuple that a later field names -------------------------

#[test]
fn a_field_a_later_field_names_is_implicit() {
    // `len` is erased and a later field names it, so it is inferred from the
    // field that mentions it (`lang.md` 2.13).
    let out = written(
        "extern k: Nat;\n\
         extern empty: Vec(Nat, k);\n\
         pub sized: 0 (len: Nat, items: Vec(Nat, len), more: Nat) = (empty, k);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // And it is written by name after the positional fields when nothing
    // fixes it.
    let named = written(
        "extern k: Nat;\n\
         extern empty: Vec(Nat, k);\n\
         pub sized: 0 (len: Nat, items: Vec(Nat, len), more: Nat) = (empty, k, len = k);\n",
    );
    assert_eq!(named.codes(), Vec::<String>::new());
}

// ---- source-dependent forms -------------------------------------------------

#[test]
fn a_path_reaches_a_field_of_a_type_written_in_the_source() {
    let out = written(
        "pub Holder = type { Held(content: u64, count: u64) };\n\
         extern it: Holder;\n\
         pub n: u64 = it.count;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- a prelude with records in it -------------------------------------------

/// What [`records`] adds to the machine: four record types a path is asked
/// about. `Holder` has two fields, `Sized` has a second field that
/// mentions the first, `Same` has one constructor that refines an index, and
/// `Shut` has a constructor that is not exported.
const RECORDS: &str = "pub extern Fam: function (n: u64) -> 0 Type;\n\
     pub Holder = type { pub Held(content: u64, count: u64) };\n\
     pub Sized = type { pub Made(len: u64, proof: Fam(len)) };\n\
     pub Same = type (n: Nat) { pub Only(got: u64): Self(.Zero) };\n\
     pub Shut = type { Hidden(inside: u64) };\n\
     pub extern holder: Holder;\n\
     pub extern sized: Sized;\n\
     pub extern same: Same(.Zero);\n\
     pub extern shut: Shut;\n";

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
    let out = classes("extern f: function (n: Const u64, x: u64) -> u64;\n");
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
        "extern f: function (n: 0 Const u64) -> Nat;\n",
        "extern f: function (n: 1 Mut u64) -> Nat;\n",
        "extern f: function (p: * (a: u64, b: u64)) -> Nat;\n",
        "extern f: function (p: 1 (a: u64, b: u64)) -> Nat;\n",
    ] {
        assert_eq!(code_of(text), Some("LUS2018".to_string()), "{text}");
    }
}

#[test]
#[ignore = "waits for lends that name their cell (lang.md 4.6)"]
fn a_writer_of_a_constant_is_an_error() {
    // Nothing computed is a cell that runtime code writes (`lang.md` 2.15).
    assert_eq!(
        code_of("extern f: function (n: Mut Const u64) -> Nat;\n"),
        Some("LUS4015".to_string())
    );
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
        // Bare `Type` holds every type, so only the pointer's rule is read.
        let source = format!("extern heap: Region;\nx: Type = {ty};\n");
        let out = classes_with(&[("lib/memory.lus", MEMORY)], &source);
        assert_eq!(out.codes().first().map(String::as_str), code, "{ty}");
    }
}

#[test]
fn a_static_pointer_is_known_through_an_alias() {
    for text in [
        "Ptr = std.memory.Ptr;\nx: Type = Ptr(Heap, std.memory.static);\n",
        "memory = std.memory;\nx: Type = memory.Ptr(Heap, memory.static);\n",
        "memory = std.memory;\nPtr = memory.Ptr;\n\
         extern f: function (p: 0 Ptr(Heap, memory.static)) -> Nat;\n",
    ] {
        let out = classes_with(&[("lib/memory.lus", MEMORY)], text);
        assert_eq!(out.codes(), vec!["LUS2019"], "{text}");
    }
}

#[test]
fn a_declared_function_that_gives_a_value_is_no_former() {
    // `nat(x)` is a call of a function: unification does not see through
    // it, so `x` and `y` are written (`lang.md` 2.3). So for a function
    // declared ahead of its body and for a `0 function`.
    let out = classes(
        "extern nat: function (x: u64) -> Nat;\n\
         g: function (n: Nat) -> Nat;\n\
         extern h: 0 function (n: Nat) -> Nat;\n\
         extern f: function (x: u64, y: u64, e: Eq(nat(x), nat(y))) -> Nat;\n\
         extern k: function (x: Nat, y: Nat, e: Eq(g(x), g(y))) -> Nat;\n\
         extern m: function (x: Nat, y: Nat, e: Eq(h(x), h(y))) -> Nat;\n\
         g = function (n: Nat) -> Nat { n };\n",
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
fn a_declared_former_is_seen_through() {
    let out = classes(
        "extern F: function (n: Nat) -> 0 Type;\n\
         extern f: function (a: Nat, e: F(a)) -> Nat;\n",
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
    // the recursive occurrence at `0` (`lang.md` 2.4): `A` is `0`, so its
    // function field is an erased callee, and `B` is `*` by its `u64`.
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
            "Acc = 0 type (T: Type, less: function (small: T, big: T) -> 0 Type, x: T) {\n\
             \x20   Acc(below: function (y: T, smaller: less(y, x)) -> Self(less, y))\n\
             };\n"
        ),
        vec![vec![Role::Implicit, Role::Positional]]
    );
    // A binder whose type is `Self` is read at that class too.
    assert_eq!(
        field_roles("C = 0 type { C(f: function (c: Self, x: u64) -> u64) };\n"),
        vec![vec![Role::Implicit, Role::Named]]
    );
}

#[test]
fn a_key_on_a_type_is_read_at_each_instance_of_a_former() {
    let source = "extern heap: Region;\n\
                  Two = type (A: 1 Type, B: 1 Type) { Two(a: Box(A), b: Box(B)) };\n\
                  extern f: function (r: Const Two(u64, std.memory.Ptr(u64, heap))) -> Nat;\n";
    let out = classes_with(&[("lib/memory.lus", MEMORY)], source);
    assert_eq!(out.codes(), vec!["LUS2018"]);
    let fine = "Two = type (A: 1 Type, B: 1 Type) { Two(a: Box(A), b: Box(B)) };\n\
                extern f: function (r: Const Two(u64, u64)) -> Nat;\n";
    assert_eq!(code_of(fine), None);
}

#[test]
fn a_type_is_checked_by_class_wherever_a_sort_with_a_class_is_expected() {
    for (text, code) in [
        // A binding of a block.
        (
            "f = function (t: u64) -> u64 { X: 0 Type = Heap; t };\n",
            Some("LUS2019"),
        ),
        (
            "f = function (t: u64) -> u64 { X: 0 Type = Nat; t };\n",
            None,
        ),
        // A definition of the top level.
        ("X: * Type = Heap;\n", Some("LUS2019")),
        ("X: 1 Type = u64;\n", None),
        // The body of a function against its result.
        (
            "F = function (n: u64) -> * Type { Heap };\n",
            Some("LUS2019"),
        ),
        ("G = function (T: Type) -> 0 Type { T };\n", Some("LUS2019")),
        ("H = function (T: Type) -> 1 Type { T };\n", None),
        ("K = function (T: Type) -> Type { T };\n", None),
        // The field of a constructor.
        (
            "R = type { R(T: * Type) };\nr: R = .R(Heap);\n",
            Some("LUS2019"),
        ),
        ("R = type { R(T: * Type) };\nr: R = .R(u64);\n", None),
        // The body of a lambda against its expected result.
        (
            "rel = function (less: function (a: u64, b: u64) -> 0 Type, t: u64) -> u64 { t };\n\
             f = function (t: u64) -> u64 { rel(t, less = function (a, b) { Heap }) };\n",
            Some("LUS2019"),
        ),
    ] {
        assert_eq!(code_of(text).as_deref(), code, "{text}");
    }
}

#[test]
fn a_one_before_a_ref_counts_it_once() {
    // `1 Ref T` is allowed as `1 u64` is; a lend itself is not read yet, so
    // what comes back is no refusal of the mark.
    let code = code_of("extern f: function (n: 1 Ref u64) -> Nat;\n");
    assert_ne!(code.as_deref(), Some("LUS2018"));
}

#[test]
fn a_mark_on_a_binding_is_the_bindings() {
    let out = classes("f = function (x: u64) -> u64 { y: 0 u64 = x; z: 1 u64 = x; z };\n");
    assert!(out.errors.is_empty(), "{:?}", out.errors);
    assert!(out.dump.contains("y: 0 u64 = x"), "{}", out.dump);
    assert!(out.dump.contains("z: 1 u64 = x"), "{}", out.dump);
    for (text, code) in [
        (
            "f = function (x: u64) -> u64 { y: * u64 = x; x };\n",
            "LUS2018",
        ),
        (
            "f = function (x: u64) -> u64 { n: 1 Nat = .Zero; x };\n",
            "LUS2018",
        ),
        (
            "f = function (x: u64) -> u64 { p: 1 (a: u64, b: u64) = (a = x, b = x); x };\n",
            "LUS2018",
        ),
        ("k: * u64 = 3;\n", "LUS2018"),
        // A top-level value used once would be a fresh one at each mention.
        ("k: 1 u64 = 3;\n", "LUS2031"),
    ] {
        assert_eq!(code_of(text).as_deref(), Some(code), "{text}");
    }
}

#[test]
fn a_default_on_a_binder_a_call_writes_is_that_error_before_its_type() {
    // `3` does not fit `T`, but the binder runs, and a default there is the
    // first error (`lang.md` 2.3).
    assert_eq!(
        code_of("extern f: function (T: Type, x: T = 3) -> u64;\n").as_deref(),
        Some("LUS2022")
    );
    assert_eq!(
        code_of("R = type (T: Type) { R(x: T = 3) };\n").as_deref(),
        Some("LUS2022")
    );
}

#[test]
fn a_type_declared_ahead_names_itself() {
    // The global being defined is the recursive occurrence, not a `1 Type`
    // of its own.
    assert_eq!(code_of("T: 1 Type;\nT = * type { A(x: Box(T)) };\n"), None);
    // And it is read at its structural class: `U` is `0`, which `1 Type`
    // does not hold.
    assert_eq!(
        code_of("U: 1 Type;\nU = type { B(f: function (x: u64) -> U) };\n").as_deref(),
        Some("LUS2019")
    );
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
         pub g: u64 = const d(n = one);\n",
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
