//! The rows of a `match` (`lang.md` 2.6): nested patterns, or-patterns and
//! a row that tests inside a field before rows that take the same
//! constructor. Each program runs through the elaborator, the passes over the
//! core and the kernel.
//!
//! A row reached on two paths shares one body: each leaf holds a copy, and
//! `CheckInfo::joins` lists the copies for the backend, `2x1` for two
//! copies of a body that binds one name.

use crate::std_lib;
use std_lib::{Out, run};

/// A program no pass and no check of the kernel refuses.
fn accepted(text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    out
}

/// A program refused with exactly these codes.
fn refused(text: &str, codes: &[&str]) -> Out {
    let out = run(text);
    assert_eq!(out.codes, codes, "{}", out.text);
    out
}

/// The rows of `name` reached on two paths, each as copies x names.
fn joins<'a>(out: &'a Out, name: &str) -> Vec<&'a str> {
    out.joins
        .iter()
        .find(|(found, _)| found == name)
        .map_or_else(Vec::new, |(_, rows)| {
            rows.iter().map(String::as_str).collect()
        })
}

#[test]
fn an_or_pattern_shares_one_body() {
    let out = accepted(&lus_testkit::program!("an_or_pattern_shares_one_body"));
    // `.Circle(radius = r) | .Square(side = r)` is two leaves of one body
    // that binds `r`; the `_` after `.Successor(.Successor(k))` is two leaves
    // of one body that binds nothing.
    assert_eq!(joins(&out, "size"), ["2x1"], "{}", out.dump);
    assert_eq!(joins(&out, "pred2"), ["2x0"], "{}", out.dump);
}

#[test]
fn rows_of_tuples_test_their_fields_in_order() {
    let out = accepted(&lus_testkit::program!(
        "rows_of_tuples_test_their_fields_in_order"
    ));
    assert_eq!(joins(&out, "both"), ["2x1"], "{}", out.dump);
}

#[test]
fn an_or_pattern_on_an_indexed_type() {
    accepted(&lus_testkit::program!("an_or_pattern_on_an_indexed_type"));
}

#[test]
fn an_or_pattern_in_a_binding_shares_the_rest_of_the_block() {
    let out = accepted(&lus_testkit::program!(
        "an_or_pattern_in_a_binding_shares_the_rest_of_the_block"
    ));
    assert_eq!(joins(&out, "f"), ["2x1"], "{}", out.dump);
}

#[test]
fn a_shared_body_changes_a_local() {
    accepted(&lus_testkit::program!("a_shared_body_changes_a_local"));
}

#[test]
fn a_shared_body_uses_a_linear_field_once_on_each_path() {
    accepted(&lus_testkit::program!(
        "a_shared_body_uses_a_linear_field_once_on_each_path"
    ));
}

#[test]
fn a_shared_body_that_leaves_a_linear_field_is_refused() {
    refused(
        &lus_testkit::program!("a_shared_body_that_leaves_a_linear_field_is_refused"),
        &["LUS4001"],
    );
}

#[test]
fn a_row_the_rows_before_it_cover_is_never_taken() {
    let out = refused(
        &lus_testkit::program!("a_row_the_rows_before_it_cover_is_never_taken"),
        &["LUS2003"],
    );
    assert!(
        out.text
            .contains("the branches before it take every value `_` matches"),
        "{}",
        out.text
    );
}

#[test]
fn a_value_no_row_takes_is_shown_as_a_pattern() {
    let out = refused(
        &lus_testkit::program!("a_value_no_row_takes_is_shown_as_a_pattern"),
        &["LUS2014"],
    );
    assert!(
        out.text
            .contains("`(.None, .None)` fits here and has no branch"),
        "{}",
        out.text
    );
}

#[test]
fn the_sides_of_an_or_pattern_bind_the_same_names() {
    let out = refused(
        &lus_testkit::program!("the_sides_of_an_or_pattern_bind_the_same_names"),
        &["LUS2056"],
    );
    assert!(
        out.text.contains("`y` is bound on one side of `|`"),
        "{}",
        out.text
    );
}

#[test]
fn a_name_of_a_shared_row_has_one_type() {
    let out = refused(
        &lus_testkit::program!("a_name_of_a_shared_row_has_one_type"),
        &["LUS2056"],
    );
    assert!(
        out.text
            .contains("`x` is a `u32` on one path and a `u64` on another"),
        "{}",
        out.text
    );
}

#[test]
fn a_shared_row_knows_the_scrutinee_is_no_earlier_closed_row() {
    let out = accepted(&lus_testkit::program!(
        "a_shared_row_knows_the_scrutinee_is_no_earlier_closed_row"
    ));
    // One hypothesis and no name: one `Let` around each copy.
    assert_eq!(joins(&out, "f"), ["2x1"], "{}", out.dump);
}

#[test]
fn a_shared_row_knows_nothing_of_a_value_no_row_before_it_names() {
    let out = run(&lus_testkit::program!(
        "a_shared_row_knows_nothing_of_a_value_no_row_before_it_names"
    ));
    assert_eq!(out.codes.len(), 1, "{}", out.text);
    assert!(out.codes[0].starts_with("LUS300"), "{}", out.text);
}
