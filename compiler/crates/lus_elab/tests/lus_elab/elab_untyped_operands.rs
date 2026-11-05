//! An operand with no type of its own takes the type of the other
//! (`lang.md` 2.12): a literal, and a `match` or a block whose value is a
//! literal in some branch, on either side of the operator. Where neither
//! operand has a type, what is expected of the operator gives it.
//!
//! Each accepted program runs through the elaborator, the passes over the
//! core and the kernel.

use crate::std_lib;
use std_lib::run;

fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A body that is one operator on `a` and `x`, both `u64`.
fn body(expr: &str) -> String {
    format!("public f = function (a: u64, x: u64) -> u64 {{\n    {expr}\n}};\n")
}

#[test]
fn a_match_of_literals_takes_the_type_of_the_other_operand() {
    accepted(&body(
        "y = match a == 1 { .Yes { 0 } .No { 1 } } == x;\n    a",
    ));
    accepted(&body(
        "y = x < match a == 1 { .Yes { 0 } .No { 1 } };\n    a",
    ));
    accepted(&body(
        "y = match a == 1 { .Yes { 0 } .No { 1 } } < x;\n    a",
    ));
}

/// A `match` with a literal in one branch only is checked against the type
/// of the other operand too, whichever branch comes first.
#[test]
fn a_match_with_one_literal_branch_takes_the_type_of_the_other_operand() {
    accepted(&body(
        "y = match a == 1 { .Yes { 0 } .No { x } } == x;\n    a",
    ));
    accepted(&body(
        "y = match a == 1 { .Yes { x } .No { 0 } } % 3;\n    y",
    ));
}

/// Two operands with no type of their own take the type expected of the
/// operator: the result of the body, or the declared type of the binding.
#[test]
fn two_operands_with_no_type_take_the_type_expected_of_the_operator() {
    accepted(&body("match a == 1 { .Yes { 0 } .No { 1 } } % 3"));
    accepted(&body(
        "y: u64 = match a == 1 { .Yes { 0 } .No { 1 } } % 3;\n    y",
    ));
}

/// With nothing expected, two operands with no type of their own have none,
/// and the error says so.
#[test]
fn two_operands_with_no_type_and_nothing_expected_are_refused() {
    let out = run(&body(
        "y = match a == 1 { .Yes { 0 } .No { 1 } } % 3;\n    a",
    ));
    assert_eq!(out.codes, vec!["LUS2002"], "{}", out.text);
}
