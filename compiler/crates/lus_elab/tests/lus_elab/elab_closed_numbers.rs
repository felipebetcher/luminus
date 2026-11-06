//! Closed numbers compute in binary in both checkers (`lang.md` 2.11):
//! `natural_product`, `natural_total_quotient` and `natural_total_remainder` of numbers far past a machine word are one step,
//! a `Natural` literal has no bound, and a `constant` of large operands computes
//! its value. Each program is written over `std/` as it is.

use crate::std_lib;
use std_lib::run;

/// `2^64` squared, and the division and the remainder that undo it, past
/// any machine word.
#[test]
fn mul_div_and_rem_of_numbers_past_a_word_compute() {
    let out = run(&lus_testkit::program!(
        "mul_div_and_rem_of_numbers_past_a_word_compute"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A wrong product is refused.
#[test]
fn a_wrong_product_past_a_word_is_refused() {
    let out = run(&lus_testkit::program!(
        "a_wrong_product_past_a_word_is_refused"
    ));
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// A `constant` whose product, quotient and remainder are near the top of
/// `u64` computes each, and both checkers agree on the value.
#[test]
fn a_const_of_large_operands_computes() {
    let out = run(&lus_testkit::program!("a_const_of_large_operands_computes"));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}
