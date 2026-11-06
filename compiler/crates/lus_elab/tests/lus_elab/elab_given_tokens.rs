//! A token the program names at a call (`lang.md` 3.4 and 4.6): it is
//! checked in its place, and where an address the call writes before it is
//! proved the same as its own, it is cast to that address as a token the
//! search finds is.

use crate::std_lib;
use std_lib::run;

#[test]
fn a_token_given_by_name_is_cast_along_a_proof_of_its_address() {
    let out = run(&lus_testkit::program!(
        "a_token_given_by_name_is_cast_along_a_proof_of_its_address"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A hypothesis in scope that only leaves an equation waiting with what a
/// call asks is no answer: the proof is a hole of 3.1.
#[test]
fn a_test_on_a_local_bound_to_a_match_is_no_proof_of_a_sum() {
    let out = run(&lus_testkit::program!(
        "a_test_on_a_local_bound_to_a_match_is_no_proof_of_a_sum"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}
