//! A hole in a `type` written in a block (`lang.md` 2.4 and 3.1, "When"),
//! from source over the library: it is decided at the end of the `type`, and
//! each local of the scope that its solution reads is a parameter of the
//! former, though the text names none of them.

use crate::std_lib;
use std_lib::{Out, accepted, refused};

const FILE: &str = "elab_holes_of_a_type_in_a_block";

/// The proof that `machine_integer_sum` leaves out is decided from `small`, so the
/// former is over `k` and `small`, and the binding applies it to both.
#[test]
fn a_hole_that_reads_a_fact_of_the_scope_makes_that_fact_a_parameter() {
    let out: Out = accepted(
        FILE,
        "a_hole_that_reads_a_fact_of_the_scope_makes_that_fact_a_parameter",
        &lus_testkit::program!("a_hole_that_reads_a_fact_of_the_scope_makes_that_fact_a_parameter"),
    );
    assert!(out.dump.contains("Holder(k, small)"), "{}", out.dump);
}

/// A fact that mentions no local, only a call of a declared function, is a
/// parameter once the hole reads it, and the hole reads it there through the
/// parameter, not through the fact of the scope it stands for.
#[test]
fn a_fact_of_no_local_is_read_through_its_parameter() {
    let out: Out = accepted(
        FILE,
        "a_fact_of_no_local_is_read_through_its_parameter",
        &lus_testkit::program!("a_fact_of_no_local_is_read_through_its_parameter"),
    );
    assert!(out.dump.contains("Holder(ok)"), "{}", out.dump);
}

/// With no fact that bounds `k`, the hole fails at the end of the `type`,
/// and the error is the one of the hole, at the call.
#[test]
fn a_hole_of_the_type_that_fails_is_the_error_of_the_hole() {
    let out = refused(
        FILE,
        "a_hole_of_the_type_that_fails_is_the_error_of_the_hole",
        "LUS3001",
        &lus_testkit::program!("a_hole_of_the_type_that_fails_is_the_error_of_the_hole"),
    );
    assert!(out.text.contains("Fits(Add, k, 1)"), "{}", out.text);
}

/// The same type written for a parameter of a function, where its hole is
/// decided at the end of the definition.
#[test]
fn the_same_type_for_a_parameter_is_decided_at_the_end_of_the_definition() {
    accepted(
        FILE,
        "the_same_type_for_a_parameter_is_decided_at_the_end_of_the_definition",
        &lus_testkit::program!(
            "the_same_type_for_a_parameter_is_decided_at_the_end_of_the_definition"
        ),
    );
}
