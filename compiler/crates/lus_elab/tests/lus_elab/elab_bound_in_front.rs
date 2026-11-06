//! What a statement binds in front of itself (`lang.md` 2.7 and 2.12): a
//! call that is no term and a read through an address inside a list
//! literal, as anywhere else in an expression, and the binding of the
//! source that an operator is, whose local is a cell where its `.pointer` is
//! taken (`lang.md` 2.10).
//!
//! Each program runs through the elaborator, the passes over the core and
//! the kernel, and every one of them accepts it.

use crate::std_lib;
use std_lib::run;

fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// An action in an element of a list and in the value of `[value; count]`:
/// each call takes the `Host` in front of the statement and gives it back
/// there.
#[test]
fn a_call_that_is_no_term_inside_a_list_is_bound_in_front() {
    accepted(&lus_testkit::program!(
        "a_call_that_is_no_term_inside_a_list_is_bound_in_front"
    ));
}

/// A read of a local with an address, a read through an address and the
/// address of an element, each inside a list: the reads take the access in
/// front of the statement and give it back, and `index` makes the address.
#[test]
fn a_read_and_the_address_of_an_element_inside_a_list_are_bound_in_front() {
    accepted(&lus_testkit::program!(
        "a_read_and_the_address_of_an_element_inside_a_list_are_bound_in_front"
    ));
}

/// `y = a | 2;` is bound by the operator itself, and `y.pointer` makes `y` a
/// cell from there, written with the value of the operator.
#[test]
fn the_local_an_operator_binds_is_a_cell_where_its_address_is_taken() {
    accepted(&lus_testkit::program!(
        "the_local_an_operator_binds_is_a_cell_where_its_address_is_taken"
    ));
}

/// An operator over the read of a field of a cell of an array held whole,
/// with 700 cells, in the branch that took the array out of a value: the
/// read is bound in front of the statement and checks in the time a short
/// array takes.
#[test]
fn an_operator_over_a_read_of_a_large_array_held_whole_is_bound_in_front() {
    accepted(&lus_testkit::program!(
        "an_operator_over_a_read_of_a_large_array_held_whole_is_bound_in_front"
    ));
}
