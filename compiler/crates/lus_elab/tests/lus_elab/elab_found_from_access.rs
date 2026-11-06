//! What unification finds that a call leaves out (`lang.md` 2.3), from
//! source: the items of a signature under `contents`, the family of a
//! result that is called with a binder, and a token with a part that a
//! branch leaves (`lang.md` 2.6).
//!
//! Each program is elaborated, checked by the passes over its core and
//! then by the kernel.

use crate::std_lib;
use std_lib::{Out, run};

/// A program that every checker accepts.
fn passes(text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    out
}

/// `contents(x)` against `contents(y)` gives `x` as `y` (`lang.md` 2.3):
/// the content asked is `contents(items)` with `items` unknown, and the
/// access that answers holds `contents` of a list in scope.
#[test]
fn the_items_under_contents_are_found_from_the_access_that_answers() {
    let out = passes(&lus_testkit::program!(
        "the_items_under_contents_are_found_from_the_access_that_answers"
    ));
    assert!(out.dump.contains("first(4, items, values,"), "{}", out.dump);
}

/// The same through a record taken apart with its access left out: the
/// field that holds the items has no name of the source, and it is found
/// all the same.
#[test]
fn the_items_are_found_from_an_access_that_has_no_name() {
    passes(&lus_testkit::program!(
        "the_items_are_found_from_an_access_that_has_no_name"
    ));
}

/// `contents(x)` against a list whose cells are all `.Initialized` gives `x` as
/// the list of their values (`lang.md` 2.3): the content of a local array
/// is that list.
#[test]
fn the_items_are_the_values_of_the_full_cells_of_a_local_array() {
    let out = passes(&lus_testkit::program!(
        "the_items_are_the_values_of_the_full_cells_of_a_local_array"
    ));
    assert!(out.dump.contains("first(2, [a, b],"), "{}", out.dump);
}

/// An unknown applied to distinct bound variables is solved (`lang.md`
/// 2.3). `R` is a family over the state, and the result of `run` is
/// `R(state)` under the binder `state`: the family is the function of
/// `state` that the function given has for its result.
#[test]
fn a_family_called_with_a_binder_is_found_from_the_function_given() {
    let out = passes(&lus_testkit::program!(
        "a_family_called_with_a_binder_is_found_from_the_function_given"
    ));
    assert!(
        out.dump
            .contains("launch(u64, function (state: u64) { Twice(state); }, k, twice)"),
        "{}",
        out.dump
    );
}

/// A token that a branch makes leaves it when its type names nothing of
/// the branch (`lang.md` 2.6). The part of an access is a number, which
/// names nothing.
#[test]
fn an_access_with_a_part_that_a_branch_makes_leaves_the_branch() {
    passes(&lus_testkit::program!(
        "an_access_with_a_part_that_a_branch_makes_leaves_the_branch"
    ));
}
