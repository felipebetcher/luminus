//! `Full` is deep (`lang.md` 3.1): a content is full when it is `.Initialized(v)`
//! and `Filled(v)` holds, so every cell of every array in `v` is full. A
//! read of a whole cell, a `move_out` and their forms at an index owe it, so
//! no value the program has in hand holds a byte that nothing defined.
//! Each program is checked by the elaborator and then by the kernel.
//!
//! The library is the one of `std/` at the root of the repository.

use crate::std_lib;
use std_lib::run;

/// Every pass and the kernel accept the program.
fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The program is refused with LUS4005, and the error says each of `said`.
fn refused(text: &str, said: &[&str]) {
    let out = run(text);
    assert_eq!(out.codes, vec!["LUS4005".to_string()], "{}", out.text);
    for one in said {
        assert!(out.text.contains(one), "`{one}` in\n{}", out.text);
    }
}

// ---- a whole read ---------------------------------------------------------------

/// The cells of `cells` are not known: a caller may give `[.Uninitialized; 4]`.
#[test]
fn an_array_whose_cells_are_not_known_is_not_read_whole() {
    refused(
        &lus_testkit::program!("an_array_whose_cells_are_not_known_is_not_read_whole"),
        &[
            "`at.dereference` is not known to be full",
            "the cells of `cells` are not written out",
        ],
    );
}

/// Written out, the empty cells are named, and the checker and the kernel
/// agree that the read is refused.
#[test]
fn an_array_of_empty_cells_is_not_read_whole() {
    refused(
        &lus_testkit::program!("an_array_of_empty_cells_is_not_read_whole"),
        &["cell 0 of an array in it is `.Uninitialized`"],
    );
}

/// A signature that states the content as full is read whole: by its form,
/// or by a fact.
#[test]
fn an_array_stated_full_is_read_whole() {
    accepted(&lus_testkit::program!("an_array_stated_full_is_read_whole"));
}

/// Writes over cells that are not known leave `update`s of them in the
/// content (`lang.md` 2.10). `Filled` reads `update(a, i, c)` as the list
/// `a` and the cell `c` (3.5): with `Filled(cells)` in scope it holds at
/// any two indices; with nothing said of `cells` it does not, even where
/// the writes reach every cell.
#[test]
fn an_array_updated_over_cells_not_known_is_read_whole_where_they_are_filled() {
    accepted(&lus_testkit::program!(
        "an_array_updated_over_cells_not_known_is_read_whole_where_they_are_filled"
    ));
    refused(
        &lus_testkit::program!(
            "an_array_updated_over_cells_not_known_is_read_whole_where_they_are_filled_2"
        ),
        &["the cells of `cells` are not written out"],
    );
}

/// A record that holds an array field is read whole only where the field
/// is known full. A record that holds no array is read whatever it holds.
#[test]
fn a_record_with_an_array_field_is_read_whole_where_the_field_is_full() {
    refused(
        &lus_testkit::program!(
            "a_record_with_an_array_field_is_read_whole_where_the_field_is_full"
        ),
        &["`held` is not written out", "a `Rec` holds an array"],
    );
    accepted(&lus_testkit::program!(
        "a_record_with_an_array_field_is_read_whole_where_the_field_is_full_2"
    ));
}

/// `move_out` and the two reads at an index owe the same: an array of
/// values used once moves out, and an array of numbers is read.
#[test]
fn a_move_and_a_read_at_an_index_owe_it_too() {
    refused(
        &lus_testkit::program!("a_move_and_a_read_at_an_index_owe_it_too"),
        &["the cells of `cells` are not written out"],
    );
    refused(
        &lus_testkit::program!("a_move_and_a_read_at_an_index_owe_it_too_2"),
        &["the cells of `first` are not written out"],
    );
    refused(
        &lus_testkit::program!("a_move_and_a_read_at_an_index_owe_it_too_3"),
        &["the cells of `first` are not written out"],
    );
}

// ---- the hole -------------------------------------------------------------------

/// A hole of `Filled` and of `Solid` is decided by looking at the type and
/// the value.
#[test]
fn a_hole_of_filled_is_decided_by_the_type_and_the_value() {
    accepted(&lus_testkit::program!(
        "a_hole_of_filled_is_decided_by_the_type_and_the_value"
    ));
    refused(
        &lus_testkit::program!("a_hole_of_filled_is_decided_by_the_type_and_the_value_2"),
        &["the cells of `v` are not written out"],
    );
    refused(
        &lus_testkit::program!("a_hole_of_filled_is_decided_by_the_type_and_the_value_3"),
        &["a `Rec` holds an array"],
    );
    refused(
        &lus_testkit::program!("a_hole_of_filled_is_decided_by_the_type_and_the_value_4"),
        &["the layout of `T` is not known"],
    );
}

/// `contents(items)` is full at every cell, and a fact of every value of
/// the element type says the rest, where `items` is not written out.
#[test]
fn contents_is_filled_where_a_fact_says_it_of_every_value() {
    accepted(&lus_testkit::program!(
        "contents_is_filled_where_a_fact_says_it_of_every_value"
    ));
}

/// `Nest(u64)` holds `Nest(Array(u64, 1))` in `next`, which holds an array
/// in `x`: the former met again at other arguments is another type, and
/// nothing is decided of it.
#[test]
fn a_former_met_again_at_other_arguments_is_not_decided() {
    refused(
        &lus_testkit::program!("a_former_met_again_at_other_arguments_is_not_decided"),
        &["the layout of `Nest(u64)` is not known: `Filled` of it does not compute"],
    );
    // At the same arguments it is a cycle, and adds no array, but a type
    // that holds itself has no layout (`lang.md` section 5), and `Filled`
    // is read through the layout.
    refused(
        &lus_testkit::program!("a_former_met_again_at_other_arguments_is_not_decided_2"),
        &["the layout of `Chain(u64)` is not known"],
    );
}

/// `List` is a `ghost type` and holds no array, so `Filled` at
/// `List(Content(Array(u8, 1)))` holds of every list. It says nothing of
/// the cells of that list read as an `Array(Array(u8, 1), 1)`: `xs` may be
/// `[.Initialized([.Uninitialized])]`.
#[test]
fn a_fact_at_another_type_says_nothing_of_the_cells() {
    refused(
        &lus_testkit::program!("a_fact_at_another_type_says_nothing_of_the_cells"),
        &["the cells of `xs` are not written out"],
    );
    accepted(&lus_testkit::program!(
        "a_fact_at_another_type_says_nothing_of_the_cells_2"
    ));
}

// ---- a cell every branch left full ----------------------------------------------

/// A local written in each branch of a `match` on a call is full after it:
/// the scrutinee is no variable, so the value is a field of the value of
/// the `match`, and the content is `.Initialized` of it (`lang.md` 2.6).
#[test]
fn a_local_written_in_each_branch_of_a_match_on_a_call_is_full_after_it() {
    accepted(&lus_testkit::program!(
        "a_local_written_in_each_branch_of_a_match_on_a_call_is_full_after_it"
    ));
}

/// The same of a cell reached through an address.
#[test]
fn a_cell_written_in_each_branch_of_a_match_on_a_call_is_full_after_it() {
    accepted(&lus_testkit::program!(
        "a_cell_written_in_each_branch_of_a_match_on_a_call_is_full_after_it"
    ));
}
