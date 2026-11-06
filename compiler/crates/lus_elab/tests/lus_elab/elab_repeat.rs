//! A repeat of a closed count is kept as the call, `n` copies of one item,
//! and never as its cells (`lang.md` 2.11): `length` of it is its count and
//! `content_at` of it at a closed index is the item or `.Uninitialized`, each in one
//! step. So a long `[e; n]` costs the checker and the kernel what a short one
//! does. Each program is written over `std/` as it is.

use crate::std_lib;
use std_lib::run;

/// The count of a repeat is its length, by computation.
#[test]
fn the_length_of_a_long_repeat_is_its_count() {
    let out = run(&lus_testkit::program!(
        "the_length_of_a_long_repeat_is_its_count"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A cell below the count is the item, and the last one too.
#[test]
fn a_cell_of_a_long_repeat_is_its_item() {
    let out = run(&lus_testkit::program!(
        "a_cell_of_a_long_repeat_is_its_item"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// From the count on, a cell is `.Uninitialized`, as `content_at` says past the end
/// of a list.
#[test]
fn a_cell_past_a_long_repeat_is_uninit() {
    let out = run(&lus_testkit::program!(
        "a_cell_past_a_long_repeat_is_uninit"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The cell at the count is not the item.
#[test]
fn a_cell_past_a_long_repeat_is_not_its_item() {
    let out = run(&lus_testkit::program!(
        "a_cell_past_a_long_repeat_is_not_its_item"
    ));
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// Two repeats of different counts are different lists.
#[test]
fn repeats_of_two_counts_differ() {
    let out = run(&lus_testkit::program!("repeats_of_two_counts_differ"));
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// A local array of a hundred thousand cells, written and read at an index
/// the caller proves in range.
#[test]
fn a_local_repeat_of_a_hundred_thousand_cells_is_written_and_read() {
    let out = run(&lus_testkit::program!(
        "a_local_repeat_of_a_hundred_thousand_cells_is_written_and_read"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// An array of a hundred thousand cells passed by value and given back.
#[test]
fn a_repeat_of_a_hundred_thousand_cells_is_passed_by_value() {
    let out = run(&lus_testkit::program!(
        "a_repeat_of_a_hundred_thousand_cells_is_passed_by_value"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A write at the last cell of a long local is read back where it was
/// written, and the cells nothing wrote are the copy (`lang.md` 2.11).
#[test]
fn a_write_at_the_last_cell_of_a_long_local_is_read_back() {
    let out = run(&lus_testkit::program!(
        "a_write_at_the_last_cell_of_a_long_local_is_read_back"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A function that gives back a long repeat: what it gave is read at its
/// last cell.
#[test]
fn a_long_repeat_given_back_is_read_at_its_last_cell() {
    let out = run(&lus_testkit::program!(
        "a_long_repeat_given_back_is_read_at_its_last_cell"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The cell written last is not the copy any more.
#[test]
fn a_written_cell_is_not_the_copy() {
    let out = run(&lus_testkit::program!("a_written_cell_is_not_the_copy"));
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}
