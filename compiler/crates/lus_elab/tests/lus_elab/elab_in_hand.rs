//! The two readings of an array (`lang.md` 2.10): an array held at `linear` or
//! `free` is `n` values, and a type names it by its name, the list of the
//! contents of its cells, every one full. So it is `Filled`, and its bytes
//! are a value of its type. An array held at `ghost` is a list of contents nothing
//! is known of. Each
//! program is checked by the elaborator and then by the kernel.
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

/// The program is refused with `code`, and the error says each of `said`.
fn refused(text: &str, code: &str, said: &[&str]) {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    for one in said {
        assert!(out.text.contains(one), "`{one}` in\n{}", out.text);
    }
}

// ---- `Filled` -------------------------------------------------------------------

/// A parameter of a function that runs is in hand: written into a cell, it
/// is read back whole, which owes that its cells are full.
#[test]
fn a_parameter_in_hand_is_read_back_whole() {
    accepted(&lus_testkit::program!(
        "a_parameter_in_hand_is_read_back_whole"
    ));
}

/// A literal is `contents` of its values where a type names it: written into
/// a cell, it is read back whole.
/// A tuple whose fields in the program are each in hand or a number is in
/// hand (`lang.md` 2.10), whatever the layout of its type: its cell is read
/// back whole though nothing computes the layout of `T`.
#[test]
fn a_tuple_of_values_in_hand_is_read_back_whole() {
    accepted(&lus_testkit::program!(
        "a_tuple_of_values_in_hand_is_read_back_whole"
    ));
}

/// A hole of `Filled` of a parameter in hand is decided by looking at it
/// where it stands (`lang.md` 3.1): `held` proves it at the site, where the
/// parameter is in hand, though over the binders of the goal alone it is not.
#[test]
fn a_written_filled_of_a_parameter_in_hand_is_decided() {
    accepted(&lus_testkit::program!(
        "a_written_filled_of_a_parameter_in_hand_is_decided"
    ));
}

#[test]
fn a_literal_written_is_read_back_whole() {
    accepted(&lus_testkit::program!(
        "a_literal_written_is_read_back_whole"
    ));
}

/// A binder held at `ghost` is given a list of contents, and knows nothing of it
/// unless its signature says so. A caller with the array in hand decides
/// what the signature asks; one with an erased array cannot.
#[test]
fn an_erased_binder_takes_the_fullness_its_signature_states() {
    accepted(&lus_testkit::program!(
        "an_erased_binder_takes_the_fullness_its_signature_states"
    ));
    refused(
        &lus_testkit::program!("an_erased_binder_takes_the_fullness_its_signature_states_2"),
        "LUS4005",
        &["the cells of `cells` are not written out"],
    );
}

// ---- the bytes of a value in hand ----------------------------------------------

/// An array in hand is filled, so its bytes are a value of its type. Its
/// cells are not written out, so at another type no value is read from them.
#[test]
fn the_bytes_of_an_array_in_hand_are_that_array() {
    accepted(&lus_testkit::program!(
        "the_bytes_of_an_array_in_hand_are_that_array"
    ));
    refused(
        &lus_testkit::program!("the_bytes_of_an_array_in_hand_are_that_array_2"),
        "LUS3005",
        &["no value of it is read from them"],
    );
}

/// An erased array is a list of contents: a caller may give `[.Uninitialized; 4]`.
#[test]
fn the_bytes_of_an_erased_array_are_not_an_integer() {
    refused(
        &lus_testkit::program!("the_bytes_of_an_erased_array_are_not_an_integer"),
        "LUS3005",
        &["`bytes.to_bytes(cells)` is not known to be full"],
    );
}

// ---- a literal where a type names it --------------------------------------------

/// A local bound to a literal is the list of its full cells in every type
/// after it, a hole over the local among them: a read at an index that is
/// not known is full.
#[test]
fn a_local_literal_is_read_at_an_index_not_known() {
    accepted(&lus_testkit::program!(
        "a_local_literal_is_read_at_an_index_not_known"
    ));
}

/// A local copied from a local literal is read where the copy is.
#[test]
fn a_copy_of_a_local_literal_is_read() {
    accepted(&lus_testkit::program!("a_copy_of_a_local_literal_is_read"));
}

/// A constant whose value is a literal is that literal: copied into a
/// local, it is read at an index that is not known.
#[test]
fn a_constant_copied_into_a_local_is_read_at_an_index_not_known() {
    accepted(&lus_testkit::program!(
        "a_constant_copied_into_a_local_is_read_at_an_index_not_known"
    ));
}

/// The rule reaches into a record written out, and into a constant whose
/// value is one: the field that is an array holds full cells.
#[test]
fn an_array_in_a_record_written_out_is_read_by_index() {
    accepted(&lus_testkit::program!(
        "an_array_in_a_record_written_out_is_read_by_index"
    ));
}

/// The same in a tuple, and in a literal of arrays.
#[test]
fn an_array_in_a_tuple_or_in_a_literal_is_read_by_index() {
    accepted(&lus_testkit::program!(
        "an_array_in_a_tuple_or_in_a_literal_is_read_by_index"
    ));
}

/// A repeat whose count is no number is `[.Initialized(e); n]` whether it runs or
/// is written in a type, so a write of it leaves the content its signature
/// writes.
#[test]
fn a_repeat_of_a_count_not_known_is_spelled_one_way() {
    accepted(&lus_testkit::program!(
        "a_repeat_of_a_count_not_known_is_spelled_one_way"
    ));
}

/// A cell of static memory that starts with a literal holds its full cells,
/// a repeat of a hundred among them.
#[test]
fn a_static_cell_of_a_literal_is_read_by_index() {
    accepted(&lus_testkit::program!(
        "a_static_cell_of_a_literal_is_read_by_index"
    ));
}

/// A key is given a literal: a value form, which the checker does not run
/// and which no erased list stands for.
#[test]
fn a_key_is_given_an_array_literal() {
    accepted(&lus_testkit::program!("a_key_is_given_an_array_literal"));
}

/// A local of ten thousand cells: its closed length is a chain of ten
/// thousand `.Successor`, which neither checker reads as a deep term.
#[test]
fn a_local_of_ten_thousand_cells_is_written_and_read() {
    accepted(&lus_testkit::program!(
        "a_local_of_ten_thousand_cells_is_written_and_read"
    ));
}

/// A parameter of an erased function is held at `ghost`, whatever its mark: it
/// names no value in hand.
#[test]
fn a_parameter_of_an_erased_function_is_not_in_hand() {
    refused(
        &lus_testkit::program!("a_parameter_of_an_erased_function_is_not_in_hand"),
        "LUS3005",
        &["`bytes.to_bytes(xs)` is not known to be full"],
    );
}

// ---- a read at an index that is not known ---------------------------------------

/// An array in hand is full at every cell: a read at an index that is not
/// known owes `Full` of that cell, which `content_of_filled_cells_is_full` of the prelude gives
/// from `held` of the array and the bound of the index.
#[test]
fn a_parameter_is_read_at_an_index_not_known() {
    accepted(&lus_testkit::program!(
        "a_parameter_is_read_at_an_index_not_known"
    ));
}

/// The value a call gave is in hand: its field is read by index.
#[test]
fn an_array_a_call_gave_is_read_by_index() {
    accepted(&lus_testkit::program!(
        "an_array_a_call_gave_is_read_by_index"
    ));
}

// ---- a call that is a term ------------------------------------------------------

/// A call that is a term, of a function that runs, given values, gives
/// values (`lang.md` 2.10): a binding of a call of an `external` names a
/// value in hand, and an array in a field of it is read by index.
#[test]
fn a_field_of_a_call_given_values_is_read_by_index() {
    accepted(&lus_testkit::program!(
        "a_field_of_a_call_given_values_is_read_by_index"
    ));
}

/// The arguments say whether a call was given values: in a type, a
/// function that runs may be given an erased array, a list of contents with
/// an empty cell, and gives back what it was given (`lang.md` 2.10).
#[test]
fn a_call_given_an_erased_array_is_not_in_hand() {
    refused(
        &lus_testkit::program!("a_call_given_an_erased_array_is_not_in_hand"),
        "LUS4005",
        &["is not known to hold no empty cell"],
    );
    accepted(&lus_testkit::program!(
        "a_call_given_an_erased_array_is_not_in_hand_2"
    ));
}

/// A hypothesis `Empty` in scope refutes any goal, `Filled` too
/// (`lang.md` 3.1).
#[test]
fn a_goal_under_a_hypothesis_empty_holds() {
    accepted(&lus_testkit::program!(
        "a_goal_under_a_hypothesis_empty_holds"
    ));
}

/// `absurd` gives a `T` of no known class, so a call of it is no value in
/// hand, at an array type too (`lang.md` 2.10). The `Empty` it takes apart
/// is no hypothesis in scope, which would refute the goal.
#[test]
fn absurd_at_an_array_type_is_not_in_hand() {
    refused(
        &lus_testkit::program!("absurd_at_an_array_type_is_not_in_hand"),
        "LUS4005",
        &["is not known to hold no empty cell"],
    );
}

/// A key is in hand: in each copy it is a value form. Read through the
/// address of its value in static data, a cell of it is full.
#[test]
fn the_address_of_a_key_is_read_at_an_index_not_known() {
    accepted(&lus_testkit::program!(
        "the_address_of_a_key_is_read_at_an_index_not_known"
    ));
}

/// An element of a key, and of a constant, is a cell of its value in
/// static data, read in place with no `.pointer`.
#[test]
fn a_constant_is_read_by_index_in_place() {
    accepted(&lus_testkit::program!(
        "a_constant_is_read_by_index_in_place"
    ));
}

/// An element of an element of a local is read by two index steps, as by a
/// binding of the row and a step on it.
#[test]
fn an_element_of_an_element_is_read_by_two_index_steps() {
    accepted(&lus_testkit::program!(
        "an_element_of_an_element_is_read_by_two_index_steps"
    ));
}

// ---- an index step stands on a place --------------------------------------------

/// The element of an array is reached through the address of the array, so
/// a value that is no place has none: LUS2038, with `Pointer` in scope.
#[test]
fn an_index_of_a_call_is_refused() {
    refused(
        &lus_testkit::program!("an_index_of_a_call_is_refused"),
        "LUS2038",
        &["keep the value in a variable first"],
    );
}

/// The same value bound first is a place, and the step reads it.
#[test]
fn an_index_of_a_call_bound_first_is_read() {
    accepted(&lus_testkit::program!(
        "an_index_of_a_call_bound_first_is_read"
    ));
}

/// In a type the step goes through an address, which says nothing of what
/// the cell holds: the content names the element there.
#[test]
fn an_index_in_a_type_is_refused() {
    refused(
        &lus_testkit::program!("an_index_in_a_type_is_refused"),
        "LUS2011",
        &["goes through an address"],
    );
}
