//! Cells of static memory (`lang.md` 2.2, 2.15 and 4.2), from source. A
//! definition at the top level whose value is a call of `memory.static` is
//! a cell: its name is an address, and the access to it is in scope in
//! `main` from its first statement, whole, with the content the cell starts
//! with. `main` may leave that access, and nothing else may.

use crate::std_lib;
use std_lib::{Out, accepted_but, refused};

const FILE: &str = "elab_static";

fn passes(name: &str, text: &str) -> Out {
    accepted_but(FILE, name, text, &[])
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, text)
}

/// `main` writes the cell and reads it back with the access it holds from
/// its first statement, and leaves that access at its `}`.
#[test]
fn a_static_cell_is_read_and_written_through_its_access_in_main() {
    let text =
        &lus_testkit::program!("a_static_cell_is_read_and_written_through_its_access_in_main");
    let out = passes(
        "a_static_cell_is_read_and_written_through_its_access_in_main",
        text,
    );
    assert!(
        out.dump.contains("static counter : Pointer(u64)"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("counter = static(u64, 0)"),
        "{}",
        out.dump
    );
    // The access starts whole with the content `ghost`, and the write leaves
    // one with the content `5`.
    assert!(
        out.dump
            .contains("Access(u64, counter, Initialized(u64, 0), 1) = the access to `counter`"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("Access(u64, counter, Initialized(u64, 5), 1)"),
        "{}",
        out.dump
    );
}

/// A function that writes the cell takes the access and gives it back, as
/// it would for any cell, and `main` passes on the one it holds.
#[test]
fn a_function_takes_the_access_and_gives_it_back() {
    let text = &lus_testkit::program!("a_function_takes_the_access_and_gives_it_back");
    passes("a_function_takes_the_access_and_gives_it_back", text);
}

/// The call stands as the value of a definition at the top level and
/// nowhere else: in a body the checker runs it, and there it makes no cell.
#[test]
fn a_call_of_static_inside_a_function_is_refused() {
    let out = fails(
        "a_call_of_static_inside_a_function_is_refused",
        "LUS2029",
        &lus_testkit::program!("a_call_of_static_inside_a_function_is_refused"),
    );
    assert!(out.text.contains("stuck at `static`"), "{}", out.text);
}

/// Nor does it stand under anything at the top level: only the whole value
/// of the definition is the cell.
#[test]
fn a_call_of_static_inside_a_value_at_the_top_level_is_refused() {
    fails(
        "a_call_of_static_inside_a_value_at_the_top_level_is_refused",
        "LUS2029",
        &lus_testkit::program!("a_call_of_static_inside_a_value_at_the_top_level_is_refused"),
    );
}

/// Each definition is a cell of its own: two cells that start alike are two
/// addresses, each with its access, and a write to one leaves the other.
#[test]
fn two_cells_are_two_addresses() {
    let out = passes(
        "two_cells_are_two_addresses",
        &lus_testkit::program!("two_cells_are_two_addresses"),
    );
    assert!(
        out.dump
            .contains("Access(u64, left, Initialized(u64, 1), 1)"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains(
            "read(u64, right, Initialized(u64, 0), 1, Full(u64, 0, _), the access to `right`'1)"
        ),
        "{}",
        out.dump
    );
}

/// The name of a cell is a new address that only its type speaks of: no
/// conversion makes two cells one.
#[test]
fn two_cells_are_not_equal_by_computation() {
    fails(
        "two_cells_are_not_equal_by_computation",
        "LUS2001",
        &lus_testkit::program!("two_cells_are_not_equal_by_computation"),
    );
}

/// The access to one cell answers no request at another: two cells of
/// static memory are apart, so there is no access, and the search never
/// stops at not knowing (`lang.md` 3.2 and 4.2).
#[test]
fn the_access_to_one_cell_does_not_read_another() {
    fails(
        "the_access_to_one_cell_does_not_read_another",
        "LUS4018",
        &lus_testkit::program!("the_access_to_one_cell_does_not_read_another"),
    );
}

/// Where no access to the cell is in scope, a write of it is LUS4018: only
/// `main` holds the access, and a function is given it.
#[test]
fn a_write_with_no_access_in_scope_is_refused() {
    let text = &lus_testkit::program!("a_write_with_no_access_in_scope_is_refused");
    fails(
        "a_write_with_no_access_in_scope_is_refused",
        "LUS4018",
        text,
    );
}

/// A write asks the whole access: a part of it reads and does not write.
#[test]
fn a_write_through_a_part_of_the_access_is_refused() {
    let text = &lus_testkit::program!("a_write_through_a_part_of_the_access_is_refused");
    fails(
        "a_write_through_a_part_of_the_access_is_refused",
        "LUS4019",
        text,
    );
}

/// Only `main` may leave the access: a function that takes it gives it
/// back, or the token is used zero times (`lang.md` 1.1).
#[test]
fn a_function_that_is_not_main_does_not_leave_the_access() {
    let text = &lus_testkit::program!("a_function_that_is_not_main_does_not_leave_the_access");
    fails(
        "a_function_that_is_not_main_does_not_leave_the_access",
        "LUS4001",
        text,
    );
}

/// What the cell starts with is computed as a `constant` is: the term is
/// closed, and the access says the value form it computes to.
#[test]
fn the_value_is_computed_by_the_checker() {
    let out = passes(
        "the_value_is_computed_by_the_checker",
        &lus_testkit::program!("the_value_is_computed_by_the_checker"),
    );
    assert!(
        out.dump
            .contains("steps = static(u64, constant second(1, 2))"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("Access(u64, steps, Initialized(u64, 2), 1) = the access to `steps`"),
        "{}",
        out.dump
    );
}

// ---- an address inside a top-level address (`lang.md` 2.15) -------------------

/// The address of a field of a cell of static memory is a value form: the
/// field is written and read through it, the access to the cell is cut by
/// field, and `main` leaves the pieces.
#[test]
fn a_field_of_a_static_cell_is_written_and_read_through_its_address() {
    let text =
        &lus_testkit::program!("a_field_of_a_static_cell_is_written_and_read_through_its_address");
    let out = passes(
        "a_field_of_a_static_cell_is_written_and_read_through_its_address",
        text,
    );
    assert!(
        out.dump.contains("Pointer(u64) = cell.left.pointer"),
        "{}",
        out.dump
    );
}

/// A definition at the top level may be such an address: it writes no
/// `constant`, and a mention of it is the address.
#[test]
fn an_address_inside_a_static_cell_is_a_definition_at_the_top_level() {
    let text =
        &lus_testkit::program!("an_address_inside_a_static_cell_is_a_definition_at_the_top_level");
    let out = passes(
        "an_address_inside_a_static_cell_is_a_definition_at_the_top_level",
        text,
    );
    assert!(out.dump.contains("left_at : Pointer(u64)"), "{}", out.dump);
}

/// The address of a field of a constant is read through the `Frozen` of
/// the constant, in any function, with no access passed.
#[test]
fn a_field_of_a_constant_is_read_through_its_address() {
    let text = &lus_testkit::program!("a_field_of_a_constant_is_read_through_its_address");
    let out = passes("a_field_of_a_constant_is_read_through_its_address", text);
    assert!(
        out.dump.contains("pair.pointer.right.pointer"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("thaw("), "{}", out.dump);
}

/// The example of `lang.md` 2.15: an address loaded from a table of
/// addresses has no `Frozen` of its own, and the erased function beside the
/// table gives the one its `.pointer` made. 3.2 reads the address loaded as the
/// read wrote it, and `found.same` with the content of `bounds` says it is
/// `found.at`: the `Frozen` in the field `found.frozen` answers the read.
#[test]
fn an_address_loaded_from_a_table_is_read_through_the_frozen_beside_it() {
    let out = passes(
        "an_address_loaded_from_a_table_is_read_through_the_frozen_beside_it",
        &lus_testkit::program!(
            "an_address_loaded_from_a_table_is_read_through_the_frozen_beside_it"
        ),
    );
    assert!(out.dump.contains("thaw("), "{}", out.dump);
}

/// The address of an element of a constant at a closed index is a value
/// form, and two mentions of it are one address.
#[test]
fn an_element_of_a_constant_at_a_closed_index_is_read_through_its_address() {
    let text = &lus_testkit::program!(
        "an_element_of_a_constant_at_a_closed_index_is_read_through_its_address"
    );
    let out = passes(
        "an_element_of_a_constant_at_a_closed_index_is_read_through_its_address",
        text,
    );
    assert!(
        out.dump.contains("at_cell(u64, 4, table.pointer, 2)"),
        "{}",
        out.dump
    );
}

/// A constant is never written: a write through the address of a field of
/// it finds no access, and its `Frozen` does not answer.
#[test]
fn a_field_of_a_constant_is_not_written() {
    let text = &lus_testkit::program!("a_field_of_a_constant_is_not_written");
    fails("a_field_of_a_constant_is_not_written", "LUS4018", text);
}

/// A `Frozen` on a parameter answers a read of a field of its cell: the
/// access it gives is cut by field, and the record is mended and frozen
/// again after the read (`lang.md` 4.6).
#[test]
fn a_field_is_read_through_a_frozen_on_a_parameter() {
    let text = &lus_testkit::program!("a_field_is_read_through_a_frozen_on_a_parameter");
    let out = passes("a_field_is_read_through_a_frozen_on_a_parameter", text);
    assert!(out.dump.contains("freeze(Pair, at,"), "{}", out.dump);
}

/// A constant is in read-only data, apart from every cell of static
/// memory: a read through its address in `main`, which holds the access
/// to each cell, is answered by its `Frozen`.
#[test]
fn a_constant_is_read_where_the_access_to_a_cell_is_in_scope() {
    let text = &lus_testkit::program!("a_constant_is_read_where_the_access_to_a_cell_is_in_scope");
    passes(
        "a_constant_is_read_where_the_access_to_a_cell_is_in_scope",
        text,
    );
}

/// A closed index past the end of the array is no address inside it: the
/// index owes what `index` of `memory.lus` owes (`lang.md` 2.10).
#[test]
fn an_element_past_the_end_of_a_constant_is_refused() {
    let text = &lus_testkit::program!("an_element_past_the_end_of_a_constant_is_refused");
    fails(
        "an_element_past_the_end_of_a_constant_is_refused",
        "LUS3001",
        text,
    );
}
