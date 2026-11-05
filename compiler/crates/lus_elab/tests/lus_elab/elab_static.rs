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

/// The cell every program here has.
const COUNTER: &str = "public counter = memory.static(value = 0, T = u64);\n";

/// `main` writes the cell and reads it back with the access it holds from
/// its first statement, and leaves that access at its `}`.
#[test]
fn a_static_cell_is_read_and_written_through_its_access_in_main() {
    let text = format!(
        "{COUNTER}\
         public main = function (host: Host(.Nil)) -> (host: Host(_)) {{\n\
         \x20   before = counter.dereference;\n\
         \x20   mutable counter.dereference = 5;\n\
         \x20   after = counter.dereference;\n\
         }};\n"
    );
    let out = passes(
        "a_static_cell_is_read_and_written_through_its_access_in_main",
        &text,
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
    let text = format!(
        "{COUNTER}\
         fill = function (value: ghost u64, access: Access(counter, value))\n\
         \x20   -> (access: Access(counter, 7)) {{\n\
         \x20   mutable counter.dereference = 7;\n\
         }};\n\
         public main = function (host: Host(.Nil)) -> (host: Host(_)) {{\n\
         \x20   fill();\n\
         \x20   seven = counter.dereference;\n\
         }};\n"
    );
    passes("a_function_takes_the_access_and_gives_it_back", &text);
}

/// The call stands as the value of a definition at the top level and
/// nowhere else: in a body the checker runs it, and there it makes no cell.
#[test]
fn a_call_of_static_inside_a_function_is_refused() {
    let out = fails(
        "a_call_of_static_inside_a_function_is_refused",
        "LUS2029",
        "public make = function () -> Pointer(u64) {\n\
         \x20   memory.static(value = 0, T = u64)\n\
         };\n",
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
        "public maybe: Option(Pointer(u64)) = .Some(value = memory.static(value = 0, T = u64));\n",
    );
}

/// Each definition is a cell of its own: two cells that start alike are two
/// addresses, each with its access, and a write to one leaves the other.
#[test]
fn two_cells_are_two_addresses() {
    let out = passes(
        "two_cells_are_two_addresses",
        "public left = memory.static(value = 0, T = u64);\n\
         public right = memory.static(value = 0, T = u64);\n\
         public main = function (host: Host(.Nil)) -> (host: Host(_)) {\n\
         \x20   mutable left.dereference = 1;\n\
         \x20   still = right.dereference;\n\
         };\n",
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
        "public left = memory.static(value = 0, T = u64);\n\
         public right = memory.static(value = 0, T = u64);\n\
         public same: Equal(left, right) = .Reflexivity;\n",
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
        "public left = memory.static(value = 0, T = u64);\n\
         public right = memory.static(value = 0, T = u64);\n\
         peek = function (value: ghost u64, access: Access(left, value)) -> (got: u64, access) {\n\
         \x20   (got = right.dereference, access)\n\
         };\n",
    );
}

/// Where no access to the cell is in scope, a write of it is LUS4018: only
/// `main` holds the access, and a function is given it.
#[test]
fn a_write_with_no_access_in_scope_is_refused() {
    let text = format!(
        "{COUNTER}\
         public reset = function (to: u64) -> u64 {{\n\
         \x20   mutable counter.dereference = to;\n\
         \x20   to\n\
         }};\n"
    );
    fails(
        "a_write_with_no_access_in_scope_is_refused",
        "LUS4018",
        &text,
    );
}

/// A write asks the whole access: a part of it reads and does not write.
#[test]
fn a_write_through_a_part_of_the_access_is_refused() {
    let text = format!(
        "{COUNTER}\
         public reset = function (value: ghost u64, read: Access(counter, value, 1/2)) -> (read) {{\n\
         \x20   mutable counter.dereference = 0;\n\
         }};\n"
    );
    fails(
        "a_write_through_a_part_of_the_access_is_refused",
        "LUS4019",
        &text,
    );
}

/// Only `main` may leave the access: a function that takes it gives it
/// back, or the token is used zero times (`lang.md` 1.1).
#[test]
fn a_function_that_is_not_main_does_not_leave_the_access() {
    let text = format!(
        "{COUNTER}\
         public drop = function (value: ghost u64, access: Access(counter, value)) {{\n\
         }};\n"
    );
    fails(
        "a_function_that_is_not_main_does_not_leave_the_access",
        "LUS4001",
        &text,
    );
}

/// What the cell starts with is computed as a `constant` is: the term is
/// closed, and the access says the value form it computes to.
#[test]
fn the_value_is_computed_by_the_checker() {
    let out = passes(
        "the_value_is_computed_by_the_checker",
        "second = function (a: u64, b: u64) -> u64 { b };\n\
         public steps = memory.static(value = second(a = 1, b = 2), T = u64);\n\
         public main = function (host: Host(.Nil)) -> (host: Host(_)) {\n\
         \x20   now = steps.dereference;\n\
         };\n",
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

/// A record in a cell, a table and a record that are constants.
const PLACES: &str = "\
public Pair = type { Pair(left: u64, right: u64) };\n\
public cell = memory.static(value = .Pair(left = 5, right = 6), T = Pair);\n\
public table: Array(u64, 4) = [1, 2, 4, 8];\n\
public pair: Pair = .Pair(left = 3, right = 4);\n";

/// The address of a field of a cell of static memory is a value form: the
/// field is written and read through it, the access to the cell is cut by
/// field, and `main` leaves the pieces.
#[test]
fn a_field_of_a_static_cell_is_written_and_read_through_its_address() {
    let text = format!(
        "{PLACES}\
         public main = function (host: Host(.Nil)) -> (host: Host(_)) {{\n\
         \x20   at = cell.left.pointer;\n\
         \x20   mutable at.dereference = 9;\n\
         \x20   got = at.dereference;\n\
         \x20   other = cell.right;\n\
         }};\n"
    );
    let out = passes(
        "a_field_of_a_static_cell_is_written_and_read_through_its_address",
        &text,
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
    let text = format!(
        "{PLACES}\
         public left_at = cell.left.pointer;\n\
         public same: Equal(left_at, cell.left.pointer) = .Reflexivity;\n\
         public main = function (host: Host(.Nil)) -> (host: Host(_)) {{\n\
         \x20   mutable left_at.dereference = 9;\n\
         \x20   got = left_at.dereference;\n\
         }};\n"
    );
    let out = passes(
        "an_address_inside_a_static_cell_is_a_definition_at_the_top_level",
        &text,
    );
    assert!(out.dump.contains("left_at : Pointer(u64)"), "{}", out.dump);
}

/// The address of a field of a constant is read through the `Frozen` of
/// the constant, in any function, with no access passed.
#[test]
fn a_field_of_a_constant_is_read_through_its_address() {
    let text = format!(
        "{PLACES}\
         public right_of = function () -> u64 {{\n\
         \x20   at = pair.right.pointer;\n\
         \x20   at.dereference\n\
         }};\n"
    );
    let out = passes("a_field_of_a_constant_is_read_through_its_address", &text);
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
        "low: u64 = 10;\n\
         high: u64 = 20;\n\
         bounds: Array(Pointer(u64), 2) = [low.pointer, high.pointer];\n\
         Bound = function (i: Natural) -> Type {\n\
         \x20   (\n\
         \x20       at: Pointer(u64),\n\
         \x20       same: .Initialized(at) == content_at(contents([low.pointer, high.pointer]), i),\n\
         \x20       value: u64,\n\
         \x20       frozen: Frozen(at, .Initialized(value)),\n\
         \x20   )\n\
         };\n\
         bound_frozen = ghost function (i: Natural, below: i < 2) -> Bound(i) {\n\
         \x20   match i {\n\
         \x20       .Zero { (at = low.pointer, value = low) }\n\
         \x20       .Successor(j) {\n\
         \x20           match j {\n\
         \x20               .Zero { (at = high.pointer, value = high) }\n\
         \x20               .Successor(_) { absurd() }\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\
         };\n\
         public bound = function (index: u64, inside: natural(index) < 2) -> u64 {\n\
         \x20   entry = bounds.pointer;\n\
         \x20   at = entry[index];\n\
         \x20   found: ghost Bound(index) = bound_frozen(index, inside);\n\
         \x20   at.dereference\n\
         };\n",
    );
    assert!(out.dump.contains("thaw("), "{}", out.dump);
}

/// The address of an element of a constant at a closed index is a value
/// form, and two mentions of it are one address.
#[test]
fn an_element_of_a_constant_at_a_closed_index_is_read_through_its_address() {
    let text = format!(
        "{PLACES}\
         public third_at = table[2].pointer;\n\
         public same: Equal(third_at, table[2].pointer) = .Reflexivity;\n\
         public third = function () -> u64 {{\n\
         \x20   at = table[2].pointer;\n\
         \x20   at.dereference\n\
         }};\n\
         public by_name = function () -> u64 {{\n\
         \x20   third_at.dereference\n\
         }};\n"
    );
    let out = passes(
        "an_element_of_a_constant_at_a_closed_index_is_read_through_its_address",
        &text,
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
    let text = format!(
        "{PLACES}\
         public spoil = function () -> u64 {{\n\
         \x20   at = pair.right.pointer;\n\
         \x20   mutable at.dereference = 0;\n\
         \x20   0\n\
         }};\n"
    );
    fails("a_field_of_a_constant_is_not_written", "LUS4018", &text);
}

/// A `Frozen` on a parameter answers a read of a field of its cell: the
/// access it gives is cut by field, and the record is mended and frozen
/// again after the read (`lang.md` 4.6).
#[test]
fn a_field_is_read_through_a_frozen_on_a_parameter() {
    let text = format!(
        "{PLACES}\
         public through = function (at: Pointer(Pair), value: ghost Pair, frozen: memory.Frozen(at, value))\n\
         \x20   -> u64 {{\n\
         \x20   left = at.left;\n\
         \x20   right = at.right;\n\
         \x20   right\n\
         }};\n"
    );
    let out = passes("a_field_is_read_through_a_frozen_on_a_parameter", &text);
    assert!(out.dump.contains("freeze(Pair, at,"), "{}", out.dump);
}

/// A constant is in read-only data, apart from every cell of static
/// memory: a read through its address in `main`, which holds the access
/// to each cell, is answered by its `Frozen`.
#[test]
fn a_constant_is_read_where_the_access_to_a_cell_is_in_scope() {
    let text = format!(
        "{PLACES}\
         public main = function (host: Host(.Nil)) -> (host: Host(_)) {{\n\
         \x20   at = table[1].pointer;\n\
         \x20   got = at.dereference;\n\
         }};\n"
    );
    passes(
        "a_constant_is_read_where_the_access_to_a_cell_is_in_scope",
        &text,
    );
}

/// A closed index past the end of the array is no address inside it: the
/// index owes what `index` of `memory.lus` owes (`lang.md` 2.10).
#[test]
fn an_element_past_the_end_of_a_constant_is_refused() {
    let text = format!(
        "{PLACES}\
         public past = function () -> Pointer(u64) {{\n\
         \x20   at = table[5].pointer;\n\
         \x20   at\n\
         }};\n"
    );
    fails(
        "an_element_past_the_end_of_a_constant_is_refused",
        "LUS3001",
        &text,
    );
}
