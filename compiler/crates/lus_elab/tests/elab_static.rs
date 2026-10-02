//! Cells of static memory (`lang.md` 2.2, 2.15 and 4.2), from source. A
//! definition at the top level whose value is a call of `memory.static` is
//! a cell: its name is an address, and the access to it is in scope in
//! `main` from its first statement, whole, with the content the cell starts
//! with. `main` may leave that access, and nothing else may.

mod memory_lib;

use memory_lib::{Out, accepted_but, refused};

const FILE: &str = "elab_static";

fn passes(name: &str, text: &str) -> Out {
    accepted_but(FILE, name, text, &[])
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, text)
}

/// The cell every program here has.
const COUNTER: &str = "pub counter = memory.static(value = 0, T = u64);\n";

/// `main` writes the cell and reads it back with the access it holds from
/// its first statement, and leaves that access at its `}`.
#[test]
fn a_static_cell_is_read_and_written_through_its_access_in_main() {
    let text = format!(
        "{COUNTER}\
         pub main = function (host: Host) -> (host) {{\n\
         \x20   before = counter.deref;\n\
         \x20   mut counter.deref = 5;\n\
         \x20   after = counter.deref;\n\
         }};\n"
    );
    let out = passes(
        "a_static_cell_is_read_and_written_through_its_access_in_main",
        &text,
    );
    assert!(
        out.dump.contains("static counter : Ref(u64)"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("counter = static(u64, 0)"),
        "{}",
        out.dump
    );
    // The access starts whole with the content `0`, and the write leaves
    // one with the content `5`.
    assert!(
        out.dump
            .contains("Access(u64, counter, Init(u64, 0), 1) = the access to `counter`"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("Access(u64, counter, Init(u64, 5), 1)"),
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
         fill = function (value: 0 u64, access: Access(counter, value))\n\
         \x20   -> (access: Access(counter, 7)) {{\n\
         \x20   mut counter.deref = 7;\n\
         }};\n\
         pub main = function (host: Host) -> (host) {{\n\
         \x20   fill();\n\
         \x20   seven = counter.deref;\n\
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
        "pub make = function () -> Ref(u64) {\n\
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
        "pub maybe: Option(Ref(u64)) = .Some(value = memory.static(value = 0, T = u64));\n",
    );
}

/// Each definition is a cell of its own: two cells that start alike are two
/// addresses, each with its access, and a write to one leaves the other.
#[test]
fn two_cells_are_two_addresses() {
    let out = passes(
        "two_cells_are_two_addresses",
        "pub left = memory.static(value = 0, T = u64);\n\
         pub right = memory.static(value = 0, T = u64);\n\
         pub main = function (host: Host) -> (host) {\n\
         \x20   mut left.deref = 1;\n\
         \x20   still = right.deref;\n\
         };\n",
    );
    assert!(
        out.dump.contains("Access(u64, left, Init(u64, 1), 1)"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("read(u64, right, Init(u64, 0), 1, Full(u64, 0), the access to `right`)"),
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
        "pub left = memory.static(value = 0, T = u64);\n\
         pub right = memory.static(value = 0, T = u64);\n\
         pub same: Eq(left, right) = .Refl;\n",
    );
}

/// The access to one cell answers no request at another. With one access
/// in scope no fact says the two addresses are apart, so the search stops
/// where it does not know (`lang.md` 3.2).
#[test]
fn the_access_to_one_cell_does_not_read_another() {
    fails(
        "the_access_to_one_cell_does_not_read_another",
        "LUS4008",
        "pub left = memory.static(value = 0, T = u64);\n\
         pub right = memory.static(value = 0, T = u64);\n\
         peek = function (value: 0 u64, access: Access(left, value)) -> (got: u64, access) {\n\
         \x20   (got = right.deref, access)\n\
         };\n",
    );
}

/// Where no access to the cell is in scope, a write of it is LUS4018: only
/// `main` holds the access, and a function is given it.
#[test]
fn a_write_with_no_access_in_scope_is_refused() {
    let text = format!(
        "{COUNTER}\
         pub reset = function (to: u64) -> u64 {{\n\
         \x20   mut counter.deref = to;\n\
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
         pub reset = function (value: 0 u64, read: Access(counter, value, 1/2)) -> (read) {{\n\
         \x20   mut counter.deref = 0;\n\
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
         pub drop = function (value: 0 u64, access: Access(counter, value)) {{\n\
         }};\n"
    );
    fails(
        "a_function_that_is_not_main_does_not_leave_the_access",
        "LUS4001",
        &text,
    );
}

/// What the cell starts with is computed as a `const` is: the term is
/// closed, and the access says the value form it computes to.
#[test]
fn the_value_is_computed_by_the_checker() {
    let out = passes(
        "the_value_is_computed_by_the_checker",
        "second = function (a: u64, b: u64) -> u64 { b };\n\
         pub steps = memory.static(value = second(a = 1, b = 2), T = u64);\n\
         pub main = function (host: Host) -> (host) {\n\
         \x20   now = steps.deref;\n\
         };\n",
    );
    assert!(
        out.dump.contains("steps = static(u64, const second(1, 2))"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("Access(u64, steps, Init(u64, 2), 1) = the access to `steps`"),
        "{}",
        out.dump
    );
}
