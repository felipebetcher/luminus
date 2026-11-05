//! The steps of the contents in front of a goal that is no read (`lang.md`
//! 3.1, "Contents"), from source: a goal of arithmetic that mentions the
//! `length` of a content, the cell a store of a type of class `linear` asks
//! `.Uninitialized`, and two contents that a request for an access compares.
//!
//! Where the kernel refuses a program here that the elaborator and the
//! passes over the core accept, what it says is written beside it.

use crate::std_lib;
use std_lib::{Out, accepted_but, refused};

const FILE: &str = "elab_contents_goals";

fn passes(name: &str, text: &str, refusals: &[&str]) -> Out {
    accepted_but(FILE, name, text, refusals)
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, text)
}

/// A record that holds a block as `ArrayList` of `array_list.lus` does: the items, full,
/// then `capacity - count` empty cells.
const STACK: &str = "\
public Stack = type (T: linear Type = _, items: List(T)) {
    Stack(
        count: u64,
        capacity: u64,
        buffer: Pointer(Array(T, capacity)),
        length_ok: count == length(items),
        capacity_ok: natural(count) <= natural(capacity),
        buffer_access: Access(buffer, append(contents(items), [.Uninitialized; sub(capacity, count)])),
        allocation: Allocation(buffer),
    ),
};
";

/// The `length` of an `append` is an atom to 3.1 as it is written. The
/// steps bring it to the sum of the two lengths, the `length` of a
/// `contents` to the length of its items and the `length` of a repeat to
/// its count, and the goal is then one of arithmetic over the facts in
/// scope (`lang.md` 3.1).
#[test]
fn a_goal_of_arithmetic_reads_the_length_of_a_content_by_the_steps() {
    let out = passes(
        "a_goal_of_arithmetic_reads_the_length_of_a_content_by_the_steps",
        "public fits = function (T: Type = _, items: List(T), count: u64 = _, capacity: u64, bigger: u64,\n\
         \x20                    length_ok: count == length(items), capacity_ok: natural(count) <= natural(capacity),\n\
         \x20                    more: natural(capacity) < natural(bigger))\n\
         \x20   -> (kept: take(bigger, append(contents(items), [.Uninitialized; sub(capacity, count)])) == append(contents(items), [.Uninitialized; sub(capacity, count)])) {\n\
         \x20   (kept = take_past_end_is_whole_list(_, list = append(contents(items), [.Uninitialized; sub(capacity, count)]), n = bigger))\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("take_past_end_is_whole_list("),
        "{}",
        out.dump
    );
}

/// The same goal where nothing bounds `capacity`: the steps are taken, and the
/// counterexample gives the numbers that break the sum (LUS3001).
#[test]
fn a_length_of_a_content_that_the_facts_do_not_bound_is_refused() {
    let out = fails(
        "a_length_of_a_content_that_the_facts_do_not_bound_is_refused",
        "LUS3001",
        "public fits = function (T: Type = _, items: List(T), count: u64 = _, capacity: u64, bigger: u64,\n\
         \x20                    length_ok: count == length(items), capacity_ok: natural(count) <= natural(capacity),\n\
         \x20                    more: natural(count) < natural(bigger))\n\
         \x20   -> (kept: take(bigger, append(contents(items), [.Uninitialized; sub(capacity, count)])) == append(contents(items), [.Uninitialized; sub(capacity, count)])) {\n\
         \x20   (kept = take_past_end_is_whole_list(_, list = append(contents(items), [.Uninitialized; sub(capacity, count)]), n = bigger))\n\
         };\n",
    );
    assert!(out.text.contains("counterexample"), "{}", out.text);
    assert!(out.text.contains("natural(capacity) = "), "{}", out.text);
}

/// A store of a type of class `linear` asks that the cell is `.Uninitialized`
/// (`lang.md` 2.10). At the first cell past the items the step of `append`
/// goes right and the step of the repeat gives `.Uninitialized`, each under the
/// condition 3.1 decides.
#[test]
fn a_store_past_the_items_finds_the_cell_empty_by_the_steps() {
    let out = passes(
        "a_store_past_the_items_finds_the_cell_empty_by_the_steps",
        "public put = function (T: linear Type, items: List(T), spare: Natural, buffer: Pointer(Array(T, length(items) + spare)),\n\
         \x20                   access: Access(buffer, append(contents(items), [.Uninitialized; spare])),\n\
         \x20                   i: u64, at_end: i == length(items), room: 0 < spare, item: T)\n\
         \x20   -> (access: Access(buffer, update(append(contents(items), [.Uninitialized; spare]), i, .Initialized(item)))) {\n\
         \x20   mutable buffer[i] = item;\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("append_shifts_right_contents("),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("every_content_of_replicate_is_value("),
        "{}",
        out.dump
    );
}

/// A store at an index that nothing puts past the items: neither step of
/// `append` has its condition, the cell is not known `.Uninitialized`, and the
/// error shows the content the steps stopped at (LUS3002).
#[test]
fn a_store_at_an_index_not_known_past_the_items_is_refused() {
    let out = fails(
        "a_store_at_an_index_not_known_past_the_items_is_refused",
        "LUS3002",
        "public put = function (T: linear Type, items: List(T), spare: Natural, buffer: Pointer(Array(T, length(items) + spare)),\n\
         \x20                   access: Access(buffer, append(contents(items), [.Uninitialized; spare])),\n\
         \x20                   i: u64, inside: i < length(items) + spare, item: T)\n\
         \x20   -> (access: Access(buffer, update(append(contents(items), [.Uninitialized; spare]), i, .Initialized(item)))) {\n\
         \x20   mutable buffer[i] = item;\n\
         };\n",
    );
    assert!(
        out.text.contains("equal to `Uninitialized`"),
        "{}",
        out.text
    );
}

/// The block of a record with no items is `.Nil` followed by `capacity - count`
/// empty cells. `append(.Nil, r)` computes to `r`, `length_ok` says that `count`
/// is `ghost`, and the two repeats are equal by congruence at their counts,
/// which 3.1 decides equal (`lang.md` 3.2).
///
/// The access is cast along the equation between the two arrays, which
/// `equal_contents_give_equal_arrays` of the prelude gives from the one between the lists
/// (`lang.md` 2.10).
#[test]
fn the_block_of_an_empty_record_is_as_many_empty_cells_as_it_has() {
    let text = format!(
        "{STACK}\
         public end = function (T: linear Type, state: Heap, stack: Stack(.Nil, T = T)) -> (state) {{\n\
         \x20   .Stack(buffer) = stack;\n\
         \x20   memory.deallocate_array(at = buffer);\n\
         }};\n"
    );
    let out = passes(
        "the_block_of_an_empty_record_is_as_many_empty_cells_as_it_has",
        &text,
        &[],
    );
    assert!(
        out.dump.contains("equal_contents_give_equal_arrays("),
        "{}",
        out.dump
    );
    assert!(!out.dump.contains("function (x: List("), "{}", out.dump);
}

/// The same access written as the argument (`lang.md` 3.4): its content is
/// not the one the parameter asks by conversion, and the cast the checker
/// puts around it is the same one, over the array.
#[test]
fn an_access_written_as_an_argument_is_cast_over_the_array() {
    let out = passes(
        "an_access_written_as_an_argument_is_cast_over_the_array",
        "public end = function (T: linear Type, state: Heap, capacity: u64, count: u64, none: natural(count) == 0,\n\
         \x20                   buffer: Pointer(Array(T, capacity)),\n\
         \x20                   access: Access(buffer, [.Uninitialized; sub(capacity, count)]), allocation: Allocation(buffer))\n\
         \x20   -> (state) {\n\
         \x20   memory.deallocate_array(at = buffer, access = access);\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("equal_contents_give_equal_arrays("),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("function (_'1: Array(T, natural(Bits64, capacity)))"),
        "{}",
        out.dump
    );
    assert!(!out.dump.contains("function (x: List("), "{}", out.dump);
}

/// The same record with items nothing says are none: the two contents are
/// not equal, and the error shows both (LUS3002).
#[test]
fn the_block_of_a_record_with_items_is_not_empty_cells() {
    let text = format!(
        "{STACK}\
         public end = function (T: linear Type, state: Heap, items: List(T), stack: Stack(items, T = T)) -> (state) {{\n\
         \x20   .Stack(buffer) = stack;\n\
         \x20   memory.deallocate_array(at = buffer);\n\
         }};\n"
    );
    let out = fails(
        "the_block_of_a_record_with_items_is_not_empty_cells",
        "LUS3002",
        &text,
    );
    assert!(out.text.contains("asks the cell to hold"), "{}", out.text);
}

/// Two contents of an array that differ in one cell, equal by the
/// hypothesis on that cell: congruence at `.Initialized` is taken at the array
/// its field declares, and the chain between the two lists of cells is
/// brought there by `equal_contents_give_equal_arrays` (`lang.md` 2.10 and 3.2). A family over
/// the bare list is no function `.Initialized` takes, and the kernel refuses it.
#[test]
fn two_contents_of_an_array_equal_cell_by_cell_are_equal_at_the_array() {
    let out = passes(
        "two_contents_of_an_array_equal_cell_by_cell_are_equal_at_the_array",
        "same = function (a: u64, b: u64 = _, c: u64 = _, h: b == c)\n\
         \x20   -> Equal([a, b], [a, c], T = Content(Array(u64, 2))) {\n\
         \x20   _\n\
         };\n",
        &[],
    );
    assert!(
        out.dump
            .contains("equal_contents_give_equal_arrays(u64, 2,"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("function (x: Array(u64, 2)) { Initialized("),
        "{}",
        out.dump
    );
}
