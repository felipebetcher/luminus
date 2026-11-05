//! An array in a cell (`lang.md` 2.10 and 4.6), from source: a read and a
//! write at an index, the content of a local array, forgetting cell by
//! cell, an array that is `.Uninitialized` and its cells, and the access to an
//! array cut by range and by cell and mended.
//!
//! Where the kernel refuses a program here that the elaborator and the
//! passes over the core accept, what it says is written beside it.

use crate::std_lib;
use std_lib::{Out, accepted_but, refused, run};

const FILE: &str = "elab_tokens_arrays";

fn passes(name: &str, text: &str, refusals: &[&str]) -> Out {
    accepted_but(FILE, name, text, refusals)
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, text)
}

/// A write at an index leaves `update` in the content, and a read at the
/// same index after it reads what was written (`lang.md` 2.10): the
/// content at `i` is brought to a constructor by the steps of 3.1, and the
/// value read is that content, by conversion. Over a content of class `free`
/// the write is `forget_at` then `write_at`, and the access is cast along
/// `second_update_overwrites_first` to one update of the cell.
#[test]
fn a_read_and_a_write_at_an_index_leave_the_content_updated() {
    let out = passes(
        "a_read_and_a_write_at_an_index_leave_the_content_updated",
        "public store = function (n: Natural, a: Pointer(Array(u64, n)), cells: ghost Array(u64, n), access: Access(a, cells),\n\
         \x20                     i: u64, inside: i < n, v: u64)\n\
         \x20   -> (got: u64, same: got == v, access: Access(a, update(cells, i, v))) {\n\
         \x20   mutable a[i] = v;\n\
         \x20   back = a[i];\n\
         \x20   (got = back, same = .Reflexivity)\n\
         };\n",
        &[],
    );
    for call in [
        "forget_at(u64, n, a, cells, natural(Bits64, i),",
        "write_at(u64, n, a, update(u64, cells, natural(Bits64, i), Uninitialized(u64)), i,",
        "second_update_overwrites_first(u64, cells, natural(Bits64, i), Uninitialized(u64), Initialized(u64, v))",
    ] {
        assert!(out.dump.contains(call), "{call} in\n{}", out.dump);
    }
    assert!(
        out.dump.contains("update_writes_its_index("),
        "{}",
        out.dump
    );
}

/// A read at an index of an array that holds the items of a list is the
/// item at that index (`lang.md` 2.10): `content_at(contents(items), i)`
/// is `.Initialized(nth(items, i, _))` by a step, under the bound that the
/// checker decides.
#[test]
fn a_read_at_an_index_is_the_item_of_the_list_at_that_index() {
    let out = passes(
        "a_read_at_an_index_is_the_item_of_the_list_at_that_index",
        "public get = function (T: free Type, solid: Solid(T), items: List(T), values: Pointer(Array(T, length(items))),\n\
         \x20                   read: Access(values, items, part = _), i: u64, inside: i < length(items))\n\
         \x20   -> (got: T, bound: i < length(items), same: got == nth(items, i, bound), read) {\n\
         \x20   v = values[i];\n\
         \x20   (got = v, same = .Reflexivity)\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("contents_hold_initialized_elements("),
        "{}",
        out.dump
    );
}

/// The value read converts with the item where the proof of the bound is
/// left out (`lang.md` 2.10): `nth(items, natural(i), _)` is the value, and the
/// bound that the steps decided fills the hole.
#[test]
fn a_read_through_the_items_is_the_item_under_a_bound_left_out() {
    let out = passes(
        "a_read_through_the_items_is_the_item_under_a_bound_left_out",
        "public Holds = type (T: Type = _, items: List(T), key: T, index: u64) {\n\
         \x20   public Holds(in_bounds: index < length(items), same: nth(items, index, in_bounds) == key),\n\
         };\n\
         public get = function (T: free Type, solid: Solid(T), items: List(T), values: Pointer(Array(T, length(items))),\n\
         \x20                   read: Access(values, items, part = _), i: u64, inside: i < length(items))\n\
         \x20   -> (got: T, holds: Holds(items, got, i), read) {\n\
         \x20   v = values[i];\n\
         \x20   (got = v, holds = .Holds(_, .Reflexivity))\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("contents_hold_initialized_elements("),
        "{}",
        out.dump
    );
}

/// A read below the length of the items, of an array that holds them and
/// then cells that are `.Uninitialized`, is the item at that index (`lang.md`
/// 2.10): the step of `append` goes left, and the step of `contents` gives
/// the item. `nth` does not depend on its bound, by `element_ignores_bound_proof`.
#[test]
fn a_read_on_the_left_of_an_append_is_the_item_of_the_list() {
    let out = passes(
        "a_read_on_the_left_of_an_append_is_the_item_of_the_list",
        "public get = function (T: free Type, solid: Solid(T), items: List(T), spare: Natural, values: Pointer(Array(T, length(items) + spare)),\n\
         \x20                   read: Access(values, append(contents(items), [.Uninitialized; spare]), part = _),\n\
         \x20                   i: u64, inside: i < length(items))\n\
         \x20   -> (got: T, same: got == nth(items, i, inside), read) {\n\
         \x20   v = values[i];\n\
         \x20   (got = v, same = element_ignores_bound_proof(items, i, _, inside))\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("append_keeps_left_contents("),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("contents_hold_initialized_elements("),
        "{}",
        out.dump
    );
}

/// A read at an index that nothing puts below the length of the items is
/// refused (`lang.md` 2.10): no step says which side of the `append` the
/// cell is on, so the cell is not known to be full. The error names the
/// condition of the step, not the items the `append` is stuck on.
#[test]
fn a_read_at_an_index_not_known_below_the_length_is_refused() {
    let out = fails(
        "a_read_at_an_index_not_known_below_the_length_is_refused",
        "LUS4005",
        "public get = function (T: free Type, solid: Solid(T), items: List(T), spare: Natural, values: Pointer(Array(T, length(items) + spare)),\n\
         \x20                   read: Access(values, append(contents(items), [.Uninitialized; spare]), part = _),\n\
         \x20                   i: u64, inside: i < length(items) + spare)\n\
         \x20   -> (got: T, read) {\n\
         \x20   v = values[i];\n\
         \x20   (got = v)\n\
         };\n",
    );
    assert!(out.text.contains("`values[..]`"), "{}", out.text);
    assert!(out.text.contains("`i < length(items)`"), "{}", out.text);
}

/// A read past the items, where the cells are `.Uninitialized`, is LUS4005
/// (`lang.md` 2.10): the step of `append` goes right and the cell there
/// holds nothing.
#[test]
fn a_read_on_the_right_of_an_append_is_an_empty_cell() {
    let out = fails(
        "a_read_on_the_right_of_an_append_is_an_empty_cell",
        "LUS4005",
        "public get = function (T: free Type, solid: Solid(T), items: List(T), spare: Natural, values: Pointer(Array(T, length(items) + spare)),\n\
         \x20                   read: Access(values, append(contents(items), [.Uninitialized; spare]), part = _),\n\
         \x20                   i: u64, past: length(items) <= i, inside: i < length(items) + spare)\n\
         \x20   -> (got: T, read) {\n\
         \x20   v = values[i];\n\
         \x20   (got = v)\n\
         };\n",
    );
    assert!(out.text.contains("`values[..]`"), "{}", out.text);
}

/// A local array is a local with an address (`lang.md` 2.10): its cell
/// holds the list of its cells, each full, and a read by name at an index
/// reads through the access of the local.
#[test]
fn a_local_array_holds_its_cells_and_is_read_at_an_index() {
    let out = passes(
        "a_local_array_holds_its_cells_and_is_read_at_an_index",
        "public second = function () -> (got: u64, same: got == 4) {\n\
         \x20   pair: Array(u64, 2) = [3, 4];\n\
         \x20   value = pair[1];\n\
         \x20   (got = value, same = .Reflexivity)\n\
         };\n",
        &[],
    );
    assert!(
        out.dump
            .contains("Initialized(Array(u64, 2), contents(u64, [3, 4]))"),
        "{}",
        out.dump
    );
}

/// A block of the heap is written at two indices, read, and freed
/// (`lang.md` 2.10 and 4.2). `deallocate_array` asks every cell `.Uninitialized`, and a
/// `u64` is of class `free`: each cell that is full is forgotten, by a call of
/// `forget_at` for each.
#[test]
fn a_block_is_cleared_by_forgetting_each_full_cell() {
    let out = passes(
        "a_block_is_cleared_by_forgetting_each_full_cell",
        "public block = function (state: Heap) -> (state, got: u64, same: got == 10) {\n\
         \x20   .Some(value = (at = buffer)) = memory.allocate_array(count = 4, T = u64).made else {\n\
         \x20       .None { (got = 10, same = .Reflexivity) }\n\
         \x20   };\n\
         \x20   mutable buffer[0] = 10;\n\
         \x20   mutable buffer[1] = 20;\n\
         \x20   first = buffer[0];\n\
         \x20   memory.deallocate_array(at = buffer);\n\
         \x20   (got = first, same = .Reflexivity)\n\
         };\n",
        &[],
    );
    assert_eq!(
        out.dump.matches("= forget_at(u64, 4, buffer,").count(),
        2,
        "{}",
        out.dump
    );
}

/// An array that is `.Uninitialized` is its cells, each `.Uninitialized`, and back
/// (`lang.md` 2.10): the checker goes from one to the other where either
/// is asked, by `spread` and `gather` of `memory.lus`.
#[test]
fn an_empty_array_is_spread_into_its_cells_and_gathered() {
    let out = passes(
        "an_empty_array_is_spread_into_its_cells_and_gathered",
        "public Handle = linear type { Handle(fd: u64) };\n\
         public external look: function (at: Pointer(Array(Handle, 2)), access: Access(at, [.Uninitialized; 2])) -> (access);\n\
         public both = function (state: Heap) -> (state) {\n\
         \x20   .Some(value = (at = buffer)) = memory.allocate(T = Array(Handle, 2)).made else {\n\
         \x20       .None { }\n\
         \x20   };\n\
         \x20   look(at = buffer);\n\
         \x20   memory.deallocate(at = buffer);\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("= spread(Handle, 2, buffer,"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("= gather(Handle, 2, buffer,"),
        "{}",
        out.dump
    );
}

/// A function that takes the access to one cell and keeps it.
const KEEP: &str =
    "public external keep: function (at: Pointer(u64), c: Content(u64), access: Access(at, c));\n";

/// `buffer[i].pointer` is the address of one cell of an array, and a request at
/// it cuts the access to the array around the cell (`lang.md` 4.6): the
/// cells before it, the cell, taken as an access to a cell, and the cells
/// after it. The two ranges hold what `lang.md` 2.10 says: `take(i,
/// cells)` and `drop(.Successor(i), cells)`. Each is cast to that spelling along
/// `equal_contents_give_equal_arrays` of the prelude, under a family that binds an erased array,
/// so the kernel reads the length of what it is given.
#[test]
fn the_address_of_an_element_cuts_the_array_around_one_cell() {
    let out = passes(
        "the_address_of_an_element_cuts_the_array_around_one_cell",
        &format!(
            "{KEEP}public around = function (n: Natural, buffer: Pointer(Array(u64, n)), cells: ghost Array(u64, n), access: Access(buffer, cells),\n\
             \x20                      i: u64, inside: i < n)\n\
             \x20   -> (\n\
             \x20       front: Access(at_offset(buffer, 0, count = i), take(i, cells)),\n\
             \x20       back: Access(\n\
             \x20           at_offset(at_offset(buffer, i, count = sub(n, i)), 1, count = sub(sub(n, i), 1)),\n\
             \x20           drop(.Successor(i), cells),\n\
             \x20       ),\n\
             \x20   ) {{\n\
             \x20   keep(at = buffer[i].pointer);\n\
             }};\n"
        ),
        &[],
    );
    assert_eq!(out.dump.matches("= cut(u64,").count(), 2, "{}", out.dump);
    assert!(out.dump.contains("= as_cell(u64,"), "{}", out.dump);
    assert!(
        out.dump
            .contains("cell_of_offset_range_is_shifted_cell(u64,"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("equal_contents_give_equal_arrays(u64,"),
        "{}",
        out.dump
    );
}

/// A function that writes 7 in a cell.
const SEVEN: &str = "public external seven: function (at: Pointer(u64), old: Content(u64), access: Access(at, old))\n\
                     \x20   -> (access: Access(at, 7));\n";

/// The address of an element given to a call that writes it, and the whole
/// access asked afterwards (`lang.md` 4.6): the pieces are mended into the
/// access to the array, whose content is `update` of what it was at that
/// index (`lang.md` 2.10), by `pieces_around_new_value_are_update` of the prelude.
#[test]
fn a_cell_written_by_a_call_is_mended_into_the_array_updated() {
    let out = passes(
        "a_cell_written_by_a_call_is_mended_into_the_array_updated",
        &format!(
            "{SEVEN}public write = function (n: Natural, buffer: Pointer(Array(u64, n)), cells: ghost Array(u64, n), access: Access(buffer, cells),\n\
             \x20                     i: u64, inside: i < n)\n\
             \x20   -> (access: Access(buffer, update(cells, i, 7))) {{\n\
             \x20   seven(at = buffer[i].pointer);\n\
             }};\n"
        ),
        &[],
    );
    assert!(out.dump.contains("= as_array(u64,"), "{}", out.dump);
    assert_eq!(out.dump.matches("= mend(u64,").count(), 2, "{}", out.dump);
    assert!(
        out.dump.contains("pieces_around_new_value_are_update("),
        "{}",
        out.dump
    );
}

/// A cell at the first or the last index, or of an array of one cell, is
/// cut with a range of no cell beside it, which names no cut of the range
/// that holds the cell: the pieces are mended all the same (`lang.md`
/// 2.10).
#[test]
fn a_cell_at_an_end_of_its_array_is_mended_into_the_array() {
    passes(
        "a_cell_at_an_end_of_its_array_is_mended_into_the_array",
        &format!(
            "{SEVEN}public one = function (buffer: Pointer(Array(u64, 1)), c: Content(u64), access: Access(buffer, [c]))\n\
             \x20   -> (access: Access(buffer, [7])) {{\n\
             \x20   seven(at = buffer[0].pointer);\n\
             }};\n\
             public first = function (buffer: Pointer(Array(u64, 2)), cells: ghost Array(u64, 2), access: Access(buffer, cells))\n\
             \x20   -> (access: Access(buffer, update(cells, 0, 7))) {{\n\
             \x20   seven(at = buffer[0].pointer);\n\
             }};\n\
             public last = function (buffer: Pointer(Array(u64, 2)), c: Content(u64), d: Content(u64), access: Access(buffer, [c, d]))\n\
             \x20   -> (access: Access(buffer, [c, 7])) {{\n\
             \x20   seven(at = buffer[1].pointer);\n\
             }};\n\
             public only = function (buffer: Pointer(Array(u64, 1)), cells: ghost Array(u64, 1), access: Access(buffer, cells),\n\
             \x20                    i: u64, inside: natural(i) < 1)\n\
             \x20   -> (access: Access(buffer, update(cells, i, 7))) {{\n\
             \x20   seven(at = buffer[i].pointer);\n\
             }};\n"
        ),
        &[],
    );
}

/// Two cells written one after the other, the second after the first: the
/// change after the cell comes out of the mend, by `update_after_cell_moves_into_pieces`, and
/// the whole is `update` of `update` (`lang.md` 2.10).
#[test]
fn two_cells_written_one_by_one_are_mended_into_the_whole() {
    let out = passes(
        "two_cells_written_one_by_one_are_mended_into_the_whole",
        &format!(
            "{SEVEN}public two = function (n: Natural, buffer: Pointer(Array(u64, n)), cells: ghost Array(u64, n), access: Access(buffer, cells),\n\
             \x20                   i: u64, j: u64, inside: j < n, apart: natural(i) < natural(j))\n\
             \x20   -> (access: Access(buffer, update(update(cells, i, 7), j, 7))) {{\n\
             \x20   seven(at = buffer[i].pointer);\n\
             \x20   seven(at = buffer[j].pointer);\n\
             }};\n"
        ),
        &[],
    );
    assert!(
        out.dump.contains("update_after_cell_moves_into_pieces("),
        "{}",
        out.dump
    );
}

/// The same, with a read at that index after the call (`lang.md` 2.10):
/// the read asks the access to the array, which is mended first, and the
/// content at the index is what the call wrote, by `update_writes_its_index`.
#[test]
fn a_cell_written_by_a_call_is_read_at_its_index() {
    let out = passes(
        "a_cell_written_by_a_call_is_read_at_its_index",
        &format!(
            "{SEVEN}public write = function (n: Natural, buffer: Pointer(Array(u64, n)), cells: ghost Array(u64, n), access: Access(buffer, cells),\n\
             \x20                     i: u64, inside: i < n)\n\
             \x20   -> (got: u64, same: got == 7, access: Access(buffer, update(cells, i, 7))) {{\n\
             \x20   seven(at = buffer[i].pointer);\n\
             \x20   back = buffer[i];\n\
             \x20   (got = back, same = .Reflexivity)\n\
             }};\n"
        ),
        &[],
    );
    assert!(
        out.dump.contains("pieces_around_new_value_are_update("),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("update_writes_its_index("),
        "{}",
        out.dump
    );
}

/// A function that fills a range of an array with zeros.
const CLEAR: &str = "public external clear: function (k: Natural, at: Pointer(Array(u64, k)), old: ghost Array(u64, k), access: Access(at, old))\n\
                     \x20   -> (access: Access(at, [.Initialized(0); k]));\n";

/// A function that takes the access to a range of an array and gives it
/// back as it was.
const LOOK: &str = "public external look_at: function (k: Natural, at: Pointer(Array(u64, k)), old: ghost Array(u64, k), access: Access(at, old))\n\
                    \x20   -> (access: Access(at, old));\n";

/// The address of a range cuts the access to the array at an index
/// (`lang.md` 4.6), and the two halves, each given to a call that leaves
/// it as it was, are mended into the access they were cut from: its
/// content is the one it had (`lang.md` 2.10), by `take_then_drop_rebuild_list`. A
/// half that a call gave back is at the address the call was given, and is
/// cast to the address the cut gave it. The addresses of the halves are
/// parameters, each with the equation that says which range it is.
#[test]
fn two_halves_given_to_two_calls_are_mended_as_they_were_cut() {
    let out = passes(
        "two_halves_given_to_two_calls_are_mended_as_they_were_cut",
        &format!(
            "{LOOK}public two_halves_sum_to_whole = function (buffer: Pointer(Array(u64, 4)), cells: ghost Array(u64, 4), access: Access(buffer, cells),\n\
             \x20                      left: Pointer(Array(u64, 2)), is_left: Equal(left, at_offset(buffer, 0, count = 2)),\n\
             \x20                      right: Pointer(Array(u64, 2)), is_right: Equal(right, at_offset(buffer, 2, count = 2)))\n\
             \x20   -> (access: Access(buffer, cells)) {{\n\
             \x20   look_at(at = left);\n\
             \x20   look_at(at = right);\n\
             }};\n"
        ),
        &[],
    );
    assert_eq!(out.dump.matches("= cut(u64,").count(), 1, "{}", out.dump);
    assert_eq!(out.dump.matches("= mend(u64,").count(), 1, "{}", out.dump);
    assert!(
        out.dump.contains("take_then_drop_rebuild_list("),
        "{}",
        out.dump
    );
}

/// The same where each call changes its half (`lang.md` 2.10): the array
/// holds the two contents one after the other, and the length of each is
/// the one its range has. No content is cast.
#[test]
fn two_halves_written_by_two_calls_are_mended_into_the_two_contents() {
    let out = passes(
        "two_halves_written_by_two_calls_are_mended_into_the_two_contents",
        &format!(
            "{CLEAR}public two_halves_sum_to_whole = function (buffer: Pointer(Array(u64, 4)), cells: ghost Array(u64, 4), access: Access(buffer, cells),\n\
             \x20                      left: Pointer(Array(u64, 2)), is_left: Equal(left, at_offset(buffer, 0, count = 2)),\n\
             \x20                      right: Pointer(Array(u64, 2)), is_right: Equal(right, at_offset(buffer, 2, count = 2)))\n\
             \x20   -> (access: Access(buffer, append([.Initialized(0); 2], [.Initialized(0); 2], T = Content(u64)))) {{\n\
             \x20   clear(at = left);\n\
             \x20   clear(at = right);\n\
             }};\n"
        ),
        &[],
    );
    assert_eq!(out.dump.matches("= cut(u64,").count(), 1, "{}", out.dump);
    assert_eq!(out.dump.matches("= mend(u64,").count(), 1, "{}", out.dump);
}

/// A range in the middle of an array cuts its access twice, into three
/// pieces (`lang.md` 4.6): the cells before the range, the range, and the
/// cells after it, spelled `drop(natural_sum(from, count), cells)` by `drop_twice_is_drop_of_sum`
/// of the prelude (`lang.md` 2.10). The law `offset_of_offset` is stated,
/// so the range is known at its address in the array. Given to a call that
/// leaves it as it was, the three are mended into the content they were
/// cut from, by `three_pieces_rebuild_list`.
#[test]
fn a_range_in_the_middle_given_to_a_call_is_mended_as_it_was_cut() {
    let out = passes(
        "a_range_in_the_middle_given_to_a_call_is_mended_as_it_was_cut",
        &format!(
            "{LOOK}public middle = function (buffer: Pointer(Array(u64, 4)), cells: ghost Array(u64, 4), access: Access(buffer, cells),\n\
             \x20                      mid: Pointer(Array(u64, 2)), is_mid: Equal(mid, at_offset(buffer, 1, count = 2)))\n\
             \x20   -> (access: Access(buffer, cells)) {{\n\
             \x20   look_at(at = mid);\n\
             }};\n"
        ),
        &[],
    );
    assert_eq!(out.dump.matches("= cut(u64,").count(), 2, "{}", out.dump);
    assert_eq!(out.dump.matches("= mend(u64,").count(), 2, "{}", out.dump);
    assert!(out.dump.contains("offset_of_offset(u64,"), "{}", out.dump);
    assert!(
        out.dump.contains("drop_twice_is_drop_of_sum("),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("three_pieces_rebuild_list("),
        "{}",
        out.dump
    );
}

/// The same where the call changes the range (`lang.md` 2.10): the array
/// holds the cells before the range, what the call left, and the cells
/// after it, `append(take(from, cells), append(r, drop(natural_sum(from, count),
/// cells)))`. No lemma says more of it, and `three_pieces_rebuild_list` is not called.
#[test]
fn a_range_in_the_middle_written_by_a_call_is_mended_around_what_it_left() {
    let out = passes(
        "a_range_in_the_middle_written_by_a_call_is_mended_around_what_it_left",
        &format!(
            "{CLEAR}public middle = function (buffer: Pointer(Array(u64, 4)), cells: ghost Array(u64, 4), access: Access(buffer, cells),\n\
             \x20                      mid: Pointer(Array(u64, 2)), is_mid: Equal(mid, at_offset(buffer, 1, count = 2)))\n\
             \x20   -> (access: Access(buffer, append(take(1, cells), append([.Initialized(0); 2], drop(3, cells), T = Content(u64))))) {{\n\
             \x20   clear(at = mid);\n\
             }};\n"
        ),
        &[],
    );
    assert_eq!(out.dump.matches("= mend(u64,").count(), 2, "{}", out.dump);
    assert!(
        out.dump.contains("drop_twice_is_drop_of_sum("),
        "{}",
        out.dump
    );
    assert!(
        !out.dump.contains("three_pieces_rebuild_list("),
        "{}",
        out.dump
    );
}

// ---- what is refused ------------------------------------------------------------

/// A request at a cell of an array, where the access in scope is to
/// another cell of it and nothing says the two indices are the same or
/// differ, stops the search with the numbers that tell them apart
/// (LUS4008, `lang.md` 4.6).
#[test]
fn two_indices_neither_equal_nor_apart_are_refused() {
    let out = fails(
        "two_indices_neither_equal_nor_apart_are_refused",
        "LUS4008",
        &format!(
            "{KEEP}public other = function (n: Natural, buffer: Pointer(Array(u64, n)), x: Content(u64), i: u64, j: u64,\n\
             \x20                     within: j <= n, access: Access(at_cell(buffer, i), x)) {{\n\
             \x20   keep(at = buffer[j].pointer);\n\
             }};\n"
        ),
    );
    assert!(out.text.contains("`natural(j) = 1`"), "{}", out.text);
    assert!(out.text.contains("`natural(i) = 0`"), "{}", out.text);
}

/// A read of a cell that nothing wrote is LUS4005 (`lang.md` 2.10): the
/// content at the index is `.Uninitialized`.
#[test]
fn a_read_of_an_empty_cell_at_an_index_is_refused() {
    let out = fails(
        "a_read_of_an_empty_cell_at_an_index_is_refused",
        "LUS4005",
        "public block = function (state: Heap) -> (state, got: u64) {\n\
         \x20   .Some(value = (at = buffer)) = memory.allocate_array(count = 4, T = u64).made else {\n\
         \x20       .None { (got = 10) }\n\
         \x20   };\n\
         \x20   mutable buffer[0] = 10;\n\
         \x20   third = buffer[2];\n\
         \x20   memory.deallocate_array(at = buffer);\n\
         \x20   (got = third)\n\
         };\n",
    );
    assert!(out.text.contains("`buffer[..]`"), "{}", out.text);
}

/// A read at an index of an array nothing is known of is LUS4005
/// (`lang.md` 3.1): `content_at(cells, natural(j))` is stuck on `cells`, and
/// a hypothesis `Full` of it is not a step. The error names what the
/// content is stuck on, and no case of `cells`: its `.Nil` is one that
/// `NaturalLess(natural(j), n)` excludes.
#[test]
fn a_read_of_a_cell_stuck_on_its_array_names_the_array_and_no_case() {
    let out = fails(
        "a_read_of_a_cell_stuck_on_its_array_names_the_array_and_no_case",
        "LUS4005",
        "public look = function (n: Natural, at: Pointer(Array(u64, n)), cells: ghost Array(u64, n), access: Access(at, cells),\n\
         \x20                    j: u64, inside: j < n, full: Full(content_at(cells, j)))\n\
         \x20   -> (got: u64, access: Access(at, _)) {\n\
         \x20   back = at[j];\n\
         \x20   (got = back)\n\
         };\n",
    );
    assert!(out.text.contains("is stuck on `cells`"), "{}", out.text);
    assert!(!out.text.contains(".Nil"), "{}", out.text);
}

/// Two ranges of one array that start at numbers the arithmetic of 3.1
/// decides the same are one address (`lang.md` 3.2): nothing depends on
/// where a range starts, so congruence is taken there. The count of a range
/// stands in its type, and the two are written with one count.
#[test]
fn two_ranges_that_start_at_numbers_decided_equal_are_one_address() {
    let out = passes(
        "two_ranges_that_start_at_numbers_decided_equal_are_one_address",
        "public same = function (n: Natural = _, a: Pointer(Array(u64, n)), k: Natural, c: Natural)\n\
         \x20   -> Equal(at_offset(a, k + 1, count = c), at_offset(a, .Successor(k), count = c)) {\n\
         \x20   _\n\
         };\n\
         public inner = function (n: Natural = _, a: Pointer(Array(u64, n)), k: Natural, c: Natural)\n\
         \x20   -> Equal(at_offset(at_offset(a, k, count = sub(n, k)), 1, count = c), at_offset(a, .Successor(k), count = c)) {\n\
         \x20   law = memory.offset_of_offset(a, k, sub(n, k), 1, c);\n\
         \x20   _\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("cong("), "{}", out.dump);
}

/// Two ranges that start at two numbers nothing relates are not known to be
/// one address (LUS3002).
#[test]
fn two_ranges_that_start_at_numbers_nothing_relates_are_not_one_address() {
    let out = fails(
        "two_ranges_that_start_at_numbers_nothing_relates_are_not_one_address",
        "LUS3002",
        "public same = function (n: Natural = _, a: Pointer(Array(u64, n)), k: Natural, j: Natural, c: Natural)\n\
         \x20   -> Equal(at_offset(a, j, count = c), at_offset(a, k, count = c)) {\n\
         \x20   _\n\
         };\n",
    );
    assert!(out.text.contains("left = j, right = k"), "{}", out.text);
}

/// A function that writes `count` cells at indices nothing relates to `j`
/// and then reads the cell at `j`: the read splits once on each write.
fn writes_then_a_read(count: usize) -> String {
    let mut binders = String::new();
    let mut writes = String::new();
    for at in 0..count {
        binders.push_str(&format!("i{at}: u64, in{at}: i{at} < n, "));
        writes.push_str(&format!("    mutable a[i{at}] = 0;\n"));
    }
    format!(
        "public store = function (n: Natural, a: Pointer(Array(u64, n)), access: Access(a, [0; n]),\n\
         \x20                     {binders}j: u64, inside: j < n)\n\
         \x20   -> (got: u64, access: Access(a, _)) {{\n\
         {writes}\
         \x20   back = a[j];\n\
         \x20   (got = back)\n\
         }};\n"
    )
}

/// A read over writes at indices that 3.1 decides neither equal to its own
/// nor apart from it is checked under each (`lang.md` 3.1): eight writes
/// are eight splits, and every side reads one value. The proof is an erased
/// `match` on `decide_natural_equal` of the two indices at each split, and the kernel
/// checks it.
#[test]
fn a_read_over_eight_writes_at_undecided_indices_is_split_eight_times() {
    let out = std_lib::run(&writes_then_a_read(8));
    assert!(out.codes.is_empty(), "{}", out.text);
    assert!(
        out.dump.contains("decide_natural_equal("),
        "the read is not split"
    );
    assert!(out.kernel.is_empty(), "{:?}", out.kernel);
}

/// A ninth split is a limit of the compiler and not a cell that is not
/// full (LUS9006, `lang.md` 3.1): the error shows the goal and the indices
/// whose equality was not decided.
#[test]
fn a_read_that_needs_a_ninth_split_is_a_limit_of_the_compiler() {
    let out = fails(
        "a_read_that_needs_a_ninth_split_is_a_limit_of_the_compiler",
        "LUS9006",
        &writes_then_a_read(9),
    );
    assert!(out.text.contains("more than 8 splits"), "{}", out.text);
    assert!(
        out.text.contains("natural(i0) = natural(j)"),
        "{}",
        out.text
    );
}

/// A read over a write at an index that 3.1 decides neither equal to the
/// one read nor apart from it is checked on both sides (`lang.md` 3.1).
/// Where they differ the cell read is the one of `cells`, which nothing
/// says is full: the error is that side, with numbers that put the read
/// there (LUS4008).
#[test]
fn a_read_whose_side_of_a_split_is_not_full_shows_that_side() {
    let out = fails(
        "a_read_whose_side_of_a_split_is_not_full_shows_that_side",
        "LUS4008",
        "public store = function (n: Natural, a: Pointer(Array(u64, n)), cells: ghost Array(u64, n), access: Access(a, cells),\n\
         \x20                     i: u64, in_i: i < n, j: u64, in_j: j < n)\n\
         \x20   -> (got: u64, access: Access(a, _)) {\n\
         \x20   mutable a[i] = 0;\n\
         \x20   back = a[j];\n\
         \x20   (got = back)\n\
         };\n",
    );
    assert!(
        out.text.contains("where `natural(i) != natural(j)`"),
        "{}",
        out.text
    );
}

/// A hypothesis `Not(Equal(i, j))` decides that the index written is not the
/// one read (`lang.md` 3.1), so the read is not split: the cell read is the
/// one of `cells`, which nothing says is full (LUS4005), and no side of a
/// split is named.
#[test]
fn a_read_after_a_write_at_an_index_known_to_differ_is_not_split() {
    let out = fails(
        "a_read_after_a_write_at_an_index_known_to_differ_is_not_split",
        "LUS4005",
        "public store = function (n: Natural, a: Pointer(Array(u64, n)), cells: ghost Array(u64, n), access: Access(a, cells),\n\
         \x20                     i: u64, in_i: i < n, j: u64, in_j: j < n, apart: i != j)\n\
         \x20   -> (got: u64, access: Access(a, _)) {\n\
         \x20   mutable a[i] = 0;\n\
         \x20   back = a[j];\n\
         \x20   (got = back)\n\
         };\n",
    );
    assert!(!out.text.contains("LUS4008"), "{}", out.text);
}

/// The address of an element of a local array, then a read through it
/// (`lang.md` 2.10): the access to the array is cut around the cell, the
/// read is answered by the access to the cell, and the array is mended at
/// the end of its cell. Each index reads its own cell.
#[test]
fn a_read_through_the_address_of_an_element_of_a_local_array() {
    for (index, value) in [(0, 5), (1, 32)] {
        let name = format!("a_read_through_the_address_of_element_{index}_of_a_local_array");
        let out = passes(
            &name,
            &format!(
                "public element = function () -> (got: u64, same: got == {value}) {{\n\
                 \x20   cells: Array(u64, 2) = [5, 32];\n\
                 \x20   p = cells[{index}].pointer;\n\
                 \x20   x = p.dereference;\n\
                 \x20   (got = x, same = .Reflexivity)\n\
                 }};\n"
            ),
            &[],
        );
        assert!(out.dump.contains("as_cell(u64,"), "{}", out.dump);
        assert!(out.dump.contains("as_array(u64,"), "{}", out.dump);
    }
}

/// The address of a field of an element of a local array is one path, a
/// cell and then a field (`lang.md` 2.10): the access to the array is cut
/// at the cell, the access to the cell by field, and at the end of the cell
/// of the array the record is mended first and then the array.
#[test]
fn a_read_through_the_address_of_a_field_of_an_element() {
    let out = passes(
        "a_read_through_the_address_of_a_field_of_an_element",
        "Pair = type { Pair(x: u64, y: u64) };\n\
         public second = function () -> (got: u64, same: got == 4) {\n\
         \x20   pairs: Array(Pair, 2) = [.Pair(x = 1, y = 2), .Pair(x = 3, y = 4)];\n\
         \x20   p = pairs[1].y.pointer;\n\
         \x20   v = p.dereference;\n\
         \x20   (got = v, same = .Reflexivity)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("as_cell(Pair,"), "{}", out.dump);
    assert!(out.dump.contains("as_array(Pair,"), "{}", out.dump);
}

/// A write at `j` and a read at `k`, with `Equal(k, j)` at `u64` in scope: 3.1
/// reads `Equal(natural(k), natural(j))`, a hypothesis it makes of that one, and the
/// step of the read over the write decides the two indices equal with it
/// (`lang.md` 3.1). The value read is the one written.
#[test]
fn a_read_at_an_index_equal_to_the_one_written_reads_what_was_written() {
    let out = passes(
        "a_read_at_an_index_equal_to_the_one_written_reads_what_was_written",
        "plain = function (at: Pointer(Array(u64, 4)), cells: ghost Array(u64, 4), access: Access(at, cells),\n\
         \x20                j: u64, k: u64, same: k == j, jj: natural(j) < 4, kk: natural(k) < 4)\n\
         \x20   -> (got: u64, same_value: got == 7, access: Access(at, _)) {\n\
         \x20   mutable at[j] = 7;\n\
         \x20   v = at[k];\n\
         \x20   (got = v, same_value = .Reflexivity)\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("update_writes_its_index("),
        "{}",
        out.dump
    );
}

/// The same where the index read is a field of a record, equal to the
/// index written: the closure of 3.2 makes `natural(count)` and `natural(held.count)`
/// one, and 3.1 reads their equation (`lang.md` 3.1).
#[test]
fn a_read_at_a_field_equal_to_the_index_written_reads_what_was_written() {
    let out = passes(
        "a_read_at_a_field_equal_to_the_index_written_reads_what_was_written",
        "Meta = type { Meta(count: u64) };\n\
         field = function (at: Pointer(Array(u64, 4)), cells: ghost Array(u64, 4), access: Access(at, cells),\n\
         \x20                held: Meta, count: u64, same: count == held.count, inside: natural(held.count) < 4)\n\
         \x20   -> (got: u64, same_value: got == 7, access: Access(at, _)) {\n\
         \x20   mutable at[count] = 7;\n\
         \x20   v = at[held.count];\n\
         \x20   (got = v, same_value = .Reflexivity)\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("update_writes_its_index("),
        "{}",
        out.dump
    );
}

/// The address of a cell of an array that is a field of a record is one
/// path (`lang.md` 2.10): a read through it cuts the access to the record by
/// that field, then the access to the field by cell (4.6). The record asked
/// whole after it mends the cells of the field first, then the record.
#[test]
fn the_address_of_a_cell_of_an_array_field_is_cut_from_its_record() {
    passes(
        "the_address_of_a_cell_of_an_array_field_is_cut_from_its_record",
        "public Pair = free type { public Pair(first: u64, rest: Array(u64, 3)) };\n\
         public third = function (p: Pointer(Pair), v: Pair, access: Access(p, .Initialized(v)))\n\
         \x20   -> (got: u64, access: Access(p, .Initialized(v))) {\n\
         \x20   at = p.rest[2].pointer;\n\
         \x20   (got = at.dereference)\n\
         };\n",
        &[],
    );
}

/// A cell of a top-level constant is read in place through its `Frozen`
/// at any index (`lang.md` 2.15): in an array of arrays at an index that
/// runs, the address of the inner array is the one `index` gives, which an
/// equation says is a cell of the outer one, so the access the `Frozen`
/// gives is cut there.
#[test]
fn a_cell_of_a_constant_array_of_arrays_is_read_at_an_index_that_runs() {
    passes(
        "a_cell_of_a_constant_array_of_arrays_is_read_at_an_index_that_runs",
        "grid: Array(Array(u64, 2), 2) = [[1, 2], [3, 4]];\n\
         public second = function (i: u64, inside: natural(i) < 2) -> u64 { grid[i][1] };\n",
        &[],
    );
}

/// The address of a cell of an array that is a field of a top-level
/// constant is read through the `Frozen` of the constant (`lang.md` 2.15):
/// the access it gives is cut by field and by cell, and mended back before
/// it is frozen again.
#[test]
fn the_address_of_a_cell_of_an_array_field_of_a_constant_is_read() {
    passes(
        "the_address_of_a_cell_of_an_array_field_of_a_constant_is_read",
        "public Pair = free type { public Pair(first: u64, rest: Array(u64, 3)) };\n\
         pair: Pair = .Pair(first = 1, rest = [2, 3, 4]);\n\
         public last = function () -> u64 { at = pair.rest[2].pointer; at.dereference };\n\
         public nth = function (j: u64, inside: natural(j) < 3) -> u64 { at = pair.rest[j].pointer; at.dereference };\n",
        &[],
    );
}

/// A read through the address of a constant in the last expression of a
/// branch thaws its `Frozen` inside the branch and freezes it again there
/// (`lang.md` 2.15 and 4.6): the body of a branch is a statement of its
/// own, so the other branch, which reads nothing, leaves the same tokens.
#[test]
fn a_read_through_the_address_of_a_constant_in_a_branch_thaws_it_there() {
    passes(
        "a_read_through_the_address_of_a_constant_in_a_branch_thaws_it_there",
        "table: Array(u64, 4) = [5, 6, 7, 8];\n\
         public at_or_zero = function (i: u64) -> u64 {\n\
         \x20   entry = table.pointer;\n\
         \x20   match i < 4 { .Yes { entry[i] } .No { 0 } }\n\
         };\n",
        &[],
    );
}

/// An array of arrays is one path through two arrays (`lang.md` 2.10 and
/// 4.6): the address of a cell of the inner array cuts the outer array at
/// that cell, then the inner one at its cell, and both are mended back.
#[test]
fn the_address_of_a_cell_of_an_array_of_arrays_is_cut_twice() {
    passes(
        "the_address_of_a_cell_of_an_array_of_arrays_is_cut_twice",
        "public corner = function (at: Pointer(Array(Array(u64, 2), 2)), v: Array(Array(u64, 2), 2),\n\
         \x20                       access: Access(at, .Initialized(v)))\n\
         \x20   -> (got: u64, access: Access(at, .Initialized(v))) {\n\
         \x20   r = at[1][0].pointer;\n\
         \x20   (got = r.dereference)\n\
         };\n",
        &[],
    );
}

/// Three addresses into a local array of arrays, written through and read
/// in turn, and a write at a fourth cell beside them: each request cuts
/// the outer array, then the inner one, then the record, and the end of the
/// body mends them all. The pieces are told apart by the cells they cover
/// (`lang.md` 3.2), and an index bound states no pair of tokens
/// (`lang.md` 4.6). The core is checked by the kernel, and not kept: it is
/// long and says nothing a shorter case does not.
#[test]
fn three_addresses_into_an_array_of_arrays_are_written_and_read() {
    let out = run("public In = type { public In(a: u64, b: u64) };\n\
         public f = function () -> u64 {\n\
         \x20   g: Array(Array(In, 3), 3) = [[.In(a = 1, b = 2); 3]; 3];\n\
         \x20   r = g.pointer;\n\
         \x20   c = r[2][1].b.pointer;\n\
         \x20   d = r[0][2].a.pointer;\n\
         \x20   e = r[1][1].pointer;\n\
         \x20   mutable c.dereference = 5;\n\
         \x20   mutable d.dereference = 6;\n\
         \x20   x = e.dereference;\n\
         \x20   mutable r[2][2].a = x.a;\n\
         \x20   c.dereference\n\
         };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    assert!(!out.dump.contains("= apart("), "{}", out.dump);
}

/// The address of a cell of an array of arrays that is a field of a record,
/// read through it, for a local, a top-level constant and a key: the record
/// is cut by field and the arrays by cell, and mended back, the inner array
/// first (`lang.md` 4.6). In the local, the branch that `w == 3` refutes
/// decides every goal; a token a field or a cell above the address asked is
/// still no token at it, so no proof is asked of the two numbers.
#[test]
fn the_address_of_a_cell_of_an_array_of_arrays_in_a_record_is_read() {
    let grid = "public Grid = free type { public Grid(a: u64, rows: Array(Array(u64, 2), 2)) };\n";
    for text in [
        "(exit, Exited) = std.effects;\n\
         public main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   p: Grid = .Grid(a = 1, rows = [[1, 2], [3, 4]]);\n\
         \x20   at = p.rows[1][0].pointer;\n\
         \x20   w = at.dereference;\n\
         \x20   match w == 3 { .Yes { exit(status = 0) } .No { exit(status = 1) } }\n\
         };\n",
        "public pair: Grid = .Grid(a = 1, rows = [[1, 2], [3, 4]]);\n\
         public read = function () -> u64 {\n\
         \x20   at = pair.rows[1][0].pointer;\n\
         \x20   at.dereference\n\
         };\n",
        "public read = function (p: constant Grid) -> (value: u64) {\n\
         \x20   at = p.rows[1][0].pointer;\n\
         \x20   (value = at.dereference)\n\
         };\n",
    ] {
        let out = run(&format!("{grid}{text}"));
        assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
        assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    }
}

/// A record of two arrays of 3,000 cells, handed to an `external` by value
/// and then read at a cell. The repeats stay `replicate(3000, ..)` in every
/// reading of 3.1, as 2.11 keeps them, and are never their cells.
#[test]
fn a_record_of_long_repeats_is_read_after_a_call_takes_it() {
    let out = run(
        "public Pair = (a: Array(u64, 3000), b: Array(u64, 3000));\n\
         public external pair_sum: function (pair: Pair) -> u64;\n\
         public f = function (n: u64) -> u64 {\n\
         \x20   pair: Pair = (a = [3; 3000], b = [4; 3000]);\n\
         \x20   s = pair_sum(pair);\n\
         \x20   xor(a = s, b = pair.a[2999]).result\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A field of a cell of an array that is a field of a record: the record
/// is cut by field, the array by cell, and the record in the cell by field
/// again, each from the token above it (`lang.md` 4.6).
#[test]
fn a_field_of_a_cell_of_an_array_field_is_cut_from_the_record() {
    passes(
        "a_field_of_a_cell_of_an_array_field_is_cut_from_the_record",
        "public In = type { public In(a: u64, b: u64) };\n\
         public S = type { public S(n: u64, items: Array(In, 3)) };\n\
         public second = function (s: Pointer(S), v: S, access: Access(s, .Initialized(v)))\n\
         \x20   -> (got: u64, access: Access(s, .Initialized(v))) {\n\
         \x20   at = s.items[1].b.pointer;\n\
         \x20   (got = at.dereference)\n\
         };\n",
        &[],
    );
}
