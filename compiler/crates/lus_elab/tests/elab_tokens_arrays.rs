//! An array in a cell (`lang.md` 2.10 and 4.6), from source: a read and a
//! write at an index, the content of a local array, forgetting cell by
//! cell, an array that is `.Uninit` and its cells, and the access to an
//! array cut by range and by cell and mended.
//!
//! The kernel has no rule yet for a list of contents where the content of
//! an array is expected, so it refuses each program here that the
//! elaborator and the passes over the core accept: what it says is written
//! beside each.

mod memory_lib;

use memory_lib::{Out, accepted_but, refused};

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
/// value read is that content, by conversion.
#[test]
fn a_read_and_a_write_at_an_index_leave_the_content_updated() {
    let out = passes(
        "a_read_and_a_write_at_an_index_leave_the_content_updated",
        "pub store = function (n: Nat, a: Ref(Array(u64, n)), cells: 0 Array(u64, n), access: Access(a, cells),\n\
         \x20                     i: u64, inside: Lt(nat(i), n), v: u64)\n\
         \x20   -> (got: u64, same: Eq(got, v), access: Access(a, update(cells, nat(i), v))) {\n\
         \x20   mut a[i] = v;\n\
         \x20   back = a[i];\n\
         \x20   (got = back, same = .Refl)\n\
         };\n",
        &["Mismatch at `cells`"],
    );
    assert!(
        out.dump.contains("set_at(u64, n, a, cells, i,"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("content_at_update_same("), "{}", out.dump);
}

/// A read at an index of an array that holds the items of a list is the
/// item at that index (`lang.md` 2.10): `content_at(contents(items), i)`
/// is `.Init(nth(items, i, _))` by a step, under the bound that the
/// checker decides.
#[test]
fn a_read_at_an_index_is_the_item_of_the_list_at_that_index() {
    let out = passes(
        "a_read_at_an_index_is_the_item_of_the_list_at_that_index",
        "pub get = function (T: * Type, items: List(T), values: Ref(Array(T, length(items))),\n\
         \x20                   read: Access(values, items, part = _), i: u64, inside: Lt(nat(i), length(items)))\n\
         \x20   -> (got: T, bound: 0 Lt(nat(i), length(items)), same: Eq(got, nth(items, nat(i), bound)), read) {\n\
         \x20   v = values[i];\n\
         \x20   (got = v, same = .Refl)\n\
         };\n",
        &["Mismatch at `items`"],
    );
    assert!(out.dump.contains("content_at_contents("), "{}", out.dump);
}

/// A local array is a local with an address (`lang.md` 2.10): its cell
/// holds the list of its cells, each full, and a read by name at an index
/// reads through the access of the local.
#[test]
fn a_local_array_holds_its_cells_and_is_read_at_an_index() {
    let out = passes(
        "a_local_array_holds_its_cells_and_is_read_at_an_index",
        "pub second = function () -> (got: u64, same: Eq(got, 4)) {\n\
         \x20   pair: Array(u64, 2) = [3, 4];\n\
         \x20   value = pair[1];\n\
         \x20   (got = value, same = .Refl)\n\
         };\n",
        &["Mismatch at ``"],
    );
    assert!(
        out.dump
            .contains("Init(Array(u64, 2), contents(u64, Cons(u64, 3, Cons(u64, 4, Nil(u64)))))"),
        "{}",
        out.dump
    );
}

/// A block of the heap is written at two indices, read, and freed
/// (`lang.md` 2.10 and 4.2). `free_array` asks every cell `.Uninit`, and a
/// `u64` is of class `*`: each cell that is full is forgotten, by a call of
/// `forget_at` for each.
#[test]
fn a_block_is_cleared_by_forgetting_each_full_cell() {
    let out = passes(
        "a_block_is_cleared_by_forgetting_each_full_cell",
        "pub block = function (state: Heap) -> (state, got: u64, same: Eq(got, 10)) {\n\
         \x20   .Some(value = (at = buf)) = memory.alloc_array(count = 4, T = u64).made else {\n\
         \x20       .None { (got = 10, same = .Refl) }\n\
         \x20   };\n\
         \x20   mut buf[0] = 10;\n\
         \x20   mut buf[1] = 20;\n\
         \x20   first = buf[0];\n\
         \x20   memory.free_array(at = buf);\n\
         \x20   (got = first, same = .Refl)\n\
         };\n",
        &["Mismatch at ``"],
    );
    assert_eq!(
        out.dump.matches("= forget_at(u64, 4, buf,").count(),
        2,
        "{}",
        out.dump
    );
}

/// An array that is `.Uninit` is its cells, each `.Uninit`, and back
/// (`lang.md` 2.10): the checker goes from one to the other where either
/// is asked, by `spread` and `gather` of `memory.lus`.
#[test]
fn an_empty_array_is_spread_into_its_cells_and_gathered() {
    let out = passes(
        "an_empty_array_is_spread_into_its_cells_and_gathered",
        "pub extern Handle: 1 Type;\n\
         pub extern look: function (at: Ref(Array(Handle, 2)), access: Access(at, [.Uninit; 2])) -> (access);\n\
         pub both = function (state: Heap) -> (state) {\n\
         \x20   .Some(value = (at = buf)) = memory.alloc(T = Array(Handle, 2)).made else {\n\
         \x20       .None { }\n\
         \x20   };\n\
         \x20   look(at = buf);\n\
         \x20   memory.free(at = buf);\n\
         };\n",
        &["Mismatch at `[.Uninit; 2]`", "Mismatch at ``"],
    );
    assert!(
        out.dump.contains("= spread(Handle, 2, buf,"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("= gather(Handle, 2, buf,"),
        "{}",
        out.dump
    );
}

/// A function that takes the access to one cell and keeps it.
const KEEP: &str =
    "pub extern keep: function (at: Ref(u64), c: 0 Content(u64), access: Access(at, c));\n";

/// `buf[i].ref` is the address of one cell of an array, and a request at
/// it cuts the access to the array around the cell (`lang.md` 4.6): the
/// cells before it, the cell, taken as an access to a cell, and the cells
/// after it. The two ranges hold what `lang.md` 2.10 says: `take(i,
/// cells)` and `drop(.Succ(i), cells)`.
#[test]
fn the_address_of_an_element_cuts_the_array_around_one_cell() {
    let out = passes(
        "the_address_of_an_element_cuts_the_array_around_one_cell",
        &format!(
            "{KEEP}pub around = function (n: Nat, buf: Ref(Array(u64, n)), cells: 0 Array(u64, n), access: Access(buf, cells),\n\
             \x20                      i: u64, inside: Lt(nat(i), n))\n\
             \x20   -> (\n\
             \x20       front: Access(at_offset(buf, 0, count = nat(i)), take(nat(i), cells)),\n\
             \x20       back: Access(\n\
             \x20           at_offset(at_offset(buf, nat(i), count = sub(n, nat(i))), 1, count = sub(sub(n, nat(i)), 1)),\n\
             \x20           drop(.Succ(nat(i)), cells),\n\
             \x20       ),\n\
             \x20   ) {{\n\
             \x20   keep(at = buf[i].ref);\n\
             }};\n"
        ),
        &["Mismatch at `cells`"],
    );
    assert_eq!(out.dump.matches("= cut(u64,").count(), 2, "{}", out.dump);
    assert!(out.dump.contains("= as_cell(u64,"), "{}", out.dump);
    assert!(out.dump.contains("cell_of_offset(u64,"), "{}", out.dump);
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
            "{KEEP}pub other = function (n: Nat, buf: Ref(Array(u64, n)), x: 0 Content(u64), i: u64, j: u64,\n\
             \x20                     within: Le(nat(j), n), access: Access(at_cell(buf, nat(i)), x)) {{\n\
             \x20   keep(at = buf[j].ref);\n\
             }};\n"
        ),
    );
    assert!(out.text.contains("`nat(j) = 1`"), "{}", out.text);
    assert!(out.text.contains("`nat(i) = 0`"), "{}", out.text);
}

/// A read of a cell that nothing wrote is LUS4005 (`lang.md` 2.10): the
/// content at the index is `.Uninit`.
#[test]
fn a_read_of_an_empty_cell_at_an_index_is_refused() {
    let out = fails(
        "a_read_of_an_empty_cell_at_an_index_is_refused",
        "LUS4005",
        "pub block = function (state: Heap) -> (state, got: u64) {\n\
         \x20   .Some(value = (at = buf)) = memory.alloc_array(count = 4, T = u64).made else {\n\
         \x20       .None { (got = 10) }\n\
         \x20   };\n\
         \x20   mut buf[0] = 10;\n\
         \x20   third = buf[2];\n\
         \x20   memory.free_array(at = buf);\n\
         \x20   (got = third)\n\
         };\n",
    );
    assert!(out.text.contains("`buf[..]`"), "{}", out.text);
}
