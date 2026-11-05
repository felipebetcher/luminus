//! A repeat of a closed count is kept as the call, `n` copies of one item,
//! and never as its cells (`lang.md` 2.11): `length` of it is its count and
//! `content_at` of it at a closed index is the item or `.Uninitialized`, each in one
//! step. So a long `[e; n]` costs the checker and the kernel what a short one
//! does. Each program is written over `std/` as it is.

use crate::std_lib;
use std_lib::{run, run_main};

/// The count of a repeat is its length, by computation.
#[test]
fn the_length_of_a_long_repeat_is_its_count() {
    let out = run(
        "seven: Natural = 7;\nlong: length(replicate(100000, seven)) == 100000 = .Reflexivity;\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A cell below the count is the item, and the last one too.
#[test]
fn a_cell_of_a_long_repeat_is_its_item() {
    let out = run("cell: Content(Natural) = .Initialized(7);\n\
         first: content_at(replicate(100000, cell), 0) == .Initialized(7) = .Reflexivity;\n\
         last: content_at(replicate(100000, cell), 99999) == .Initialized(7) = .Reflexivity;\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// From the count on, a cell is `.Uninitialized`, as `content_at` says past the end
/// of a list.
#[test]
fn a_cell_past_a_long_repeat_is_uninit() {
    let out = run("cell: Content(Natural) = .Initialized(7);\n\
         past: content_at(replicate(100000, cell), 100000) == .Uninitialized = .Reflexivity;\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The cell at the count is not the item.
#[test]
fn a_cell_past_a_long_repeat_is_not_its_item() {
    let out = run("cell: Content(Natural) = .Initialized(7);\n\
         past: content_at(replicate(100000, cell), 100000) == .Initialized(7) = .Reflexivity;\n");
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// Two repeats of different counts are different lists.
#[test]
fn repeats_of_two_counts_differ() {
    let out = run(
        "seven: Natural = 7;\ntwo: replicate(100000, seven) == replicate(99999, seven) = .Reflexivity;\n",
    );
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// A local array of a hundred thousand cells, written and read at an index
/// the caller proves in range.
#[test]
fn a_local_repeat_of_a_hundred_thousand_cells_is_written_and_read() {
    let out = run_main(
        "(Host, exit, Exited) = std.effects;\n\
         \n\
         big = function (i: u64, inside: natural(i) < 100000) -> u64 {\n\
         \x20   xs: Array(u64, 100000) = [0; 100000];\n\
         \x20   mutable xs[i] = 7;\n\
         \x20   xs[i]\n\
         };\n\
         \n\
         main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   inputs: Array(u64, 2) = [1, 2];\n\
         \x20   i = inputs[0];\n\
         \x20   exit(status = big(i))\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// An array of a hundred thousand cells passed by value and given back.
#[test]
fn a_repeat_of_a_hundred_thousand_cells_is_passed_by_value() {
    let out = run_main(
        "(Host, exit, Exited) = std.effects;\n\
         \n\
         keep = function (xs: Array(u64, 100000)) -> Array(u64, 100000) {\n\
         \x20   xs\n\
         };\n\
         \n\
         main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   inputs: Array(u64, 2) = [1, 2];\n\
         \x20   i = inputs[0];\n\
         \x20   xs: Array(u64, 100000) = [1; 100000];\n\
         \x20   ys = keep(xs);\n\
         \x20   exit(status = i)\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A write at the last cell of a long local is read back where it was
/// written, and the cells nothing wrote are the copy (`lang.md` 2.11).
#[test]
fn a_write_at_the_last_cell_of_a_long_local_is_read_back() {
    let out = run_main(
        "(Host, exit, Exited) = std.effects;\n\
         \n\
         main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   data: Array(u64, 100000) = [7; 100000];\n\
         \x20   mutable data[99999] = 3;\n\
         \x20   mutable data[5] = 4;\n\
         \x20   mutable data[99999] = 2;\n\
         \x20   (sum = some) = add_wrap(a = data[99999], b = data[5]);\n\
         \x20   (sum = status) = add_wrap(a = some, b = data[6]);\n\
         \x20   exit(status)\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A function that gives back a long repeat: what it gave is read at its
/// last cell.
#[test]
fn a_long_repeat_given_back_is_read_at_its_last_cell() {
    let out = run_main(
        "(Host, exit, Exited) = std.effects;\n\
         \n\
         make = function (seed: u64) -> Array(u64, 5000) {\n\
         \x20   [7; 5000]\n\
         };\n\
         \n\
         main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   inputs: Array(u64, 2) = [1, 2];\n\
         \x20   data: Array(u64, 5000) = make(seed = inputs[0]);\n\
         \x20   exit(status = data[4999])\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The cell written last is not the copy any more.
#[test]
fn a_written_cell_is_not_the_copy() {
    let out = run("cell: Content(Natural) = .Initialized(7);\n\
         other: Content(Natural) = .Initialized(3);\n\
         written: content_at(update(replicate(100000, cell), 99999, other), 99999) == cell = .Reflexivity;\n");
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}
