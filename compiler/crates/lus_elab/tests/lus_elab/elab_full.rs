//! `Full` is deep (`lang.md` 3.1): a content is full when it is `.Initialized(v)`
//! and `Filled(v)` holds, so every cell of every array in `v` is full. A
//! read of a whole cell, a `move_out` and their forms at an index owe it, so
//! no value the program has in hand holds a byte that nothing defined.
//! Each program is checked by the elaborator and then by the kernel.
//!
//! The library is the one of `std/` at the root of the repository.

use crate::std_lib;
use std_lib::{Out, run_main};

const NAMES: &str = "\
(Pointer, Access) = std.memory;
memory = std.memory;
public Rec = type { public Rec(n: u64, rest: Array(u8, 4)), };
public Plain = type { public Plain(n: u64, m: u32), };
public Once = linear type { public Once(n: u64), };
";

fn run(text: &str) -> Out {
    run_main(&format!("{NAMES}{text}"))
}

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
        "public whole = function (at: Pointer(Array(u8, 4)), cells: ghost Array(u8, 4),\n\
         \x20                      access: Access(at, cells))\n\
         \x20   -> (got: Array(u8, 4), access) {\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n",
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
        "public whole = function (at: Pointer(Array(u8, 4)), access: Access(at, [.Uninitialized; 4]))\n\
         \x20   -> (got: Array(u8, 4), access) {\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n",
        &["cell 0 of an array in it is `.Uninitialized`"],
    );
}

/// A signature that states the content as full is read whole: by its form,
/// or by a fact.
#[test]
fn an_array_stated_full_is_read_whole() {
    accepted(
        "public whole = function (at: Pointer(Array(u8, 4)), values: List(u8),\n\
         \x20                      long: length(values) == 4, access: Access(at, contents(values)))\n\
         \x20   -> (got: Array(u8, 4), access) {\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n\
         public said = function (at: Pointer(Array(u8, 4)), cells: ghost Array(u8, 4), filled: Filled(cells),\n\
         \x20                     access: Access(at, cells))\n\
         \x20   -> (got: Array(u8, 4), access) {\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n",
    );
}

/// Writes over cells that are not known leave `update`s of them in the
/// content (`lang.md` 2.10). `Filled` reads `update(a, i, c)` as the list
/// `a` and the cell `c` (3.5): with `Filled(cells)` in scope it holds at
/// any two indices; with nothing said of `cells` it does not, even where
/// the writes reach every cell.
#[test]
fn an_array_updated_over_cells_not_known_is_read_whole_where_they_are_filled() {
    accepted(
        "public said = function (n: Natural, at: Pointer(Array(u8, n)), cells: ghost Array(u8, n), filled: Filled(cells),\n\
         \x20                     access: Access(at, cells), i: u64, j: u64,\n\
         \x20                     ii: i < n, jj: j < n)\n\
         \x20   -> (got: Array(u8, n), access: Access(at, _)) {\n\
         \x20   mutable at[i] = 1;\n\
         \x20   mutable at[j] = 2;\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n",
    );
    refused(
        "public every = function (at: Pointer(Array(u8, 2)), cells: ghost Array(u8, 2), access: Access(at, cells))\n\
         \x20   -> (got: Array(u8, 2), access: Access(at, _)) {\n\
         \x20   mutable at[0] = 1;\n\
         \x20   mutable at[1] = 2;\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n",
        &["the cells of `cells` are not written out"],
    );
}

/// A record that holds an array field is read whole only where the field
/// is known full. A record that holds no array is read whatever it holds.
#[test]
fn a_record_with_an_array_field_is_read_whole_where_the_field_is_full() {
    refused(
        "public whole = function (at: Pointer(Rec), held: ghost Rec, access: Access(at, held))\n\
         \x20   -> (got: Rec, access) {\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n",
        &["`held` is not written out", "a `Rec` holds an array"],
    );
    accepted(
        "public whole = function (at: Pointer(Rec), n: ghost u64, values: List(u8),\n\
         \x20                      long: length(values) == 4,\n\
         \x20                      access: Access(at, .Rec(n, rest = contents(values))))\n\
         \x20   -> (got: Rec, access) {\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n\
         public plain = function (at: Pointer(Plain), held: ghost Plain, access: Access(at, held))\n\
         \x20   -> (got: Plain, access) {\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n",
    );
}

/// `move_out` and the two reads at an index owe the same: an array of
/// values used once moves out, and an array of numbers is read.
#[test]
fn a_move_and_a_read_at_an_index_owe_it_too() {
    refused(
        "public moved = function (at: Pointer(Array(Once, 2)), cells: ghost Array(Once, 2),\n\
         \x20                      access: Access(at, cells))\n\
         \x20   -> (got: Array(Once, 2), access: Access(at, .Uninitialized)) {\n\
         \x20   (got = at.dereference)\n\
         };\n",
        &["the cells of `cells` are not written out"],
    );
    refused(
        "public row = function (at: Pointer(Array(Array(u8, 2), 2)), first: ghost Array(u8, 2),\n\
         \x20                    access: Access(at, [.Initialized(first), .Uninitialized]))\n\
         \x20   -> (got: Array(u8, 2), access: Access(at, [.Initialized(first), .Uninitialized])) {\n\
         \x20   (got = at[0])\n\
         };\n",
        &["the cells of `first` are not written out"],
    );
    refused(
        "public row = function (at: Pointer(Array(Array(Once, 2), 2)), first: ghost Array(Once, 2),\n\
         \x20                    access: Access(at, [.Initialized(first), .Uninitialized]))\n\
         \x20   -> (got: Array(Once, 2), access: Access(at, [.Uninitialized, .Uninitialized])) {\n\
         \x20   (got = at[0])\n\
         };\n",
        &["the cells of `first` are not written out"],
    );
}

// ---- the hole -------------------------------------------------------------------

/// A hole of `Filled` and of `Solid` is decided by looking at the type and
/// the value.
#[test]
fn a_hole_of_filled_is_decided_by_the_type_and_the_value() {
    accepted(
        "public one = function (v: ghost u64) -> Filled(v) { _ };\n\
         public two = function (a: ghost u8) -> Filled([.Initialized(a), .Initialized(a)], T = Array(u8, 2)) { _ };\n\
         public three = function () -> Solid(Plain) { _ };\n\
         public four = function (T: Type = _, solid: Solid(T), v: ghost T) -> Filled(v) { _ };\n\
         public five = function (v: ghost Array(u8, 2), filled: Filled(v)) -> Filled(v) { _ };\n",
    );
    refused(
        "public one = function (v: ghost Array(u8, 2)) -> Filled(v) { _ };\n",
        &["the cells of `v` are not written out"],
    );
    refused(
        "public two = function () -> Solid(Rec) { _ };\n",
        &["a `Rec` holds an array"],
    );
    refused(
        "public three = function (T: Type = _, v: ghost T) -> Filled(v) { _ };\n",
        &["the layout of `T` is not known"],
    );
}

/// `contents(items)` is full at every cell, and a fact of every value of
/// the element type says the rest, where `items` is not written out.
#[test]
fn contents_is_filled_where_a_fact_says_it_of_every_value() {
    accepted(
        "public six = function (T: Type = _, solid: Solid(T), items: ghost List(T),\n\
         \x20   long: length(items) == 2)\n\
         \x20   -> Filled(contents(items), T = Array(T, 2)) { _ };\n",
    );
}

/// `Nest(u64)` holds `Nest(Array(u64, 1))` in `next`, which holds an array
/// in `x`: the former met again at other arguments is another type, and
/// nothing is decided of it.
#[test]
fn a_former_met_again_at_other_arguments_is_not_decided() {
    refused(
        "public Nest = type (X: Type) { public Stop(x: X), public More(next: Self(Array(X, 1))), };\n\
         public one = function (v: ghost Nest(u64)) -> Filled(v) { _ };\n",
        &["the layout of `Nest(u64)` is not known: `Filled` of it does not compute"],
    );
    // At the same arguments it is a cycle, and adds no array, but a type
    // that holds itself has no layout (`lang.md` section 5), and `Filled`
    // is read through the layout.
    refused(
        "public Chain = type (X: Type) { public End, public Link(x: X, next: Self(X)), };\n\
         public one = function (v: ghost Chain(u64)) -> Filled(v) { _ };\n",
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
        "public bad = function (xs: List(Content(Array(u8, 1))), long: length(xs) == 1)\n\
         \x20   -> Filled(xs, T = Array(Array(u8, 1), 1)) {\n\
         \x20   known: Filled(xs) = _;\n\
         \x20   _\n\
         };\n",
        &["the cells of `xs` are not written out"],
    );
    accepted(
        "public good = function (xs: List(Content(Array(u8, 1))), long: length(xs) == 1,\n\
         \x20                     known: Filled(xs, T = Array(Array(u8, 1), 1)))\n\
         \x20   -> Filled(append(xs, []), T = Array(Array(u8, 1), 1)) { _ };\n",
    );
}

// ---- a cell every branch left full ----------------------------------------------

/// A local written in each branch of a `match` on a call is full after it:
/// the scrutinee is no variable, so the value is a field of the value of
/// the `match`, and the content is `.Initialized` of it (`lang.md` 2.6).
#[test]
fn a_local_written_in_each_branch_of_a_match_on_a_call_is_full_after_it() {
    accepted(
        "public f = function (a: u64, b: u64) -> u64 {\n\
         \x20   x: u64 = a;\n\
         \x20   r = x.pointer;\n\
         \x20   match b == 1 { .Yes { mutable x = 2; } .No { mutable x = 3; } };\n\
         \x20   x\n\
         };\n",
    );
}

/// The same of a cell reached through an address.
#[test]
fn a_cell_written_in_each_branch_of_a_match_on_a_call_is_full_after_it() {
    accepted(
        "public f = function (b: u64, buffer: Pointer(u64), access: Access(buffer, .Uninitialized))\n\
         \x20   -> (x: u64, access: Access(buffer, .Uninitialized)) {\n\
         \x20   match b == 1 { .Yes { mutable buffer.dereference = 2; } .No { mutable buffer.dereference = 3; } };\n\
         \x20   x = buffer.dereference;\n\
         \x20   (x)\n\
         };\n",
    );
}
