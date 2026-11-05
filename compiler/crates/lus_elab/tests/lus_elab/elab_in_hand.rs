//! The two readings of an array (`lang.md` 2.10): an array held at `linear` or
//! `free` is `n` values, and a type names it by its name, the list of the
//! contents of its cells, every one full. So it is `Filled`, and its bytes
//! are a value of its type. An array held at `ghost` is a list of contents nothing
//! is known of. Each
//! program is checked by the elaborator and then by the kernel.
//!
//! The library is the one of `std/` at the root of the repository.

use crate::std_lib;
use std_lib::{Out, run_main};

const NAMES: &str = "\
(Pointer, Access) = std.memory;
memory = std.memory;
bytes = std.bytes;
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
    accepted(
        "public copy = function (xs: Array(u8, 4)) -> Array(u8, 4) {\n\
         \x20   ys: Array(u8, 4) = xs;\n\
         \x20   ys\n\
         };\n",
    );
}

/// A literal is `contents` of its values where a type names it: written into
/// a cell, it is read back whole.
/// A tuple whose fields in the program are each in hand or a number is in
/// hand (`lang.md` 2.10), whatever the layout of its type: its cell is read
/// back whole though nothing computes the layout of `T`.
#[test]
fn a_tuple_of_values_in_hand_is_read_back_whole() {
    accepted(
        "probe = function (T: free Type, x: T, y: u64) -> (got: T, n: u64) {
            pair: (got: T, n: u64) = (got = x, n = y);
            at = pair.pointer;
            at.dereference
        };",
    );
}

/// A hole of `Filled` of a parameter in hand is decided by looking at it
/// where it stands (`lang.md` 3.1): `held` proves it at the site, where the
/// parameter is in hand, though over the binders of the goal alone it is not.
#[test]
fn a_written_filled_of_a_parameter_in_hand_is_decided() {
    accepted(
        "probe = function (T: free Type, x: T) -> T {
            full: Filled(x) = _;
            x
        };",
    );
}

#[test]
fn a_literal_written_is_read_back_whole() {
    accepted(
        "public four = function () -> Array(u8, 4) {\n\
         \x20   ys: Array(u8, 4) = [1, 2, 3, 4];\n\
         \x20   ys\n\
         };\n\
         public zeros = function () -> Array(u8, 4) {\n\
         \x20   zs: Array(u8, 4) = [0; 4];\n\
         \x20   zs\n\
         };\n",
    );
}

/// A binder held at `ghost` is given a list of contents, and knows nothing of it
/// unless its signature says so. A caller with the array in hand decides
/// what the signature asks; one with an erased array cannot.
#[test]
fn an_erased_binder_takes_the_fullness_its_signature_states() {
    let need = "public need = function (n: u64, xs: ghost Array(u8, 4), full: Filled(xs)) -> u64 {\n\
                \x20   n\n\
                };\n";
    accepted(&format!(
        "{need}public caller = function (n: u64, xs: Array(u8, 4)) -> u64 {{\n\
         \x20   need(n, xs = xs)\n\
         }};\n"
    ));
    refused(
        &format!(
            "{need}public caller = function (n: u64, cells: ghost Array(u8, 4)) -> u64 {{\n\
             \x20   need(n, xs = cells)\n\
             }};\n"
        ),
        "LUS4005",
        &["the cells of `cells` are not written out"],
    );
}

// ---- the bytes of a value in hand ----------------------------------------------

/// An array in hand is filled, so its bytes are a value of its type. Its
/// cells are not written out, so at another type no value is read from them.
#[test]
fn the_bytes_of_an_array_in_hand_are_that_array() {
    accepted(
        "public word = function (xs: Array(u8, 4)) -> u64 {\n\
         \x20   proof: bytes.Valid(Array(u8, 4), bytes.to_bytes(xs)) = _;\n\
         \x20   0\n\
         };\n",
    );
    refused(
        "public word = function (xs: Array(u8, 4)) -> u64 {\n\
         \x20   proof: bytes.Valid(u32, bytes.to_bytes(xs)) = _;\n\
         \x20   0\n\
         };\n",
        "LUS3005",
        &["no value of it is read from them"],
    );
}

/// An erased array is a list of contents: a caller may give `[.Uninitialized; 4]`.
#[test]
fn the_bytes_of_an_erased_array_are_not_an_integer() {
    refused(
        "public word = function (cells: ghost Array(u8, 4)) -> u64 {\n\
         \x20   proof: bytes.Valid(u32, bytes.to_bytes(cells)) = _;\n\
         \x20   0\n\
         };\n",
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
    accepted(
        "public pick = function (i: u64, inside: natural(i) < 3) -> u64 {\n\
         \x20   cells: Array(u64, 3) = [2, 3, 4];\n\
         \x20   cells[i]\n\
         };\n",
    );
}

/// A local copied from a local literal is read where the copy is.
#[test]
fn a_copy_of_a_local_literal_is_read() {
    accepted(
        "public second = function () -> u64 {\n\
         \x20   xs: Array(u64, 4) = [0; 4];\n\
         \x20   ys = xs;\n\
         \x20   ys[1]\n\
         };\n",
    );
}

/// A constant whose value is a literal is that literal: copied into a
/// local, it is read at an index that is not known.
#[test]
fn a_constant_copied_into_a_local_is_read_at_an_index_not_known() {
    accepted(
        "table: Array(u64, 3) = [1, 2, 3];\n\
         public pick = function (i: u64, inside: natural(i) < 3) -> u64 {\n\
         \x20   copy: Array(u64, 3) = table;\n\
         \x20   copy[i]\n\
         };\n",
    );
}

/// The rule reaches into a record written out, and into a constant whose
/// value is one: the field that is an array holds full cells.
#[test]
fn an_array_in_a_record_written_out_is_read_by_index() {
    accepted(
        "Pair = type { Pair(first: u64, rest: Array(u64, 3)) };\n\
         pair: Pair = .Pair(first = 1, rest = [2, 3, 4]);\n\
         public written = function () -> u64 {\n\
         \x20   copy: Pair = .Pair(first = 1, rest = [2, 3, 4]);\n\
         \x20   copy.rest[1]\n\
         };\n\
         public copied = function (i: u64, inside: natural(i) < 3) -> u64 {\n\
         \x20   copy = pair;\n\
         \x20   copy.rest[i]\n\
         };\n",
    );
}

/// The same in a tuple, and in a literal of arrays.
#[test]
fn an_array_in_a_tuple_or_in_a_literal_is_read_by_index() {
    accepted(
        "public in_tuple = function () -> u64 {\n\
         \x20   both: (first: u64, rest: Array(u64, 2)) = (first = 1, rest = [5, 6]);\n\
         \x20   both.rest[1]\n\
         };\n\
         public nested = function (i: u64, inside: natural(i) < 2) -> u64 {\n\
         \x20   rows: Array(Array(u64, 2), 2) = [[1, 2], [3, 4]];\n\
         \x20   row = rows[1];\n\
         \x20   row[i]\n\
         };\n",
    );
}

/// A repeat whose count is no number is `[.Initialized(e); n]` whether it runs or
/// is written in a type, so a write of it leaves the content its signature
/// writes.
#[test]
fn a_repeat_of_a_count_not_known_is_spelled_one_way() {
    accepted(
        "public zero = function (n: u64, at: Pointer(Array(u64, n)), old: ghost Array(u64, n), access: Access(at, old))\n\
         \x20   -> (access: Access(at, [0; n])) {\n\
         \x20   mutable at.dereference = [0; n];\n\
         };\n",
    );
}

/// A cell of static memory that starts with a literal holds its full cells,
/// a repeat of a hundred among them.
#[test]
fn a_static_cell_of_a_literal_is_read_by_index() {
    accepted(
        "(Event, Host, exit, Exited) = std.effects;\n\
         public cells = memory.static(value = [1, 2, 3], T = Array(u32, 3));\n\
         public zeros = memory.static(value = [0; 100], T = Array(u64, 100));\n\
         public main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   x = cells[1];\n\
         \x20   y = zeros[99];\n\
         \x20   wide = convert(x, sign = .Unsigned, width = .Bits64);\n\
         \x20   (sum = status) = add_wrap(a = wide.to, b = y);\n\
         \x20   exit(status)\n\
         };\n",
    );
}

/// A key is given a literal: a value form, which the checker does not run
/// and which no erased list stands for.
#[test]
fn a_key_is_given_an_array_literal() {
    accepted(
        "(Event, Host, exit, Exited) = std.effects;\n\
         public first = function (done: List(Event), host: Host(done), i: u64, table: constant Array(u32, 3)) -> (x: u64, host: Host(append(_, done))) {\n\
         \x20   (x = i, host = host)\n\
         };\n\
         public main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   a = first(i = 1, table = [1, 2, 3]).x;\n\
         \x20   b = first(i = 2, table = [7; 3]).x;\n\
         \x20   (sum = status) = add_wrap(a, b);\n\
         \x20   exit(status)\n\
         };\n",
    );
}

/// A local of ten thousand cells: its closed length is a chain of ten
/// thousand `.Successor`, which neither checker reads as a deep term.
#[test]
fn a_local_of_ten_thousand_cells_is_written_and_read() {
    accepted(
        "public big = function () -> u64 {\n\
         \x20   xs: Array(u64, 10000) = [0; 10000];\n\
         \x20   mutable xs[5] = 3;\n\
         \x20   xs[5]\n\
         };\n",
    );
}

/// A parameter of an erased function is held at `ghost`, whatever its mark: it
/// names no value in hand.
#[test]
fn a_parameter_of_an_erased_function_is_not_in_hand() {
    refused(
        "public word = ghost function (xs: Array(u8, 4)) -> bytes.Valid(u32, bytes.to_bytes(xs)) {\n\
         \x20   _\n\
         };\n",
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
    accepted(
        "public pick = function (cells: Array(u64, 3), i: u64, inside: natural(i) < 3) -> u64 {\n\
         \x20   cells[i]\n\
         };\n",
    );
}

/// The value a call gave is in hand: its field is read by index.
#[test]
fn an_array_a_call_gave_is_read_by_index() {
    accepted(
        "(Event, Host) = std.effects;\n\
         public external give: function (done: List(Event), host: Host(done)) -> (x: Array(u64, 3), host: Host(append(_, done)));\n\
         public second = function (done: List(Event), host: Host(done)) -> (got: u64, host: Host(append(_, done))) {\n\
         \x20   xs = give().x;\n\
         \x20   (got = xs[1])\n\
         };\n\
         public pick = function (done: List(Event), host: Host(done), i: u64, inside: natural(i) < 3) -> (got: u64, host: Host(append(_, done))) {\n\
         \x20   xs = give().x;\n\
         \x20   (got = xs[i])\n\
         };\n",
    );
}

// ---- a call that is a term ------------------------------------------------------

/// A call that is a term, of a function that runs, given values, gives
/// values (`lang.md` 2.10): a binding of a call of an `external` names a
/// value in hand, and an array in a field of it is read by index.
#[test]
fn a_field_of_a_call_given_values_is_read_by_index() {
    accepted(
        "public Counted = (count: u64, items: Array(u64, 5000));\n\
         public external counted_of: function (count: u64) -> Counted;\n\
         public direct = function (n: u64) -> u64 {\n\
         \x20   length_field_counts_items = counted_of(count = n);\n\
         \x20   xor(a = length_field_counts_items.count, b = length_field_counts_items.items[4999]).result\n\
         };\n\
         public any = function (n: u64, i: u64, inside: natural(i) < 5000) -> u64 {\n\
         \x20   length_field_counts_items = counted_of(count = n);\n\
         \x20   length_field_counts_items.items[i]\n\
         };\n",
    );
}

/// The arguments say whether a call was given values: in a type, a
/// function that runs may be given an erased array, a list of contents with
/// an empty cell, and gives back what it was given (`lang.md` 2.10).
#[test]
fn a_call_given_an_erased_array_is_not_in_hand() {
    let same = "public external same: function (a: Array(u64, 2)) -> Array(u64, 2);\n";
    refused(
        &format!(
            "{same}public erased = function (cells: ghost Array(u64, 2)) -> u64 {{\n\
             \x20   fact: Filled(same(a = cells)) = _;\n\
             \x20   0\n\
             }};\n"
        ),
        "LUS4005",
        &["is not known to hold no empty cell"],
    );
    accepted(&format!(
        "{same}public held = function (cells: Array(u64, 2)) -> u64 {{\n\
         \x20   fact: Filled(same(a = cells)) = _;\n\
         \x20   0\n\
         }};\n"
    ));
}

/// `absurd` gives a `T` of no known class, so a call of it is no value in
/// hand, at an array type too (`lang.md` 2.10).
#[test]
fn absurd_at_an_array_type_is_not_in_hand() {
    refused(
        "public probe = function (no: Empty) -> u64 {\n\
         \x20   fact: Filled(absurd(T = Array(u64, 2), e = no)) = _;\n\
         \x20   0\n\
         };\n",
        "LUS4005",
        &["is not known to hold no empty cell"],
    );
}

/// A key is in hand: in each copy it is a value form. Read through the
/// address of its value in static data, a cell of it is full.
#[test]
fn the_address_of_a_key_is_read_at_an_index_not_known() {
    accepted(
        "public pick = function (i: u64, inside: natural(i) < 3, table: constant Array(u64, 3)) -> u64 {\n\
         \x20   p = table.pointer;\n\
         \x20   p[i]\n\
         };\n",
    );
}

/// An element of a key, and of a constant, is a cell of its value in
/// static data, read in place with no `.pointer`.
#[test]
fn a_constant_is_read_by_index_in_place() {
    accepted(
        "public pick = function (i: u64, inside: natural(i) < 3, table: constant Array(u64, 3)) -> u64 {\n\
         \x20   table[i]\n\
         };\n\
         public second = function (table: constant Array(u64, 3)) -> u64 {\n\
         \x20   table[1]\n\
         };\n\
         table: Array(u64, 3) = [1, 2, 3];\n\
         public top = function (i: u64, inside: natural(i) < 3) -> u64 {\n\
         \x20   table[i]\n\
         };\n\
         public last = function () -> u64 {\n\
         \x20   table[2]\n\
         };\n",
    );
}

/// An element of an element of a local is read by two index steps, as by a
/// binding of the row and a step on it.
#[test]
fn an_element_of_an_element_is_read_by_two_index_steps() {
    accepted(
        "public direct = function (i: u64, inside: natural(i) < 2) -> u64 {\n\
         \x20   rows: Array(Array(u64, 2), 2) = [[1, 2], [3, 4]];\n\
         \x20   rows[1][i]\n\
         };\n",
    );
}

// ---- an index step stands on a place --------------------------------------------

/// The element of an array is reached through the address of the array, so
/// a value that is no place has none: LUS2038, with `Pointer` in scope.
#[test]
fn an_index_of_a_call_is_refused() {
    refused(
        "public give = function (n: u64) -> Array(u64, 3) { [n; 3] };\n\
         public any = function (n: u64, i: u64, inside: natural(i) < 3) -> u64 {\n\
         \x20   give(n)[i]\n\
         };\n",
        "LUS2038",
        &["keep the value in a variable first"],
    );
}

/// The same value bound first is a place, and the step reads it.
#[test]
fn an_index_of_a_call_bound_first_is_read() {
    accepted(
        "public give = function (n: u64) -> Array(u64, 3) { [n; 3] };\n\
         public any = function (n: u64, i: u64, inside: natural(i) < 3) -> u64 {\n\
         \x20   cells = give(n);\n\
         \x20   cells[i]\n\
         };\n",
    );
}

/// In a type the step goes through an address, which says nothing of what
/// the cell holds: the content names the element there.
#[test]
fn an_index_in_a_type_is_refused() {
    refused(
        "public any = function (a: Array(u64, 3), i: u64, inside: natural(i) < 3, zero: Equal(a[i], 0)) -> u64 {\n\
         \x20   a[i]\n\
         };\n",
        "LUS2011",
        &["goes through an address"],
    );
}
