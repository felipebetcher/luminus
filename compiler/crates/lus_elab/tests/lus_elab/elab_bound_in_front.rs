//! What a statement binds in front of itself (`lang.md` 2.7 and 2.12): a
//! call that is no term and a read through an address inside a list
//! literal, as anywhere else in an expression, and the binding of the
//! source that an operator is, whose local is a cell where its `.pointer` is
//! taken (`lang.md` 2.10).
//!
//! Each program runs through the elaborator, the passes over the core and
//! the kernel, and every one of them accepts it.

use crate::std_lib;
use std_lib::run;

fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// An action in an element of a list and in the value of `[value; count]`:
/// each call takes the `Host` in front of the statement and gives it back
/// there.
#[test]
fn a_call_that_is_no_term_inside_a_list_is_bound_in_front() {
    accepted(
        "public external tick: function (done: List(Event), host: Host(done)) -> (value: u64, host: Host(append(_, done)));\n\
         public both = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done)), value: u64) {\n\
         \x20   pair: Array(u64, 2) = [tick().value, 2];\n\
         \x20   same: Array(u64, 2) = [tick().value; 2];\n\
         \x20   (value = pair[0])\n\
         };\n",
    );
}

/// A read of a local with an address, a read through an address and the
/// address of an element, each inside a list: the reads take the access in
/// front of the statement and give it back, and `index` makes the address.
#[test]
fn a_read_and_the_address_of_an_element_inside_a_list_are_bound_in_front() {
    accepted(
        "public listed = function (a: u64) -> u64 {\n\
         \x20   x: u64 = a;\n\
         \x20   p = x.pointer;\n\
         \x20   values: Array(u64, 2) = [x, p.dereference];\n\
         \x20   places: Array(Pointer(u64), 1) = [values[1].pointer];\n\
         \x20   values[0]\n\
         };\n",
    );
}

/// `y = a | 2;` is bound by the operator itself, and `y.pointer` makes `y` a
/// cell from there, written with the value of the operator.
#[test]
fn the_local_an_operator_binds_is_a_cell_where_its_address_is_taken() {
    accepted(
        "public kept = function (a: u64) -> u64 {\n\
         \x20   (result = y) = or(a, b = 2);\n\
         \x20   p = y.pointer;\n\
         \x20   p.dereference\n\
         };\n",
    );
}

/// An operator over the read of a field of a cell of an array held whole,
/// with 700 cells, in the branch that took the array out of a value: the
/// read is bound in front of the statement and checks in the time a short
/// array takes.
#[test]
fn an_operator_over_a_read_of_a_large_array_held_whole_is_bound_in_front() {
    accepted(
        "public Cell = (x: u32, y: u64);\n\
         public Mixed = type { public Pairs(head: u8, p: Array(Cell, 700)), public Bytes(b: Array(u8, 1366)) };\n\
         public pick = function (m: Mixed) -> u64 {\n\
         \x20   match m {\n\
         \x20       .Pairs(head, p) {\n\
         \x20           (to = w) = convert(x = head, sign = .Unsigned, width = .Bits64);\n\
         \x20           xor(a = w, b = p[0].y).result\n\
         \x20       }\n\
         \x20       .Bytes { 0 }\n\
         \x20   }\n\
         };\n",
    );
}
