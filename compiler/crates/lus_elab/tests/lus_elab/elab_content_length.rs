//! A list given where the content of an `Array(T, n)` is expected owes that
//! its length is `n` (`lang.md` 2.10), from source: in a type as in a term,
//! the length is read off the list and decided with the facts in scope, and
//! a length that is not decided is the error of 3.1 with its counterexample.

use crate::std_lib;
use std_lib::{Out, accepted_but, refused};

const FILE: &str = "elab_content_length";

fn passes(name: &str, text: &str, refusals: &[&str]) -> Out {
    accepted_but(FILE, name, text, refusals)
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, text)
}

/// The `take` of a content is `k` cells long when `k` is within the content
/// (`lang.md` 3.1, "Contents"): the bound is a binder before the type that
/// names the piece, so it is a fact in scope there.
#[test]
fn a_take_is_the_content_of_a_piece_under_its_bound() {
    passes(
        "a_take_is_the_content_of_a_piece_under_its_bound",
        "public Left = function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n),\n\
         \x20                    k: Natural = _, fits: k <= n) -> tracked Type {\n\
         \x20   (left: Access(at_offset(at, 0, count = k), take(k, cells)))\n\
         };\n",
        &[],
    );
}

/// With nothing that bounds `k`, the `take` is as long as the content where
/// the content is shorter, so its length is not `k`: the error says which
/// length is owed and shows the numbers that break it.
#[test]
fn a_take_with_no_bound_owes_its_length() {
    let out = fails(
        "a_take_with_no_bound_owes_its_length",
        "LUS3001",
        "public Left = function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n),\n\
         \x20                    k: Natural) -> tracked Type {\n\
         \x20   (left: Access(at_offset(at, 0, count = k), take(k, cells)))\n\
         };\n",
    );
    assert!(
        out.text
            .contains("the content of `Array(T, k)` and owes that its length is `k`"),
        "{}",
        out.text
    );
    assert!(out.text.contains("counterexample"), "{}", out.text);
}

/// The `drop` of a content is what is left of it past `k`: it is `m` cells
/// long when a fact in scope says that `k` and `m` make the whole.
#[test]
fn a_drop_is_the_content_of_a_piece_under_its_bound() {
    passes(
        "a_drop_is_the_content_of_a_piece_under_its_bound",
        "public Right = function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n),\n\
         \x20                     k: Natural, m: Natural, whole: k + m == n) -> tracked Type {\n\
         \x20   (right: Access(at_offset(at, k, count = m), drop(k, cells)))\n\
         };\n",
        &[],
    );
}

/// With no fact about `m`, the `drop` is `truncated_difference(n, k)` cells long and nothing
/// says that this is `m`.
#[test]
fn a_drop_with_no_bound_owes_its_length() {
    let out = fails(
        "a_drop_with_no_bound_owes_its_length",
        "LUS3001",
        "public Right = function (T: linear Type = _, n: Natural = _, at: Pointer(Array(T, n)), cells: ghost Array(T, n),\n\
         \x20                     k: Natural, m: Natural) -> tracked Type {\n\
         \x20   (right: Access(at_offset(at, k, count = m), drop(k, cells)))\n\
         };\n",
    );
    assert!(
        out.text
            .contains("owes that its length is `m`: its length is `sub(n, k)`"),
        "{}",
        out.text
    );
    assert!(out.text.contains("counterexample"), "{}", out.text);
}

/// A list named in a tuple type is an atom: nothing gives its length, so it
/// is no content of an array of 8 cells.
#[test]
fn a_named_list_in_a_tuple_type_owes_its_length() {
    let out = fails(
        "a_named_list_in_a_tuple_type_owes_its_length",
        "LUS3001",
        "public Held = function (at: Pointer(Array(u64, 8))) -> tracked Type {\n\
         \x20   (items: List(u64), access: Access(at, items))\n\
         };\n",
    );
    assert!(
        out.text
            .contains("owes that its length is `8`: its length is `length(items)`"),
        "{}",
        out.text
    );
}

/// The same list with its length stated by the entry before the access: in
/// a type the facts in scope are the binders before it.
#[test]
fn a_named_list_in_a_tuple_type_has_the_length_an_entry_states() {
    passes(
        "a_named_list_in_a_tuple_type_has_the_length_an_entry_states",
        "public Held = function (at: Pointer(Array(u64, 8))) -> tracked Type {\n\
         \x20   (items: List(u64), full: length(items) == 8, access: Access(at, items))\n\
         };\n",
        &[],
    );
}

/// An erased array named in a tuple type is a content whose length is
/// known, so nothing is owed.
#[test]
fn an_erased_array_in_a_tuple_type_owes_nothing() {
    passes(
        "an_erased_array_in_a_tuple_type_owes_nothing",
        "public Held = function (at: Pointer(Array(u64, 8))) -> tracked Type {\n\
         \x20   (cells: ghost Array(u64, 8), access: Access(at, cells))\n\
         };\n",
        &[],
    );
}

/// What a list of contents is built from, and the law of its length.
const CELLS_OF: &str = "\
public external cells_of: function (n: Natural, item: u64) -> List(Content(u64));\n\
public external cells_len: function (n: Natural = _, item: u64) -> length(cells_of(n, item)) == n;\n";

/// The body of an erased function is an erased position (`lang.md` 1.1), so
/// an `Array(T, n)` it gives is the list of its contents. The value of a
/// `match` is that of a branch and the value of a block is its last
/// expression: the list is given there, and owes its length with the facts
/// in scope there.
#[test]
fn a_list_at_the_end_of_a_branch_owes_its_length_there() {
    passes(
        "a_list_at_the_end_of_a_branch_owes_its_length_there",
        &format!(
            "{CELLS_OF}\
             public held = ghost function (n: Natural = _, content: Content(u64)) -> Array(u64, n) {{\n\
             \x20   match content {{\n\
             \x20       .Uninitialized {{ [.Uninitialized; n] }}\n\
             \x20       .Initialized(item) {{\n\
             \x20           long = cells_len(item, n = n);\n\
             \x20           cells_of(n, item)\n\
             \x20       }}\n\
             \x20   }}\n\
             }};\n"
        ),
        &[],
    );
}

/// With no fact in scope at the end of the branch, the length is owed.
#[test]
fn a_list_at_the_end_of_a_branch_with_no_fact_owes_its_length() {
    let out = fails(
        "a_list_at_the_end_of_a_branch_with_no_fact_owes_its_length",
        "LUS3001",
        &format!(
            "{CELLS_OF}\
             public held = ghost function (n: Natural = _, content: Content(u64)) -> Array(u64, n) {{\n\
             \x20   match content {{\n\
             \x20       .Uninitialized {{ [.Uninitialized; n] }}\n\
             \x20       .Initialized(item) {{ cells_of(n, item) }}\n\
             \x20   }}\n\
             }};\n"
        ),
    );
    assert!(
        out.text
            .contains("owes that its length is `n`: its length is `length(cells_of(n, item))`"),
        "{}",
        out.text
    );
}
