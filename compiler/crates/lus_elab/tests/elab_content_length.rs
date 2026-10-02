//! A list given where the content of an `Array(T, n)` is expected owes that
//! its length is `n` (`lang.md` 2.10), from source: in a type as in a term,
//! the length is read off the list and decided with the facts in scope, and
//! a length that is not decided is the error of 3.1 with its counterexample.

mod memory_lib;

use memory_lib::{Out, accepted_but, refused};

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
        "pub Left = function (T: 1 Type, n: Nat, at: Ref(Array(T, n)), cells: 0 Array(T, n),\n\
         \x20                    k: Nat, fits: Le(k, n)) -> tracked Type {\n\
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
        "pub Left = function (T: 1 Type, n: Nat, at: Ref(Array(T, n)), cells: 0 Array(T, n),\n\
         \x20                    k: Nat) -> tracked Type {\n\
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
        "pub Right = function (T: 1 Type, n: Nat, at: Ref(Array(T, n)), cells: 0 Array(T, n),\n\
         \x20                     k: Nat, m: Nat, whole: Eq(add(k, m), n)) -> tracked Type {\n\
         \x20   (right: Access(at_offset(at, k, count = m), drop(k, cells)))\n\
         };\n",
        &[],
    );
}

/// With no fact about `m`, the `drop` is `sub(n, k)` cells long and nothing
/// says that this is `m`.
#[test]
fn a_drop_with_no_bound_owes_its_length() {
    let out = fails(
        "a_drop_with_no_bound_owes_its_length",
        "LUS3001",
        "pub Right = function (T: 1 Type, n: Nat, at: Ref(Array(T, n)), cells: 0 Array(T, n),\n\
         \x20                     k: Nat, m: Nat) -> tracked Type {\n\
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
        "pub Held = function (at: Ref(Array(u64, 8))) -> tracked Type {\n\
         \x20   (items: 0 List(u64), access: Access(at, items))\n\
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
        "pub Held = function (at: Ref(Array(u64, 8))) -> tracked Type {\n\
         \x20   (items: 0 List(u64), full: Eq(length(items), 8), access: Access(at, items))\n\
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
        "pub Held = function (at: Ref(Array(u64, 8))) -> tracked Type {\n\
         \x20   (cells: 0 Array(u64, 8), access: Access(at, cells))\n\
         };\n",
        &[],
    );
}
