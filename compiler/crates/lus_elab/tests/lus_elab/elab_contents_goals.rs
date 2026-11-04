//! The steps of the contents in front of a goal that is no read (`lang.md`
//! 3.1, "Contents"), from source: a goal of arithmetic that mentions the
//! `length` of a content, the cell a store of a type of class `linear` asks
//! `.Uninit`, and two contents that a request for an access compares.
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

/// A record that holds a block as `Vec` of `vec.lus` does: the items, full,
/// then `cap - len` empty cells.
const STACK: &str = "\
pub Stack = type (T: linear Type, items: List(T)) {
    Stack(
        len: u64,
        cap: u64,
        buf: Ref(Array(T, nat(cap))),
        len_ok: Eq(nat(len), length(items)),
        cap_ok: Le(nat(len), nat(cap)),
        buf_access: Access(buf, append(contents(items), [.Uninit; sub(nat(cap), nat(len))])),
        alloc: Alloc(buf),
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
        "pub fits = function (T: Type, items: List(T), len: u64, cap: u64, bigger: u64,\n\
         \x20                    len_ok: Eq(nat(len), length(items)), cap_ok: Le(nat(len), nat(cap)),\n\
         \x20                    more: Lt(nat(cap), nat(bigger)))\n\
         \x20   -> (kept: Eq(take(nat(bigger), append(contents(items), [.Uninit; sub(nat(cap), nat(len))])),\n\
         \x20                append(contents(items), [.Uninit; sub(nat(cap), nat(len))]))) {\n\
         \x20   (kept = take_past(_, list = append(contents(items), [.Uninit; sub(nat(cap), nat(len))]), n = nat(bigger)))\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("take_past("), "{}", out.dump);
}

/// The same goal where nothing bounds `cap`: the steps are taken, and the
/// counterexample gives the numbers that break the sum (LUS3001).
#[test]
fn a_length_of_a_content_that_the_facts_do_not_bound_is_refused() {
    let out = fails(
        "a_length_of_a_content_that_the_facts_do_not_bound_is_refused",
        "LUS3001",
        "pub fits = function (T: Type, items: List(T), len: u64, cap: u64, bigger: u64,\n\
         \x20                    len_ok: Eq(nat(len), length(items)), cap_ok: Le(nat(len), nat(cap)),\n\
         \x20                    more: Lt(nat(len), nat(bigger)))\n\
         \x20   -> (kept: Eq(take(nat(bigger), append(contents(items), [.Uninit; sub(nat(cap), nat(len))])),\n\
         \x20                append(contents(items), [.Uninit; sub(nat(cap), nat(len))]))) {\n\
         \x20   (kept = take_past(_, list = append(contents(items), [.Uninit; sub(nat(cap), nat(len))]), n = nat(bigger)))\n\
         };\n",
    );
    assert!(out.text.contains("counterexample"), "{}", out.text);
    assert!(out.text.contains("nat(cap) = "), "{}", out.text);
}

/// A store of a type of class `linear` asks that the cell is `.Uninit`
/// (`lang.md` 2.10). At the first cell past the items the step of `append`
/// goes right and the step of the repeat gives `.Uninit`, each under the
/// condition 3.1 decides.
#[test]
fn a_store_past_the_items_finds_the_cell_empty_by_the_steps() {
    let out = passes(
        "a_store_past_the_items_finds_the_cell_empty_by_the_steps",
        "pub put = function (T: linear Type, items: List(T), spare: Nat, buf: Ref(Array(T, add(length(items), spare))),\n\
         \x20                   access: Access(buf, append(contents(items), [.Uninit; spare])),\n\
         \x20                   i: u64, at_end: Eq(nat(i), length(items)), room: Lt(0, spare), item: T)\n\
         \x20   -> (access: Access(buf, update(append(contents(items), [.Uninit; spare]), nat(i), .Init(item)))) {\n\
         \x20   mut buf[i] = item;\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("content_at_append_right("),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("content_at_replicate("), "{}", out.dump);
}

/// A store at an index that nothing puts past the items: neither step of
/// `append` has its condition, the cell is not known `.Uninit`, and the
/// error shows the content the steps stopped at (LUS3002).
#[test]
fn a_store_at_an_index_not_known_past_the_items_is_refused() {
    let out = fails(
        "a_store_at_an_index_not_known_past_the_items_is_refused",
        "LUS3002",
        "pub put = function (T: linear Type, items: List(T), spare: Nat, buf: Ref(Array(T, add(length(items), spare))),\n\
         \x20                   access: Access(buf, append(contents(items), [.Uninit; spare])),\n\
         \x20                   i: u64, inside: Lt(nat(i), add(length(items), spare)), item: T)\n\
         \x20   -> (access: Access(buf, update(append(contents(items), [.Uninit; spare]), nat(i), .Init(item)))) {\n\
         \x20   mut buf[i] = item;\n\
         };\n",
    );
    assert!(out.text.contains("equal to `Uninit`"), "{}", out.text);
}

/// The block of a record with no items is `.Nil` followed by `cap - len`
/// empty cells. `append(.Nil, r)` computes to `r`, `len_ok` says that `len`
/// is `ghost`, and the two repeats are equal by congruence at their counts,
/// which 3.1 decides equal (`lang.md` 3.2).
///
/// The access is cast along the equation between the two arrays, which
/// `array_eq` of the prelude gives from the one between the lists
/// (`lang.md` 2.10).
#[test]
fn the_block_of_an_empty_record_is_as_many_empty_cells_as_it_has() {
    let text = format!(
        "{STACK}\
         pub end = function (T: linear Type, state: Heap, stack: Stack(.Nil, T = T)) -> (state) {{\n\
         \x20   .Stack(buf) = stack;\n\
         \x20   memory.deallocate_array(at = buf);\n\
         }};\n"
    );
    let out = passes(
        "the_block_of_an_empty_record_is_as_many_empty_cells_as_it_has",
        &text,
        &[],
    );
    assert!(out.dump.contains("array_eq("), "{}", out.dump);
    assert!(!out.dump.contains("function (x: List("), "{}", out.dump);
}

/// The same access written as the argument (`lang.md` 3.4): its content is
/// not the one the parameter asks by conversion, and the cast the checker
/// puts around it is the same one, over the array.
#[test]
fn an_access_written_as_an_argument_is_cast_over_the_array() {
    let out = passes(
        "an_access_written_as_an_argument_is_cast_over_the_array",
        "pub end = function (T: linear Type, state: Heap, cap: u64, len: u64, none: Eq(nat(len), 0),\n\
         \x20                   buf: Ref(Array(T, nat(cap))),\n\
         \x20                   access: Access(buf, [.Uninit; sub(nat(cap), nat(len))]), alloc: Alloc(buf))\n\
         \x20   -> (state) {\n\
         \x20   memory.deallocate_array(at = buf, access = access);\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("array_eq("), "{}", out.dump);
    assert!(
        out.dump.contains("function (_'1: Array(T, nat(W64, cap)))"),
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
         pub end = function (T: linear Type, state: Heap, items: List(T), stack: Stack(items, T = T)) -> (state) {{\n\
         \x20   .Stack(buf) = stack;\n\
         \x20   memory.deallocate_array(at = buf);\n\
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
/// hypothesis on that cell: congruence at `.Init` is taken at the array
/// its field declares, and the chain between the two lists of cells is
/// brought there by `array_eq` (`lang.md` 2.10 and 3.2). A family over
/// the bare list is no function `.Init` takes, and the kernel refuses it.
#[test]
fn two_contents_of_an_array_equal_cell_by_cell_are_equal_at_the_array() {
    let out = passes(
        "two_contents_of_an_array_equal_cell_by_cell_are_equal_at_the_array",
        "same = function (a: u64, b: u64, c: u64, h: Eq(b, c))\n\
         \x20   -> Eq([a, b], [a, c], T = Content(Array(u64, 2))) {\n\
         \x20   _\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("array_eq(u64, 2,"), "{}", out.dump);
    assert!(
        out.dump.contains("function (x: Array(u64, 2)) { Init("),
        "{}",
        out.dump
    );
}
