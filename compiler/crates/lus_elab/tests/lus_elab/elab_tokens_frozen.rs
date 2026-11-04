//! A read through a `Frozen` (`lang.md` 4.6), from source: a request for an
//! access that its call gives back, where only the fact is in scope, is
//! answered by `thaw` in front of the call, and what the call gives back is
//! frozen again by `freeze` after it.
//!
//! Where the kernel refuses a program here that the elaborator and the
//! passes over the core accept, what it says is written beside it.

use crate::std_lib;
use std_lib::{Out, accepted_but, refused};

const FILE: &str = "elab_tokens_frozen";

fn passes(name: &str, text: &str, refusals: &[&str]) -> Out {
    accepted_but(FILE, name, text, refusals)
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, text)
}

/// How many times `what` stands in `text`.
fn count(text: &str, what: &str) -> usize {
    text.matches(what).count()
}

/// A string literal has `Frozen(literal, bytes)` (`lang.md` 2.11), and
/// `puts` asks an access of any part that it gives back: `thaw` gives one
/// from the fact, and what `puts` gives back is frozen again.
#[test]
fn a_string_literal_is_read_through_its_frozen() {
    let out = passes(
        "a_string_literal_is_read_through_its_frozen",
        "pub say = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done))) {\n\
         \x20   puts(text = \"hello\");\n\
         };\n",
        &[],
    );
    assert_eq!(count(&out.dump, "thaw("), 1, "{}", out.dump);
    assert_eq!(count(&out.dump, "freeze("), 1, "{}", out.dump);
}

/// A `Frozen` is a fact, so a read through it leaves it in scope: the same
/// literal is read twice, by one `thaw` and one `freeze` each time.
#[test]
fn the_same_literal_is_read_twice() {
    let out = passes(
        "the_same_literal_is_read_twice",
        "pub say = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done))) {\n\
         \x20   text = \"hello\";\n\
         \x20   puts(text);\n\
         \x20   puts(text);\n\
         };\n",
        &[],
    );
    assert_eq!(count(&out.dump, "thaw("), 2, "{}", out.dump);
    assert_eq!(count(&out.dump, "freeze("), 2, "{}", out.dump);
}

/// A `Frozen` that a binder holds answers as the one of a literal does.
#[test]
fn a_frozen_that_is_a_binder_answers_a_read() {
    let out = passes(
        "a_frozen_that_is_a_binder_answers_a_read",
        "pub say = function (done: List(Event), host: Host(done), text: Ref(Str), bytes: ghost Str, pinned: Frozen(text, bytes))\n\
         \x20   -> (host: Host(append(_, done))) {\n\
         \x20   puts(text);\n\
         };\n",
        &[],
    );
    assert_eq!(count(&out.dump, "thaw("), 1, "{}", out.dump);
    assert_eq!(count(&out.dump, "freeze("), 1, "{}", out.dump);
}

/// A cell of a machine integer is read through its `Frozen` too: a read is
/// a call that gives its access back (`lang.md` 2.10).
#[test]
fn a_cell_is_read_through_a_frozen() {
    let out = passes(
        "a_cell_is_read_through_a_frozen",
        "pub get = function (cell: Ref(u64), held: ghost u64, pinned: Frozen(cell, held))\n\
         \x20   -> (got: u64, same: Eq(got, held)) {\n\
         \x20   value = cell.deref;\n\
         \x20   (got = value, same = .Refl)\n\
         };\n",
        &[],
    );
    assert_eq!(count(&out.dump, "thaw("), 1, "{}", out.dump);
    assert_eq!(count(&out.dump, "freeze("), 1, "{}", out.dump);
}

/// A write changes what it takes, so no `Frozen` answers it: there is no
/// access (LUS4018, `lang.md` 4.6).
#[test]
fn a_write_through_a_frozen_is_refused() {
    let out = fails(
        "a_write_through_a_frozen_is_refused",
        "LUS4018",
        "pub poke = function (cell: Ref(u64), held: ghost u64, pinned: Frozen(cell, held)) {\n\
         \x20   mut cell.deref = 7;\n\
         };\n",
    );
    assert!(out.text.contains("there is no access"), "{}", out.text);
}

/// `.ref` of a constant is the address of its value in static data, and
/// `Frozen(limit.ref, .Init(limit))` holds where the address is made (`lang.md`
/// 2.15, 4.6): the read finds it, and no access is passed. The fact says
/// what the constant holds, so the value read is known.
#[test]
fn a_constant_is_read_through_the_frozen_of_its_address() {
    let out = passes(
        "a_constant_is_read_through_the_frozen_of_its_address",
        "limit: u64 = 4096;\n\
         \n\
         pub get = function (seed: u64) -> (got: u64, same: Eq(got, 4096)) {\n\
         \x20   at = limit.ref;\n\
         \x20   value = at.deref;\n\
         \x20   (got = value, same = .Refl)\n\
         };\n",
        &[],
    );
    assert_eq!(count(&out.dump, "= Frozen(limit.ref)"), 1, "{}", out.dump);
    assert_eq!(count(&out.dump, "thaw("), 1, "{}", out.dump);
    assert_eq!(count(&out.dump, "freeze("), 1, "{}", out.dump);
}

/// A table is read at an index through the fact, from two functions, at an
/// index that is a variable and at one that is closed (`lang.md` 4.6).
#[test]
fn a_table_is_read_at_an_index_from_two_functions() {
    let out = passes(
        "a_table_is_read_at_an_index_from_two_functions",
        "table: Array(u64, 4) = [1, 2, 4, 8];\n\
         \n\
         pub power = function (index: u64, inside: Lt(nat(index), 4)) -> u64 {\n\
         \x20   entry = table.ref;\n\
         \x20   entry[index]\n\
         };\n\
         \n\
         pub second = function (seed: u64) -> (got: u64, same: Eq(got, 2)) {\n\
         \x20   entry = table.ref;\n\
         \x20   value = entry[1];\n\
         \x20   (got = value, same = .Refl)\n\
         };\n",
        &[],
    );
    assert_eq!(count(&out.dump, "= Frozen(table.ref)"), 2, "{}", out.dump);
    assert_eq!(count(&out.dump, "read_at("), 2, "{}", out.dump);
}

/// A table of 64 words read at four places: the fact and each read name
/// the table, and none of them writes out its list (`lang.md` 2.10). A
/// step that needs a cell unfolds the name, so each read is still known.
#[test]
fn the_reads_of_a_top_level_constant_name_it_and_not_its_list() {
    let out = passes(
        "the_reads_of_a_top_level_constant_name_it_and_not_its_list",
        "table: Array(u64, 64) = [0, 7, 14, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 98, 105, 112, 119, 126, 133, 140, 147, 154, 161, 168, 175, 182, 189, 196, 203, 210, 217, 224, 231, 238, 245, 1, 8, 15, 22, 29, 36, 43, 50, 57, 64, 71, 78, 85, 92, 99, 106, 113, 120, 127, 134, 141, 148, 155, 162, 169, 176, 183, 190];\n\
         \n\
         pub four = function (seed: u64) -> (got: u64, same: Eq(got, 7)) {\n\
         \x20   entry = table.ref;\n\
         \x20   one = entry[1];\n\
         \x20   two = entry[2];\n\
         \x20   three = entry[3];\n\
         \x20   four = entry[4];\n\
         \x20   (got = one, same = .Refl)\n\
         };\n",
        &[],
    );
    assert_eq!(count(&out.dump, "= Frozen(table.ref)"), 1, "{}", out.dump);
    assert_eq!(count(&out.dump, "read_at("), 4, "{}", out.dump);
    assert_eq!(count(&out.dump, "contents("), 0, "{}", out.dump);
    assert!(
        out.dump.contains("Init(Array(u64, 64), table)"),
        "{}",
        out.dump
    );
}

/// A key is a variable of the body: the fact of its address names it, and
/// nothing unfolds it there (`lang.md` 2.10, 2.15).
#[test]
fn the_fact_of_the_address_of_a_key_names_the_key() {
    let out = passes(
        "the_fact_of_the_address_of_a_key_names_the_key",
        "pub second = function (table: const Array(u64, 4), seed: u64) -> u64 {\n\
         \x20   entry = table.ref;\n\
         \x20   entry[1]\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("Init(Array(u64, 4), table)"),
        "{}",
        out.dump
    );
    assert_eq!(count(&out.dump, "contents("), 0, "{}", out.dump);
}

/// A local of type `const T` is a binding, and a type reads it as its value
/// (`lang.md` 2.7, 2.10): the fact of its address holds its list.
#[test]
fn the_fact_of_the_address_of_a_local_constant_holds_its_value() {
    let out = passes(
        "the_fact_of_the_address_of_a_local_constant_holds_its_value",
        "pub second = function (seed: u64) -> (got: u64, same: Eq(got, 2)) {\n\
         \x20   table: const Array(u64, 4) = [1, 2, 4, 8];\n\
         \x20   entry = table.ref;\n\
         \x20   value = entry[1];\n\
         \x20   (got = value, same = .Refl)\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("Init(Array(u64, 4), contents(u64, "),
        "{}",
        out.dump
    );
}

/// Two mentions of `.ref` of one constant are one address (`lang.md` 2.15).
#[test]
fn two_mentions_of_the_address_of_a_constant_are_one_address() {
    passes(
        "two_mentions_of_the_address_of_a_constant_are_one_address",
        "limit: u64 = 4096;\n\
         \n\
         pub get = function (seed: u64) -> u64 {\n\
         \x20   one = limit.ref;\n\
         \x20   two = limit.ref;\n\
         \x20   same: Eq(one, two) = .Refl;\n\
         \x20   two.deref\n\
         };\n",
        &[],
    );
}

/// `.ref` of a constant is a value form of `Ref(T)`, an address the linker
/// resolves (`lang.md` 2.15): it stands where a value does and is no closed
/// computation.
#[test]
fn the_address_of_a_constant_is_a_value_form() {
    let out = passes(
        "the_address_of_a_constant_is_a_value_form",
        "limit: u64 = 4096;\n\
         \n\
         pub at = function (seed: u64) -> Ref(u64) {\n\
         \x20   limit.ref\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("limit.ref"), "{}", out.dump);
}

/// A constant has no access, only its `Frozen`, and a write changes what it
/// takes: there is no access (LUS4018, `lang.md` 4.2 and 4.6).
#[test]
fn a_write_through_the_address_of_a_constant_is_refused() {
    let out = fails(
        "a_write_through_the_address_of_a_constant_is_refused",
        "LUS4018",
        "limit: u64 = 4096;\n\
         \n\
         pub poke = function (seed: u64) {\n\
         \x20   at = limit.ref;\n\
         \x20   mut at.deref = seed;\n\
         };\n",
    );
    assert!(out.text.contains("there is no access"), "{}", out.text);
}

/// A write at an index of a table that is a constant is refused the same
/// way.
#[test]
fn a_write_at_an_index_of_a_constant_table_is_refused() {
    let out = fails(
        "a_write_at_an_index_of_a_constant_table_is_refused",
        "LUS4018",
        "table: Array(u64, 4) = [1, 2, 4, 8];\n\
         \n\
         pub poke = function (seed: u64) {\n\
         \x20   entry = table.ref;\n\
         \x20   mut entry[0] = seed;\n\
         };\n",
    );
    assert!(out.text.contains("there is no access"), "{}", out.text);
}
