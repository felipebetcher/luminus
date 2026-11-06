//! A cell and its bytes (`lang.md` 2.10, 3.5 and 4.6), from source: the
//! access to a cell answers a request at the address of its bytes, and the
//! access to bytes answers a request at the cell over them, where they are
//! a value of its type at an address aligned for it.
//!
//! The library is the one of `std/` at the root of the repository:
//! `std.prelude`, `std.fixed_integers`, `std.memory`, `std.effects` and
//! `std.bytes`.

use crate::std_lib;
use lus_testkit::snapshot;
use std_lib::{Out, run, snapshot_path};

const FILE: &str = "elab_bytes";

/// A program that every pass accepts, where the kernel refuses exactly
/// `refusals`. Its core is the snapshot `name.core`.
fn passes(name: &str, text: &str, refusals: &[&str]) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    let wanted: Vec<String> = refusals.iter().map(|one| one.to_string()).collect();
    assert_eq!(out.kernel, wanted, "what the kernel says of\n{}", out.dump);
    snapshot(&snapshot_path(FILE, &format!("{name}.core")), &out.dump);
    out
}

/// A program with one error, of that code. What the error prints is the
/// snapshot `name.txt`.
fn fails(name: &str, code: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(FILE, &format!("{name}.txt")), &out.text);
    out
}

/// A request at `bytes_of(at)` is answered by the access to the cell at
/// `at`: the checker writes `as_bytes`, after `placed` and `bytes_keep_alignment`,
/// which say that the bytes are aligned for the type of the cell.
#[test]
fn the_access_to_a_cell_answers_at_its_bytes() {
    let out = passes(
        "the_access_to_a_cell_answers_at_its_bytes",
        &lus_testkit::program!("the_access_to_a_cell_answers_at_its_bytes"),
        &[],
    );
    for call in ["placed(", "bytes_keep_alignment(", "as_bytes("] {
        assert!(out.dump.contains(call), "{call} in\n{}", out.dump);
    }
}

/// What the bytes hold is `content_bytes` of the content of the cell: a
/// function that gives the access back says so in its result.
#[test]
fn the_bytes_hold_the_bytes_of_the_content() {
    passes(
        "the_bytes_hold_the_bytes_of_the_content",
        &lus_testkit::program!("the_bytes_hold_the_bytes_of_the_content"),
        &[],
    );
}

/// With no access to the cell in scope, nothing answers at its bytes.
#[test]
fn no_access_to_the_cell_is_no_access_to_its_bytes() {
    let out = fails(
        "no_access_to_the_cell_is_no_access_to_its_bytes",
        "LUS4018",
        &lus_testkit::program!("no_access_to_the_cell_is_no_access_to_its_bytes"),
    );
    assert!(out.text.contains("bytes_of(at = word)"), "{}", out.text);
}

/// A request at `value_at(raw)` is answered by the access at `raw`, where
/// facts in scope say the bytes are `Valid` at the type and `Kept` there,
/// and another that the address is aligned for it: the checker writes
/// `as_value`.
#[test]
fn bytes_that_are_a_value_answer_at_the_cell() {
    let out = passes(
        "bytes_that_are_a_value_answer_at_the_cell",
        &lus_testkit::program!("bytes_that_are_a_value_answer_at_the_cell"),
        &[],
    );
    assert!(out.dump.contains("as_value("), "{}", out.dump);
}

/// Bytes that nothing says are full are not a `u64`: at an integer type
/// every byte is full (`lang.md` 3.5).
#[test]
fn bytes_not_known_to_be_numbers_are_no_integer() {
    let out = fails(
        "bytes_not_known_to_be_numbers_are_no_integer",
        "LUS3005",
        &lus_testkit::program!("bytes_not_known_to_be_numbers_are_no_integer"),
    );
    assert!(
        out.text.contains("`cells` is not known to be full"),
        "{}",
        out.text
    );
}

/// An address that nothing says is aligned for the type is not the address
/// of a cell of it: `as_value` owes `Aligned(T, raw)`, and the error shows
/// a number that breaks it.
#[test]
fn an_address_not_aligned_for_the_type_is_no_cell() {
    let out = fails(
        "an_address_not_aligned_for_the_type_is_no_cell",
        "LUS3001",
        &lus_testkit::program!("an_address_not_aligned_for_the_type_is_no_cell"),
    );
    assert!(out.text.contains("Aligned(u64, raw)"), "{}", out.text);
    assert!(out.text.contains("counterexample"), "{}", out.text);
}

/// Bytes that nothing defined are an empty cell again: `as_uninitialized` owes no
/// `Valid`. It owes that the layout of the type is whole, which computes at
/// a closed type.
#[test]
fn bytes_that_nothing_defined_are_an_empty_cell() {
    let out = passes(
        "bytes_that_nothing_defined_are_an_empty_cell",
        &lus_testkit::program!("bytes_that_nothing_defined_are_an_empty_cell"),
        &[],
    );
    assert!(out.dump.contains("as_uninitialized("), "{}", out.dump);
}

/// Bytes keep no erased field, so bytes that nothing defined are no empty
/// cell of a type that has one: its layout is not whole (`lang.md` 3.5).
#[test]
fn bytes_that_nothing_defined_are_no_empty_cell_of_a_type_with_an_erased_field() {
    fails(
        "bytes_that_nothing_defined_are_no_empty_cell_of_a_type_with_an_erased_field",
        "LUS3002",
        &lus_testkit::program!(
            "bytes_that_nothing_defined_are_no_empty_cell_of_a_type_with_an_erased_field"
        ),
    );
}

/// There and back: the cell is asked again after its bytes were written,
/// with no call. The access to the bytes at `bytes_of(word)` is the access
/// to the cell at `word`, by the law `value_at_of_bytes_is_itself`, and the `Aligned`
/// it owes is the one stated on the way to the bytes.
#[test]
fn the_bytes_of_a_cell_are_the_cell_again() {
    let out = passes(
        "the_bytes_of_a_cell_are_the_cell_again",
        &lus_testkit::program!("the_bytes_of_a_cell_are_the_cell_again"),
        &[],
    );
    for call in ["as_bytes(", "as_value(", "value_at_of_bytes_is_itself("] {
        assert!(out.dump.contains(call), "{call} in\n{}", out.dump);
    }
}

/// The bytes of a cell that were written by a function that says nothing
/// of them are not the cell again.
#[test]
fn bytes_written_over_a_cell_are_not_the_cell_again() {
    fails(
        "bytes_written_over_a_cell_are_not_the_cell_again",
        "LUS3005",
        &lus_testkit::program!("bytes_written_over_a_cell_are_not_the_cell_again"),
    );
}

/// Bytes that are numbers are a `u64` with no fact that says so: the
/// `Valid` that `as_value` owes is a hole, decided by looking at the type
/// (`lang.md` 3.5).
#[test]
fn numbers_over_a_cell_are_the_cell_again() {
    let out = passes(
        "numbers_over_a_cell_are_the_cell_again",
        &lus_testkit::program!("numbers_over_a_cell_are_the_cell_again"),
        &[],
    );
    assert!(out.dump.contains("as_value("), "{}", out.dump);
}

/// The bytes of a value of the type are that value: the cell over them
/// holds it, by the law `from_to_bytes`, so what `copy_bytes` leaves in a
/// cell is the value that was copied (`lang.md` 3.5 and 4.6).
#[test]
fn the_cell_over_the_bytes_of_a_value_holds_that_value() {
    let out = passes(
        "the_cell_over_the_bytes_of_a_value_holds_that_value",
        &lus_testkit::program!("the_cell_over_the_bytes_of_a_value_holds_that_value"),
        &[],
    );
    for call in ["copy_bytes(", "as_value(", "from_to_bytes("] {
        assert!(out.dump.contains(call), "{call} in\n{}", out.dump);
    }
}

/// A request that asks the cell empty reads no byte: bytes that are no
/// value of the type are forgotten, and the move is `as_uninitialized`, which owes
/// no `Valid` (`lang.md` 4.6).
#[test]
fn bytes_that_are_no_value_are_forgotten_where_the_cell_is_asked_empty() {
    let out = passes(
        "bytes_that_are_no_value_are_forgotten_where_the_cell_is_asked_empty",
        &lus_testkit::program!(
            "bytes_that_are_no_value_are_forgotten_where_the_cell_is_asked_empty"
        ),
        &[],
    );
    assert!(out.dump.contains("as_uninitialized("), "{}", out.dump);
    assert!(!out.dump.contains("as_value("), "{}", out.dump);
}

/// No list of numbers is an address: `from_bytes` at a `Pointer` owes a
/// `Valid` that numbers do not give (`lang.md` 3.5).
#[test]
fn from_bytes_of_numbers_is_no_address() {
    let out = fails(
        "from_bytes_of_numbers_is_no_address",
        "LUS3005",
        &lus_testkit::program!("from_bytes_of_numbers_is_no_address"),
    );
    assert!(out.text.contains("a number is no address"), "{}", out.text);
}

/// Four bytes at an odd place of an array are a `u32` at no address that
/// is known to be aligned for it: the `Aligned` that `as_value` owes fails.
/// At `Unaligned(u32)` the same bytes are a cell, by `every_address_is_aligned_for_unaligned`.
#[test]
fn bytes_at_any_address_are_no_aligned_cell() {
    let out = fails(
        "bytes_at_any_address_are_no_aligned_cell",
        "LUS3001",
        &lus_testkit::program!("bytes_at_any_address_are_no_aligned_cell"),
    );
    assert!(out.text.contains("Aligned(u32, raw)"), "{}", out.text);
}

/// A byte that nothing defined is not read: the bytes of a cell that is
/// empty are `.Uninitialized`, each of them (`lang.md` 2.10).
#[test]
fn a_byte_that_nothing_defined_is_not_read() {
    fails(
        "a_byte_that_nothing_defined_is_not_read",
        "LUS4005",
        &lus_testkit::program!("a_byte_that_nothing_defined_is_not_read"),
    );
}

/// Bytes that a function left with nothing said of them are not known to
/// be full, so none is read (`lang.md` 2.10).
#[test]
fn a_byte_not_known_to_be_full_is_not_read() {
    fails(
        "a_byte_not_known_to_be_full_is_not_read",
        "LUS4005",
        &lus_testkit::program!("a_byte_not_known_to_be_full_is_not_read"),
    );
}

/// A write to a cell whose bytes are held reads no byte: it is a `write`,
/// which asks the cell empty, so the bytes are forgotten whatever they are
/// (`lang.md` 4.6).
#[test]
fn a_write_over_bytes_that_are_no_value_forgets_them() {
    let out = passes(
        "a_write_over_bytes_that_are_no_value_forgets_them",
        &lus_testkit::program!("a_write_over_bytes_that_are_no_value_forgets_them"),
        &[],
    );
    for call in ["as_uninitialized(", "write("] {
        assert!(out.dump.contains(call), "{call} in\n{}", out.dump);
    }
}

/// Bytes cut by range are mended before the write: it is a `write` over
/// them as over bytes held whole (`lang.md` 4.6).
#[test]
fn a_write_over_bytes_cut_by_range_mends_them_and_forgets_them() {
    let out = agrees(&lus_testkit::program!(
        "a_write_over_bytes_cut_by_range_mends_them_and_forgets_them"
    ));
    for call in ["mend(", "as_uninitialized(", "write("] {
        assert!(out.dump.contains(call), "{call} in\n{}", out.dump);
    }
    assert!(!out.dump.contains("as_value("), "{}", out.dump);
}

/// A write to the cell over bytes is a `write` too where no access to the
/// cell is held, only the bytes, whole or cut into pieces: it reads no byte,
/// so it owes no `Valid` of them (`lang.md` 4.6).
#[test]
fn a_write_to_the_cell_over_bytes_held_as_pieces_forgets_them() {
    for case in 1..=2 {
        let out = agrees(&lus_testkit::program!(&format!(
            "a_write_to_the_cell_over_bytes_held_as_pieces_forgets_them_case_{case}"
        )));
        for call in ["as_uninitialized(", "write("] {
            assert!(out.dump.contains(call), "{call} in\n{}", out.dump);
        }
        assert!(!out.dump.contains("as_value("), "{}", out.dump);
        assert!(!out.dump.contains("= forget(u64,"), "{}", out.dump);
    }
}

/// Bytes held in two parts are joined before they are forgotten: what a
/// cell holds is forgotten through the whole access, and `as_uninitialized` takes
/// it whole (`lang.md` 4.6).
#[test]
fn a_write_over_bytes_held_in_two_parts_joins_them_first() {
    let out = agrees(&lus_testkit::program!(
        "a_write_over_bytes_held_in_two_parts_joins_them_first"
    ));
    let join = out.dump.find("join_part(").expect("join_part");
    let forget = out.dump.find("forget(").expect("forget");
    assert!(join < forget, "{}", out.dump);
    assert_eq!(out.dump.matches("forget(").count(), 1, "{}", out.dump);
}

/// One part of bytes that hold something is not forgotten: another holder
/// reads them. The write is LUS4019, as a write below part 1 is.
#[test]
fn a_write_over_bytes_held_below_part_1_is_not_whole() {
    let out = run(&lus_testkit::program!(
        "a_write_over_bytes_held_below_part_1_is_not_whole"
    ));
    assert_eq!(out.codes, vec!["LUS4019".to_string()], "{}", out.text);
    assert!(out.text.contains("asks `left` empty"), "{}", out.text);
}

/// A write to a field takes the bytes of the record as the record first,
/// and a record is made only of bytes that are a value of it: the bytes of
/// the other field are not known to be full (`lang.md` 3.5 and 4.6). The
/// bytes of a field are no range of the bytes of its record by any law, so
/// they are not held by themselves.
#[test]
fn a_write_to_a_field_over_bytes_that_are_no_record_is_refused() {
    let out = run(&lus_testkit::program!(
        "a_write_to_a_field_over_bytes_that_are_no_record_is_refused"
    ));
    assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
    assert!(out.text.contains("a value of `Pair`"), "{}", out.text);
}

/// `size(T)` of a closed type computes to its number in conversion
/// (`lang.md` 2.10): the bytes of a `u64`, the bytes of a record of two
/// `u32` and eight bytes are one type, with no cast, to both checkers.
#[test]
fn the_size_of_a_closed_type_is_its_number() {
    passes(
        "the_size_of_a_closed_type_is_its_number",
        &lus_testkit::program!("the_size_of_a_closed_type_is_its_number"),
        &[],
    );
}

/// The size of a type variable is stuck: it is no number, even where every
/// type it could be has one size. An address is one word whatever it points
/// to, so `size(Pointer(T))` is `8` (`lang.md` 2.10).
#[test]
fn the_size_of_a_type_that_is_not_closed_is_stuck() {
    fails(
        "the_size_of_a_type_that_is_not_closed_is_stuck",
        "LUS2001",
        &lus_testkit::program!("the_size_of_a_type_that_is_not_closed_is_stuck"),
    );
    agrees(&lus_testkit::program!(
        "the_size_of_a_type_that_is_not_closed_is_stuck_2"
    ));
}

/// A closed type of several constructors is laid out where a field's type is
/// a call stuck on a field before it: the `match` it unfolds to waits on that
/// field and names no other variable, so whether the constructor is built is
/// the same at every value (`lang.md` 2.10). `Gate(mode)` is `ghost` by the sort
/// `Gate` declares (`lang.md` 1.3), so `One` is its `u64`, under a tag.
#[test]
fn a_field_stuck_on_a_field_before_it_leaves_the_size_known() {
    agrees(&lus_testkit::program!(
        "a_field_stuck_on_a_field_before_it_leaves_the_size_known"
    ));
}

/// A program that every pass accepts and the kernel accepts too. Nothing of
/// it is kept as a snapshot.
fn agrees(text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "what the kernel says");
    out
}

/// A name bound to what a conversion of a literal gives is that number
/// (`lang.md` 2.7): `wide` is `3`, so the sum owes `NaturalLess(43, power_of_two(64))` with
/// no unknown, and the kernel reads the problem the certificate was found
/// for (`lang.md` 3.1). The conversion and the sum are closed, so each
/// writes `constant` (2.15).
#[test]
fn a_name_bound_to_a_conversion_of_a_literal_is_the_number() {
    agrees(&lus_testkit::program!(
        "a_name_bound_to_a_conversion_of_a_literal_is_the_number"
    ));
}

/// The same after a byte move: the fields of the copy are read back as the
/// numbers the source held, each is converted, and the sums over them owe
/// facts with no unknown on either side.
#[test]
fn sums_over_conversions_of_fields_moved_as_bytes_have_no_unknown() {
    agrees(&lus_testkit::program!(
        "sums_over_conversions_of_fields_moved_as_bytes_have_no_unknown"
    ));
}

/// The one conversion and no sum: the exit status is the converted field.
#[test]
fn a_conversion_of_a_field_moved_as_bytes_is_the_number() {
    agrees(&lus_testkit::program!(
        "a_conversion_of_a_field_moved_as_bytes_is_the_number"
    ));
}

// ---- an empty cell below part 1 -------------------------------------------------

/// An empty cell and its bytes spell one state two ways: `.Uninitialized`, and
/// `[.Uninitialized; size(T)]`. At `T = Array(Byte, n)` the two are one cell at one
/// type, so half of the access taken through the move and the other half
/// kept would agree on two contents. An empty cell below part 1 is neither
/// read nor written, so the move asks part 1 (`lang.md` 2.10): the error is
/// the one a write gives.
#[test]
fn empty_bytes_below_part_1_are_no_empty_cell() {
    let out = fails(
        "empty_bytes_below_part_1_are_no_empty_cell",
        "LUS4019",
        &lus_testkit::program!("empty_bytes_below_part_1_are_no_empty_cell"),
    );
    assert!(out.text.contains("below part 1"), "{}", out.text);
}

#[test]
fn an_empty_cell_below_part_1_is_not_its_bytes() {
    let out = fails(
        "an_empty_cell_below_part_1_is_not_its_bytes",
        "LUS4019",
        &lus_testkit::program!("an_empty_cell_below_part_1_is_not_its_bytes"),
    );
    assert!(out.text.contains("below part 1"), "{}", out.text);
}

/// A content that is not known to be full is taken as its bytes at part 1
/// only: it may be empty.
#[test]
fn a_content_not_known_to_be_full_below_part_1_is_not_its_bytes() {
    fails(
        "a_content_not_known_to_be_full_below_part_1_is_not_its_bytes",
        "LUS4019",
        &lus_testkit::program!("a_content_not_known_to_be_full_below_part_1_is_not_its_bytes"),
    );
}

/// A cell that holds a value is its bytes at any part, and the bytes of a
/// value are the cell again at that part.
#[test]
fn a_full_cell_is_its_bytes_at_any_part() {
    passes(
        "a_full_cell_is_its_bytes_at_any_part",
        &lus_testkit::program!("a_full_cell_is_its_bytes_at_any_part"),
        &[],
    );
}

/// An empty cell at part 1 is its bytes, and empty bytes at part 1 are the
/// cell.
#[test]
fn an_empty_cell_at_part_1_is_its_bytes_and_back() {
    passes(
        "an_empty_cell_at_part_1_is_its_bytes_and_back",
        &lus_testkit::program!("an_empty_cell_at_part_1_is_its_bytes_and_back"),
        &[],
    );
}

/// A cell of an array type inside a value may be empty too, and so may a
/// cell of an array: below part 1 the cell is its bytes only where the
/// value it holds is full all the way down (`lang.md` 4.6). A type that is
/// not known may hold an array.
#[test]
fn a_cell_not_known_full_all_the_way_down_below_part_1_is_not_its_bytes() {
    let out = fails(
        "an_array_of_arrays_below_part_1_is_not_its_bytes",
        "LUS4019",
        &lus_testkit::program!(
            "a_cell_not_known_full_all_the_way_down_below_part_1_is_not_its_bytes"
        ),
    );
    assert!(out.text.contains("full all the way down"), "{}", out.text);
    let out = run(&lus_testkit::program!(
        "a_cell_not_known_full_all_the_way_down_below_part_1_is_not_its_bytes_2"
    ));
    assert_eq!(out.codes, vec!["LUS4019".to_string()], "{}", out.text);
    let out = run(&lus_testkit::program!(
        "a_cell_not_known_full_all_the_way_down_below_part_1_is_not_its_bytes_3"
    ));
    assert_eq!(out.codes, vec!["LUS4019".to_string()], "{}", out.text);
}

/// An array whose cells are full is its bytes at any part, and any array is
/// at part 1.
#[test]
fn an_array_of_cells_is_its_bytes_at_any_part() {
    passes(
        "an_array_of_cells_is_its_bytes_at_any_part",
        &lus_testkit::program!("an_array_of_cells_is_its_bytes_at_any_part"),
        &[],
    );
}

/// A piece of an address is byte `k` of its number (`lang.md` 3.5): the law
/// `value_piece` says which number, and `freeze_bytes` leaves the byte that
/// is that number where it was given the piece.
#[test]
fn a_frozen_piece_of_an_address_is_that_byte_of_its_number() {
    passes(
        "a_frozen_piece_of_an_address_is_that_byte_of_its_number",
        &lus_testkit::program!("a_frozen_piece_of_an_address_is_that_byte_of_its_number"),
        &[],
    );
}

/// Byte 0 of an address is not its byte 1.
#[test]
fn a_piece_is_not_another_byte_of_the_number() {
    fails(
        "a_piece_is_not_another_byte_of_the_number",
        "LUS2001",
        &lus_testkit::program!("a_piece_is_not_another_byte_of_the_number"),
    );
}
