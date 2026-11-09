//! `Valid` (`lang.md` 3.5), from source: a hole of type `Valid(T, bytes)`
//! is decided by looking at `T`, then at the bytes. Each rule is accepted
//! on bytes that are a value of the type, and refused with LUS3005 on
//! bytes that are not, with the byte that no rule reads or the field that
//! is not made from bytes.
//!
//! The library is the one of `std/` at the root of the repository.

use crate::std_lib;
use std_lib::run;

/// The program's `proof`, whose result holds `Valid(T, list)` proved by a
/// hole, is accepted: the hole is decided, and the kernel reads the same
/// rule and agrees.
fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// As `accepted`, where `proof` is a function the program runs. Its
/// parameters are in the program's hand, so each address among them is
/// bounded (`lang.md` 2.10).
fn held(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The hole of `proof` fails with LUS3005, and the error holds each of
/// `said`.
fn refused(text: &str, said: &[&str]) {
    let out = run(text);
    assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
    for one in said {
        assert!(out.text.contains(one), "`{one}` in\n{}", out.text);
    }
}

// ---- an integer type ----------------------------------------------------------

#[test]
fn bytes_that_are_numbers_are_an_integer() {
    accepted(&lus_testkit::program!(
        "bytes_that_are_numbers_are_an_integer"
    ));
}

/// A byte of an integer is a number. A byte that is full but may be a
/// piece of an address is no number, and the pieces of an address are no
/// integer: the address has a reach and a provenance that the number has
/// not (`lang.md` 3.5).
#[test]
fn a_piece_of_an_address_is_no_byte_of_an_integer() {
    refused(
        &lus_testkit::program!("a_piece_of_an_address_is_no_byte_of_an_integer"),
        &["byte 1 is not known to be a number"],
    );
    refused(
        &lus_testkit::program!("a_piece_of_an_address_is_no_byte_of_an_integer_2"),
        &["byte 0 is a piece of an address"],
    );
    refused(
        &lus_testkit::program!("a_piece_of_an_address_is_no_byte_of_an_integer_3"),
        &["byte 0 is a piece of an address"],
    );
    refused(
        &lus_testkit::program!("a_piece_of_an_address_is_no_byte_of_an_integer_4"),
        &["byte 8 is a piece of an address"],
    );
    refused(
        &lus_testkit::program!("a_piece_of_an_address_is_no_byte_of_an_integer_5"),
        &["byte 0 is a piece of an address"],
    );
    refused(
        &lus_testkit::program!("a_piece_of_an_address_is_no_byte_of_an_integer_6"),
        &["byte 0 is not known to be a number"],
    );
}

/// A list of numbers of a length that is no number is full at every byte,
/// and a fact in scope says how many they are.
#[test]
fn numbers_are_an_integer() {
    accepted(&lus_testkit::program!("numbers_are_an_integer"));
}

/// At an array the numbers are read by `array_of_plain_is_plain` of the proof at the
/// element, under the two binders of `Plain`: no cell is written out.
#[test]
fn numbers_are_an_array_by_the_proof_at_its_element() {
    let out = run(&lus_testkit::program!(
        "numbers_are_an_array_by_the_proof_at_its_element"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    assert!(
        out.dump.contains("array_of_plain_is_plain(u16, 3, "),
        "{}",
        out.dump
    );
    assert_eq!(
        out.dump.matches("numbers_at_read_as_integer(").count(),
        1,
        "{}",
        out.dump
    );
}

/// The length of the numbers is owed at an array as at any type.
#[test]
fn numbers_of_another_length_are_no_array() {
    refused(
        &lus_testkit::program!("numbers_of_another_length_are_no_array"),
        &["these bytes are not known to be as many as `Array(u16, 3)` has"],
    );
}

/// An empty array of cells of no size is written out: it has no cell.
#[test]
fn numbers_are_an_empty_array_of_cells_of_no_size() {
    accepted(&lus_testkit::program!(
        "numbers_are_an_empty_array_of_cells_of_no_size"
    ));
}

/// The hole owes `Equal(length(bytes), size(T))` first (`lang.md` 3.5, "The
/// length"), and nothing in scope says how many the numbers are.
#[test]
fn numbers_of_no_known_length_are_no_integer() {
    refused(
        &lus_testkit::program!("numbers_of_no_known_length_are_no_integer"),
        &[
            "these bytes are not known to be as many as `u64` has",
            "length(bytes.numbers(values))",
        ],
    );
}

/// A length that a fact in scope says is another fails there too.
#[test]
fn numbers_of_another_length_are_no_integer() {
    refused(
        &lus_testkit::program!("numbers_of_another_length_are_no_integer"),
        &["these bytes are not known to be as many as `u64` has"],
    );
}

/// The fact may be one a statement of the body gives.
#[test]
fn the_length_is_read_from_a_fact_of_a_statement() {
    let out = run(&lus_testkit::program!(
        "the_length_is_read_from_a_fact_of_a_statement"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The bytes written before a part of no known length have a place, the
/// numbers of a list after them are read in order, and the lengths add up.
#[test]
fn bytes_before_a_part_of_no_known_length_are_read_at_their_place() {
    held(&lus_testkit::program!(
        "bytes_before_a_part_of_no_known_length_are_read_at_their_place"
    ));
    // The numbers after a part of no known length have no place, so no
    // integer is made of them, though every byte is a number.
    refused(
        &lus_testkit::program!("bytes_before_a_part_of_no_known_length_are_read_at_their_place_2"),
        &["no value of it is read from them"],
    );
    refused(
        &lus_testkit::program!("bytes_before_a_part_of_no_known_length_are_read_at_their_place_3"),
        &[
            "the length of `bytes.numbers(values)` is no number",
            "in the field `next`",
        ],
    );
}

#[test]
fn an_empty_byte_is_no_byte_of_an_integer() {
    refused(
        &lus_testkit::program!("an_empty_byte_is_no_byte_of_an_integer"),
        &[
            "byte 1 is `.Uninitialized`",
            "at an integer type every byte is full",
            "byte: 1",
        ],
    );
}

#[test]
fn bytes_that_nothing_says_are_full_are_no_integer() {
    refused(
        &lus_testkit::program!("bytes_that_nothing_says_are_full_are_no_integer"),
        &["`cells` is not known to be full"],
    );
}

#[test]
fn fewer_bytes_than_the_type_has_are_no_value() {
    refused(
        &lus_testkit::program!("fewer_bytes_than_the_type_has_are_no_value"),
        &[
            "they are 1 byte, and the type has 2 bytes",
            "byte 1 is missing",
        ],
    );
}

#[test]
fn more_bytes_than_the_type_has_are_no_value() {
    refused(
        &lus_testkit::program!("more_bytes_than_the_type_has_are_no_value"),
        &["the type has 2 bytes, and no rule reads byte 2", "byte: 2"],
    );
}

// ---- `Byte` -------------------------------------------------------------------

#[test]
fn a_full_byte_is_a_byte() {
    accepted(&lus_testkit::program!("a_full_byte_is_a_byte"));
}

#[test]
fn an_empty_byte_is_no_byte() {
    refused(
        &lus_testkit::program!("an_empty_byte_is_no_byte"),
        &["byte 0 is `.Uninitialized`", "at `Byte` the byte is full"],
    );
}

// ---- `Unaligned(T)` -----------------------------------------------------------

#[test]
fn bytes_are_read_at_the_type_under_unaligned() {
    accepted(&lus_testkit::program!(
        "bytes_are_read_at_the_type_under_unaligned"
    ));
}

#[test]
fn an_empty_byte_is_no_byte_of_an_unaligned_integer() {
    refused(
        &lus_testkit::program!("an_empty_byte_is_no_byte_of_an_unaligned_integer"),
        &["byte 3 is `.Uninitialized`"],
    );
}

/// `Unaligned(T)` is `T` at alignment 1, so no padding stands before it.
#[test]
fn an_unaligned_field_has_no_padding_before_it() {
    accepted(&lus_testkit::program!(
        "an_unaligned_field_has_no_padding_before_it"
    ));
}

// ---- `Array(T, n)` ------------------------------------------------------------

#[test]
fn the_bytes_of_each_element_are_read_at_its_type() {
    accepted(&lus_testkit::program!(
        "the_bytes_of_each_element_are_read_at_its_type"
    ));
}

#[test]
fn an_empty_byte_in_an_element_is_no_array() {
    refused(
        &lus_testkit::program!("an_empty_byte_in_an_element_is_no_array"),
        &["byte 2 is `.Uninitialized`", "byte: 2"],
    );
}

/// The padding of each element is free.
#[test]
fn the_padding_of_an_element_is_free() {
    accepted(&lus_testkit::program!("the_padding_of_an_element_is_free"));
}

#[test]
fn an_array_of_a_length_that_is_no_number_is_not_decided() {
    refused(
        &lus_testkit::program!("an_array_of_a_length_that_is_no_number_is_not_decided"),
        &["the layout of `Array(u8, n)` is not known"],
    );
}

// ---- a tuple type and a `type` with one constructor ---------------------------

#[test]
fn the_bytes_of_padding_are_free_in_a_tuple() {
    accepted(&lus_testkit::program!(
        "the_bytes_of_padding_are_free_in_a_tuple"
    ));
}

#[test]
fn an_empty_byte_in_a_field_is_no_tuple() {
    refused(
        &lus_testkit::program!("an_empty_byte_in_a_field_is_no_tuple"),
        &[
            "byte 3 is `.Uninitialized`, in the field `high`",
            "byte: 3",
            "field: high",
        ],
    );
}

#[test]
fn the_bytes_of_padding_are_free_in_a_type_with_one_constructor() {
    accepted(&lus_testkit::program!(
        "the_bytes_of_padding_are_free_in_a_type_with_one_constructor"
    ));
}

/// The size is rounded up to the largest alignment: the padding at the end
/// is bytes of the type, and free.
#[test]
fn the_padding_at_the_end_is_bytes_of_the_type() {
    accepted(&lus_testkit::program!(
        "the_padding_at_the_end_is_bytes_of_the_type"
    ));
    refused(
        &lus_testkit::program!("the_padding_at_the_end_is_bytes_of_the_type_2"),
        &["they are 5 bytes, and the type has 8 bytes"],
    );
}

#[test]
fn an_empty_byte_in_a_field_is_no_value_of_the_type() {
    refused(
        &lus_testkit::program!("an_empty_byte_in_a_field_is_no_value_of_the_type"),
        &[
            "byte 4 is `.Uninitialized`, in the field `high`",
            "field: high",
        ],
    );
}

/// A field inside a field is named by its path.
#[test]
fn a_field_of_a_field_is_named_by_its_path() {
    refused(
        &lus_testkit::program!("a_field_of_a_field_is_named_by_its_path"),
        &["in the field `rest.high`", "field: rest.high"],
    );
}

/// A proof is not made from bytes.
#[test]
fn a_type_with_an_erased_field_is_no_type_of_bytes() {
    refused(
        &lus_testkit::program!("a_type_with_an_erased_field_is_no_type_of_bytes"),
        &["the field `small` is erased", "field: small"],
    );
    refused(
        &lus_testkit::program!("a_type_with_an_erased_field_is_no_type_of_bytes_2"),
        &["the field `hidden` is erased", "field: hidden"],
    );
}

/// Not even the bytes of a value of the type are.
#[test]
fn the_bytes_of_a_value_with_an_erased_field_are_not_valid() {
    refused(
        &lus_testkit::program!("the_bytes_of_a_value_with_an_erased_field_are_not_valid"),
        &["the field `small` is erased"],
    );
}

/// A token is not made from bytes.
#[test]
fn a_type_with_a_tracked_field_is_no_type_of_bytes() {
    refused(
        &lus_testkit::program!("a_type_with_a_tracked_field_is_no_type_of_bytes"),
        &["the field `access` is tracked", "field: access"],
    );
}

/// An empty byte may stand at the padding, but where it stands is not known
/// when the length of a part before it is no number.
#[test]
fn an_empty_byte_with_no_place_is_not_decided() {
    refused(
        &lus_testkit::program!("an_empty_byte_with_no_place_is_not_decided"),
        &["the length of `bytes.numbers(values)` is no number"],
    );
}

// ---- a `type` with a tag ------------------------------------------------------

/// `Shape` is 12 bytes: the last constructor is 2, so the tag is one byte,
/// and the fields of each constructor start at byte 4, the first offset
/// after it that the alignment of `Box` divides (`lang.md` 5). The tag
/// names the constructor whose fields are read.
#[test]
fn the_tag_of_each_constructor_chooses_its_fields() {
    accepted(&lus_testkit::program!(
        "the_tag_of_each_constructor_chooses_its_fields"
    ));
    accepted(&lus_testkit::program!(
        "the_tag_of_each_constructor_chooses_its_fields_2"
    ));
    accepted(&lus_testkit::program!(
        "the_tag_of_each_constructor_chooses_its_fields_3"
    ));
}

#[test]
fn an_empty_byte_in_a_field_of_the_constructor_is_no_value() {
    refused(
        &lus_testkit::program!("an_empty_byte_in_a_field_of_the_constructor_is_no_value"),
        &[
            "byte 4 is `.Uninitialized`, in the field `length`",
            "field: length",
        ],
    );
    refused(
        &lus_testkit::program!("an_empty_byte_in_a_field_of_the_constructor_is_no_value_2"),
        &["byte 8 is `.Uninitialized`, in the field `height`"],
    );
}

/// What the largest constructor has past a smaller one is free, and so are
/// the padding after the tag and the padding of the constructor.
#[test]
fn the_bytes_past_a_smaller_constructor_are_free() {
    accepted(&lus_testkit::program!(
        "the_bytes_past_a_smaller_constructor_are_free"
    ));
    accepted(&lus_testkit::program!(
        "the_bytes_past_a_smaller_constructor_are_free_2"
    ));
    accepted(&lus_testkit::program!(
        "the_bytes_past_a_smaller_constructor_are_free_3"
    ));
    refused(
        &lus_testkit::program!("the_bytes_past_a_smaller_constructor_are_free_4"),
        &["they are 4 bytes, and the type has 12 bytes"],
    );
}

#[test]
fn a_number_no_constructor_has_is_no_tag() {
    refused(
        &lus_testkit::program!("a_number_no_constructor_has_is_no_tag"),
        &["the tag at byte 0 is 3", "the type has 3 constructors"],
    );
    // The byte order is that of the target: the lowest byte first. A tag of
    // eight bytes, which `#[tagged(u64)]` asks, shows it (`lang.md` 5).
    let out = run(&lus_testkit::program!(
        "a_number_no_constructor_has_is_no_tag_2"
    ));
    assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
    assert!(
        out.text.contains("the tag at byte 0 is 72057594037927936"),
        "{}",
        out.text
    );
}

/// Bytes that are full and whose numbers are not known choose no
/// constructor.
#[test]
fn the_tag_is_read_from_closed_numbers() {
    refused(
        &lus_testkit::program!("the_tag_is_read_from_closed_numbers"),
        &["byte 0 is not known to be a number", "byte: 0"],
    );
    refused(
        &lus_testkit::program!("the_tag_is_read_from_closed_numbers_2"),
        &["byte 0 is not known to be a number"],
    );
    refused(
        &lus_testkit::program!("the_tag_is_read_from_closed_numbers_3"),
        &["the length of `bytes.numbers(values)` is no number"],
    );
    refused(
        &lus_testkit::program!("the_tag_is_read_from_closed_numbers_4"),
        &["byte 0 is a piece of an address"],
    );
    refused(
        &lus_testkit::program!("the_tag_is_read_from_closed_numbers_5"),
        &["byte 0 is `.Uninitialized`"],
    );
}

/// A type with a tag in a field, in an element and under `Unaligned`.
/// `Shape` is aligned to 4, so in a field after a `u8` it starts at byte 4.
#[test]
fn a_type_with_a_tag_is_read_where_it_stands() {
    accepted(&lus_testkit::program!(
        "a_type_with_a_tag_is_read_where_it_stands"
    ));
    accepted(&lus_testkit::program!(
        "a_type_with_a_tag_is_read_where_it_stands_2"
    ));
    // `Option(u64)` is a tag of one byte and the `u64` at 8, 16 bytes,
    // whatever its alignment.
    accepted(&lus_testkit::program!(
        "a_type_with_a_tag_is_read_where_it_stands_3"
    ));
    refused(
        &lus_testkit::program!("a_type_with_a_tag_is_read_where_it_stands_4"),
        &["byte 8 is `.Uninitialized`, in the field `shape.length`"],
    );
}

/// No bytes give a proof, and the bytes of a value of a type that keeps
/// one anywhere do not fix the value: no bytes are a value of it, whatever
/// constructor they choose (`lang.md` 3.5). `Checked` is one byte: `small`
/// leaves `n` the values `0 ..= 9`, and `.Not` is 255, just below them.
#[test]
fn a_type_with_an_erased_field_is_made_from_no_bytes() {
    refused(
        &lus_testkit::program!("a_type_with_an_erased_field_is_made_from_no_bytes"),
        &["the field `small` is erased"],
    );
    refused(
        &lus_testkit::program!("a_type_with_an_erased_field_is_made_from_no_bytes_2"),
        &["the field `small` is erased"],
    );
    refused(
        &lus_testkit::program!("a_type_with_an_erased_field_is_made_from_no_bytes_3"),
        &["the field `small` is erased"],
    );
    refused(
        &lus_testkit::program!("a_type_with_an_erased_field_is_made_from_no_bytes_4"),
        &["the field `small` is erased"],
    );
}

// ---- the niche shape ----------------------------------------------------------

/// `Link` and `Option(Pointer(u8))` have the niche shape: the record of the
/// constructor that holds the address, one word (`lang.md` 5). Any value of
/// the word but the one taken is that constructor, and is read as an
/// address. Bytes that are full and whose numbers are not known choose no
/// constructor (`lang.md` 3.5).
#[test]
fn a_type_of_the_niche_of_an_address_is_the_pieces_of_one_address() {
    held(&lus_testkit::program!(
        "a_type_of_the_niche_of_an_address_is_the_pieces_of_one_address"
    ));
    held(&lus_testkit::program!(
        "a_type_of_the_niche_of_an_address_is_the_pieces_of_one_address_2"
    ));
    refused(
        &lus_testkit::program!("a_type_of_the_niche_of_an_address_is_the_pieces_of_one_address_3"),
        &["byte 0 is not piece 0 of an address"],
    );
    refused(
        &lus_testkit::program!("a_type_of_the_niche_of_an_address_is_the_pieces_of_one_address_4"),
        &["byte 0 is not known to be a number"],
    );
}

/// The niche of an address is `1 ..= 2^64 - 1`, so the one constructor
/// that holds no address is the value just below it: eight zeros. Any other
/// number is the address, and a number is no address.
#[test]
fn the_constructor_the_niche_of_an_address_takes_is_eight_zeros() {
    accepted(&lus_testkit::program!(
        "the_constructor_the_niche_of_an_address_takes_is_eight_zeros"
    ));
    accepted(&lus_testkit::program!(
        "the_constructor_the_niche_of_an_address_takes_is_eight_zeros_2"
    ));
    refused(
        &lus_testkit::program!("the_constructor_the_niche_of_an_address_takes_is_eight_zeros_3"),
        &["byte 0 is a number, and a number is no address, in the field `at`"],
    );
    refused(
        &lus_testkit::program!("the_constructor_the_niche_of_an_address_takes_is_eight_zeros_4"),
        &["byte 0 is a number, and a number is no address"],
    );
    refused(
        &lus_testkit::program!("the_constructor_the_niche_of_an_address_takes_is_eight_zeros_5"),
        &["the type has 8 bytes"],
    );
}

/// The niche of `Shape` is its tag, `0 ..= 2`, so `Option(Shape)` is a
/// `Shape` with `.None` at 255, just below 0 as the tag wraps. Any other
/// value of the tag is `.Some`, and is read as the tag of a `Shape`
/// (`lang.md` 5).
#[test]
fn the_constructor_the_niche_of_a_tag_takes_is_below_it() {
    accepted(&lus_testkit::program!(
        "the_constructor_the_niche_of_a_tag_takes_is_below_it"
    ));
    accepted(&lus_testkit::program!(
        "the_constructor_the_niche_of_a_tag_takes_is_below_it_2"
    ));
    accepted(&lus_testkit::program!(
        "the_constructor_the_niche_of_a_tag_takes_is_below_it_3"
    ));
    refused(
        &lus_testkit::program!("the_constructor_the_niche_of_a_tag_takes_is_below_it_4"),
        &["the tag at byte 0 is 254", "the type has 3 constructors"],
    );
}

// ---- `Pointer(T)` -----------------------------------------------------------------

#[test]
fn the_eight_pieces_of_one_address_in_order_are_an_address() {
    held(&lus_testkit::program!(
        "the_eight_pieces_of_one_address_in_order_are_an_address"
    ));
}

/// An address that is not in the program's hand has no bound of its own:
/// the bound is a goal of 3.1, and facts in scope prove it.
#[test]
fn an_address_not_in_hand_owes_its_bound() {
    refused(
        &lus_testkit::program!("an_address_not_in_hand_owes_its_bound"),
        &["nothing says that it is not null"],
    );
    accepted(&lus_testkit::program!(
        "an_address_not_in_hand_owes_its_bound_2"
    ));
}

#[test]
fn pieces_out_of_order_are_no_address() {
    refused(
        &lus_testkit::program!("pieces_out_of_order_are_no_address"),
        &["byte 0 is not piece 0 of an address", "byte: 0"],
    );
}

#[test]
fn pieces_of_two_addresses_are_no_address() {
    refused(
        &lus_testkit::program!("pieces_of_two_addresses_are_no_address"),
        &[
            "byte 5 is not piece 5 of the address of the pieces before it",
            "byte: 5",
        ],
    );
}

/// No list of numbers is an address.
#[test]
fn a_number_is_no_address() {
    refused(
        &lus_testkit::program!("a_number_is_no_address"),
        &[
            "byte 0 is a number, and a number is no address",
            "the eight pieces of one address, in order",
        ],
    );
}

// ---- the bound of an address --------------------------------------------------

/// A `Pointer(T)` says that a cell of `T` at its number ends below `2^64`
/// (`lang.md` 2.10). Read from the pieces of the address of a `U`, it does
/// where `T` is `U`, and where `T` is no larger than `U`, by computation.
#[test]
fn an_address_read_at_a_type_no_larger_keeps_its_bound() {
    held(&lus_testkit::program!(
        "an_address_read_at_a_type_no_larger_keeps_its_bound"
    ));
    held(&lus_testkit::program!(
        "an_address_read_at_a_type_no_larger_keeps_its_bound_2"
    ));
    held(&lus_testkit::program!(
        "an_address_read_at_a_type_no_larger_keeps_its_bound_3"
    ));
    held(&lus_testkit::program!(
        "an_address_read_at_a_type_no_larger_keeps_its_bound_4"
    ));
    held(&lus_testkit::program!(
        "an_address_read_at_a_type_no_larger_keeps_its_bound_5"
    ));
}

/// At a larger type the bound is a goal of 3.1, and nothing says that the
/// address is not the last one a `u8` has: a field of the cell read there
/// would be at the number zero.
#[test]
fn an_address_read_at_a_larger_type_owes_its_bound() {
    let said = [
        "byte 0 is the first piece of `at`, the address of a `u8`",
        "a cell of `u64` ends below `2^64`",
        "counterexample",
    ];
    refused(
        &lus_testkit::program!("an_address_read_at_a_larger_type_owes_its_bound"),
        &said,
    );
    refused(
        &lus_testkit::program!("an_address_read_at_a_larger_type_owes_its_bound_2"),
        &["a cell of `u64` ends below `2^64`"],
    );
    refused(
        &lus_testkit::program!("an_address_read_at_a_larger_type_owes_its_bound_3"),
        &["a cell of `u64` ends below `2^64`"],
    );
    refused(
        &lus_testkit::program!("an_address_read_at_a_larger_type_owes_its_bound_4"),
        &["a cell of `u64` ends below `2^64`"],
    );
    refused(
        &lus_testkit::program!("an_address_read_at_a_larger_type_owes_its_bound_5"),
        &[
            "byte 8 is the first piece of `at`",
            "in the field `next`",
            "field: next",
        ],
    );
    refused(
        &lus_testkit::program!("an_address_read_at_a_larger_type_owes_its_bound_6"),
        &["a cell of `T` ends below `2^64`"],
    );
}

/// A fact in scope that states the bound proves it, and the kernel proves
/// it again under the same fact. An address in hand keeps its own low
/// bound at a larger type.
#[test]
fn the_bound_of_an_address_is_read_from_a_fact() {
    held(&lus_testkit::program!(
        "the_bound_of_an_address_is_read_from_a_fact"
    ));
    held(&lus_testkit::program!(
        "the_bound_of_an_address_is_read_from_a_fact_2"
    ));
    held(&lus_testkit::program!(
        "the_bound_of_an_address_is_read_from_a_fact_3"
    ));
    refused(
        &lus_testkit::program!("the_bound_of_an_address_is_read_from_a_fact_4"),
        &["a cell of `u64` ends below `2^64`"],
    );
}

// ---- the bytes of an array ------------------------------------------------------

/// An array is the list of the contents of its cells (`lang.md` 2.10), so
/// the bytes of one that is not written out are not known to be full: a
/// caller may give `[.Uninitialized; 4]`, and four bytes nothing defined are no
/// `u32`.
#[test]
fn the_bytes_of_an_array_that_is_not_written_are_not_known_to_be_full() {
    let out = run(&lus_testkit::program!(
        "the_bytes_of_an_array_that_is_not_written_are_not_known_to_be_full"
    ));
    assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
    assert!(
        out.text
            .contains("`bytes.to_bytes(cells)` is not known to be full"),
        "{}",
        out.text
    );
    refused(
        &lus_testkit::program!(
            "the_bytes_of_an_array_that_is_not_written_are_not_known_to_be_full_2"
        ),
        &["byte 0 is `.Uninitialized`"],
    );
    refused(
        &lus_testkit::program!(
            "the_bytes_of_an_array_that_is_not_written_are_not_known_to_be_full_3"
        ),
        &["byte 2 is `.Uninitialized`"],
    );
    // In a field of a record, and under another array.
    refused(
        &lus_testkit::program!(
            "the_bytes_of_an_array_that_is_not_written_are_not_known_to_be_full_4"
        ),
        &["is not known to be full"],
    );
    refused(
        &lus_testkit::program!(
            "the_bytes_of_an_array_that_is_not_written_are_not_known_to_be_full_5"
        ),
        &["is not known to be full"],
    );
}

/// The cells that are written `.Initialized` are the bytes of their values.
#[test]
fn the_bytes_of_an_array_whose_cells_are_full_are_full() {
    accepted(&lus_testkit::program!(
        "the_bytes_of_an_array_whose_cells_are_full_are_full"
    ));
    // The cells of a list of values are not read one by one: the bytes of
    // their values are not known to be numbers. `numbers` of the list are.
    refused(
        &lus_testkit::program!("the_bytes_of_an_array_whose_cells_are_full_are_full_2"),
        &["byte 0 is not known to be a number"],
    );
    held(&lus_testkit::program!(
        "the_bytes_of_an_array_whose_cells_are_full_are_full_3"
    ));
    // At its own type an array in hand is its bytes.
    held(&lus_testkit::program!(
        "the_bytes_of_an_array_whose_cells_are_full_are_full_4"
    ));
}

/// `contents` of a list is full, but where more of the array follows it,
/// nothing says how many cells it gives: no cell after it has a place, and
/// nothing is known of them. Here the last cell is `.Uninitialized`.
#[test]
fn the_cells_after_contents_in_the_first_part_of_an_array_are_not_known() {
    refused(
        &lus_testkit::program!(
            "the_cells_after_contents_in_the_first_part_of_an_array_are_not_known"
        ),
        &["is not known to be full"],
    );
}

/// An address that a value holds in a field has no term that names it, so
/// it is read at a type no larger than the one it points to and at no
/// other.
#[test]
fn an_address_held_in_a_field_is_read_at_no_larger_type() {
    refused(
        &lus_testkit::program!("an_address_held_in_a_field_is_read_at_no_larger_type"),
        &[
            "byte 8 is the first piece of the address of a `u8`, in the field `link`",
            "no term names it",
        ],
    );
    held(&lus_testkit::program!(
        "an_address_held_in_a_field_is_read_at_no_larger_type_2"
    ));
}

#[test]
fn an_address_in_a_field_is_read_at_its_offset() {
    held(&lus_testkit::program!(
        "an_address_in_a_field_is_read_at_its_offset"
    ));
    refused(
        &lus_testkit::program!("an_address_in_a_field_is_read_at_its_offset_2"),
        &[
            "byte 8 is a number, and a number is no address, in the field `next`",
            "field: next",
        ],
    );
}

// ---- a function type and a type variable --------------------------------------

#[test]
fn no_bytes_are_a_function() {
    refused(
        &lus_testkit::program!("no_bytes_are_a_function"),
        &["no bytes are a code address"],
    );
    refused(
        &lus_testkit::program!("no_bytes_are_a_function_2"),
        &["the field `run` is a function", "field: run"],
    );
}

#[test]
fn a_type_variable_is_not_decided() {
    refused(
        &lus_testkit::program!("a_type_variable_is_not_decided"),
        &[
            "not known to be a value of `T`",
            "the layout of `T` is not known",
        ],
    );
}

// ---- `to_bytes` ---------------------------------------------------------------

/// The bytes of a value of a whole type are `Valid` at it, and read back
/// as it by `to_bytes_reads_back`, where the value is in hand. A type variable is
/// not known to be whole, and a value not in hand has no bound of its own.
#[test]
fn the_bytes_of_a_value_are_valid_at_its_type() {
    held(&lus_testkit::program!(
        "the_bytes_of_a_value_are_valid_at_its_type"
    ));
    held(&lus_testkit::program!(
        "the_bytes_of_a_value_are_valid_at_its_type_2"
    ));
    refused(
        &lus_testkit::program!("the_bytes_of_a_value_are_valid_at_its_type_3"),
        &["nothing proves `bytes.whole(layout(T)) == Yes`"],
    );
    refused(
        &lus_testkit::program!("the_bytes_of_a_value_are_valid_at_its_type_4"),
        &["nothing proves `bytes.Bounded(item)`"],
    );
}

/// At another type they are read byte by byte, by the layout of the type
/// of the value.
#[test]
fn the_bytes_of_a_value_are_read_at_another_type() {
    accepted(&lus_testkit::program!(
        "the_bytes_of_a_value_are_read_at_another_type"
    ));
    held(&lus_testkit::program!(
        "the_bytes_of_a_value_are_read_at_another_type_2"
    ));
}

/// The bytes of a field that is an address are the eight pieces of that
/// address: read at the same offset, they are an address again.
#[test]
fn an_address_in_a_field_of_a_value_keeps_its_pieces() {
    held(&lus_testkit::program!(
        "an_address_in_a_field_of_a_value_keeps_its_pieces"
    ));
    held(&lus_testkit::program!(
        "an_address_in_a_field_of_a_value_keeps_its_pieces_2"
    ));
}

/// The bytes of a number in a field are no address, and two halves of two
/// addresses are no address.
#[test]
fn the_bytes_of_a_field_that_is_no_address_are_no_address() {
    refused(
        &lus_testkit::program!("the_bytes_of_a_field_that_is_no_address_are_no_address"),
        &["byte 0 is a number, and a number is no address, in the field `link`"],
    );
    refused(
        &lus_testkit::program!("the_bytes_of_a_field_that_is_no_address_are_no_address_2"),
        &["byte 8 is not piece 0 of an address"],
    );
}

/// The padding of a value with an address in a field is `.Uninitialized`.
#[test]
fn the_padding_of_a_value_with_an_address_is_no_byte_of_an_integer() {
    refused(
        &lus_testkit::program!("the_padding_of_a_value_with_an_address_is_no_byte_of_an_integer"),
        &["byte 1 is `.Uninitialized`", "byte: 1"],
    );
}

/// The padding of the value is `.Uninitialized`, and no integer holds it.
#[test]
fn the_padding_of_a_value_is_no_byte_of_an_integer() {
    refused(
        &lus_testkit::program!("the_padding_of_a_value_is_no_byte_of_an_integer"),
        &["byte 1 is `.Uninitialized`", "byte: 1"],
    );
}

/// The bytes of a number are no address.
#[test]
fn the_bytes_of_a_number_are_no_address() {
    refused(
        &lus_testkit::program!("the_bytes_of_a_number_are_no_address"),
        &["byte 0 is a number, and a number is no address"],
    );
}

// ---- a fact in scope ----------------------------------------------------------

/// A fact in scope that is the goal is the proof, at a type the rules do
/// not decide.
#[test]
fn a_fact_in_scope_is_the_proof() {
    let out = run(&lus_testkit::program!("a_fact_in_scope_is_the_proof"));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A `_` for the proof of `from_bytes` in the content of a cell, in the
/// type of a parameter or of a result, is a binder in front, of the type
/// the place asks: `numbers` is a `match` on `values` that does not
/// compute, and the length is read from the fact before it. The kernel
/// reads the branch of `.Reflexivity` on the content as the checker does.
#[test]
fn a_hole_of_valid_in_the_content_of_a_cell_is_a_binder_in_front() {
    let out = run(&lus_testkit::program!(
        "a_hole_of_valid_in_the_content_of_a_cell_is_a_binder_in_front"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A cell a call filled with valid bytes, `from_bytes(valid)` at a type that
/// holds an array, is read whole (`lang.md` 3.5): the content is full by
/// `valid.filled`, which the checker writes as the proof of `Filled`, and
/// `from_bytes` in the content is taken at `Pair` and not at `Content(Pair)`
/// (2.10).
#[test]
fn a_cell_filled_with_valid_bytes_is_read_whole() {
    accepted(&lus_testkit::program!(
        "a_cell_filled_with_valid_bytes_is_read_whole"
    ));
}

// ---- A narrower cell ------------------------------------------------------------

/// `retype(U = u32, at)` of a cell of `u64` is the cell of `u32` over its
/// first four bytes (`lang.md` 2.10): the cell is taken as its bytes, the
/// first four are cut off and read as a `u32`, and the way back gives the
/// cell its value again.
#[test]
fn a_narrower_cell_is_read_through_the_first_bytes_of_its_cell() {
    accepted(&lus_testkit::program!(
        "a_narrower_cell_is_read_through_the_first_bytes_of_its_cell"
    ));
}

/// The same through any part of the access: `Kept` holds of bytes that are
/// the value's exactly.
#[test]
fn a_narrower_cell_is_read_at_any_part() {
    accepted(&lus_testkit::program!(
        "a_narrower_cell_is_read_at_any_part"
    ));
}

/// The moves are of `bytes.lus`: a program that does not bring it into
/// scope is told so (LUS4018).
#[test]
fn a_narrower_cell_asks_the_bytes_module() {
    let out = run(&lus_testkit::program!(
        "a_narrower_cell_asks_the_bytes_module"
    ));
    assert_eq!(out.codes, vec!["LUS4018".to_string()], "{}", out.text);
    assert!(out.text.contains("bytes = std.bytes"), "{}", out.text);
}

/// The first bytes of a `Pointer` are pieces of an address, no bytes of an
/// integer: `Valid` at `u32` fails (LUS3005), as CompCert gives `Vundef`.
#[test]
fn a_narrower_cell_of_an_address_is_no_integer() {
    let out = run(&lus_testkit::program!(
        "a_narrower_cell_of_an_address_is_no_integer"
    ));
    assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
}

// ---- `to_bytes` of a value whose type has a tag -------------------------------

/// Where the value computes to a constructor, the tag is the bytes of its
/// number and the fields are read by the layout of that constructor.
/// `Shape` is a tag of one byte and the fields from byte 4, 12 bytes.
#[test]
fn the_bytes_of_a_constructor_are_read_at_another_type() {
    accepted(&lus_testkit::program!(
        "the_bytes_of_a_constructor_are_read_at_another_type"
    ));
    // The number of `Line` is 1, which is `Error` of a `Result`, and its
    // `u8` is at byte 4 in both.
    accepted(&lus_testkit::program!(
        "the_bytes_of_a_constructor_are_read_at_another_type_2"
    ));
    accepted(&lus_testkit::program!(
        "the_bytes_of_a_constructor_are_read_at_another_type_3"
    ));
    // Every byte past the tag of a constructor with no field is `.Uninitialized`.
    refused(
        &lus_testkit::program!("the_bytes_of_a_constructor_are_read_at_another_type_4"),
        &["byte 4 is `.Uninitialized`, in the field `rest`"],
    );
    refused(
        &lus_testkit::program!("the_bytes_of_a_constructor_are_read_at_another_type_5"),
        &["byte 5 is `.Uninitialized`, in the field `width`"],
    );
    // The number of `Line` is 1, which is `Some` of an `Option`.
    refused(
        &lus_testkit::program!("the_bytes_of_a_constructor_are_read_at_another_type_6"),
        &["byte 5 is `.Uninitialized`, in the field `value"],
    );
}

/// Where it does not compute to one, no rule reads its bytes at another
/// type. At its own type they are a value.
#[test]
fn the_bytes_of_a_value_that_is_no_constructor_are_not_read() {
    held(&lus_testkit::program!(
        "the_bytes_of_a_value_that_is_no_constructor_are_not_read"
    ));
    refused(
        &lus_testkit::program!("the_bytes_of_a_value_that_is_no_constructor_are_not_read_2"),
        &["`item` computes to no constructor"],
    );
    refused(
        &lus_testkit::program!("the_bytes_of_a_value_that_is_no_constructor_are_not_read_3"),
        &["`item` computes to no constructor"],
    );
}

/// The bytes of a value of one word: its address or zeros. Where it
/// computes to neither constructor, they are read at its own type only.
#[test]
fn the_bytes_of_a_value_of_one_word_are_its_address_or_zero() {
    held(&lus_testkit::program!(
        "the_bytes_of_a_value_of_one_word_are_its_address_or_zero"
    ));
    accepted(&lus_testkit::program!(
        "the_bytes_of_a_value_of_one_word_are_its_address_or_zero_2"
    ));
    accepted(&lus_testkit::program!(
        "the_bytes_of_a_value_of_one_word_are_its_address_or_zero_3"
    ));
    held(&lus_testkit::program!(
        "the_bytes_of_a_value_of_one_word_are_its_address_or_zero_4"
    ));
    held(&lus_testkit::program!(
        "the_bytes_of_a_value_of_one_word_are_its_address_or_zero_5"
    ));
    refused(
        &lus_testkit::program!("the_bytes_of_a_value_of_one_word_are_its_address_or_zero_6"),
        &["byte 0 is a number, and a number is no address"],
    );
    refused(
        &lus_testkit::program!("the_bytes_of_a_value_of_one_word_are_its_address_or_zero_7"),
        &["byte 0 is not known to be a piece of an address"],
    );
}

/// A field that is erased or tracked has no bytes: the bytes of a value
/// that holds one are those of its other fields, at any type but its own.
#[test]
fn an_erased_field_of_a_value_has_no_bytes() {
    accepted(&lus_testkit::program!(
        "an_erased_field_of_a_value_has_no_bytes"
    ));
    accepted(&lus_testkit::program!(
        "an_erased_field_of_a_value_has_no_bytes_2"
    ));
    // `Checked` is the byte of `n` alone: `.Sure` is the constructor its
    // niche holds.
    accepted(&lus_testkit::program!(
        "an_erased_field_of_a_value_has_no_bytes_3"
    ));
}

// ---- `Kept` -------------------------------------------------------------------

/// Below part 1 a byte of an integer is a number, whether or not its value
/// is known (`lang.md` 3.5, `Kept`). A byte that nothing says is a number may
/// be a piece of an address, and is not.
#[test]
fn a_number_not_known_is_kept_below_part_one() {
    let out = run(&lus_testkit::program!(
        "a_number_not_known_is_kept_below_part_one"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    let out = run(&lus_testkit::program!(
        "a_number_not_known_is_kept_below_part_one_2"
    ));
    assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
}

/// A `replicate` of a count that is a number has a known length: the cells
/// after it have their place, and are read there.
#[test]
fn the_cells_after_a_replicate_in_the_first_part_of_an_array_are_read() {
    accepted(&lus_testkit::program!(
        "the_cells_after_a_replicate_in_the_first_part_of_an_array_are_read"
    ));
}

/// The move writes no byte: a `u64` cell made over the pieces of an address
/// keeps the pieces, and its bytes would be read as numbers after, by
/// `as_full_bytes`. So it is refused at part 1 too (`lang.md` 3.5, `Kept`).
#[test]
fn the_pieces_of_an_address_make_no_integer_cell_at_part_one() {
    let out = run(&lus_testkit::program!(
        "the_pieces_of_an_address_make_no_integer_cell_at_part_one"
    ));
    assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
    assert!(
        out.text.contains("`Valid` or `Kept` fails")
            && out.text.contains("byte 0 is a piece of an address"),
        "{}",
        out.text
    );
    // Over numbers the cell is made, at part 1 and below.
    let out = run(&lus_testkit::program!(
        "the_pieces_of_an_address_make_no_integer_cell_at_part_one_2"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// `[.Uninitialized]` and `[.Initialized([.Uninitialized])]` at `Array(Array(u8, 1), 1)` are one
/// byte `.Uninitialized`: the bytes of a value are that value where it is filled
/// only, at any part. Two halves of one access would otherwise make a cell
/// of each, and `agree` equate them.
#[test]
fn the_bytes_of_a_value_are_kept_as_it_where_it_is_filled() {
    for part in ["p", "1"] {
        let out = run(&lus_testkit::program!(&format!(
            "the_bytes_of_a_value_are_kept_as_it_where_it_is_filled_{part}"
        )));
        assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
    }
    let out = run(&lus_testkit::program!(
        "the_bytes_of_a_value_are_kept_as_it_where_it_is_filled"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}
