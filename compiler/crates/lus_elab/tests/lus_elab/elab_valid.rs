//! `Valid` (`lang.md` 3.5), from source: a hole of type `Valid(T, bytes)`
//! is decided by looking at `T`, then at the bytes. Each rule is accepted
//! on bytes that are a value of the type, and refused with LUS3005 on
//! bytes that are not, with the byte that no rule reads or the field that
//! is not made from bytes.
//!
//! The library is the one of `std/` at the root of the repository.

use crate::std_lib;
use std_lib::{Out, run_main};

/// The names of the library a test writes bare, and the types of the tests:
/// one with padding, one with a proof, one with a token, one with a tag,
/// one of the niche of an address, and one whose niche a proof in a
/// constructor gives.
const NAMES: &str = "\
(Pointer, Access) = std.memory;
memory = std.memory;
bytes = std.bytes;
(Valid, Unaligned) = std.bytes;
public Pair = type { public Pair(low: u8, high: u32), };
public Proved = type { public Proved(n: u64, small: natural(n) < 10), };
public Held = type (at: Pointer(u64)) { public Held(n: u64, access: Access(at, .Initialized(n))), };
public Shape = type { public Dot, public Line(length: u8), public Box(width: u32, height: u32), };
public Link = type { public Null, public At(at: Pointer(u64)), };
public Checked = type { public Sure(n: u8, small: natural(n) < 10), public Not, };
";

fn run(text: &str) -> Out {
    run_main(&format!("{NAMES}{text}"))
}

/// A definition whose result is `Valid(ty, list)`, proved by a hole.
fn hole(binders: &str, ty: &str, list: &str) -> String {
    format!("public proof = function ({binders}) -> Valid({ty}, {list}) {{ _ }};\n")
}

/// The hole is decided, and the kernel reads the same rule and agrees.
fn accepted(binders: &str, ty: &str, list: &str) {
    let out = run(&hole(binders, ty, list));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A function the program runs, whose result holds `Valid(ty, list)`
/// proved by a hole. Its parameters are in the program's hand, so each
/// address among them is bounded (`lang.md` 2.10).
fn held_hole(binders: &str, ty: &str, list: &str) -> String {
    format!(
        "public proof = function ({binders}) -> (n: u8, valid: Valid({ty}, {list})) {{ (n = 0) }};\n"
    )
}

/// As `accepted`, with the parameters in hand.
fn held(binders: &str, ty: &str, list: &str) {
    let out = run(&held_hole(binders, ty, list));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The hole fails with LUS3005, and the error holds each of `said`.
fn refused(binders: &str, ty: &str, list: &str, said: &[&str]) {
    let out = run(&hole(binders, ty, list));
    assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
    for one in said {
        assert!(out.text.contains(one), "`{one}` in\n{}", out.text);
    }
}

/// The eight pieces of the address `at`, with piece `first` at byte 0 and
/// piece `second` at byte 1.
fn pieces(first: u32, second: u32) -> String {
    let mut all = vec![first, second];
    all.extend(2..8);
    let all: Vec<String> = all
        .iter()
        .map(|k| format!(".Initialized(bytes.piece(at, {k}))"))
        .collect();
    format!("[{}]", all.join(", "))
}

// ---- an integer type ----------------------------------------------------------

#[test]
fn bytes_that_are_numbers_are_an_integer() {
    accepted(
        "a: u8, b: u8",
        "u16",
        "[.Initialized(bytes.number(n = a)), .Initialized(bytes.number(n = b))]",
    );
}

/// A byte of an integer is a number. A byte that is full but may be a
/// piece of an address is no number, and the pieces of an address are no
/// integer: the address has a reach and a provenance that the number has
/// not (`lang.md` 3.5).
#[test]
fn a_piece_of_an_address_is_no_byte_of_an_integer() {
    refused(
        "a: u8, b: Byte = _",
        "u16",
        "[.Initialized(bytes.number(n = a)), .Initialized(b)]",
        &["byte 1 is not known to be a number"],
    );
    refused(
        "at: Pointer(u64)",
        "u64",
        &pieces(0, 1),
        &["byte 0 is a piece of an address"],
    );
    refused(
        "item: Pointer(u8)",
        "u64",
        "bytes.to_bytes(item)",
        &["byte 0 is a piece of an address"],
    );
    refused(
        "item: (count: u64, next: Pointer(u64))",
        "Array(u64, 2)",
        "bytes.to_bytes(item)",
        &["byte 8 is a piece of an address"],
    );
    refused(
        "at: Pointer(u64)",
        "u64",
        "bytes.to_bytes(Link.At(at))",
        &["byte 0 is a piece of an address"],
    );
    refused(
        "item: Link",
        "u64",
        "bytes.to_bytes(item)",
        &["byte 0 is not known to be a number"],
    );
}

/// A list of numbers of a length that is no number is full at every byte,
/// and a fact in scope says how many they are.
#[test]
fn numbers_are_an_integer() {
    accepted(
        "values: List(u8), long: length(bytes.numbers(values)) == 8",
        "u64",
        "contents(bytes.numbers(values))",
    );
}

/// At an array the numbers are read by `array_of_plain_is_plain` of the proof at the
/// element, under the two binders of `Plain`: no cell is written out.
#[test]
fn numbers_are_an_array_by_the_proof_at_its_element() {
    let out = run(&hole(
        "values: List(u8), long: length(bytes.numbers(values)) == 6",
        "Array(u16, 3)",
        "contents(bytes.numbers(values))",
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
        "values: List(u8), long: length(bytes.numbers(values)) == 4",
        "Array(u16, 3)",
        "contents(bytes.numbers(values))",
        &["these bytes are not known to be as many as `Array(u16, 3)` has"],
    );
}

/// An empty array of cells of no size is written out: it has no cell.
#[test]
fn numbers_are_an_empty_array_of_cells_of_no_size() {
    accepted(
        "values: List(u8), long: length(bytes.numbers(values)) == 0",
        "Array(Array(u8, 0), 0)",
        "contents(bytes.numbers(values))",
    );
}

/// The hole owes `Equal(length(bytes), size(T))` first (`lang.md` 3.5, "The
/// length"), and nothing in scope says how many the numbers are.
#[test]
fn numbers_of_no_known_length_are_no_integer() {
    refused(
        "values: List(u8)",
        "u64",
        "contents(bytes.numbers(values))",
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
        "values: List(u8), long: length(bytes.numbers(values)) == 4",
        "u64",
        "contents(bytes.numbers(values))",
        &["these bytes are not known to be as many as `u64` has"],
    );
}

/// The fact may be one a statement of the body gives.
#[test]
fn the_length_is_read_from_a_fact_of_a_statement() {
    let out = run("public proof = function (values: List(u8), \
         known: function () -> length(bytes.numbers(values)) == 8)\n\
         \x20   -> Valid(u64, contents(bytes.numbers(values))) {\n\
         \x20   long = known();\n\
         \x20   _\n\
         };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The bytes written before a part of no known length have a place, the
/// numbers of a list after them are read in order, and the lengths add up.
#[test]
fn bytes_before_a_part_of_no_known_length_are_read_at_their_place() {
    let list = format!("append({}, contents(bytes.numbers(values)))", pieces(0, 1));
    held(
        "at: Pointer(u64), values: List(u8), long: length(bytes.numbers(values)) == 8",
        "(next: Pointer(u64), count: u64)",
        &list,
    );
    // The numbers after a part of no known length have no place, so no
    // integer is made of them, though every byte is a number.
    refused(
        "a: u8, n: Natural, values: List(u8), \
         long: n + length(bytes.numbers(values)) == 6",
        "(low: u16, high: u16, rest: u32)",
        "append([.Initialized(bytes.number(n = a)); 2], append([.Initialized(bytes.number(n = a)); n], contents(bytes.numbers(values))))",
        &["no value of it is read from them"],
    );
    refused(
        "a: u8, values: List(u8), long: length(bytes.numbers(values)) == 8",
        "(count: u64, next: Pointer(u64))",
        "append([.Initialized(bytes.number(n = a)); 8], contents(bytes.numbers(values)))",
        &[
            "the length of `bytes.numbers(values)` is no number",
            "in the field `next`",
        ],
    );
}

#[test]
fn an_empty_byte_is_no_byte_of_an_integer() {
    refused(
        "a: u8",
        "u16",
        "[.Initialized(bytes.number(n = a)), .Uninitialized]",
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
        "cells: List(Content(Byte)) = _, long: length(cells) == 2",
        "u16",
        "cells",
        &["`cells` is not known to be full"],
    );
}

#[test]
fn fewer_bytes_than_the_type_has_are_no_value() {
    refused(
        "a: u8",
        "u16",
        "[.Initialized(bytes.number(n = a))]",
        &[
            "they are 1 byte, and the type has 2 bytes",
            "byte 1 is missing",
        ],
    );
}

#[test]
fn more_bytes_than_the_type_has_are_no_value() {
    refused(
        "a: u8",
        "u16",
        "[.Initialized(bytes.number(n = a)); 3]",
        &["the type has 2 bytes, and no rule reads byte 2", "byte: 2"],
    );
}

// ---- `Byte` -------------------------------------------------------------------

#[test]
fn a_full_byte_is_a_byte() {
    accepted("a: u8", "Byte", "[.Initialized(bytes.number(n = a))]");
}

#[test]
fn an_empty_byte_is_no_byte() {
    refused(
        "",
        "Byte",
        "[.Uninitialized]",
        &["byte 0 is `.Uninitialized`", "at `Byte` the byte is full"],
    );
}

// ---- `Unaligned(T)` -----------------------------------------------------------

#[test]
fn bytes_are_read_at_the_type_under_unaligned() {
    accepted(
        "a: u8",
        "Unaligned(u32)",
        "[.Initialized(bytes.number(n = a)); 4]",
    );
}

#[test]
fn an_empty_byte_is_no_byte_of_an_unaligned_integer() {
    refused(
        "a: u8",
        "Unaligned(u32)",
        "append([.Initialized(bytes.number(n = a)); 3], [.Uninitialized])",
        &["byte 3 is `.Uninitialized`"],
    );
}

/// `Unaligned(T)` is `T` at alignment 1, so no padding stands before it.
#[test]
fn an_unaligned_field_has_no_padding_before_it() {
    accepted(
        "a: u8",
        "(low: u8, high: Unaligned(u32))",
        "[.Initialized(bytes.number(n = a)); 5]",
    );
}

// ---- `Array(T, n)` ------------------------------------------------------------

#[test]
fn the_bytes_of_each_element_are_read_at_its_type() {
    accepted(
        "a: u8",
        "Array(u16, 2)",
        "[.Initialized(bytes.number(n = a)); 4]",
    );
}

#[test]
fn an_empty_byte_in_an_element_is_no_array() {
    refused(
        "a: u8",
        "Array(u16, 2)",
        "[.Initialized(bytes.number(n = a)), .Initialized(bytes.number(n = a)), .Uninitialized, .Initialized(bytes.number(n = a))]",
        &["byte 2 is `.Uninitialized`", "byte: 2"],
    );
}

/// The padding of each element is free.
#[test]
fn the_padding_of_an_element_is_free() {
    accepted(
        "a: u8",
        "Array((low: u8, high: u16), 2)",
        "[.Initialized(bytes.number(n = a)), .Uninitialized, .Initialized(bytes.number(n = a)), .Initialized(bytes.number(n = a)), .Initialized(bytes.number(n = a)), .Uninitialized, .Initialized(bytes.number(n = a)), .Initialized(bytes.number(n = a))]",
    );
}

#[test]
fn an_array_of_a_length_that_is_no_number_is_not_decided() {
    refused(
        "n: Natural = _, a: u8",
        "Array(u8, n)",
        "[.Initialized(bytes.number(n = a))]",
        &["the layout of `Array(u8, n)` is not known"],
    );
}

// ---- a tuple type and a `type` with one constructor ---------------------------

#[test]
fn the_bytes_of_padding_are_free_in_a_tuple() {
    accepted(
        "a: u8",
        "(low: u8, high: u16)",
        "[.Initialized(bytes.number(n = a)), .Uninitialized, .Initialized(bytes.number(n = a)), .Initialized(bytes.number(n = a))]",
    );
}

#[test]
fn an_empty_byte_in_a_field_is_no_tuple() {
    refused(
        "a: u8",
        "(low: u8, high: u16)",
        "[.Initialized(bytes.number(n = a)), .Uninitialized, .Initialized(bytes.number(n = a)), .Uninitialized]",
        &[
            "byte 3 is `.Uninitialized`, in the field `high`",
            "byte: 3",
            "field: high",
        ],
    );
}

#[test]
fn the_bytes_of_padding_are_free_in_a_type_with_one_constructor() {
    accepted(
        "a: u8",
        "Pair",
        "append([.Initialized(bytes.number(n = a))], append([.Uninitialized; 3], [.Initialized(bytes.number(n = a)); 4]))",
    );
}

/// The size is rounded up to the largest alignment: the padding at the end
/// is bytes of the type, and free.
#[test]
fn the_padding_at_the_end_is_bytes_of_the_type() {
    accepted(
        "a: u8",
        "(high: u32, low: u8)",
        "append([.Initialized(bytes.number(n = a)); 5], [.Uninitialized; 3])",
    );
    refused(
        "a: u8",
        "(high: u32, low: u8)",
        "[.Initialized(bytes.number(n = a)); 5]",
        &["they are 5 bytes, and the type has 8 bytes"],
    );
}

#[test]
fn an_empty_byte_in_a_field_is_no_value_of_the_type() {
    refused(
        "a: u8",
        "Pair",
        "append([.Initialized(bytes.number(n = a))], [.Uninitialized; 7])",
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
        "a: u8",
        "(first: u8, rest: (low: u8, high: u8))",
        "[.Initialized(bytes.number(n = a)), .Initialized(bytes.number(n = a)), .Uninitialized]",
        &["in the field `rest.high`", "field: rest.high"],
    );
}

/// A proof is not made from bytes.
#[test]
fn a_type_with_an_erased_field_is_no_type_of_bytes() {
    refused(
        "values: List(u8)",
        "Proved",
        "contents(bytes.numbers(values))",
        &["the field `small` is erased", "field: small"],
    );
    refused(
        "a: u8",
        "(n: u8, hidden: ghost u8)",
        "[.Initialized(bytes.number(n = a))]",
        &["the field `hidden` is erased", "field: hidden"],
    );
}

/// Not even the bytes of a value of the type are.
#[test]
fn the_bytes_of_a_value_with_an_erased_field_are_not_valid() {
    refused(
        "item: Proved",
        "Proved",
        "bytes.to_bytes(item)",
        &["the field `small` is erased"],
    );
}

/// A token is not made from bytes.
#[test]
fn a_type_with_a_tracked_field_is_no_type_of_bytes() {
    refused(
        "at: Pointer(u64) = _, values: List(u8)",
        "Held(at)",
        "contents(bytes.numbers(values))",
        &["the field `access` is tracked", "field: access"],
    );
}

/// An empty byte may stand at the padding, but where it stands is not known
/// when the length of a part before it is no number.
#[test]
fn an_empty_byte_with_no_place_is_not_decided() {
    refused(
        "values: List(u8), long: length(bytes.numbers(values)) == 3",
        "(low: u8, high: u16)",
        "append(contents(bytes.numbers(values)), [.Uninitialized])",
        &["the length of `bytes.numbers(values)` is no number"],
    );
}

// ---- a `type` with a tag ------------------------------------------------------

/// The first four bytes of a `Shape`: its tag of one byte, which holds
/// `number`, and the three bytes of padding before its fields.
fn tag(number: u8) -> String {
    format!("append([.Initialized(bytes.number(n = {number}))], [.Uninitialized; 3])")
}

/// `Shape` is 12 bytes: the last constructor is 2, so the tag is one byte,
/// and the fields of each constructor start at byte 4, the first offset
/// after it that the alignment of `Box` divides (`lang.md` 5). The tag
/// names the constructor whose fields are read.
#[test]
fn the_tag_of_each_constructor_chooses_its_fields() {
    accepted(
        "",
        "Shape",
        &format!("append({}, [.Uninitialized; 8])", tag(0)),
    );
    accepted(
        "a: u8",
        "Shape",
        &format!(
            "append({}, append([.Initialized(bytes.number(n = a))], [.Uninitialized; 7]))",
            tag(1)
        ),
    );
    accepted(
        "a: u8",
        "Shape",
        &format!("append({}, [.Initialized(bytes.number(n = a)); 8])", tag(2)),
    );
}

#[test]
fn an_empty_byte_in_a_field_of_the_constructor_is_no_value() {
    refused(
        "",
        "Shape",
        &format!("append({}, [.Uninitialized; 8])", tag(1)),
        &[
            "byte 4 is `.Uninitialized`, in the field `length`",
            "field: length",
        ],
    );
    refused(
        "a: u8",
        "Shape",
        &format!(
            "append({}, append([.Initialized(bytes.number(n = a)); 4], [.Uninitialized; 4]))",
            tag(2)
        ),
        &["byte 8 is `.Uninitialized`, in the field `height`"],
    );
}

/// What the largest constructor has past a smaller one is free, and so are
/// the padding after the tag and the padding of the constructor.
#[test]
fn the_bytes_past_a_smaller_constructor_are_free() {
    accepted(
        "a: u8",
        "Shape",
        &format!("append({}, [.Initialized(bytes.number(n = a)); 8])", tag(0)),
    );
    accepted(
        "a: u8",
        "Shape",
        &format!("append({}, [.Initialized(bytes.number(n = a)); 8])", tag(1)),
    );
    accepted(
        "a: u8",
        "Shape",
        "append([.Initialized(bytes.number(n = 1))], [.Initialized(bytes.number(n = a)); 11])",
    );
    refused(
        "",
        "Shape",
        &tag(0),
        &["they are 4 bytes, and the type has 12 bytes"],
    );
}

#[test]
fn a_number_no_constructor_has_is_no_tag() {
    refused(
        "a: u8",
        "Shape",
        &format!("append({}, [.Initialized(bytes.number(n = a)); 8])", tag(3)),
        &["the tag at byte 0 is 3", "the type has 3 constructors"],
    );
    // The byte order is that of the target: the lowest byte first. A tag of
    // eight bytes, which `#[tagged(u64)]` asks, shows it (`lang.md` 5).
    let out = run(&format!(
        "#[tagged(u64)]\n\
         public Wide = type {{ public Dot, public Line(length: u8), public Box(width: u32, height: u32), }};\n{}",
        hole(
            "a: u8",
            "Wide",
            "append([.Initialized(bytes.number(n = 0)); 7], append([.Initialized(bytes.number(n = 1))], [.Initialized(bytes.number(n = a)); 8]))",
        )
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
        "a: u8",
        "Shape",
        "[.Initialized(bytes.number(n = a)); 12]",
        &["byte 0 is not known to be a number", "byte: 0"],
    );
    refused(
        "n: u8, a: u8",
        "Shape",
        "append([.Initialized(bytes.number(n))], append([.Uninitialized; 3], [.Initialized(bytes.number(n = a)); 8]))",
        &["byte 0 is not known to be a number"],
    );
    refused(
        "values: List(u8), long: length(bytes.numbers(values)) == 12",
        "Shape",
        "contents(bytes.numbers(values))",
        &["the length of `bytes.numbers(values)` is no number"],
    );
    refused(
        "at: Pointer(u64), a: u8",
        "Shape",
        &format!(
            "append({}, [.Initialized(bytes.number(n = a)); 4])",
            pieces(0, 1)
        ),
        &["byte 0 is a piece of an address"],
    );
    refused(
        "a: u8",
        "Shape",
        "append([.Uninitialized; 4], [.Initialized(bytes.number(n = a)); 8])",
        &["byte 0 is `.Uninitialized`"],
    );
}

/// A type with a tag in a field, in an element and under `Unaligned`.
/// `Shape` is aligned to 4, so in a field after a `u8` it starts at byte 4.
#[test]
fn a_type_with_a_tag_is_read_where_it_stands() {
    accepted(
        "a: u8",
        "(first: u8, shape: Shape)",
        &format!(
            "append([.Initialized(bytes.number(n = a))], append([.Uninitialized; 3], append({}, [.Uninitialized; 8])))",
            tag(0)
        ),
    );
    accepted(
        "a: u8",
        "Array(Shape, 2)",
        &format!(
            "append({}, append([.Uninitialized; 8], append({}, [.Initialized(bytes.number(n = a)); 8])))",
            tag(0),
            tag(2)
        ),
    );
    // `Option(u64)` is a tag of one byte and the `u64` at 8, 16 bytes,
    // whatever its alignment.
    accepted(
        "a: u8",
        "Unaligned(Option(u64))",
        "append([.Initialized(bytes.number(n = 1))], append([.Uninitialized; 7], [.Initialized(bytes.number(n = a)); 8]))",
    );
    refused(
        "a: u8",
        "(first: u8, shape: Shape)",
        &format!(
            "append([.Initialized(bytes.number(n = a))], append([.Uninitialized; 3], append({}, [.Uninitialized; 8])))",
            tag(1)
        ),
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
        "",
        "Checked",
        "[.Initialized(bytes.number(n = 255))]",
        &["the field `small` is erased"],
    );
    refused(
        "",
        "Checked",
        "[.Initialized(bytes.number(n = 3))]",
        &["the field `small` is erased"],
    );
    refused(
        "",
        "Checked",
        "bytes.to_bytes(Checked.Not)",
        &["the field `small` is erased"],
    );
    refused(
        "item: Checked",
        "Checked",
        "bytes.to_bytes(item)",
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
    held("at: Pointer(u64)", "Link", &pieces(0, 1));
    held("at: Pointer(u64)", "Option(Pointer(u8))", &pieces(0, 1));
    refused(
        "at: Pointer(u64)",
        "Link",
        &pieces(1, 0),
        &["byte 0 is not piece 0 of an address"],
    );
    refused(
        "a: u8",
        "Link",
        "[.Initialized(bytes.number(n = a)); 8]",
        &["byte 0 is not known to be a number"],
    );
}

/// The niche of an address is `1 ..= 2^64 - 1`, so the one constructor
/// that holds no address is the value just below it: eight zeros. Any other
/// number is the address, and a number is no address.
#[test]
fn the_constructor_the_niche_of_an_address_takes_is_eight_zeros() {
    accepted("", "Link", "[.Initialized(bytes.number(n = 0)); 8]");
    accepted(
        "",
        "Option(Pointer(u8))",
        "[.Initialized(bytes.number(n = 0)); 8]",
    );
    refused(
        "",
        "Link",
        "append([.Initialized(bytes.number(n = 0))], [.Initialized(bytes.number(n = 1)); 7])",
        &["byte 0 is a number, and a number is no address, in the field `at`"],
    );
    refused(
        "",
        "Link",
        "[.Initialized(bytes.number(n = 1)); 8]",
        &["byte 0 is a number, and a number is no address"],
    );
    refused(
        "",
        "Link",
        "[.Initialized(bytes.number(n = 0)); 16]",
        &["the type has 8 bytes"],
    );
}

/// The niche of `Shape` is its tag, `0 ..= 2`, so `Option(Shape)` is a
/// `Shape` with `.None` at 255, just below 0 as the tag wraps. Any other
/// value of the tag is `.Some`, and is read as the tag of a `Shape`
/// (`lang.md` 5).
#[test]
fn the_constructor_the_niche_of_a_tag_takes_is_below_it() {
    let none = "append([.Initialized(bytes.number(n = 255))], [.Uninitialized; 11])";
    accepted("", "Option(Shape)", none);
    accepted("", "(first: Option(Shape))", none);
    accepted(
        "",
        "Option(Shape)",
        &format!("append({}, [.Uninitialized; 8])", tag(0)),
    );
    refused(
        "",
        "Option(Shape)",
        "append([.Initialized(bytes.number(n = 254))], [.Uninitialized; 11])",
        &["the tag at byte 0 is 254", "the type has 3 constructors"],
    );
}

// ---- `Pointer(T)` -----------------------------------------------------------------

#[test]
fn the_eight_pieces_of_one_address_in_order_are_an_address() {
    held("at: Pointer(u64)", "Pointer(u64)", &pieces(0, 1));
}

/// An address that is not in the program's hand has no bound of its own:
/// the bound is a goal of 3.1, and facts in scope prove it.
#[test]
fn an_address_not_in_hand_owes_its_bound() {
    refused(
        "at: Pointer(u64)",
        "Pointer(u64)",
        &pieces(0, 1),
        &["nothing says that it is not null"],
    );
    accepted(
        "at: Pointer(u64), low: 0 < natural(memory.address(at)), \
         high: memory.address(at) + 8 < pow2(64)",
        "Pointer(u64)",
        &pieces(0, 1),
    );
}

#[test]
fn pieces_out_of_order_are_no_address() {
    refused(
        "at: Pointer(u64)",
        "Pointer(u64)",
        &pieces(1, 0),
        &["byte 0 is not piece 0 of an address", "byte: 0"],
    );
}

#[test]
fn pieces_of_two_addresses_are_no_address() {
    let list = pieces(0, 1).replace(
        ".Initialized(bytes.piece(at, 5))",
        ".Initialized(bytes.piece(other, 5))",
    );
    refused(
        "at: Pointer(u64), other: Pointer(u64)",
        "Pointer(u64)",
        &list,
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
        "k: u8",
        "Pointer(u64)",
        "[.Initialized(bytes.number(n = k)); 8]",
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
    held("at: Pointer(u64)", "Pointer(u32)", &pieces(0, 1));
    held("at: Pointer(Pair)", "Pointer(u64)", &pieces(0, 1));
    held("at: Pointer(u64)", "Pointer(Pair)", &pieces(0, 1));
    held("T: Type, at: Pointer(T)", "Pointer(T)", &pieces(0, 1));
    held(
        "at: Pointer(Array(u8, 16))",
        "Option(Pointer(Shape))",
        &pieces(0, 1),
    );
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
    refused("at: Pointer(u8)", "Pointer(u64)", &pieces(0, 1), &said);
    refused(
        "item: Pointer(u8)",
        "Pointer(u64)",
        "bytes.to_bytes(item)",
        &["a cell of `u64` ends below `2^64`"],
    );
    refused(
        "at: Pointer(u8)",
        "Option(Pointer(u64))",
        &pieces(0, 1),
        &["a cell of `u64` ends below `2^64`"],
    );
    refused(
        "at: Pointer(u8)",
        "Link",
        &pieces(0, 1),
        &["a cell of `u64` ends below `2^64`"],
    );
    let list = format!(
        "append([.Initialized(bytes.number(n = a)); 8], {})",
        pieces(0, 1)
    );
    refused(
        "a: u8, at: Pointer(u8)",
        "(count: u64, next: Pointer(u64))",
        &list,
        &[
            "byte 8 is the first piece of `at`",
            "in the field `next`",
            "field: next",
        ],
    );
    refused(
        "T: Type = _, at: Pointer(u8)",
        "Pointer(T)",
        &pieces(0, 1),
        &["a cell of `T` ends below `2^64`"],
    );
}

/// A fact in scope that states the bound proves it, and the kernel proves
/// it again under the same fact. An address in hand keeps its own low
/// bound at a larger type.
#[test]
fn the_bound_of_an_address_is_read_from_a_fact() {
    held(
        "at: Pointer(u8), fits: memory.address(at) + 8 < pow2(64)",
        "Pointer(u64)",
        &pieces(0, 1),
    );
    held(
        "at: Pointer(u8), fits: memory.address(at) + 16 < pow2(64)",
        "(first: Pointer(u64), second: Option(Pointer(Array(u8, 12))))",
        &format!("append({}, {})", pieces(0, 1), pieces(0, 1)),
    );
    held(
        "T: Type, at: Pointer(u8), fits: memory.address(at) + memory.size(T) < pow2(64)",
        "Pointer(T)",
        &pieces(0, 1),
    );
    refused(
        "at: Pointer(u8), fits: memory.address(at) + 4 < pow2(64)",
        "Pointer(u64)",
        &pieces(0, 1),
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
    let out = run(
        "public probe = function (at: Pointer(Array(u8, 4)), cells: ghost Array(u8, 4),\n\
         \x20                      access: Access(at, cells))\n\
         \x20   -> (valid: Valid(u32, bytes.to_bytes(cells)), access) {\n\
         \x20   valid: Valid(u32, bytes.to_bytes(cells)) = _;\n\
         \x20   (valid)\n\
         };\n\
         public caller = function (at: Pointer(Array(u8, 4)), access: Access(at, [.Uninitialized; 4]))\n\
         \x20   -> (valid: Valid(u32, bytes.to_bytes([.Uninitialized; 4], T = Array(u8, 4))), access) {\n\
         \x20   probe(at)\n\
         };\n",
    );
    assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
    assert!(
        out.text
            .contains("`bytes.to_bytes(cells)` is not known to be full"),
        "{}",
        out.text
    );
    refused(
        "",
        "u32",
        "bytes.to_bytes([.Uninitialized; 4], T = Array(u8, 4))",
        &["byte 0 is `.Uninitialized`"],
    );
    refused(
        "a: u8",
        "u32",
        "bytes.to_bytes([.Initialized(a), .Initialized(a), .Uninitialized, .Initialized(a)], T = Array(u8, 4))",
        &["byte 2 is `.Uninitialized`"],
    );
    // In a field of a record, and under another array.
    refused(
        "item: (low: u32, rest: Array(u8, 4))",
        "u64",
        "bytes.to_bytes(item)",
        &["is not known to be full"],
    );
    refused(
        "row: Array(u8, 2), a: u8",
        "u32",
        "bytes.to_bytes([.Initialized(row), .Initialized([.Initialized(a), .Initialized(a)])], T = Array(Array(u8, 2), 2))",
        &["is not known to be full"],
    );
}

/// The cells that are written `.Initialized` are the bytes of their values.
#[test]
fn the_bytes_of_an_array_whose_cells_are_full_are_full() {
    accepted(
        "a: u8, b: u8",
        "u32",
        "bytes.to_bytes([.Initialized(a), .Initialized(b), .Initialized(a), .Initialized(b)], T = Array(u8, 4))",
    );
    // The cells of a list of values are not read one by one: the bytes of
    // their values are not known to be numbers. `numbers` of the list are.
    refused(
        "values: List(u8), long: length(values) == 4",
        "u32",
        "bytes.to_bytes(contents(values), T = Array(u8, 4))",
        &["byte 0 is not known to be a number"],
    );
    held(
        "at: Pointer(u64), other: Pointer(u64)",
        "(first: Pointer(u8), second: Pointer(u8))",
        "bytes.to_bytes([.Initialized(at), .Initialized(other)], T = Array(Pointer(u64), 2))",
    );
    // At its own type an array in hand is its bytes.
    held(
        "cells: Array(u8, 4)",
        "Array(u8, 4)",
        "bytes.to_bytes(cells)",
    );
}

/// `contents` of a list is full, but where more of the array follows it,
/// nothing says how many cells it gives: no cell after it has a place, and
/// nothing is known of them. Here the last cell is `.Uninitialized`.
#[test]
fn the_cells_after_contents_in_the_first_part_of_an_array_are_not_known() {
    refused(
        "values: List(u8), long: length(values) == 3",
        "u32",
        "bytes.to_bytes(append(contents(values), [.Uninitialized]), T = Array(u8, 4))",
        &["is not known to be full"],
    );
}

/// An address that a value holds in a field has no term that names it, so
/// it is read at a type no larger than the one it points to and at no
/// other.
#[test]
fn an_address_held_in_a_field_is_read_at_no_larger_type() {
    refused(
        "item: (count: u64, next: Pointer(u8))",
        "(length: u64, link: Pointer(u64))",
        "bytes.to_bytes(item)",
        &[
            "byte 8 is the first piece of the address of a `u8`, in the field `link`",
            "no term names it",
        ],
    );
    held(
        "at: Pointer(u8), count: u64, fits: memory.address(at) + 8 < pow2(64)",
        "(length: u64, link: Pointer(u64))",
        "bytes.to_bytes((count, next = at), T = (count: u64, next: Pointer(u8)))",
    );
}

#[test]
fn an_address_in_a_field_is_read_at_its_offset() {
    let list = format!(
        "append([.Initialized(bytes.number(n = a)); 8], {})",
        pieces(0, 1)
    );
    held(
        "a: u8, at: Pointer(u64)",
        "(count: u64, next: Pointer(u64))",
        &list,
    );
    refused(
        "a: u8",
        "(count: u64, next: Pointer(u64))",
        "[.Initialized(bytes.number(n = a)); 16]",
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
        "a: u8",
        "function (n: u64) -> u64",
        "[.Initialized(bytes.number(n = a)); 8]",
        &["no bytes are a code address"],
    );
    refused(
        "a: u8",
        "(n: u64, run: function (n: u64) -> u64)",
        "[.Initialized(bytes.number(n = a)); 16]",
        &["the field `run` is a function", "field: run"],
    );
}

#[test]
fn a_type_variable_is_not_decided() {
    refused(
        "T: Type = _, a: u8",
        "T",
        "[.Initialized(bytes.number(n = a))]",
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
    held("item: Option(u64)", "Option(u64)", "bytes.to_bytes(item)");
    held(
        "item: (low: u8, next: Pointer(Pair))",
        "(low: u8, next: Pointer(Pair))",
        "bytes.to_bytes(item)",
    );
    refused(
        "T: Type = _, item: T",
        "T",
        "bytes.to_bytes(item)",
        &["nothing proves `bytes.whole(layout(T)) == Yes`"],
    );
    refused(
        "item: Option(u64)",
        "Option(u64)",
        "bytes.to_bytes(item)",
        &["nothing proves `bytes.Bounded(item)`"],
    );
}

/// At another type they are read byte by byte, by the layout of the type
/// of the value.
#[test]
fn the_bytes_of_a_value_are_read_at_another_type() {
    accepted("item: u32", "(low: u16, high: u16)", "bytes.to_bytes(item)");
    held("item: Pointer(u64)", "Pointer(u8)", "bytes.to_bytes(item)");
}

/// The bytes of a field that is an address are the eight pieces of that
/// address: read at the same offset, they are an address again.
#[test]
fn an_address_in_a_field_of_a_value_keeps_its_pieces() {
    held(
        "item: (count: u64, next: Pointer(u64))",
        "(length: u64, link: Pointer(u8))",
        "bytes.to_bytes(item)",
    );
    held(
        "item: (next: Pointer(u64), low: u8), a: u8",
        "(next: Pointer(u64), low: u8)",
        "append(bytes.to_bytes(item), [.Initialized(bytes.number(n = a)); 0])",
    );
}

/// The bytes of a number in a field are no address, and two halves of two
/// addresses are no address.
#[test]
fn the_bytes_of_a_field_that_is_no_address_are_no_address() {
    refused(
        "item: (count: u64, next: Pointer(u64))",
        "(link: Pointer(u8), length: u64)",
        "bytes.to_bytes(item)",
        &["byte 0 is a number, and a number is no address, in the field `link`"],
    );
    refused(
        "item: (low: u32, first: Unaligned(Pointer(u64)), second: Unaligned(Pointer(u64)), high: u32)",
        "(low: u32, gap: Array(Byte, 4), link: Pointer(u8), rest: Array(Byte, 8))",
        "bytes.to_bytes(item)",
        &["byte 8 is not piece 0 of an address"],
    );
}

/// The padding of a value with an address in a field is `.Uninitialized`.
#[test]
fn the_padding_of_a_value_with_an_address_is_no_byte_of_an_integer() {
    refused(
        "item: (low: u8, next: Pointer(u64))",
        "Array(u64, 2)",
        "bytes.to_bytes(item)",
        &["byte 1 is `.Uninitialized`", "byte: 1"],
    );
}

/// The padding of the value is `.Uninitialized`, and no integer holds it.
#[test]
fn the_padding_of_a_value_is_no_byte_of_an_integer() {
    refused(
        "item: (low: u8, high: u16)",
        "u32",
        "bytes.to_bytes(item)",
        &["byte 1 is `.Uninitialized`", "byte: 1"],
    );
}

/// The bytes of a number are no address.
#[test]
fn the_bytes_of_a_number_are_no_address() {
    refused(
        "item: u64",
        "Pointer(u64)",
        "bytes.to_bytes(item)",
        &["byte 0 is a number, and a number is no address"],
    );
}

// ---- a fact in scope ----------------------------------------------------------

/// A fact in scope that is the goal is the proof, at a type the rules do
/// not decide.
#[test]
fn a_fact_in_scope_is_the_proof() {
    let out = run(
        "public proof = function (T: Type = _, cells: List(Content(Byte)) = _, known: Valid(T, cells))\n\
         \x20   -> Valid(T, cells) { _ };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A `_` for the proof of `from_bytes` in the content of a cell, in the
/// type of a parameter or of a result, is a binder in front, of the type
/// the place asks: `numbers` is a `match` on `values` that does not
/// compute, and the length is read from the fact before it. The kernel
/// reads the branch of `.Reflexivity` on the content as the checker does.
#[test]
fn a_hole_of_valid_in_the_content_of_a_cell_is_a_binder_in_front() {
    let out = run(
        "public external peek: function (at: Pointer(u64), held: ghost u64, part: memory.Part,\n\
         \x20                          access: Access(at, held, part))\n\
         \x20   -> (count: u64, same: count == held, access);\n\
         public external fill: function (at: Pointer(u64), held: ghost u64, access: Access(at, held))\n\
         \x20   -> (values: List(u8), long: length(bytes.numbers(values)) == memory.size(u64),\n\
         \x20       access: Access(at, bytes.from_bytes(_, T = u64,\n\
         \x20                                           bytes = contents(bytes.numbers(values)))));\n\
         public held = function (word: Pointer(u64), values: List(u8),\n\
         \x20                    long: length(bytes.numbers(values)) == memory.size(u64),\n\
         \x20                    access: Access(word, bytes.from_bytes(_, T = u64,\n\
         \x20                        bytes = contents(bytes.numbers(values)))))\n\
         \x20   -> (count: u64, access: Access(word, _)) {\n\
         \x20   (count, same = same) = peek(at = word);\n\
         \x20   .Reflexivity = same;\n\
         \x20   (count)\n\
         };\n\
         public filled = function (word: Pointer(u64), v: ghost u64, access: Access(word, v))\n\
         \x20   -> (count: u64, access: Access(word, _)) {\n\
         \x20   (values) = fill(at = word);\n\
         \x20   (count, same = same) = peek(at = word);\n\
         \x20   .Reflexivity = same;\n\
         \x20   (count)\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

// ---- `to_bytes` of a value whose type has a tag -------------------------------

/// Where the value computes to a constructor, the tag is the bytes of its
/// number and the fields are read by the layout of that constructor.
/// `Shape` is a tag of one byte and the fields from byte 4, 12 bytes.
#[test]
fn the_bytes_of_a_constructor_are_read_at_another_type() {
    accepted(
        "",
        "(tag: u8, width: u32, height: u32)",
        "bytes.to_bytes(Shape.Box(width = 1, height = 2))",
    );
    // The number of `Line` is 1, which is `Error` of a `Result`, and its
    // `u8` is at byte 4 in both.
    accepted(
        "n: u8",
        "Result(Array(u32, 2), u8)",
        "bytes.to_bytes(Shape.Line(length = n))",
    );
    accepted(
        "n: u64",
        "Result(u64, u8)",
        "bytes.to_bytes(Option.Some(value = n))",
    );
    // Every byte past the tag of a constructor with no field is `.Uninitialized`.
    refused(
        "",
        "(tag: u8, rest: u32, more: u32)",
        "bytes.to_bytes(Shape.Dot)",
        &["byte 4 is `.Uninitialized`, in the field `rest`"],
    );
    refused(
        "n: u8",
        "(tag: u8, width: u32, height: u32)",
        "bytes.to_bytes(Shape.Line(length = n))",
        &["byte 5 is `.Uninitialized`, in the field `width`"],
    );
    // The number of `Line` is 1, which is `Some` of an `Option`.
    refused(
        "n: u8",
        "Option(Array(u32, 2))",
        "bytes.to_bytes(Shape.Line(length = n))",
        &["byte 5 is `.Uninitialized`, in the field `value"],
    );
}

/// Where it does not compute to one, no rule reads its bytes at another
/// type. At its own type they are a value.
#[test]
fn the_bytes_of_a_value_that_is_no_constructor_are_not_read() {
    held("item: Shape", "Shape", "bytes.to_bytes(item)");
    refused(
        "item: Shape",
        "(tag: u32, width: u32, height: u32)",
        "bytes.to_bytes(item)",
        &["`item` computes to no constructor"],
    );
    refused(
        "item: Shape",
        "Array(Byte, 12)",
        "bytes.to_bytes(item)",
        &["`item` computes to no constructor"],
    );
}

/// The bytes of a value of one word: its address or zeros. Where it
/// computes to neither constructor, they are read at its own type only.
#[test]
fn the_bytes_of_a_value_of_one_word_are_its_address_or_zero() {
    held(
        "at: Pointer(u64)",
        "Pointer(u64)",
        "bytes.to_bytes(Link.At(at))",
    );
    accepted("", "u64", "bytes.to_bytes(Link.Null)");
    accepted("", "Option(Pointer(u8))", "bytes.to_bytes(Link.Null)");
    held("item: Link", "Link", "bytes.to_bytes(item)");
    held("at: Pointer(u64)", "Link", "bytes.to_bytes(at)");
    refused(
        "",
        "Pointer(u64)",
        "bytes.to_bytes(Link.Null)",
        &["byte 0 is a number, and a number is no address"],
    );
    refused(
        "item: Link",
        "Pointer(u64)",
        "bytes.to_bytes(item)",
        &["byte 0 is not known to be a piece of an address"],
    );
}

/// A field that is erased or tracked has no bytes: the bytes of a value
/// that holds one are those of its other fields, at any type but its own.
#[test]
fn an_erased_field_of_a_value_has_no_bytes() {
    accepted("item: Proved", "u64", "bytes.to_bytes(item)");
    accepted(
        "at: Pointer(u64) = _, item: ghost Held(at)",
        "Array(u16, 4)",
        "bytes.to_bytes(item)",
    );
    // `Checked` is the byte of `n` alone: `.Sure` is the constructor its
    // niche holds.
    accepted(
        "n: u8, small: natural(n) < 10",
        "u8",
        "bytes.to_bytes(Checked.Sure(n, small = small))",
    );
}

// ---- `Kept` -------------------------------------------------------------------

/// Below part 1 a byte of an integer is a number, whether or not its value
/// is known (`lang.md` 3.5, `Kept`). A byte that nothing says is a number may
/// be a piece of an address, and is not.
#[test]
fn a_number_not_known_is_kept_below_part_one() {
    let out = run("public proof = function (p: memory.Part = _, n: u8)\n\
         \x20   -> bytes.Kept(u8, [.Initialized(bytes.number(n))], p) { _ };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    let out = run(
        "public proof = function (p: memory.Part = _, b: Byte = _)\n\
         \x20   -> bytes.Kept(u8, [.Initialized(b)], p) { _ };\n",
    );
    assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
}

/// A `replicate` of a count that is a number has a known length: the cells
/// after it have their place, and are read there.
#[test]
fn the_cells_after_a_replicate_in_the_first_part_of_an_array_are_read() {
    accepted(
        "a: u8",
        "u32",
        "bytes.to_bytes(append([.Initialized(a); 2], [.Initialized(a); 2]), T = Array(u8, 4))",
    );
}

/// The move writes no byte: a `u64` cell made over the pieces of an address
/// keeps the pieces, and its bytes would be read as numbers after, by
/// `as_full_bytes`. So it is refused at part 1 too (`lang.md` 3.5, `Kept`).
#[test]
fn the_pieces_of_an_address_make_no_integer_cell_at_part_one() {
    let out = run(&format!(
        "public made = function (raw: Pointer(Array(Byte, 8)), at: Pointer(u64),\n\
         \x20                     aligned: memory.Aligned(u64, raw),\n\
         \x20                     access: Access(raw, {}))\n\
         \x20   -> (item: ghost u64, cell: Access(bytes.value_at(raw, T = u64), item)) {{\n\
         \x20   (cell) = bytes.as_value(raw, T = u64, aligned = aligned, access = access);\n\
         \x20   (cell)\n\
         }};\n",
        pieces(0, 1)
    ));
    assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
    assert!(
        out.text.contains("`Valid` or `Kept` fails")
            && out.text.contains("byte 0 is a piece of an address"),
        "{}",
        out.text
    );
    // Over numbers the cell is made, at part 1 and below.
    let out = run(
        "public made = function (raw: Pointer(Array(Byte, 8)), p: memory.Part,\n\
         \x20                     aligned: memory.Aligned(u64, raw),\n\
         \x20                     access: Access(raw, [.Initialized(bytes.number(n = 0)); 8], p))\n\
         \x20   -> (item: ghost u64, cell: Access(bytes.value_at(raw, T = u64), item, p)) {\n\
         \x20   (cell) = bytes.as_value(raw, T = u64, part = p, aligned = aligned, access = access);\n\
         \x20   (cell)\n\
         };\n",
    );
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
        let out = run(&format!(
            "public proof = function (p: memory.Part = _)\n\
             \x20   -> bytes.Kept(Array(Array(u8, 1), 1),\n\
             \x20                 bytes.to_bytes([.Initialized([.Uninitialized])], T = Array(Array(u8, 1), 1)), {part})\n\
             \x20   {{ _ }};\n"
        ));
        assert_eq!(out.codes, vec!["LUS3005".to_string()], "{}", out.text);
    }
    let out = run("public proof = function (p: memory.Part = _, a: u8)\n\
         \x20   -> bytes.Kept(Array(Array(u8, 1), 1),\n\
         \x20                 bytes.to_bytes([.Initialized([.Initialized(a)])], T = Array(Array(u8, 1), 1)), p)\n\
         \x20   { _ };\n\
         public said = function (p: memory.Part = _, rows: Array(Array(u8, 1), 1), filled: Filled(rows))\n\
         \x20   -> bytes.Kept(Array(Array(u8, 1), 1), bytes.to_bytes(rows), p) { _ };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}
