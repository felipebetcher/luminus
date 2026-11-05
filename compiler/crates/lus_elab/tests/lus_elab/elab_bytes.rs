//! A cell and its bytes (`lang.md` 2.10, 3.5 and 4.6), from source: the
//! access to a cell answers a request at the address of its bytes, and the
//! access to bytes answers a request at the cell over them, where they are
//! a value of its type at an address aligned for it.
//!
//! The library is the one of `std/` at the root of the repository:
//! `std.prelude`, `std.machine`, `std.memory`, `std.effects` and
//! `std.bytes`.

use crate::std_lib;
use lus_testkit::snapshot;
use std_lib::{Out, run_main, snapshot_path};

const FILE: &str = "elab_bytes";

/// The names of the library a test writes bare, and three functions that
/// ask an access: `fill` writes over `n` bytes, `fill_word` leaves bytes
/// that are a `u64` and are its bytes, and `peek` reads a cell of `u64`.
const NAMES: &str = "\
(Pointer, Part, Access, size, align, Aligned) = std.memory;
bytes = std.bytes;
(Valid) = std.bytes;
public external fill: function (n: Natural, at: Pointer(Array(Byte, n)), cells: ghost Array(Byte, n),
                           access: Access(at, cells))
    -> (values: ghost Array(Byte, n), access: Access(at, values));
public external fill_word: function (at: Pointer(Array(Byte, size(u64))),
                                cells: ghost Array(Byte, size(u64)), access: Access(at, cells))
    -> (values: ghost Array(Byte, size(u64)), valid: Valid(u64, values),
        kept: bytes.Kept(u64, values, 1), access: Access(at, values));
public external peek: function (at: Pointer(u64), held: ghost u64, part: Part, access: Access(at, held, part))
    -> (count: u64, access);
";

fn run(text: &str) -> Out {
    run_main(&format!("{NAMES}{text}"))
}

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
        "public over = function (word: Pointer(u64), v: ghost u64, access: Access(word, v))\n\
         \x20   -> (at: Pointer(Array(Byte, size(u64))), access: Access(at, _)) {\n\
         \x20   raw = bytes.bytes_of(at = word);\n\
         \x20   (values) = fill(at = raw);\n\
         \x20   (at = raw)\n\
         };\n",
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
        "public seen = function (word: Pointer(u64), v: ghost u64, part: Part, access: Access(word, v, part))\n\
         \x20   -> (at: Pointer(Array(Byte, size(u64))),\n\
         \x20       access: Access(at, bytes.content_bytes(.Initialized(v)), part)) {\n\
         \x20   (at = bytes.bytes_of(at = word))\n\
         };\n",
        &[],
    );
}

/// With no access to the cell in scope, nothing answers at its bytes.
#[test]
fn no_access_to_the_cell_is_no_access_to_its_bytes() {
    let out = fails(
        "no_access_to_the_cell_is_no_access_to_its_bytes",
        "LUS4018",
        "public over = function (word: Pointer(u64)) -> (at: Pointer(Array(Byte, size(u64)))) {\n\
         \x20   raw = bytes.bytes_of(at = word);\n\
         \x20   (values) = fill(at = raw);\n\
         \x20   (at = raw)\n\
         };\n",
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
        "public read = function (raw: Pointer(Array(Byte, size(u64))), cells: ghost Array(Byte, size(u64)),\n\
         \x20                    valid: Valid(u64, cells), kept: bytes.Kept(u64, cells, 1),\n\
         \x20                    aligned: Aligned(u64, raw),\n\
         \x20                    access: Access(raw, cells))\n\
         \x20   -> (count: u64, access: Access(bytes.value_at(raw, T = u64), _)) {\n\
         \x20   (count) = peek(at = bytes.value_at(raw, T = u64));\n\
         \x20   (count)\n\
         };\n",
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
        "public read = function (raw: Pointer(Array(Byte, size(u64))), cells: ghost Array(Byte, size(u64)),\n\
         \x20                    aligned: Aligned(u64, raw), access: Access(raw, cells))\n\
         \x20   -> (count: u64, access: Access(bytes.value_at(raw, T = u64), _)) {\n\
         \x20   (count) = peek(at = bytes.value_at(raw, T = u64));\n\
         \x20   (count)\n\
         };\n",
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
        "public read = function (raw: Pointer(Array(Byte, size(u64))), cells: ghost Array(Byte, size(u64)),\n\
         \x20                    valid: Valid(u64, cells), kept: bytes.Kept(u64, cells, 1),\n\
         \x20                    access: Access(raw, cells))\n\
         \x20   -> (count: u64, access: Access(bytes.value_at(raw, T = u64), _)) {\n\
         \x20   (count) = peek(at = bytes.value_at(raw, T = u64));\n\
         \x20   (count)\n\
         };\n",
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
        "public empty = function (raw: Pointer(Array(Byte, size(u64))), aligned: Aligned(u64, raw),\n\
         \x20                     access: Access(raw, [.Uninitialized; size(u64)]))\n\
         \x20   -> (at: Pointer(u64), access: Access(at, .Uninitialized)) {\n\
         \x20   (at = bytes.value_at(raw, T = u64))\n\
         };\n",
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
        "public Counted = type { Counted(count: Natural, low: u8) };\n\
         public empty = function (raw: Pointer(Array(Byte, size(Counted))), aligned: Aligned(Counted, raw),\n\
         \x20                     access: Access(raw, [.Uninitialized; size(Counted)]))\n\
         \x20   -> (at: Pointer(Counted), access: Access(at, .Uninitialized)) {\n\
         \x20   (at = bytes.value_at(raw, T = Counted))\n\
         };\n",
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
        "public again = function (word: Pointer(u64), v: ghost u64, access: Access(word, v))\n\
         \x20   -> (count: u64, access: Access(word, _)) {\n\
         \x20   (values) = fill_word(at = bytes.bytes_of(at = word));\n\
         \x20   (count) = peek(at = word);\n\
         \x20   (count)\n\
         };\n",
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
        "public again = function (word: Pointer(u64), v: ghost u64, access: Access(word, v))\n\
         \x20   -> (count: u64, access: Access(word, _)) {\n\
         \x20   (values) = fill(at = bytes.bytes_of(at = word));\n\
         \x20   (count) = peek(at = word);\n\
         \x20   (count)\n\
         };\n",
    );
}

/// Bytes that are numbers are a `u64` with no fact that says so: the
/// `Valid` that `as_value` owes is a hole, decided by looking at the type
/// (`lang.md` 3.5).
#[test]
fn numbers_over_a_cell_are_the_cell_again() {
    let out = passes(
        "numbers_over_a_cell_are_the_cell_again",
        "public external fill_numbers: function (at: Pointer(Array(Byte, size(u64))),\n\
         \x20       cells: ghost Array(Byte, size(u64)), access: Access(at, cells))\n\
         \x20   -> (values: List(u8), long: length(bytes.numbers(values)) == size(u64),\n\
         \x20       access: Access(at, contents(bytes.numbers(values))));\n\
         public again = function (word: Pointer(u64), v: ghost u64, access: Access(word, v))\n\
         \x20   -> (count: u64, access: Access(word, _)) {\n\
         \x20   (values) = fill_numbers(at = bytes.bytes_of(at = word));\n\
         \x20   (count) = peek(at = word);\n\
         \x20   (count)\n\
         };\n",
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
        "public copy = function (a: Pointer(u64), b: Pointer(u64), v: ghost u64, w: ghost u64,\n\
         \x20                    from: Access(a, v), to: Access(b, w))\n\
         \x20   -> (from: Access(a, v), to: Access(b, v)) {\n\
         \x20   bytes.copy_bytes(count = 8, source = bytes.bytes_of(at = a),\n\
         \x20                    target = bytes.bytes_of(at = b));\n\
         };\n",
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
        "public empty = function (word: Pointer(u64), v: ghost u64, access: Access(word, v))\n\
         \x20   -> (access: Access(word, .Uninitialized)) {\n\
         \x20   (values) = fill(at = bytes.bytes_of(at = word));\n\
         };\n",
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
        "public forged = ghost function (k: u8) -> Pointer(u64) {\n\
         \x20   bytes.from_bytes(_, T = Pointer(u64), bytes = [.Initialized(bytes.number(n = k)); 8])\n\
         };\n",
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
        "public external peek_half: function (at: Pointer(u32), held: ghost u32, part: Part,\n\
         \x20                              access: Access(at, held, part))\n\
         \x20   -> (count: u32, access);\n\
         public read = function (raw: Pointer(Array(Byte, size(u32))), cells: ghost Array(Byte, size(u32)),\n\
         \x20                    valid: Valid(u32, cells), kept: bytes.Kept(u32, cells, 1),\n\
         \x20                    access: Access(raw, cells))\n\
         \x20   -> (count: u32, access: Access(bytes.value_at(raw, T = u32), _)) {\n\
         \x20   (count) = peek_half(at = bytes.value_at(raw, T = u32));\n\
         \x20   (count)\n\
         };\n",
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
        "public first = function (word: Pointer(u64), access: Access(word, .Uninitialized))\n\
         \x20   -> (byte: Byte, access: Access(word, .Uninitialized)) {\n\
         \x20   raw = bytes.bytes_of(at = word);\n\
         \x20   byte = raw[0];\n\
         \x20   (byte)\n\
         };\n",
    );
}

/// Bytes that a function left with nothing said of them are not known to
/// be full, so none is read (`lang.md` 2.10).
#[test]
fn a_byte_not_known_to_be_full_is_not_read() {
    fails(
        "a_byte_not_known_to_be_full_is_not_read",
        "LUS4005",
        "public first = function (word: Pointer(u64), v: ghost u64, access: Access(word, v))\n\
         \x20   -> (byte: Byte, at: Pointer(Array(Byte, size(u64))), access: Access(at, _)) {\n\
         \x20   raw = bytes.bytes_of(at = word);\n\
         \x20   (values) = fill(at = raw);\n\
         \x20   byte = raw[0];\n\
         \x20   (byte, at = raw)\n\
         };\n",
    );
}

/// A write to a cell whose bytes are held reads no byte: it is a `write`,
/// which asks the cell empty, so the bytes are forgotten whatever they are
/// (`lang.md` 4.6).
#[test]
fn a_write_over_bytes_that_are_no_value_forgets_them() {
    let out = passes(
        "a_write_over_bytes_that_are_no_value_forgets_them",
        "public again = function (word: Pointer(u64), v: ghost u64, access: Access(word, v))\n\
         \x20   -> (access: Access(word, 7)) {\n\
         \x20   (values) = fill(at = bytes.bytes_of(at = word));\n\
         \x20   mutable word.dereference = 7;\n\
         };\n",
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
    let out = agrees(
        "memory = std.memory;\n\
         public again = function (word: Pointer(u64), v: ghost u64, access: Access(word, v))\n\
         \x20   -> (access: Access(word, 7)) {\n\
         \x20   raw = bytes.bytes_of(at = word);\n\
         \x20   (piece = low) = memory.slice(at = raw, from = 0, count = 4);\n\
         \x20   (piece = high) = memory.slice(at = raw, from = 4, count = 4);\n\
         \x20   (values = a) = fill(at = low);\n\
         \x20   (values = b) = fill(at = high);\n\
         \x20   mutable word.dereference = 7;\n\
         };\n",
    );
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
    for cut in [
        "",
        "    (piece = low) = memory.slice(at = raw, from = 0, count = 4);\n\
         \x20   (values = a) = fill(at = low);\n",
    ] {
        let out = agrees(&format!(
            "memory = std.memory;\n\
             public again = function (raw: Pointer(Array(Byte, size(u64))), cells: ghost Array(Byte, size(u64)),\n\
             \x20                     aligned: Aligned(u64, raw), access: Access(raw, cells))\n\
             \x20   -> (access: Access(bytes.value_at(raw, T = u64), 7)) {{\n\
             {cut}\
             \x20   cell = bytes.value_at(raw, T = u64);\n\
             \x20   mutable cell.dereference = 7;\n\
             }};\n"
        ));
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
    let out = agrees(
        "public again = function (word: Pointer(u64), cells: ghost Array(Byte, size(u64)),\n\
         \x20                     aligned: Aligned(u64, bytes.bytes_of(at = word)),\n\
         \x20                     left: Access(bytes.bytes_of(at = word), cells, 1/2),\n\
         \x20                     right: Access(bytes.bytes_of(at = word), cells, 1/2))\n\
         \x20   -> (access: Access(word, 7)) {\n\
         \x20   mutable word.dereference = 7;\n\
         };\n",
    );
    let join = out.dump.find("join_part(").expect("join_part");
    let forget = out.dump.find("forget(").expect("forget");
    assert!(join < forget, "{}", out.dump);
    assert_eq!(out.dump.matches("forget(").count(), 1, "{}", out.dump);
}

/// One part of bytes that hold something is not forgotten: another holder
/// reads them. The write is LUS4019, as a write below part 1 is.
#[test]
fn a_write_over_bytes_held_below_part_1_is_not_whole() {
    let out = run(
        "public again = function (word: Pointer(u64), cells: ghost Array(Byte, size(u64)),\n\
         \x20                     aligned: Aligned(u64, bytes.bytes_of(at = word)),\n\
         \x20                     left: Access(bytes.bytes_of(at = word), cells, 1/2))\n\
         \x20   -> (access: Access(word, 7, 1/2)) {\n\
         \x20   mutable word.dereference = 7;\n\
         };\n",
    );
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
    let out = run("public Pair = type { public Pair(x: u32, y: u32), };\n\
         public again = function (p: Pointer(Pair), v: ghost Pair, access: Access(p, v))\n\
         \x20   -> (access: Access(p, _)) {\n\
         \x20   (values) = fill(at = bytes.bytes_of(at = p));\n\
         \x20   mutable p.x = 7;\n\
         };\n");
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
        "public Halves = type { Halves(low: u32, high: u32) };\n\
         public as_halves = function (at: Pointer(Array(Byte, size(u64))))\n\
         \x20   -> Pointer(Array(Byte, size(Halves))) { at };\n\
         public as_eight = function (at: Pointer(Array(Byte, size(Halves))))\n\
         \x20   -> Pointer(Array(Byte, 8)) { at };\n\
         public aligned = function (at: Pointer(Array(Byte, align(Halves))))\n\
         \x20   -> Pointer(Array(Byte, 4)) { at };\n",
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
        "public open = function (T: Type, at: Pointer(Array(Byte, size(T))))\n\
         \x20   -> Pointer(Array(Byte, 8)) { at };\n",
    );
    agrees(
        "public word = function (T: Type, at: Pointer(Array(Byte, size(Pointer(T)))))\n\
         \x20   -> Pointer(Array(Byte, 8)) { at };\n",
    );
}

/// A closed type of several constructors is laid out where a field's type is
/// a call stuck on a field before it: the `match` it unfolds to waits on that
/// field and names no other variable, so whether the constructor is built is
/// the same at every value (`lang.md` 2.10). `Gate(mode)` is `ghost` by the sort
/// `Gate` declares (`lang.md` 1.3), so `One` is its `u64`, under a tag.
#[test]
fn a_field_stuck_on_a_field_before_it_leaves_the_size_known() {
    agrees(
        "Mode = ghost type { A, B };\n\
         Gate = function (mode: Mode) -> ghost Type { match mode { .A { Unit } .B { Empty } } };\n\
         public Item = type { One(mode: Mode, gate: Gate(mode), n: u64), Two(n: u64) };\n\
         public sixteen = function (at: Pointer(Array(Byte, size(Item))))\n\
         \x20   -> Pointer(Array(Byte, 16)) { at };\n",
    );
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
    agrees(
        "(Host, exit, Exited) = std.effects;\n\
         public main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   small: u8 = 3;\n\
         \x20   wide = constant convert(x = small, sign = .Unsigned, width = .Bits64).to;\n\
         \x20   exit(status = constant { wide + 40 })\n\
         };\n",
    );
}

/// The same after a byte move: the fields of the copy are read back as the
/// numbers the source held, each is converted, and the sums over them owe
/// facts with no unknown on either side.
#[test]
fn sums_over_conversions_of_fields_moved_as_bytes_have_no_unknown() {
    agrees(
        "(Host, exit, Exited) = std.effects;\n\
         Entry = type { Entry(kind: u8, count: u64, flag: u8) };\n\
         public main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   first: Entry = .Entry(kind = 3, count = 40, flag = 1);\n\
         \x20   second: Entry = .Entry(kind = 0, count = 0, flag = 0);\n\
         \x20   bytes.copy_bytes(\n\
         \x20       count = 24,\n\
         \x20       source = bytes.bytes_of(at = first.pointer),\n\
         \x20       target = bytes.bytes_of(at = second.pointer),\n\
         \x20   );\n\
         \x20   (to = kind) = convert(x = second.kind, sign = .Unsigned, width = .Bits64);\n\
         \x20   (to = flag) = convert(x = second.flag, sign = .Unsigned, width = .Bits64);\n\
         \x20   exit(status = kind + second.count + flag)\n\
         };\n",
    );
}

/// The one conversion and no sum: the exit status is the converted field.
#[test]
fn a_conversion_of_a_field_moved_as_bytes_is_the_number() {
    agrees(
        "(Host, exit, Exited) = std.effects;\n\
         Entry = type { Entry(kind: u8, count: u64, flag: u8) };\n\
         public main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   first: Entry = .Entry(kind = 3, count = 40, flag = 1);\n\
         \x20   second: Entry = .Entry(kind = 0, count = 0, flag = 0);\n\
         \x20   bytes.copy_bytes(\n\
         \x20       count = 24,\n\
         \x20       source = bytes.bytes_of(at = first.pointer),\n\
         \x20       target = bytes.bytes_of(at = second.pointer),\n\
         \x20   );\n\
         \x20   (to = kind) = convert(x = second.kind, sign = .Unsigned, width = .Bits64);\n\
         \x20   exit(status = kind)\n\
         };\n",
    );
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
        "public half = function (raw: Pointer(Array(Byte, size(u64))), aligned: Aligned(u64, raw),\n\
         \x20                     access: Access(raw, [.Uninitialized; size(u64)], 1/2))\n\
         \x20   -> (at: Pointer(u64), access: Access(at, .Uninitialized, 1/2)) {\n\
         \x20   (at = bytes.value_at(raw, T = u64))\n\
         };\n",
    );
    assert!(out.text.contains("below part 1"), "{}", out.text);
}

#[test]
fn an_empty_cell_below_part_1_is_not_its_bytes() {
    let out = fails(
        "an_empty_cell_below_part_1_is_not_its_bytes",
        "LUS4019",
        "public half = function (word: Pointer(u64), access: Access(word, .Uninitialized, 1/2))\n\
         \x20   -> (raw: Pointer(Array(Byte, size(u64))),\n\
         \x20       access: Access(raw, [.Uninitialized; size(u64)], 1/2)) {\n\
         \x20   (raw = bytes.bytes_of(at = word))\n\
         };\n",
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
        "public half = function (word: Pointer(u64), content: Content(u64),\n\
         \x20                     access: Access(word, content, 1/2))\n\
         \x20   -> (raw: Pointer(Array(Byte, size(u64))),\n\
         \x20       access: Access(raw, bytes.content_bytes(content), 1/2)) {\n\
         \x20   (raw = bytes.bytes_of(at = word))\n\
         };\n",
    );
}

/// A cell that holds a value is its bytes at any part, and the bytes of a
/// value are the cell again at that part.
#[test]
fn a_full_cell_is_its_bytes_at_any_part() {
    passes(
        "a_full_cell_is_its_bytes_at_any_part",
        "memory = std.memory;\n\
         public half = function (word: Pointer(u64), held: ghost u64, part: Part,\n\
         \x20                     access: Access(word, held, part))\n\
         \x20   -> (raw: Pointer(Array(Byte, size(u64))),\n\
         \x20       access: Access(raw, bytes.content_bytes(held), part)) {\n\
         \x20   (raw = bytes.bytes_of(at = word))\n\
         };\n\
         public back = function (word: Pointer(u64), held: ghost u64, access: Access(word, held, 1/2))\n\
         \x20   -> (count: u64, access: Access(word, held, 1/2)) {\n\
         \x20   raw = bytes.bytes_of(at = word);\n\
         \x20   (number = seen) = memory.expose(at = raw);\n\
         \x20   peek(at = word)\n\
         };\n",
        &[],
    );
}

/// An empty cell at part 1 is its bytes, and empty bytes at part 1 are the
/// cell.
#[test]
fn an_empty_cell_at_part_1_is_its_bytes_and_back() {
    passes(
        "an_empty_cell_at_part_1_is_its_bytes_and_back",
        "public there = function (word: Pointer(u64), access: Access(word, .Uninitialized))\n\
         \x20   -> (raw: Pointer(Array(Byte, size(u64))),\n\
         \x20       access: Access(raw, [.Uninitialized; size(u64)])) {\n\
         \x20   (raw = bytes.bytes_of(at = word))\n\
         };\n",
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
        "public half = function (rows: Pointer(Array(Array(Byte, 2), 2)),\n\
         \x20                     held: ghost Array(Array(Byte, 2), 2),\n\
         \x20                     access: Access(rows, held, 1/2))\n\
         \x20   -> (raw: Pointer(Array(Byte, 4)), access: Access(raw, bytes.content_bytes(held, T = Array(Array(Byte, 2), 2)), 1/2)) {\n\
         \x20   (raw = bytes.bytes_of(at = rows))\n\
         };\n",
    );
    assert!(out.text.contains("full all the way down"), "{}", out.text);
    let out = run(
        "public half = function (words: Pointer(Array(u16, 2)), held: ghost Array(u16, 2),\n\
         \x20                     access: Access(words, held, 1/2))\n\
         \x20   -> (raw: Pointer(Array(Byte, 4)), access: Access(raw, bytes.content_bytes(held, T = Array(u16, 2)), 1/2)) {\n\
         \x20   (raw = bytes.bytes_of(at = words))\n\
         };\n",
    );
    assert_eq!(out.codes, vec!["LUS4019".to_string()], "{}", out.text);
    let out = run(
        "public half = function (T: Type, at: Pointer(T), held: ghost T, access: Access(at, held, 1/2))\n\
         \x20   -> (raw: Pointer(Array(Byte, size(T))),\n\
         \x20       access: Access(raw, bytes.content_bytes(held), 1/2)) {\n\
         \x20   (raw = bytes.bytes_of(at))\n\
         };\n",
    );
    assert_eq!(out.codes, vec!["LUS4019".to_string()], "{}", out.text);
}

/// An array whose cells are full is its bytes at any part, and any array is
/// at part 1.
#[test]
fn an_array_of_cells_is_its_bytes_at_any_part() {
    passes(
        "an_array_of_cells_is_its_bytes_at_any_part",
        "public half = function (words: Pointer(Array(u16, 2)), values: List(u16),\n\
         \x20                     long: length(values) == 2, filled: Filled(contents(values), T = Array(u16, 2)),\n\
         \x20                     access: Access(words, contents(values), 1/2))\n\
         \x20   -> (raw: Pointer(Array(Byte, 4)), access: Access(raw, bytes.content_bytes(contents(values), T = Array(u16, 2)), 1/2)) {\n\
         \x20   (raw = bytes.bytes_of(at = words))\n\
         };\n\
         public whole = function (rows: Pointer(Array(Array(Byte, 2), 2)),\n\
         \x20                      held: ghost Array(Array(Byte, 2), 2), access: Access(rows, held))\n\
         \x20   -> (raw: Pointer(Array(Byte, 4)), access: Access(raw, bytes.content_bytes(held, T = Array(Array(Byte, 2), 2)))) {\n\
         \x20   (raw = bytes.bytes_of(at = rows))\n\
         };\n",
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
        "(address) = std.memory;\n\
         public low = function (slot: Pointer(Pointer(u64)), p: ghost Pointer(u64), access: Access(slot, p))\n\
         \x20   -> (values: List(u8),\n\
         \x20       byte: content_at(contents(bytes.numbers(values)), 0) == .Initialized(bytes.number(n = bytes.value(b = bytes.piece(p, 0)))),\n\
         \x20       number: bytes.value(b = bytes.piece(p, 0)) == rem(div(address(at = p), pow2(8 * 0)), 256),\n\
         \x20       long: length(bytes.numbers(values)) == 8,\n\
         \x20       access: Access(bytes.bytes_of(at = slot), contents(bytes.numbers(values)))) {\n\
         \x20   frozen = bytes.freeze_bytes(count = 8, at = bytes.bytes_of(at = slot));\n\
         \x20   byte = frozen.pieces(0, p, 0, .Reflexivity);\n\
         \x20   (values = frozen.values, byte = byte, number = bytes.value_piece(p, 0, _),\n\
         \x20    long = frozen.long)\n\
         };\n",
        &[],
    );
}

/// Byte 0 of an address is not its byte 1.
#[test]
fn a_piece_is_not_another_byte_of_the_number() {
    fails(
        "a_piece_is_not_another_byte_of_the_number",
        "LUS2001",
        "(address) = std.memory;\n\
         public wrong = function (p: Pointer(u64))\n\
         \x20   -> bytes.value(b = bytes.piece(p, 0)) == rem(div(address(at = p), pow2(8 * 1)), 256) {\n\
         \x20   bytes.value_piece(p, 0, _)\n\
         };\n",
    );
}
