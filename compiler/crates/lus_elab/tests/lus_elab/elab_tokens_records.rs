//! A record in a cell (`lang.md` 2.10 and 4.6), from source: the access to
//! a record is cut into its shell and one access for each field where a
//! field is asked, and mended from them where the whole is asked.

use crate::std_lib;
use std_lib::{Out, accepted, accepted_but, refused, refused_beside};

const FILE: &str = "elab_tokens_records";

/// A record of two words, and one whose constructor is its module's alone.
const POINT: &str = "\
public Point = type { Point(x: u64, y: u64) };
";

fn passes(name: &str, text: &str) -> Out {
    accepted(FILE, name, &format!("{POINT}{text}"))
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, &format!("{POINT}{text}"))
}

/// A read of `p.x` cuts the access to `p` (`lang.md` 2.10): the cell of `x`
/// is read through its own access, and the record is mended where the
/// result asks the access to it. Nothing was written, so the mend gives the
/// content the record was cut with.
#[test]
fn a_field_is_read_and_the_record_is_mended_as_it_was() {
    let out = passes(
        "a_field_is_read_and_the_record_is_mended_as_it_was",
        "public get = function (p: Pointer(Point), old: ghost Point, access: Access(p, old)) -> (got: u64, access) {\n\
         \x20   value = p.x;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.dump.contains("cut("), "{}", out.dump);
    assert!(out.dump.contains("mend("), "{}", out.dump);
}

/// A record is built in its cell field by field (`lang.md` 2.10): the
/// access to an empty cell is cut into empty cells, each is written, and
/// the record is mended where it is read whole, as the constructor applied
/// to what the cells hold. `deallocate` asks the cell empty, and a `Point` is of
/// class `free`: its content is forgotten.
#[test]
fn a_record_in_a_heap_cell_is_written_field_by_field_and_read_whole() {
    let out = passes(
        "a_record_in_a_heap_cell_is_written_field_by_field_and_read_whole",
        "public build = function (state: Heap) -> (state, first: u64, same: first == 3) {\n\
         \x20   .Some(value = (at = p)) = memory.allocate(T = Point).made else {\n\
         \x20       .None { (first = 3, same = .Reflexivity) }\n\
         \x20   };\n\
         \x20   mutable p.x = 3;\n\
         \x20   mutable p.y = 4;\n\
         \x20   whole = p.dereference;\n\
         \x20   memory.deallocate(at = p);\n\
         \x20   (first = whole.x, same = .Reflexivity)\n\
         };\n",
    );
    assert!(
        out.dump.contains("mend(Initialized(Point, Point(3, 4)),"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("= forget(Point, p,"), "{}", out.dump);
}

/// A record that is cut and whose fields nothing wrote is mended to the
/// content it was cut with, at any part (`lang.md` 2.10): a reader that
/// holds a half reads a field and gives the half back.
#[test]
fn a_record_cut_below_part_one_is_mended_as_it_was() {
    let out = passes(
        "a_record_cut_below_part_one_is_mended_as_it_was",
        "public get = function (p: Pointer(Point), old: ghost Point, read: Access(p, old, 1/2)) -> (got: u64, read) {\n\
         \x20   value = p.y;\n\
         \x20   (got = value)\n\
         };\n\
         public any = function (p: Pointer(Point), old: ghost Point, part: Part, read: Access(p, old, part)) -> (got: u64, read) {\n\
         \x20   value = p.y;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.dump.contains("1/2) = mend("), "{}", out.dump);
}

/// `p.x.pointer` is the address of the cell of a field, and a function that
/// takes it writes that cell alone (`lang.md` 2.10): its request cuts the
/// access to the record, and the record is mended with what it wrote.
#[test]
fn a_function_takes_the_address_of_one_field_and_writes_it() {
    let out = passes(
        "a_function_takes_the_address_of_one_field_and_writes_it",
        "public seven = function (at: Pointer(u64), old: ghost u64, access: Access(at, old)) -> (access: Access(at, 7)) {\n\
         \x20   mutable at.dereference = 7;\n\
         };\n\
         public caller = function (p: Pointer(Point), old: ghost Point, access: Access(p, old))\n\
         \x20   -> (access: Access(p, .Point(x = 7, y = old.y))) {\n\
         \x20   seven(at = p.x.pointer);\n\
         };\n",
    );
    assert!(out.dump.contains("seven(p.x.pointer,"), "{}", out.dump);
}

/// A cell of a some-type whose content is a variable: a field written,
/// alone or through its address, is cut through to the value, and the
/// record is mended at the parameters the content left out, which the shell
/// holds (`lang.md` 2.3 and 2.10).
#[test]
fn a_field_of_a_content_of_a_some_type_is_written_and_mended() {
    passes(
        "a_field_of_a_content_of_a_some_type_is_written_and_mended",
        "public Rows = type (T: linear Type = _, items: List(T)) { public Rows(count: u64, more: u64) };\n\
         public seven = function (at: Pointer(u64), old: ghost u64, access: Access(at, old)) -> (access: Access(at, 7)) {\n\
         \x20   mutable at.dereference = 7;\n\
         };\n\
         public through = function (p: Pointer(Rows(T = u64)), c: ghost Rows(T = u64), access: Access(p, c))\n\
         \x20   -> (after: ghost Rows(T = u64), access: Access(p, after)) {\n\
         \x20   seven(at = p.count.pointer);\n\
         };\n\
         public written = function (p: Pointer(Rows(T = u64)), c: ghost Rows(T = u64), access: Access(p, c))\n\
         \x20   -> (after: ghost Rows(T = u64), access: Access(p, after), same: after.items == c.items) {\n\
         \x20   mutable p.count = 7;\n\
         \x20   (same = .Reflexivity)\n\
         };\n",
    );
}

/// `move_right` of `lang.md` 2.10: one load and one store at the offset of
/// `x`. The result is found where the body ends: `x` from the content the
/// write left, and `moved` from the equation of `+`.
#[test]
fn a_field_is_read_and_written_and_the_result_finds_what_it_holds() {
    passes(
        "a_field_is_read_and_written_and_the_result_finds_what_it_holds",
        "public move_right = function (p: Pointer(Point), old: ghost Point, write: Access(p, old),\n\
         \x20                      fits: old.x + 1 < pow2(64))\n\
         \x20   -> (x: ghost u64, moved: x == old.x + 1, write: Access(p, .Point(x, y = old.y))) {\n\
         \x20   mutable p.x = p.x + 1;\n\
         };\n",
    );
}

/// A record that holds a token (`lang.md` 2.10): the token comes out at the
/// cut, is used by following the path, and goes back in where the record is
/// mended. After a write to the cell it guards and to the field that counts
/// it, the fact of the record is decided again.
#[test]
fn a_fact_of_a_record_is_decided_again_after_a_write() {
    let out = passes(
        "a_fact_of_a_record_is_decided_again_after_a_write",
        "public Counted = type {\n\
         \x20   Counted(count: u64, at: Pointer(u64), held: ghost u64, access: Access(at, held), ok: held == count),\n\
         };\n\
         public set = function (c: Pointer(Counted), old: ghost Counted, access: Access(c, old))\n\
         \x20   -> (after: ghost Counted, access: Access(c, after), same: after.count == 5) {\n\
         \x20   mutable c.count = 5;\n\
         \x20   at = c.at;\n\
         \x20   mutable at.dereference = 5;\n\
         \x20   (same = .Reflexivity)\n\
         };\n",
    );
    assert!(
        out.dump.contains("mend(Initialized(Counted, Counted(5,"),
        "{}",
        out.dump
    );
}

/// The same record with the count written and the cell it speaks of left
/// as it was: the fact of the record fails where the record is mended, and
/// the error names its field (LUS3002).
#[test]
fn a_fact_of_a_record_that_fails_names_its_field() {
    let out = fails(
        "a_fact_of_a_record_that_fails_names_its_field",
        "LUS3002",
        "public Counted = type {\n\
         \x20   Counted(count: u64, at: Pointer(u64), held: ghost u64, access: Access(at, held), ok: held == count),\n\
         };\n\
         public set = function (c: Pointer(Counted), old: ghost Counted, access: Access(c, old), other: u64)\n\
         \x20   -> (after: ghost Counted, access: Access(c, after)) {\n\
         \x20   mutable c.count = other;\n\
         };\n",
    );
    assert!(out.text.contains("`ok`"), "{}", out.text);
}

/// A local that holds a record and whose address is taken is a cell of the
/// frame (`lang.md` 2.10): a field is written through the address, the
/// record is read by name, and the cell ends at the `}` with its access
/// mended.
#[test]
fn a_local_record_is_written_through_the_address_of_a_field() {
    let out = passes(
        "a_local_record_is_written_through_the_address_of_a_field",
        "public demo = function () -> (got: u64, same: got == 5) {\n\
         \x20   point: Point = .Point(x = 1, y = 2);\n\
         \x20   p = point.pointer;\n\
         \x20   mutable p.x = 5;\n\
         \x20   after = point;\n\
         \x20   (got = after.x, same = .Reflexivity)\n\
         };\n",
    );
    assert!(
        out.dump.contains("mend(Initialized(Point, Point(5, 2)),"),
        "{}",
        out.dump
    );
}

/// A record inside a record (`lang.md` 4.6): a field of a field cuts the
/// outer record and then the inner one, and the outer is mended after the
/// inner where the whole is asked.
#[test]
fn a_field_of_a_field_cuts_both_records_and_mends_both() {
    let out = passes(
        "a_field_of_a_field_cuts_both_records_and_mends_both",
        "public Line = type { Line(from: Point, to: Point) };\n\
         public reach = function (line: Pointer(Line), old: ghost Line, access: Access(line, old))\n\
         \x20   -> (access: Access(line, .Line(from = old.from, to = .Point(x = old.to.x, y = 9)))) {\n\
         \x20   mutable line.to.y = 9;\n\
         };\n",
    );
    assert_eq!(out.dump.matches("cut(").count(), 2, "{}", out.dump);
    assert_eq!(out.dump.matches("mend(").count(), 2, "{}", out.dump);
}

/// The access to a record is found at an address that a fact in scope
/// proves the one asked (`lang.md` 4.6): the token is cast along the proof
/// and cut at the address the path is written with.
#[test]
fn a_record_is_cut_at_an_address_proved_the_same() {
    let out = passes(
        "a_record_is_cut_at_an_address_proved_the_same",
        "public get = function (p: Pointer(Point), q: Pointer(Point), old: ghost Point, same: Equal(q, p), access: Access(p, old))\n\
         \x20   -> (got: u64, access: Access(p, old)) {\n\
         \x20   value = q.x;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.dump.contains("cut(cast("), "{}", out.dump);
}

/// The pieces of a record are proved at its address, so they answer a
/// request for the whole whatever is known of the access to another record:
/// one that is neither proved at the address nor apart from it stops the
/// search only where nothing at the address answers (`lang.md` 4.6).
#[test]
fn a_record_is_mended_beside_an_access_not_proved_apart() {
    let out = passes(
        "a_record_is_mended_beside_an_access_not_proved_apart",
        "public Held = type { Held(at: Pointer(Point), value: ghost Point, access: Access(at, value)) };\n\
         public set = function (p: Pointer(Point), q: Pointer(Point), a: ghost Point, b: ghost Point,\n\
         \x20                   left: Access(p, a), right: Access(q, b))\n\
         \x20   -> (held: Held, right) {\n\
         \x20   mutable p.x = 1;\n\
         \x20   (held = .Held(at = p))\n\
         };\n",
    );
    assert!(out.dump.contains("mend("), "{}", out.dump);
}

/// A record whose field mentions another: the address of a block of `n`
/// cells.
const PAIR: &str = "public Pair = type { Pair(n: u64, at: Pointer(Array(u64, n))) };\n";

/// The cell of a field whose type mentions another field takes a value of
/// that type at any value of the other (`lang.md` 2.10): the two fields
/// are written one after the other, and the mend checks them against each
/// other.
#[test]
fn a_field_that_mentions_another_is_written_while_the_other_stands() {
    let out = passes(
        "a_field_that_mentions_another_is_written_while_the_other_stands",
        &format!(
            "{PAIR}public swap_in = function (p: Pointer(Pair), old: ghost Pair, access: Access(p, old), m: u64, to: Pointer(Array(u64, m)))\n\
             \x20   -> (access: Access(p, .Pair(n = m, at = to))) {{\n\
             \x20   mutable p.at = to;\n\
             \x20   mutable p.n = m;\n\
             }};\n"
        ),
    );
    assert!(
        out.dump.contains("mend(Initialized(Pair, Pair(m, to)),"),
        "{}",
        out.dump
    );
}

/// A read of such a cell gives the value of the field, whose type names
/// what the cell held of the field it mentions (`lang.md` 2.10).
#[test]
fn a_field_that_mentions_another_is_read_at_the_type_of_the_field() {
    passes(
        "a_field_that_mentions_another_is_read_at_the_type_of_the_field",
        &format!(
            "{PAIR}public first = function (p: Pointer(Pair), old: ghost Pair, access: Access(p, old))\n\
             \x20   -> (at: Pointer(Array(u64, old.n)), access) {{\n\
             \x20   found = p.at;\n\
             \x20   (at = found)\n\
             }};\n"
        ),
    );
}

/// A record whose type has a parameter, the items it holds, that the type
/// of its address leaves out, and that holds the access to its block: the
/// content of the block is what the items ask.
const STACK: &str = "\
public Stack = type (items: List(u64)) {
    Stack(
        count: u64,
        capacity: u64,
        buffer: Pointer(Array(u64, capacity)),
        length_ok: count == length(items),
        capacity_ok: natural(count) <= natural(capacity),
        buffer_access: Access(buffer, append(contents(items), [.Uninitialized; sub(capacity, count)])),
    ),
};
";

/// One store to a field, and a result that asks the whole with a content
/// the mend itself gives (`lang.md` 2.10): `after` is the constructor
/// applied to the fields as they are, and its items are the ones its type
/// says. The block is asked empty, and its cells are forgotten.
#[test]
fn a_store_to_one_field_and_the_whole_asked_with_the_content_the_mend_gives() {
    let out = accepted_but(
        FILE,
        "a_store_to_one_field_and_the_whole_asked_with_the_content_the_mend_gives",
        &format!(
            "{STACK}public clear = function (s: Pointer(Stack), held: ghost Stack, access: Access(s, held))\n\
             \x20   -> (after: ghost Stack(.Nil), access: Access(s, after)) {{\n\
             \x20   mutable s.count = 0;\n\
             }};\n"
        ),
        &[],
    );
    assert!(out.dump.contains("mend(Initialized("), "{}", out.dump);
    assert!(out.dump.contains("forget("), "{}", out.dump);
}

/// A store to a cell of the block, and the whole asked with the items the
/// store leaves (`lang.md` 2.10): the access to the block holds the old
/// content with one cell written, and the equation in scope says it is
/// what the new items ask. The token is cast along it.
#[test]
fn a_field_whose_content_needs_an_equation_in_scope_is_cast_along_it() {
    let out = accepted_but(
        FILE,
        "a_field_whose_content_needs_an_equation_in_scope_is_cast_along_it",
        &format!(
            "{STACK}public set = function (s: Pointer(Stack), held: ghost Stack, access: Access(s, held), index: u64, value: u64,\n\
             \x20                  in_bounds: index < length(held.items))\n\
             \x20   -> (after: ghost Stack(set_nth(held.items, index, value)), access: Access(s, after)) {{\n\
             \x20   mutable s.buffer[index] = value;\n\
             \x20   same_length = setting_element_keeps_length(held.items, index, value);\n\
             \x20   stored = update_inside_items_sets_element(held.items, [.Uninitialized; sub(held.capacity, held.count)], index, value, in_bounds);\n\
             }};\n"
        ),
        &[],
    );
    assert!(out.dump.contains("cast("), "{}", out.dump);
    // The content of the block is an erased array: the equation the cast
    // goes along is the one between the two arrays (`lang.md` 2.10).
    assert!(
        out.dump.contains("equal_contents_give_equal_arrays("),
        "{}",
        out.dump
    );
    assert!(!out.dump.contains("function (x: List("), "{}", out.dump);
}

/// The same with a hole in the equation (`lang.md` 3.1): the type of the
/// hole is fixed where the mend asks for the fact, so the hole is decided
/// there and the fact is read.
#[test]
fn an_equation_in_scope_whose_proof_holds_a_hole_is_read_by_the_mend() {
    accepted_but(
        FILE,
        "an_equation_in_scope_whose_proof_holds_a_hole_is_read_by_the_mend",
        &format!(
            "{STACK}public set = function (s: Pointer(Stack), held: ghost Stack, access: Access(s, held), index: u64, value: u64,\n\
             \x20                  in_bounds: index < length(held.items))\n\
             \x20   -> (after: ghost Stack(set_nth(held.items, index, value)), access: Access(s, after)) {{\n\
             \x20   mutable s.buffer[index] = value;\n\
             \x20   same_length = setting_element_keeps_length(held.items, index, value);\n\
             \x20   stored = update_inside_items_sets_element(held.items, [.Uninitialized; sub(held.capacity, held.count)], index, value, _);\n\
             }};\n"
        ),
        &[],
    );
}

/// A hole of such an equation that does not hold is the error, at the `_`,
/// and not the content the mend could not reach (LUS3001).
#[test]
fn a_hole_that_fails_in_an_equation_the_mend_needs_is_the_error() {
    let out = fails(
        "a_hole_that_fails_in_an_equation_the_mend_needs_is_the_error",
        "LUS3001",
        &format!(
            "{STACK}public set = function (s: Pointer(Stack), held: ghost Stack, access: Access(s, held), index: u64, value: u64,\n\
             \x20                  in_cap: natural(index) < natural(held.capacity))\n\
             \x20   -> (after: ghost Stack(set_nth(held.items, index, value)), access: Access(s, after)) {{\n\
             \x20   mutable s.buffer[index] = value;\n\
             \x20   same_length = setting_element_keeps_length(held.items, index, value);\n\
             \x20   stored = update_inside_items_sets_element(held.items, [.Uninitialized; sub(held.capacity, held.count)], index, value, _);\n\
             }};\n"
        ),
    );
    assert!(out.text.contains("index < length("), "{}", out.text);
}

// ---- what is refused ------------------------------------------------------------

/// The module of a record whose constructor is its own.
const SHAPES: &str = "\
(Pointer, Access) = std.memory;
public Size = type { Size(wide: u64, tall: u64) };
public make = function (at: Pointer(Size), access: Access(at, .Uninitialized)) -> (access: Access(at, .Size(wide = 1, tall = 2))) {
    mutable at.wide = 1;
    mutable at.tall = 2;
};
";

/// The access to a record is cut only where the constructor of the record
/// is visible (`lang.md` 2.10 and 2.9): outside its module a field of it is
/// LUS4022.
#[test]
fn a_field_asked_outside_the_module_of_its_record_is_refused() {
    let out = refused_beside(
        FILE,
        "a_field_asked_outside_the_module_of_its_record_is_refused",
        "LUS4022",
        &[("lib/shapes.lus", SHAPES)],
        "(Size) = std.shapes;\n\
         public get = function (s: Pointer(Size), old: ghost Size, access: Access(s, old)) -> (got: u64, access) {\n\
         \x20   value = s.wide;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.text.contains("only `shapes.lus` opens"), "{}", out.text);
}

/// A content that holds a token with no part is not cut below part 1
/// (LUS4019, `lang.md` 2.10): the token would come out shared.
#[test]
fn a_cut_below_part_one_of_a_content_that_holds_a_token_with_no_part_is_refused() {
    let out = fails(
        "a_cut_below_part_one_of_a_content_that_holds_a_token_with_no_part_is_refused",
        "LUS4019",
        "public Keeper = type { Keeper(count: u64, heap: Heap) };\n\
         public get = function (k: Pointer(Keeper), old: ghost Keeper, read: Access(k, old, 1/2)) -> (got: u64, read) {\n\
         \x20   value = k.count;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(
        out.text.contains("the content holds a `Heap`"),
        "{}",
        out.text
    );
}

/// A `Stake` has a part (`lang.md` 2.10 and 3.7): a content that holds one
/// is cut below part 1, and the stake comes out at its part scaled by the
/// part of the cell. A reader that holds a half reads a field and gives the
/// half back.
#[test]
fn a_cut_below_part_one_of_a_content_that_holds_a_stake_scales_the_stake() {
    let out = passes(
        "a_cut_below_part_one_of_a_content_that_holds_a_stake_scales_the_stake",
        "(Name) = std.logical;\n\
         (Stake) = std.invariant;\n\
         public Keeper = type (name: Name) { Keeper(count: u64, stake: Stake(name, 1/2)) };\n\
         public get = function (name: Name, k: Pointer(Keeper(name)), old: ghost Keeper(name),\n\
         \x20   read: Access(k, old, 1/2)) -> (got: u64, read) {\n\
         \x20   value = k.count;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.dump.contains("cut("), "{}", out.dump);
    assert!(out.dump.contains("Stake(name, 1/4)"), "{}", out.dump);
}

/// A `Device` and a `Seen` have a part too (`lang.md` 2.10 and 3.7): each
/// comes out of a cut below part 1 at its part scaled by the part of the
/// cell.
#[test]
fn a_cut_below_part_one_of_a_content_that_holds_a_device_or_a_seen_scales_it() {
    let out = passes(
        "a_cut_below_part_one_of_a_content_that_holds_a_device_scales_the_device",
        "(Device) = std.device;\n\
         public Keeper = type (reg: Pointer(u64)) { Keeper(count: u64, device: Device(reg, 1/2)) };\n\
         public get = function (reg: Pointer(u64), k: Pointer(Keeper(reg)), old: ghost Keeper(reg),\n\
         \x20   read: Access(k, old, 1/2)) -> (got: u64, read) {\n\
         \x20   value = k.count;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.dump.contains("cut("), "{}", out.dump);
    assert!(out.dump.contains("Device(u64, reg, 1/4)"), "{}", out.dump);
    let out = passes(
        "a_cut_below_part_one_of_a_content_that_holds_a_seen_scales_the_seen",
        "(Name) = std.logical;\n\
         (Seen) = std.atomic;\n\
         public Keeper = type (at: Pointer(u64), id: Name) { Keeper(count: u64, seen: Seen(at, id, 1/2)) };\n\
         public get = function (at: Pointer(u64), id: Name, k: Pointer(Keeper(at, id)), old: ghost Keeper(at, id),\n\
         \x20   read: Access(k, old, 1/2)) -> (got: u64, read) {\n\
         \x20   value = k.count;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.dump.contains("cut("), "{}", out.dump);
    assert!(out.dump.contains("Seen(at, id, 1/4)"), "{}", out.dump);
}

/// A record whose field was written while another stays empty is no record
/// yet: the whole asked there names the field that is empty (LUS4005).
#[test]
fn a_record_asked_whole_with_an_empty_field_names_the_field() {
    let out = fails(
        "a_record_asked_whole_with_an_empty_field_names_the_field",
        "LUS4005",
        "public half = function (p: Pointer(Point), access: Access(p, .Uninitialized)) -> (after: ghost Point, access: Access(p, after)) {\n\
         \x20   mutable p.x = 3;\n\
         };\n",
    );
    assert!(out.text.contains("`p.y` is uninit"), "{}", out.text);
}

/// Below part 1 a record is mended to the content it was cut with and to
/// no other (`lang.md` 2.10): asked whole with another content, it is
/// LUS4019.
#[test]
fn a_mend_to_another_content_below_part_one_is_refused() {
    let out = fails(
        "a_mend_to_another_content_below_part_one_is_refused",
        "LUS4019",
        "public other = function (p: Pointer(Point), old: ghost Point, new: ghost Point, read: Access(p, old, 1/2))\n\
         \x20   -> (got: u64, read: Access(p, new, 1/2)) {\n\
         \x20   value = p.x;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(
        out.text.contains("which needs part 1: 1/2 is here"),
        "{}",
        out.text
    );
}

/// Below part 1 the parameters that the type of a cell leaves out are not
/// chosen again (`lang.md` 2.10): a result that asks the whole with other
/// items than the record was cut with, and a content to find, is LUS4019.
#[test]
fn a_mend_that_would_change_the_content_below_part_one_is_refused() {
    let out = fails(
        "a_mend_that_would_change_the_content_below_part_one_is_refused",
        "LUS4019",
        &format!(
            "{STACK}public other = function (s: Pointer(Stack), held: ghost Stack, read: Access(s, held, 1/2))\n\
             \x20   -> (got: u64, after: ghost Stack(.Nil), read: Access(s, after, 1/2)) {{\n\
             \x20   count = s.count;\n\
             \x20   (got = count)\n\
             }};\n"
        ),
    );
    assert!(
        out.text.contains("which needs part 1: 1/2 is here"),
        "{}",
        out.text
    );
}

/// A record in a cell is forgotten field by field (`lang.md` 2.10): `deallocate`
/// asks the cell empty while the access to it is cut, each field of class
/// `free` is forgotten, and the record is mended empty at the type of its
/// cell, which `deallocate` names `T`.
#[test]
fn a_record_cut_by_field_is_forgotten_field_by_field_where_it_is_freed() {
    let out = passes(
        "a_record_cut_by_field_is_forgotten_field_by_field_where_it_is_freed",
        "public take = function (state: Heap, p: Pointer(Point), old: ghost Point, access: Access(p, old), allocation: Allocation(p))\n\
         \x20   -> (state, got: u64, same: got == old.x) {\n\
         \x20   got = p.x;\n\
         \x20   memory.deallocate(at = p);\n\
         \x20   (got)\n\
         };\n",
    );
    assert!(out.dump.contains("forget("), "{}", out.dump);
    assert!(out.dump.contains("mend("), "{}", out.dump);
}

/// A field used once must have been moved out before the record is
/// forgotten (`lang.md` 2.10): only a field of class `free` is. `free` asks
/// the cell of `inner` empty, and it still holds its value.
#[test]
fn a_record_freed_with_a_field_used_once_still_in_it_is_refused() {
    let out = fails(
        "a_record_freed_with_a_field_used_once_still_in_it_is_refused",
        "LUS3002",
        "public Once = linear type { Once(word: u64) };\n\
         public Kept = type { Kept(count: u64, inner: Once) };\n\
         public take = function (state: Heap, p: Pointer(Kept), old: ghost Kept, access: Access(p, old), allocation: Allocation(p))\n\
         \x20   -> (state, got: u64) {\n\
         \x20   got = p.count;\n\
         \x20   memory.deallocate(at = p);\n\
         \x20   (got)\n\
         };\n",
    );
    assert!(
        out.text.contains(
            "asks the field `inner` of `p` to hold `Uninitialized`, and its cell holds `old.inner`"
        ),
        "{}",
        out.text
    );
}

/// A result that is left out and is found where a path ends
/// (`lang.md` 2.3 and 2.5): `after` is asked with the items its type says
/// and its value still to find. Nothing was stored on these paths, so each
/// field holds what `held` has, and the record is mended to `held.items`
/// and `held.self`, which is the value `after` is then. The last two exits
/// stand in a branch of a `match` that bound locals, and one of them in the
/// `else` of a binding there.
#[test]
fn a_result_left_out_is_found_by_the_mend_at_an_exit_inside_a_branch() {
    let out = accepted(
        FILE,
        "a_result_left_out_is_found_by_the_mend_at_an_exit_inside_a_branch",
        &format!(
            "{STACK}public room = function (state: Heap, s: Pointer(Stack), held: ghost Stack, access: Access(s, held))\n\
             \x20   -> (state, after: ghost Stack(held.items), access: Access(s, after),\n\
             \x20       room: Maybe(natural(after.count) < natural(after.capacity))) {{\n\
             \x20   count = s.count;\n\
             \x20   capacity = s.capacity;\n\
             \x20   .No = count < capacity else {{\n\
             \x20       .Yes {{ (room = .Yes) }}\n\
             \x20   }};\n\
             \x20   match memory.allocate_array(count = 4, T = u64).made {{\n\
             \x20       .None {{ (room = .No) }}\n\
             \x20       .Some(value = (at = fresh)) {{\n\
             \x20           .Some(value = (at = other)) = memory.allocate_array(count = 4, T = u64).made else {{\n\
             \x20               .None {{\n\
             \x20                   memory.deallocate_array(at = fresh);\n\
             \x20                   (room = .No)\n\
             \x20               }}\n\
             \x20           }};\n\
             \x20           memory.deallocate_array(at = fresh);\n\
             \x20           memory.deallocate_array(at = other);\n\
             \x20           (room = .No)\n\
             \x20       }}\n\
             \x20   }}\n\
             }};\n"
        ),
    );
    assert!(
        out.dump.contains(
            "mend(Initialized((items: ghost List(u64), self: Stack(items)), (held.items, held.self)),"
        ),
        "{}",
        out.dump
    );
}

/// The same result where a path stored to a field before its exit: the
/// fields no longer hold what `held` has, so the record is mended as its
/// fields are, with the items the type of `after` says (`lang.md` 2.10).
/// `count` is then 0 and the items are still those of `held`: the block does
/// not hold what such a record asks of it, and the error is at that exit.
#[test]
fn a_result_left_out_at_an_exit_after_a_store_owes_the_facts_of_the_record() {
    let out = refused(
        FILE,
        "a_result_left_out_at_an_exit_after_a_store_owes_the_facts_of_the_record",
        "LUS3002",
        &format!(
            "{STACK}public room = function (state: Heap, s: Pointer(Stack), held: ghost Stack, access: Access(s, held))\n\
             \x20   -> (state, after: ghost Stack(held.items), access: Access(s, after), room: Maybe(Unit)) {{\n\
             \x20   match memory.allocate_array(count = 4, T = u64).made {{\n\
             \x20       .None {{\n\
             \x20           mutable s.count = 0;\n\
             \x20           (room = .No)\n\
             \x20       }}\n\
             \x20       .Some(value = (at = fresh)) {{\n\
             \x20           memory.deallocate_array(at = fresh);\n\
             \x20           (room = .Yes)\n\
             \x20       }}\n\
             \x20   }}\n\
             }};\n"
        ),
    );
    assert!(
        out.text
            .contains("`buffer_access` asks the cell to hold `append(held.items, replicate(sub(held.capacity, 0), Uninitialized))`"),
        "{}",
        out.text
    );
}

/// A trade, as `trade.lus` declares it, with no bound: what `make` keeps
/// and the function that makes the `Get` from it and a `Give`.
const TRADE: &str = "\
public external Trade: function (Give: tracked Type, Get: tracked Type) -> tracked Type;
public external make: tracked function (
    Give: tracked Type,
    Get: tracked Type,
    Kept: tracked Type,
    kept: Kept,
    step: tracked function (kept: Kept, give: Give) -> (get: Get),
) -> (trade: Trade(Give, Get));
";

/// What is kept of the access to a `Stack` while one cell of its block is
/// lent: the cells of its fields and its shell, and the block before the
/// cell and after it, each written at an address of the block.
const REST: &str = "\
Rest = function (s: Pointer(Stack), held: ghost Stack, index: Natural, in_bounds: index < length(held.items))
    -> tracked Type {
    (
        length_cell: Access(s.count.pointer, held.count),
        capacity_cell: Access(s.capacity.pointer, held.capacity),
        buffer_cell: Access(s.buffer.pointer, held.buffer),
        shell: memory.Shell(s, held),
        left: Access(
            at_offset(held.buffer, 0, count = index),
            take(index, append(contents(held.items), [.Uninitialized; sub(held.capacity, held.count)])),
        ),
        right: Access(
            at_offset(held.buffer, .Successor(index), count = sub(sub(held.capacity, index), 1)),
            drop(.Successor(index), append(contents(held.items), [.Uninitialized; sub(held.capacity, held.count)])),
        ),
    )
};
";

/// The same with the block after the cell left out.
const REST_NO_BACK: &str = "\
Rest = function (s: Pointer(Stack), held: ghost Stack, index: Natural, in_bounds: index < length(held.items))
    -> tracked Type {
    (
        length_cell: Access(s.count.pointer, held.count),
        capacity_cell: Access(s.capacity.pointer, held.capacity),
        buffer_cell: Access(s.buffer.pointer, held.buffer),
        shell: memory.Shell(s, held),
        left: Access(
            at_offset(held.buffer, 0, count = index),
            take(index, append(contents(held.items), [.Uninitialized; sub(held.capacity, held.count)])),
        ),
    )
};
";

/// The body of a function that lends the cell at `index` of the block of a
/// `Stack`, over one of the two `Rest` above.
const LEND: &str = "\
public lend = function (s: Pointer(Stack), held: ghost Stack, access: Access(s, held), index: u64,
                     in_bounds: index < length(held.items))
    -> (element: Pointer(u64), same: Equal(element, at_cell(held.buffer, index)),
        piece: Access(element, nth(held.items, index, in_bounds)),
        back: Trade(Access(element, nth(held.items, index, in_bounds)), Access(s, held))) {
    buffer = s.buffer;
    (cell = element, same = cell_at) = memory.index(at = buffer, i = index);
    item: ghost u64 = nth(held.items, index, in_bounds);
    cells = append(contents(held.items), [.Uninitialized; sub(held.capacity, held.count)]);
    any_bound = element_ignores_bound_proof(held.items, index, in_bounds, _);
    unchanged = writing_own_content_changes_nothing(index, c = cells);
    make(
        Give = Access(element, item),
        Get = Access(s, held),
        Kept = Rest(s, held, index, in_bounds),
        step = function () { },
    );
    (element)
};
";

/// A lambda with an empty body whose result is the access to a record
/// (`lang.md` 4.9): its kept part is the record cut by field and its block
/// cut around one cell, and the cell comes back as the `Give`. Where the
/// body ends the record is mended, and its `tracked` field, the access to
/// the block, is a request of that mend (`lang.md` 2.10): the block is
/// mended first, in the body of the lambda, from the two ranges and the
/// cell, each written at an address of the block and proved at the address
/// the mend names it by. The kept part is found field by field where the
/// lambda is given: the block is cut before the cell and after it, and the
/// range of one cell that is left is the cell the function gives.
#[test]
fn a_lambda_with_an_empty_body_mends_a_block_from_its_pieces_and_then_the_record() {
    let out = accepted_but(
        FILE,
        "a_lambda_with_an_empty_body_mends_a_block_from_its_pieces_and_then_the_record",
        &format!("{STACK}{TRADE}{REST}{LEND}"),
        &[],
    );
    assert!(out.dump.contains("as_array("), "{}", out.dump);
    assert!(
        out.dump.contains("pieces_around_new_value_are_update("),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("cell_of_offset_range_is_shifted_cell("),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("offset_of_offset("), "{}", out.dump);
}

/// The same where the kept part has no block after the cell: the body of
/// the lambda holds the block before the cell and the cell, which do not
/// cover the block, so the access the record holds is not mended and the
/// record is not either (LUS4018).
#[test]
fn a_lambda_whose_kept_part_lacks_a_piece_of_the_block_is_refused() {
    let out = refused(
        FILE,
        "a_lambda_whose_kept_part_lacks_a_piece_of_the_block_is_refused",
        "LUS4018",
        &format!("{STACK}{TRADE}{REST_NO_BACK}{LEND}"),
    );
    assert!(out.text.contains("buffer_access"), "{}", out.text);
}
