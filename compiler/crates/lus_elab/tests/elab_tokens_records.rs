//! A record in a cell (`lang.md` 2.10 and 4.6), from source: the access to
//! a record is cut into its shell and one access for each field where a
//! field is asked, and mended from them where the whole is asked.

mod memory_lib;

use memory_lib::{Out, accepted, accepted_but, refused, refused_beside};

const FILE: &str = "elab_tokens_records";

/// A record of two words, and one whose constructor is its module's alone.
const POINT: &str = "\
pub Point = type { Point(x: u64, y: u64) };
";

/// What the kernel says of a definition whose type mentions `pow2(64)`:
/// it has no rule that computes it in binary.
const POW2: &str = "Limit at `function (w: Nat) -> Nat {\n    match w {\n        .Zero { 1 }\n        \
                    .Succ(w1) { add(self(w1), self(w1)) }\n    }\n}`";

fn passes(name: &str, text: &str) -> Out {
    accepted(FILE, name, &format!("{POINT}{text}"))
}

/// A program the kernel refuses where the elaborator accepts it, with what
/// the kernel says.
fn passes_but(name: &str, text: &str, refusals: &[&str]) -> Out {
    accepted_but(FILE, name, &format!("{POINT}{text}"), refusals)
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
        "pub get = function (p: Ref(Point), old: 0 Point, access: Access(p, old)) -> (got: u64, access) {\n\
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
/// to what the cells hold. `free` asks the cell empty, and a `Point` is of
/// class `*`: its content is forgotten.
#[test]
fn a_record_in_a_heap_cell_is_written_field_by_field_and_read_whole() {
    let out = passes(
        "a_record_in_a_heap_cell_is_written_field_by_field_and_read_whole",
        "pub build = function (state: Heap) -> (state, first: u64, same: Eq(first, 3)) {\n\
         \x20   .Some(value = (at = p)) = memory.alloc(T = Point).made else {\n\
         \x20       .None { (first = 3, same = .Refl) }\n\
         \x20   };\n\
         \x20   mut p.x = 3;\n\
         \x20   mut p.y = 4;\n\
         \x20   whole = p.deref;\n\
         \x20   memory.free(at = p);\n\
         \x20   (first = whole.x, same = .Refl)\n\
         };\n",
    );
    assert!(
        out.dump.contains("mend(Init(Point, Point(3, 4)),"),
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
        "pub get = function (p: Ref(Point), old: 0 Point, read: Access(p, old, 1/2)) -> (got: u64, read) {\n\
         \x20   value = p.y;\n\
         \x20   (got = value)\n\
         };\n\
         pub any = function (p: Ref(Point), old: 0 Point, part: 0 Part, read: Access(p, old, part)) -> (got: u64, read) {\n\
         \x20   value = p.y;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.dump.contains("1/2) = mend("), "{}", out.dump);
}

/// `p.x.ref` is the address of the cell of a field, and a function that
/// takes it writes that cell alone (`lang.md` 2.10): its request cuts the
/// access to the record, and the record is mended with what it wrote.
#[test]
fn a_function_takes_the_address_of_one_field_and_writes_it() {
    let out = passes_but(
        "a_function_takes_the_address_of_one_field_and_writes_it",
        "pub seven = function (at: Ref(u64), old: 0 u64, access: Access(at, old)) -> (access: Access(at, 7)) {\n\
         \x20   mut at.deref = 7;\n\
         };\n\
         pub caller = function (p: Ref(Point), old: 0 Point, access: Access(p, old))\n\
         \x20   -> (access: Access(p, .Point(x = 7, y = old.y))) {\n\
         \x20   seven(at = p.x.ref);\n\
         };\n",
        // The address of the field is bound in front of the call, and the
        // kernel does not read the binding of a built-in form through.
        &["Mismatch at `seven(at = p.x.ref)`"],
    );
    assert!(out.dump.contains("seven(p.x.ref,"), "{}", out.dump);
}

/// `move_right` of `lang.md` 2.10: one load and one store at the offset of
/// `x`. The result is found where the body ends: `x` from the content the
/// write left, and `moved` from the equation of `+`.
#[test]
fn a_field_is_read_and_written_and_the_result_finds_what_it_holds() {
    passes_but(
        "a_field_is_read_and_written_and_the_result_finds_what_it_holds",
        "pub move_right = function (p: Ref(Point), old: 0 Point, write: Access(p, old),\n\
         \x20                      fits: Lt(add(nat(old.x), 1), pow2(64)))\n\
         \x20   -> (x: 0 u64, moved: Eq(nat(x), add(nat(old.x), 1)), write: Access(p, .Point(x, y = old.y))) {\n\
         \x20   mut p.x = p.x + 1;\n\
         };\n",
        // The kernel counts `pow2(64)` in unary, and stops at its limit.
        &[POW2],
    );
}

/// A record that holds a token (`lang.md` 2.10): the token comes out at the
/// cut, is used by following the path, and goes back in where the record is
/// mended. After a write to the cell it guards and to the field that counts
/// it, the fact of the record is decided again.
#[test]
fn a_fact_of_a_record_is_decided_again_after_a_write() {
    let out = passes_but(
        "a_fact_of_a_record_is_decided_again_after_a_write",
        "pub Counted = type {\n\
         \x20   Counted(count: u64, at: Ref(u64), held: 0 u64, access: Access(at, held), ok: Eq(held, count)),\n\
         };\n\
         pub set = function (c: Ref(Counted), old: 0 Counted, access: Access(c, old))\n\
         \x20   -> (after: 0 Counted, access: Access(c, after), same: Eq(after.count, 5)) {\n\
         \x20   mut c.count = 5;\n\
         \x20   at = c.at;\n\
         \x20   mut at.deref = 5;\n\
         \x20   (same = .Refl)\n\
         };\n",
        // The address was read from a cell, and the kernel does not take
        // the access at the address the cell held for the access at what
        // was read.
        &["Mismatch at `mut at.deref = 5;`"],
    );
    assert!(
        out.dump.contains("mend(Init(Counted, Counted(5,"),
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
        "pub Counted = type {\n\
         \x20   Counted(count: u64, at: Ref(u64), held: 0 u64, access: Access(at, held), ok: Eq(held, count)),\n\
         };\n\
         pub set = function (c: Ref(Counted), old: 0 Counted, access: Access(c, old), other: u64)\n\
         \x20   -> (after: 0 Counted, access: Access(c, after)) {\n\
         \x20   mut c.count = other;\n\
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
        "pub demo = function () -> (got: u64, same: Eq(got, 5)) {\n\
         \x20   point: Point = .Point(x = 1, y = 2);\n\
         \x20   p = point.ref;\n\
         \x20   mut p.x = 5;\n\
         \x20   after = point;\n\
         \x20   (got = after.x, same = .Refl)\n\
         };\n",
    );
    assert!(
        out.dump.contains("mend(Init(Point, Point(5, 2)),"),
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
        "pub Line = type { Line(from: Point, to: Point) };\n\
         pub reach = function (line: Ref(Line), old: 0 Line, access: Access(line, old))\n\
         \x20   -> (access: Access(line, .Line(from = old.from, to = .Point(x = old.to.x, y = 9)))) {\n\
         \x20   mut line.to.y = 9;\n\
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
        "pub get = function (p: Ref(Point), q: Ref(Point), old: 0 Point, same: Eq(q, p), access: Access(p, old))\n\
         \x20   -> (got: u64, access: Access(p, old)) {\n\
         \x20   value = q.x;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.dump.contains("cut(cast("), "{}", out.dump);
}

/// A record whose field mentions another: the address of a block of `n`
/// cells.
const PAIR: &str = "pub Pair = type { Pair(n: u64, at: Ref(Array(u64, nat(n)))) };\n";

/// The cell of a field whose type mentions another field takes a value of
/// that type at any value of the other (`lang.md` 2.10): the two fields
/// are written one after the other, and the mend checks them against each
/// other.
#[test]
fn a_field_that_mentions_another_is_written_while_the_other_stands() {
    let out = passes(
        "a_field_that_mentions_another_is_written_while_the_other_stands",
        &format!(
            "{PAIR}pub swap_in = function (p: Ref(Pair), old: 0 Pair, access: Access(p, old), m: u64, to: Ref(Array(u64, nat(m))))\n\
             \x20   -> (access: Access(p, .Pair(n = m, at = to))) {{\n\
             \x20   mut p.at = to;\n\
             \x20   mut p.n = m;\n\
             }};\n"
        ),
    );
    assert!(
        out.dump.contains("mend(Init(Pair, Pair(m, to)),"),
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
            "{PAIR}pub first = function (p: Ref(Pair), old: 0 Pair, access: Access(p, old))\n\
             \x20   -> (at: Ref(Array(u64, nat(old.n))), access) {{\n\
             \x20   found = p.at;\n\
             \x20   (at = found)\n\
             }};\n"
        ),
    );
}

// ---- what is refused ------------------------------------------------------------

/// The module of a record whose constructor is its own.
const SHAPES: &str = "\
(Ref, Access) = std.memory;
pub Size = type { Size(wide: u64, tall: u64) };
pub make = function (at: Ref(Size), access: Access(at, .Uninit)) -> (access: Access(at, .Size(wide = 1, tall = 2))) {
    mut at.wide = 1;
    mut at.tall = 2;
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
         pub get = function (s: Ref(Size), old: 0 Size, access: Access(s, old)) -> (got: u64, access) {\n\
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
        "pub Keeper = type { Keeper(count: u64, heap: Heap) };\n\
         pub get = function (k: Ref(Keeper), old: 0 Keeper, read: Access(k, old, 1/2)) -> (got: u64, read) {\n\
         \x20   value = k.count;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(
        out.text.contains("the content holds a `memory.Heap`"),
        "{}",
        out.text
    );
}

/// A record whose field was written while another stays empty is no record
/// yet: the whole asked there names the field that is empty (LUS4005).
#[test]
fn a_record_asked_whole_with_an_empty_field_names_the_field() {
    let out = fails(
        "a_record_asked_whole_with_an_empty_field_names_the_field",
        "LUS4005",
        "pub half = function (p: Ref(Point), access: Access(p, .Uninit)) -> (after: 0 Point, access: Access(p, after)) {\n\
         \x20   mut p.x = 3;\n\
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
        "pub other = function (p: Ref(Point), old: 0 Point, new: 0 Point, read: Access(p, old, 1/2))\n\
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
