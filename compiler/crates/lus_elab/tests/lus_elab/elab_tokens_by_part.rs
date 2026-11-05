//! What a request takes of the parts of an access (`lang.md` 4.6), from
//! source: a fixed part takes exactly that and leaves the rest, an open
//! part takes all that is held, two requests of any part of one access in
//! one call take a half each, and parts of one address are joined when
//! more is asked.

use crate::std_lib;
use std_lib::{Out, accepted, accepted_but, refused};

const FILE: &str = "elab_tokens_by_part";

/// Two functions that read: one takes any part of two accesses and gives
/// both back, and one takes a half and keeps it.
const READERS: &str = "\
public both = function (a: Pointer(u64), b: Pointer(u64), x: ghost u64, y: ghost u64,
                     left: Access(a, x, part = _), right: Access(b, y, part = _))
    -> (first: u64, left, right) {
    value = a.dereference;
    (first = value)
};
public external keep_half: function (at: Pointer(u64), x: ghost u64, half: Access(at, x, 1/2));
";

fn passes(name: &str, text: &str) -> Out {
    accepted(FILE, name, &format!("{READERS}{text}"))
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, &format!("{READERS}{text}"))
}

/// One access answers two requests of any part in one call (`lang.md`
/// 4.6): it is split in two halves, each request takes one, and both come
/// back. The write after the call asks part 1, and the halves are joined.
#[test]
fn two_readers_of_one_address_in_one_call_take_a_half_each() {
    let out = passes(
        "two_readers_of_one_address_in_one_call_take_a_half_each",
        "public twice = function (p: Pointer(u64), x: ghost u64, access: Access(p, x)) -> (got: u64, access: Access(p, 5)) {\n\
         \x20   (first = seen) = both(a = p, b = p);\n\
         \x20   mutable p.dereference = 5;\n\
         \x20   (got = seen)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("split_part(u64, p, Initialized(u64, x), 1/2, 1/2,"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("join_part(u64, p, Initialized(u64, x), 1/2, 1/2,"),
        "{}",
        out.dump
    );
}

/// A request of a fixed part takes exactly that part and leaves the rest
/// (`lang.md` 4.6): `keep_half` keeps a half, the read after it takes the
/// half that is left, and the result is that half.
#[test]
fn a_function_keeps_a_half_and_the_caller_reads_with_the_rest() {
    let out = passes(
        "a_function_keeps_a_half_and_the_caller_reads_with_the_rest",
        "public halve = function (p: Pointer(u64), x: ghost u64, access: Access(p, x)) -> (got: u64, rest: Access(p, x, 1/2)) {\n\
         \x20   keep_half(at = p);\n\
         \x20   value = p.dereference;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("split_part(u64, p, Initialized(u64, x), 1/2, 1/2,"),
        "{}",
        out.dump
    );
}

/// A part that is no literal is split and joined the same way: the two
/// halves of `part` are joined into their sum, which the arithmetic of
/// `lang.md` 3.1 proves is `part`, and the token is cast along the proof.
#[test]
fn a_part_that_is_a_variable_is_halved_and_joined() {
    let out = accepted(
        FILE,
        "a_part_that_is_a_variable_is_halved_and_joined",
        &format!(
            "{READERS}public twice = function (p: Pointer(u64), x: ghost u64, part: Part, read: Access(p, x, part)) -> (got: u64, read) {{\n\
             \x20   (first = seen) = both(a = p, b = p);\n\
             \x20   (got = seen)\n\
             }};\n"
        ),
    );
    assert!(out.dump.contains("part_half(part)"), "{}", out.dump);
    assert!(out.dump.contains("join_part("), "{}", out.dump);
}

/// A request of an open part takes all that is held (`lang.md` 4.6): what
/// is held is two parts of one address, which are joined first.
#[test]
fn a_request_of_any_part_takes_all_the_parts_that_are_held() {
    let out = passes(
        "a_request_of_any_part_takes_all_the_parts_that_are_held",
        "public all = function (p: Pointer(u64), x: ghost u64, one: Access(p, x, 1/4), other: Access(p, x, 1/2))\n\
         \x20   -> (got: u64, read: Access(p, x, 3/4)) {\n\
         \x20   value = p.dereference;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("join_part(u64, p, Initialized(u64, x), 1/2, 1/4,"),
        "{}",
        out.dump
    );
}

/// The part a request asks may be fixed only by the call, as `clone` of
/// `arc.lus` fixes the part of a handle: here `p` is solved by unifying
/// `Mark(p)` with the type of `m`. The split is written in front of the
/// statement, which is elaborated again under it (`lang.md` 4.6), so the
/// statement is undone first and `p` is no longer solved. The part the
/// split asks is written with what `p` was solved to, `1/2`, and holds no
/// unknown the checker would meet stale.
#[test]
fn a_part_fixed_only_by_the_call_is_split_after_its_statement_is_undone() {
    let out = passes(
        "a_part_fixed_only_by_the_call_is_split_after_its_statement_is_undone",
        "public Mark = type (p: Part) { public Mark };\n\
         peek = function (at: Pointer(u64), v: ghost u64, p: Part, mark: Mark(p), access: Access(at, v, p))\n\
         \x20   -> (got: u64, access) {\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n\
         public f = function (at: Pointer(u64), v: ghost u64, access: Access(at, v)) -> (got: u64, access) {\n\
         \x20   m: Mark(memory.part_half(1)) = .Mark;\n\
         \x20   (got) = peek(at, mark = m);\n\
         \x20   (got)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("split_part(u64, at, Initialized(u64, v), part_half(1), 1/2,"),
        "{}",
        out.dump
    );
}

// ---- what is refused ------------------------------------------------------------

/// A write asks part 1 (`lang.md` 2.10). After `keep_half` only a half is
/// here, and the error says where the other went (LUS4019).
#[test]
fn a_write_with_a_half_is_refused() {
    let out = fails(
        "a_write_with_a_half_is_refused",
        "LUS4019",
        "public write = function (p: Pointer(u64), x: ghost u64, access: Access(p, x)) -> (rest: Access(p, 2, 1/2)) {\n\
         \x20   keep_half(at = p);\n\
         \x20   mutable p.dereference = 2;\n\
         };\n",
    );
    assert!(
        out.text.contains(
            "`p.dereference` needs part 1: 1/2 is here, 1/2 went to `keep_half` at line 12"
        ),
        "{}",
        out.text
    );
}

/// A function of the program named `read` is no read of `memory.lus`: a
/// token it takes does not come back at its address by its name, and the
/// error says it went there (`lang.md` 4.6). What gives a token back is
/// what is called, not what it is called.
#[test]
fn a_function_named_read_keeps_the_half_it_takes() {
    let out = fails(
        "a_function_named_read_keeps_the_half_it_takes",
        "LUS4019",
        "public external read: function (at: Pointer(u64), x: ghost u64, half: Access(at, x, 1/2));\n\
         public write = function (p: Pointer(u64), x: ghost u64, access: Access(p, x)) -> (rest: Access(p, 2, 1/2)) {\n\
         \x20   read(at = p);\n\
         \x20   mutable p.dereference = 2;\n\
         };\n",
    );
    assert!(
        out.text
            .contains("`p.dereference` needs part 1: 1/2 is here, 1/2 went to `read` at line 13"),
        "{}",
        out.text
    );
}

/// Two requests of part 1 at one address in one call: the first takes the
/// whole access, and nothing is left for the second (LUS4019).
#[test]
fn the_same_address_twice_at_part_one_in_one_call_is_refused() {
    let out = fails(
        "the_same_address_twice_at_part_one_in_one_call_is_refused",
        "LUS4019",
        "public swap = function (a: Pointer(u64), b: Pointer(u64), x: ghost u64, y: ghost u64, left: Access(a, x), right: Access(b, y))\n\
         \x20   -> (left: Access(a, y), right: Access(b, x)) {\n\
         \x20   first = a.dereference;\n\
         \x20   second = b.dereference;\n\
         \x20   mutable a.dereference = second;\n\
         \x20   mutable b.dereference = first;\n\
         };\n\
         public twice = function (p: Pointer(u64), x: ghost u64, access: Access(p, x)) -> (access: Access(p, x)) {\n\
         \x20   swap(a = p, b = p);\n\
         };\n",
    );
    assert!(
        out.text
            .contains("needs part 1: nothing is here, 1 went to `swap` at line 19"),
        "{}",
        out.text
    );
}

/// An access is split by part only when every token its content holds has
/// a part (`lang.md` 3.7 and 4.6): a cell that holds a declared token
/// with no part is not shared (LUS4019).
#[test]
fn a_split_of_a_content_that_holds_a_token_with_no_part_is_refused() {
    let out = fails(
        "a_split_of_a_content_that_holds_a_token_with_no_part_is_refused",
        "LUS4019",
        "public external Ticket: tracked Type;\n\
         public Keeper = type { Keeper(count: u64, ticket: Ticket) };\n\
         public external share: function (at: Pointer(Keeper), old: ghost Keeper, half: Access(at, old, 1/2));\n\
         public give = function (k: Pointer(Keeper), old: ghost Keeper, access: Access(k, old)) -> (rest: Access(k, old, 1/2)) {\n\
         \x20   share(at = k);\n\
         };\n",
    );
    assert!(
        out.text.contains("the content holds a `Ticket`"),
        "{}",
        out.text
    );
}

/// More is asked than every part held sums to (LUS4019).
#[test]
fn a_part_asked_that_is_more_than_what_is_held_is_refused() {
    let out = fails(
        "a_part_asked_that_is_more_than_what_is_held_is_refused",
        "LUS4019",
        "public more = function (p: Pointer(u64), x: ghost u64, one: Access(p, x, 1/4)) -> (rest: Access(p, x, 1/4)) {\n\
         \x20   keep_half(at = p);\n\
         };\n",
    );
    assert!(
        out.text.contains("`half` needs part 1/2: 1/4 is here"),
        "{}",
        out.text
    );
}

/// A record with two fields, and a function that asks a half of a field of
/// it and a half of the whole, the field first.
const PAIR: &str = "\
public Pair = free type { public Pair(a: u64, b: u64) };
public two_halves_sum_to_whole = function (at: Pointer(Pair), x: Content(u64), y: Content(Pair),
                       one: Access(at.a.pointer, x, 1/2), all: Access(at, y, 1/2))
    -> (one, all) {
};
";

/// The request at the record is answered by the one access at its address,
/// so it takes its half first, and the field is cut from the other half,
/// whatever the order of the binders. A write of the whole after the call
/// asks part 1: the half cut by field is mended, and joined with the half
/// that came back whole (`lang.md` 4.6).
#[test]
fn a_half_of_a_field_and_a_half_of_the_record_in_one_call() {
    let out = passes(
        "a_half_of_a_field_and_a_half_of_the_record_in_one_call",
        &format!(
            "{PAIR}\
             public whole_after = function (p: Pointer(Pair), access: Access(p, .Initialized(_)))\n\
             \x20   -> (access: Access(p, .Initialized(.Pair(a = 1, b = 2)))) {{\n\
             \x20   two_halves_sum_to_whole(at = p);\n\
             \x20   mutable p.dereference = .Pair(a = 1, b = 2);\n\
             }};\n"
        ),
    );
    assert!(out.dump.contains("split_part(Pair, p,"), "{}", out.dump);
    assert!(out.dump.contains("join_part(Pair, p,"), "{}", out.dump);
}

/// Two functions that ask any part of a field of a record and of the whole
/// record, in both orders of the binders.
const ANY_PAIR: &str = "\
public Pair = free type { public Pair(a: u64, b: u64) };
public field_first = function (at: Pointer(Pair), x: Content(u64), y: Content(Pair),
                            one: Access(at.a.pointer, x, part = _), all: Access(at, y, part = _))
    -> (one, all) {
};
public whole_first = function (at: Pointer(Pair), x: Content(u64), y: Content(Pair),
                            all: Access(at, y, part = _), one: Access(at.a.pointer, x, part = _))
    -> (all, one) {
};
";

/// Two requests of an open part in one call, one at a field of a record
/// and one at the whole: one access answers both, so they take a half each
/// (`lang.md` 4.6). The access is split, one half goes whole to the request
/// at the record, and the field is cut from the other. Each function gives
/// back what it took, so the caller holds the whole access after the call:
/// the half cut by field is mended and joined with the other.
#[test]
fn any_part_of_a_field_and_of_the_record_in_one_call() {
    let out = passes(
        "any_part_of_a_field_and_of_the_record_in_one_call",
        &format!(
            "{ANY_PAIR}\
             public field = function (p: Pointer(Pair), access: Access(p, .Initialized(_))) -> (access) {{\n\
             \x20   field_first(at = p);\n\
             }};\n\
             public whole = function (p: Pointer(Pair), access: Access(p, .Initialized(_))) -> (access) {{\n\
             \x20   whole_first(at = p);\n\
             }};\n\
             public written = function (p: Pointer(Pair), access: Access(p, .Initialized(_)))\n\
             \x20   -> (access: Access(p, .Initialized(.Pair(a = 1, b = 2)))) {{\n\
             \x20   field_first(at = p);\n\
             \x20   whole_first(at = p);\n\
             \x20   mutable p.dereference = .Pair(a = 1, b = 2);\n\
             }};\n"
        ),
    );
    assert!(
        out.dump
            .contains("split_part(Pair, p, Initialized(Pair, _), 1/2, 1/2,"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("join_part(Pair, p,"), "{}", out.dump);
}

/// The same call on a local whose address is taken: the cell ends at the
/// `}` of its scope, which asks the access whole (`lang.md` 2.10). The half
/// cut by field is mended and joined there, as for any request of part 1,
/// with no write of the local before it.
#[test]
fn a_local_split_by_a_call_at_a_field_and_at_the_whole_ends_whole() {
    passes(
        "a_local_split_by_a_call_at_a_field_and_at_the_whole_ends_whole",
        &format!(
            "{ANY_PAIR}\
             public field = function () -> (got: u64) {{\n\
             \x20   b = Pair.Pair(a = 1, b = 2);\n\
             \x20   field_first(at = b.pointer);\n\
             \x20   (got = b.a)\n\
             }};\n\
             public whole = function () -> (got: u64) {{\n\
             \x20   b = Pair.Pair(a = 1, b = 2);\n\
             \x20   whole_first(at = b.pointer);\n\
             \x20   (got = b.b)\n\
             }};\n\
             public nothing_after = function () -> (got: u64) {{\n\
             \x20   b = Pair.Pair(a = 1, b = 2);\n\
             \x20   field_first(at = b.pointer);\n\
             \x20   (got = 3)\n\
             }};\n"
        ),
    );
}

/// A record whose content holds the access to its block, as `ArrayList` of
/// `array_list.lus` does.
const BLOCK: &str = "\
public Row = type (T: linear Type = _, items: List(T)) {
    Row(
        count: u64,
        capacity: u64,
        buffer: Pointer(Array(T, capacity)),
        length_ok: count == length(items),
        capacity_ok: natural(count) <= natural(capacity),
        buffer_access: Access(buffer, append(contents(items), [.Uninitialized; sub(capacity, count)])),
    ),
};
";

/// A token inside a content is used by following the path (`lang.md`
/// 2.10): the address of the block is read through `read`, cut by field,
/// and the element through the access to the block, which comes out of
/// `held` at the part of `read` and goes back where `read` is given back.
/// The value read is the item at the index, by conversion.
#[test]
fn a_read_through_a_field_of_a_record_held_at_any_part_goes_through_the_token_inside() {
    let out = accepted_but(
        FILE,
        "a_read_through_a_field_of_a_record_held_at_any_part_goes_through_the_token_inside",
        &format!(
            "{READERS}{BLOCK}public get = function (\n\
             \x20   T: free Type, solid: Solid(T), row: Pointer(Row(T = T)), held: ghost Row(T = T),\n\
             \x20   read: Access(row, held, part = _),\n\
             \x20   index: u64, in_bounds: index < length(held.items),\n\
             ) -> (got: T, same: got == nth(held.items, index, in_bounds), read) {{\n\
             \x20   any_bound = element_ignores_bound_proof(held.items, index, in_bounds, _);\n\
             \x20   (got = row.buffer[index])\n\
             }};\n"
        ),
        &[],
    );
    assert!(out.dump.contains("part_product("), "{}", out.dump);
    assert!(out.dump.contains("mend("), "{}", out.dump);
}

/// The same read at an index that is only inside the block: the cell there
/// is not known to be full, so it is not read (LUS4005).
#[test]
fn a_read_through_the_token_inside_of_a_cell_not_known_full_is_refused() {
    let out = fails(
        "a_read_through_the_token_inside_of_a_cell_not_known_full_is_refused",
        "LUS4005",
        &format!(
            "{BLOCK}public get = function (\n\
             \x20   T: free Type, solid: Solid(T), row: Pointer(Row(T = T)), held: ghost Row(T = T),\n\
             \x20   read: Access(row, held, part = _),\n\
             \x20   index: u64, in_block: natural(index) < natural(held.capacity),\n\
             ) -> (got: T, read) {{\n\
             \x20   (got = row.buffer[index])\n\
             }};\n"
        ),
    );
    assert!(out.text.contains("is not known to be full"), "{}", out.text);
}
