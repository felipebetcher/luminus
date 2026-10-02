//! What a request takes of the parts of an access (`lang.md` 4.6), from
//! source: a fixed part takes exactly that and leaves the rest, an open
//! part takes all that is held, two requests of any part of one access in
//! one call take a half each, and parts of one address are joined when
//! more is asked.

mod memory_lib;

use memory_lib::{Out, accepted, accepted_but, refused};

const FILE: &str = "elab_tokens_by_part";

/// Two functions that read: one takes any part of two accesses and gives
/// both back, and one takes a half and keeps it.
const READERS: &str = "\
pub both = function (a: Ref(u64), b: Ref(u64), x: 0 u64, y: 0 u64,
                     left: Access(a, x, part = _), right: Access(b, y, part = _))
    -> (first: u64, left, right) {
    value = a.deref;
    (first = value)
};
pub extern keep_half: function (at: Ref(u64), x: 0 u64, half: Access(at, x, 1/2));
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
        "pub twice = function (p: Ref(u64), x: 0 u64, access: Access(p, x)) -> (got: u64, access: Access(p, 5)) {\n\
         \x20   (first = seen) = both(a = p, b = p);\n\
         \x20   mut p.deref = 5;\n\
         \x20   (got = seen)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("split_part(u64, p, Init(u64, x), 1/2, 1/2,"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("join_part(u64, p, Init(u64, x), 1/2, 1/2,"),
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
        "pub lend = function (p: Ref(u64), x: 0 u64, access: Access(p, x)) -> (got: u64, rest: Access(p, x, 1/2)) {\n\
         \x20   keep_half(at = p);\n\
         \x20   value = p.deref;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("split_part(u64, p, Init(u64, x), 1/2, 1/2,"),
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
            "{READERS}pub twice = function (p: Ref(u64), x: 0 u64, part: 0 Part, read: Access(p, x, part)) -> (got: u64, read) {{\n\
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
        "pub all = function (p: Ref(u64), x: 0 u64, one: Access(p, x, 1/4), other: Access(p, x, 1/2))\n\
         \x20   -> (got: u64, read: Access(p, x, 3/4)) {\n\
         \x20   value = p.deref;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("join_part(u64, p, Init(u64, x), 1/4, 1/2,"),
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
        "pub write = function (p: Ref(u64), x: 0 u64, access: Access(p, x)) -> (rest: Access(p, 2, 1/2)) {\n\
         \x20   keep_half(at = p);\n\
         \x20   mut p.deref = 2;\n\
         };\n",
    );
    assert!(
        out.text
            .contains("`p.deref` needs part 1: 1/2 is here, 1/2 went to `keep_half` at line 12"),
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
        "pub swap = function (a: Ref(u64), b: Ref(u64), x: 0 u64, y: 0 u64, left: Access(a, x), right: Access(b, y))\n\
         \x20   -> (left: Access(a, y), right: Access(b, x)) {\n\
         \x20   first = a.deref;\n\
         \x20   second = b.deref;\n\
         \x20   mut a.deref = second;\n\
         \x20   mut b.deref = first;\n\
         };\n\
         pub twice = function (p: Ref(u64), x: 0 u64, access: Access(p, x)) -> (access: Access(p, x)) {\n\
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
/// a part (`lang.md` 3.7 and 4.6): a cell that holds a `Heap` is not
/// shared (LUS4019).
#[test]
fn a_split_of_a_content_that_holds_a_token_with_no_part_is_refused() {
    let out = fails(
        "a_split_of_a_content_that_holds_a_token_with_no_part_is_refused",
        "LUS4019",
        "pub Keeper = type { Keeper(count: u64, heap: Heap) };\n\
         pub extern share: function (at: Ref(Keeper), old: 0 Keeper, half: Access(at, old, 1/2));\n\
         pub give = function (k: Ref(Keeper), old: 0 Keeper, access: Access(k, old)) -> (rest: Access(k, old, 1/2)) {\n\
         \x20   share(at = k);\n\
         };\n",
    );
    assert!(
        out.text.contains("the content holds a `Heap`"),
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
        "pub more = function (p: Ref(u64), x: 0 u64, one: Access(p, x, 1/4)) -> (rest: Access(p, x, 1/4)) {\n\
         \x20   keep_half(at = p);\n\
         };\n",
    );
    assert!(
        out.text.contains("`half` needs part 1/2: 1/4 is here"),
        "{}",
        out.text
    );
}

/// A record whose content holds the access to its block, as `Vec` of
/// `vec.lus` does.
const BLOCK: &str = "\
pub Row = type (T: 1 Type, items: List(T)) {
    Row(
        len: u64,
        cap: u64,
        buf: Ref(Array(T, nat(cap))),
        len_ok: Eq(nat(len), length(items)),
        cap_ok: Le(nat(len), nat(cap)),
        buf_access: Access(buf, append(contents(items), [.Uninit; sub(nat(cap), nat(len))])),
    ),
};
";

/// What the kernel says of a function that cuts and mends the access to a
/// `Row`: it refuses a term the checker made there.
const ROW_KERNEL: &[&str] = &["Mismatch at ``"];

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
            "{READERS}{BLOCK}pub get = function (\n\
             \x20   T: * Type, row: Ref(Row(T = T)), held: 0 Row(T = T),\n\
             \x20   read: Access(row, held, part = _),\n\
             \x20   index: u64, in_bounds: Lt(nat(index), length(held.items)),\n\
             ) -> (got: T, same: Eq(got, nth(held.items, nat(index), in_bounds)), read) {{\n\
             \x20   any_bound = nth_same(held.items, nat(index), in_bounds, _);\n\
             \x20   (got = row.buf[index])\n\
             }};\n"
        ),
        ROW_KERNEL,
    );
    assert!(out.dump.contains("part_of("), "{}", out.dump);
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
            "{BLOCK}pub get = function (\n\
             \x20   T: * Type, row: Ref(Row(T = T)), held: 0 Row(T = T),\n\
             \x20   read: Access(row, held, part = _),\n\
             \x20   index: u64, in_block: Lt(nat(index), nat(held.cap)),\n\
             ) -> (got: T, read) {{\n\
             \x20   (got = row.buf[index])\n\
             }};\n"
        ),
    );
    assert!(out.text.contains("is not known to be full"), "{}", out.text);
}
