//! An address that is a `match` (`lang.md` 4.6), from source: a request
//! whose address is stuck on a local, or that an equation in scope ties to
//! an address stuck on one, is answered under each constructor of the
//! local. The tokens each case finds are taken apart in front of the
//! statement by a `match` on the local, and each comes out with the type
//! every case gives it.
//!
//! `peek` takes an access to a `u64` cell at any content and any part and
//! gives it back, as a function that only reads does. A read through
//! `.deref` is the same request with a content that is `.Init`.
//!
//! Where the kernel refuses a program here that the elaborator and the
//! passes over the core accept, what it says is written beside it.

mod std_lib;

use std_lib::{Out, accepted_but, refused};

const FILE: &str = "elab_tokens_cases";

/// The declarations every program here starts with.
const PEEK: &str = "\
pub extern peek: function (at: Ref(u64), c: Content(u64), access: Access(at, c, part = _))
    -> (value: u64, access);
";

/// The function of `lang.md` 4.6 that gives back the address of the larger
/// of two cells, with a fact of which one it is.
const PICK: &str = "\
pick = function (first: Ref(u64), second: Ref(u64), x: 0 u64, y: 0 u64,
                 left: Access(first, x, part = _), right: Access(second, y, part = _),
                 is_second: Dec(Lt(nat(x), nat(y))))
    -> (larger: Ref(u64),
        same: Eq(larger, match is_second { .Yes { second } .No { first } }),
        left, right) {
    match is_second {
        .Yes { (larger = second, same = .Refl) }
        .No { (larger = first, same = .Refl) }
    }
};
";

fn passes(name: &str, text: &str, refusals: &[&str]) -> Out {
    accepted_but(FILE, name, &format!("{PEEK}{PICK}{text}"), refusals)
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, &format!("{PEEK}{PICK}{text}"))
}

/// The address is a `match` on a parameter. Under `.Yes` it is `second`
/// and under `.No` it is `first`, so the access each case finds is taken
/// apart by case, and `peek` takes the one found. At the end each of
/// `left` and `right` is asked at its own address, which the tokens that
/// came out of the split are at by case: they are taken apart again. The
/// access to `third` has nothing to do with it and stays out.
#[test]
fn a_request_whose_address_is_a_match_is_answered_under_each_case() {
    let out = passes(
        "a_request_whose_address_is_a_match_is_answered_under_each_case",
        "pub larger = function (first: Ref(u64), second: Ref(u64), third: Ref(u64),\n\
         \x20                     x: 0 u64, y: 0 u64, z: 0 u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y),\n\
         \x20                     other: Access(third, z), is_second: Dec(Lt(nat(x), nat(y))))\n\
         \x20   -> (value: u64, left, right, other) {\n\
         \x20   at = match is_second { .Yes { second } .No { first } };\n\
         \x20   (value = got) = peek(at);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("case: (found: tracked Access("),
        "{}",
        out.dump
    );
    assert!(!out.dump.contains("rest'1: tracked"), "{}", out.dump);
}

/// The content of the access each case finds differs, `y` under `.Yes` and
/// `x` under `.No`: the token found holds `.Init` of the `match` of the
/// two, the head they share, so the cell is known to be full and the read
/// goes through. The kernel refuses the read: where it solves the
/// equation of the value read with the content, it reads every value the
/// stuck `match` was made beside, and the value read is one of them.
#[test]
fn a_read_whose_address_is_a_match_reads_the_content_each_case_has() {
    let out = passes(
        "a_read_whose_address_is_a_match_reads_the_content_each_case_has",
        "pub larger = function (first: Ref(u64), second: Ref(u64), x: 0 u64, y: 0 u64,\n\
         \x20                     left: Access(first, x, part = _), right: Access(second, y, part = _),\n\
         \x20                     is_second: Dec(Lt(nat(x), nat(y))))\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   at = match is_second { .Yes { second } .No { first } };\n\
         \x20   got = at.deref;\n\
         \x20   (value = got)\n\
         };\n",
        &["Mismatch at ``"],
    );
    assert!(
        out.dump
            .contains("Init(Integer(Unsigned, W64), match is_second"),
        "{}",
        out.dump
    );
}

/// The example of `lang.md` 4.6: the address `larger` is no `match`, and
/// the fact `same` ties it to one. Under each case `same` says which cell
/// `larger` is, so 3.2 proves the access of that cell at `larger`, and the
/// token is cast there.
#[test]
fn an_address_an_equation_ties_to_a_match_is_answered_under_each_case() {
    let out = passes(
        "an_address_an_equation_ties_to_a_match_is_answered_under_each_case",
        "pub use_it = function (first: Ref(u64), second: Ref(u64), x: 0 u64, y: 0 u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y),\n\
         \x20                     is_second: Dec(Lt(nat(x), nat(y))))\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   (larger) = pick(first, second, is_second);\n\
         \x20   (value = got) = peek(at = larger);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("cast(Ref(u64)"), "{}", out.dump);
}

/// The same example with the read the text writes, which the kernel
/// refuses as it refuses any read of a content that is a `match`.
#[test]
fn the_read_of_the_example_finds_the_access_under_each_case() {
    passes(
        "the_read_of_the_example_finds_the_access_under_each_case",
        "pub use_it = function (a: Ref(u64), b: Ref(u64), x: 0 u64, y: 0 u64,\n\
         \x20                     left: Access(a, x), right: Access(b, y),\n\
         \x20                     is_second: Dec(Lt(nat(x), nat(y))))\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   (larger) = pick(first = a, second = b, is_second);\n\
         \x20   value = larger.deref;\n\
         \x20   (value)\n\
         };\n",
        &["Mismatch at ``"],
    );
}

/// An address stuck on two locals: under `.Yes` of the first it is still a
/// `match` on the second, which is split in its turn.
#[test]
fn an_address_stuck_on_two_locals_is_split_on_each() {
    let out = passes(
        "an_address_stuck_on_two_locals_is_split_on_each",
        "pub three = function (p: Ref(u64), q: Ref(u64), r: Ref(u64), x: 0 u64, y: 0 u64, z: 0 u64,\n\
         \x20                    one: Access(p, x), two: Access(q, y), three: Access(r, z),\n\
         \x20                    outer: Dec(Lt(nat(x), nat(y))), inner: Dec(Lt(nat(y), nat(z))))\n\
         \x20   -> (value: u64, one, two, three) {\n\
         \x20   at = match outer { .Yes { match inner { .Yes { r } .No { q } } } .No { p } };\n\
         \x20   (value = got) = peek(at);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("match inner"), "{}", out.dump);
}

/// The read asks `Full` under each case, and under `.Yes` the access found
/// is the one of `second`, which is `.Uninit`. The goal that fails there is
/// the read's own, LUS4005 (`lang.md` 3.1 and 8), and the error says what
/// the content is stuck on and the case where it is not full.
#[test]
fn a_read_whose_case_is_not_full_shows_that_case() {
    let out = fails(
        "a_read_whose_case_is_not_full_shows_that_case",
        "LUS4005",
        "pub larger = function (first: Ref(u64), second: Ref(u64), x: 0 u64,\n\
         \x20                     left: Access(first, x), right: Access(second, .Uninit),\n\
         \x20                     is_second: Dec(Lt(nat(x), 5)))\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   at = match is_second { .Yes { second } .No { first } };\n\
         \x20   got = at.deref;\n\
         \x20   (value = got)\n\
         };\n",
    );
    assert!(
        out.text
            .contains("where `is_second` is `.Yes`: the content there is `.Uninit`"),
        "{}",
        out.text
    );
}

/// A scrutinee that is a call, which a branch learns nothing of, is not
/// split on (LUS9001): the program writes the `match` around the statement.
#[test]
fn a_scrutinee_that_is_no_local_is_not_split_on() {
    let out = fails(
        "a_scrutinee_that_is_no_local_is_not_split_on",
        "LUS9001",
        "pub larger = function (first: Ref(u64), second: Ref(u64), x: 0 u64, y: 0 u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y), n: u64, m: u64)\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   at = match n < m { .Yes { second } .No { first } };\n\
         \x20   (value = got) = peek(at);\n\
         \x20   (value = got)\n\
         };\n",
    );
    assert!(out.text.contains("write a `match` on"), "{}", out.text);
}

/// Nine locals in a row: past the eighth the checker stops, as a limit of
/// the compiler (LUS9006).
#[test]
fn an_address_stuck_on_more_than_eight_locals_is_a_limit_of_the_compiler() {
    let mut params = String::new();
    let mut address = String::from("second");
    for number in (1..=9).rev() {
        params.push_str(&format!(" d{number}: Dec(Lt(nat(x), nat(y))),"));
        address = format!("match d{number} {{ .Yes {{ {address} }} .No {{ first }} }}");
    }
    fails(
        "an_address_stuck_on_more_than_eight_locals_is_a_limit_of_the_compiler",
        "LUS9006",
        &format!(
            "pub deep = function (first: Ref(u64), second: Ref(u64), x: 0 u64, y: 0 u64,\n\
             \x20                   left: Access(first, x), right: Access(second, y),{params})\n\
             \x20   -> (value: u64, left, right) {{\n\
             \x20   at = {address};\n\
             \x20   (value = got) = peek(at);\n\
             \x20   (value = got)\n\
             }};\n"
        ),
    );
}
