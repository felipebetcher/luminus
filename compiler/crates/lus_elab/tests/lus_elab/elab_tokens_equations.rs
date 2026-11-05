//! An access found by an equation of addresses (`lang.md` 4.6), from
//! source: a request at one address is answered by the access at another
//! when an equation in scope says the two are one address, and the token is
//! cast along the proof.
//!
//! The equation is a binding with a name, a field of a result that was
//! taken apart, or a fact whose proof holds a `_` that the checker decides
//! where the request needs it (`lang.md` 3.1, "When"). It may be about the
//! field of a call, which the pattern that took the call apart gave a name
//! (`lang.md` 3.2).
//!
//! `number`, `moved`, `moved_back` and `from_number` are declared here as
//! `address`, `with_address`, `moving_back_to_own_number_restores_address` and `from_exposed` of the
//! library are, with what a test needs of each.
//!
//! Where the kernel refuses a program here that the elaborator and the
//! passes over the core accept, what it says is written beside it.

use crate::std_lib;
use std_lib::{Out, accepted_but, refused};

const FILE: &str = "elab_tokens_equations";

/// The declarations every program here starts with.
const ADDRESSES: &str = "\
public external number: function (at: Pointer(u64)) -> u64;
public external moved: function (at: Pointer(u64), a: u64, not_null: natural(a) != 0)
    -> (to: Pointer(u64), same: number(at = to) == a);
public external moved_back: function (
    at: Pointer(u64) = _,
    a: u64,
    not_null: natural(a) != 0,
    same: natural(a) == natural(number(at)),
) -> Equal(moved(at, a, not_null = not_null).to, at);
public external from_number: function (a: u64, at: ghost Pointer(u64), same: natural(a) == natural(number(at)))
    -> (back: Pointer(u64), is: Equal(back, at));
";

fn passes(name: &str, text: &str, refusals: &[&str]) -> Out {
    accepted_but(FILE, name, &format!("{ADDRESSES}{text}"), refusals)
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, &format!("{ADDRESSES}{text}"))
}

/// The equation is a binding with a name: `is` says that `q` is `p`, so the
/// access at `p` answers the read through `q`.
#[test]
fn an_equation_bound_to_a_name_answers_the_request() {
    let out = passes(
        "an_equation_bound_to_a_name_answers_the_request",
        "public through = function (\n\
         \x20   p: Pointer(u64),\n\
         \x20   a: u64,\n\
         \x20   x: ghost u64,\n\
         \x20   not_null: natural(a) != 0,\n\
         \x20   same: natural(a) == natural(number(at = p)),\n\
         \x20   access: Access(p, x),\n\
         ) -> (got: u64, access: Access(p, x)) {\n\
         \x20   (to = q) = moved(at = p, a, not_null = not_null);\n\
         \x20   is = moved_back(a, not_null, same, at = p);\n\
         \x20   value = q.dereference;\n\
         \x20   (got = value)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("cast(Pointer(u64), p,"), "{}", out.dump);
}

/// The equation is a field of a result that was taken apart, and has no
/// name: `from_number` gives `back` and the fact that it is `p`. The proof
/// that its call leaves out is decided where the read needs the fact.
#[test]
fn an_equation_that_is_a_field_of_a_result_answers_the_request() {
    let out = passes(
        "an_equation_that_is_a_field_of_a_result_answers_the_request",
        "public through = function (p: Pointer(u64), x: ghost u64, access: Access(p, x))\n\
         \x20   -> (got: u64, access: Access(p, x)) {\n\
         \x20   a = number(at = p);\n\
         \x20   (back) = from_number(a, at = p);\n\
         \x20   value = back.dereference;\n\
         \x20   (got = value)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("cast(Pointer(u64), p,"), "{}", out.dump);
}

/// The proof of the equation holds a `_`: a hole whose type is fixed, so
/// it is decided at the read, from the hypotheses in scope where it stands.
#[test]
fn an_equation_whose_proof_holds_a_hole_answers_the_request() {
    let out = passes(
        "an_equation_whose_proof_holds_a_hole_answers_the_request",
        "public through = function (\n\
         \x20   p: Pointer(u64),\n\
         \x20   a: u64,\n\
         \x20   x: ghost u64,\n\
         \x20   not_null: natural(a) != 0,\n\
         \x20   same: natural(a) == natural(number(at = p)),\n\
         \x20   access: Access(p, x),\n\
         ) -> (got: u64, access: Access(p, x)) {\n\
         \x20   (to = q) = moved(at = p, a, not_null = not_null);\n\
         \x20   is = moved_back(a, not_null, _, at = p);\n\
         \x20   value = q.dereference;\n\
         \x20   (got = value)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("cast(Pointer(u64), p,"), "{}", out.dump);
}

/// The address that is read is the result of a call that left a proof out,
/// and the proof of the equation holds a `_` of the same goal. Each is
/// decided at the read, and two decided holes of one goal are one proof
/// (`lang.md` 3.1), so the equation is about the address that is read.
#[test]
fn two_holes_of_one_goal_are_one_proof_in_the_equation() {
    let out = passes(
        "two_holes_of_one_goal_are_one_proof_in_the_equation",
        "public through = function (\n\
         \x20   p: Pointer(u64),\n\
         \x20   a: u64,\n\
         \x20   x: ghost u64,\n\
         \x20   above: 0 < natural(a),\n\
         \x20   same: natural(a) == natural(number(at = p)),\n\
         \x20   access: Access(p, x),\n\
         ) -> (got: u64, access: Access(p, x)) {\n\
         \x20   (to = q) = moved(at = p, a);\n\
         \x20   is = moved_back(a, _, _, at = p);\n\
         \x20   value = q.dereference;\n\
         \x20   (got = value)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("cast(Pointer(u64), p,"), "{}", out.dump);
}

/// The equation is about an address moved twice: the first step is inside
/// the second, under the field of its result. Congruence is taken at the
/// field (`lang.md` 3.2), so the hypotheses of the two patterns bring the
/// equation to the names they bound.
#[test]
fn an_equation_under_a_field_of_a_call_answers_the_request() {
    let out = passes(
        "an_equation_under_a_field_of_a_call_answers_the_request",
        "public external moved_twice: function (\n\
         \x20   at: Pointer(u64) = _,\n\
         \x20   a: u64,\n\
         \x20   b: u64,\n\
         \x20   first: natural(a) != 0,\n\
         \x20   second: natural(b) != 0,\n\
         \x20   same: natural(b) == natural(number(at)),\n\
         ) -> Equal(moved(at = moved(at, a, not_null = first).to, a = b, not_null = second).to, at);\n\
         public through = function (\n\
         \x20   p: Pointer(u64),\n\
         \x20   a: u64,\n\
         \x20   b: u64,\n\
         \x20   x: ghost u64,\n\
         \x20   first: natural(a) != 0,\n\
         \x20   second: natural(b) != 0,\n\
         \x20   same: natural(b) == natural(number(at = p)),\n\
         \x20   access: Access(p, x),\n\
         ) -> (got: u64, access: Access(p, x)) {\n\
         \x20   (to = tagged) = moved(at = p, a, not_null = first);\n\
         \x20   (to = back) = moved(at = tagged, a = b, not_null = second);\n\
         \x20   is = moved_twice(a, b, first, second, same, at = p);\n\
         \x20   value = back.dereference;\n\
         \x20   (got = value)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("cast(Pointer(u64), p,"), "{}", out.dump);
}

/// A hole that the equation needs and that does not hold is the error, at
/// the `_`, and not the request that asked for its fact (`lang.md` 3.1,
/// "When"): nothing says that `a` is not zero.
#[test]
fn a_hole_of_the_equation_that_fails_is_the_error() {
    let out = fails(
        "a_hole_of_the_equation_that_fails_is_the_error",
        "LUS3001",
        "public through = function (\n\
         \x20   p: Pointer(u64),\n\
         \x20   a: u64,\n\
         \x20   x: ghost u64,\n\
         \x20   same: natural(a) == natural(number(at = p)),\n\
         \x20   access: Access(p, x),\n\
         ) -> (got: u64, access: Access(p, x)) {\n\
         \x20   (to = q) = moved(at = p, a);\n\
         \x20   is = moved_back(a, _, _, at = p);\n\
         \x20   value = q.dereference;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.text.contains("natural(a) != 0"), "{}", out.text);
}

/// With no equation in scope nothing says that `q` is the address of the
/// cell, and nothing says that the two are apart: the search stops with
/// the two addresses (LUS4008, `lang.md` 3.2, "The same address").
#[test]
fn an_address_with_no_equation_is_not_known_to_be_the_one_held() {
    let out = fails(
        "an_address_with_no_equation_is_not_known_to_be_the_one_held",
        "LUS4008",
        "public through = function (a: u64, not_null: natural(a) != 0) -> (got: u64) {\n\
         \x20   cell: u64 = 7;\n\
         \x20   p = cell.pointer;\n\
         \x20   (to = q) = moved(at = p, a, not_null = not_null);\n\
         \x20   value = q.dereference;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.text.contains("is `q`"), "{}", out.text);
}

/// A branch of a `match` that reads a cell through a whole access leaves
/// the access the read gives back (`lang.md` 2.6): its part is the literal
/// `linear`, which names nothing of the branch, so the token leaves it.
#[test]
fn a_branch_that_reads_through_a_whole_access_gives_it_back() {
    passes(
        "a_branch_that_reads_through_a_whole_access_gives_it_back",
        "public peek = function (at: Pointer(u64), x: ghost u64, n: u64, access: Access(at, x))\n\
         \x20   -> (value: u64, access) {\n\
         \x20   value: u64 = match std.machine.equal(a = n, b = n) {\n\
         \x20       .Yes { at.dereference }\n\
         \x20       .No { n }\n\
         \x20   };\n\
         \x20   (value)\n\
         };\n",
        &[],
    );
}
