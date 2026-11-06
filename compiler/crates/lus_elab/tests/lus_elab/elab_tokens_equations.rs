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

fn passes(name: &str, text: &str, refusals: &[&str]) -> Out {
    accepted_but(FILE, name, text, refusals)
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, text)
}

/// The equation is a binding with a name: `is` says that `q` is `p`, so the
/// access at `p` answers the read through `q`.
#[test]
fn an_equation_bound_to_a_name_answers_the_request() {
    let out = passes(
        "an_equation_bound_to_a_name_answers_the_request",
        &lus_testkit::program!("an_equation_bound_to_a_name_answers_the_request"),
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
        &lus_testkit::program!("an_equation_that_is_a_field_of_a_result_answers_the_request"),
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
        &lus_testkit::program!("an_equation_whose_proof_holds_a_hole_answers_the_request"),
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
        &lus_testkit::program!("two_holes_of_one_goal_are_one_proof_in_the_equation"),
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
        &lus_testkit::program!("an_equation_under_a_field_of_a_call_answers_the_request"),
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
        &lus_testkit::program!("a_hole_of_the_equation_that_fails_is_the_error"),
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
        &lus_testkit::program!("an_address_with_no_equation_is_not_known_to_be_the_one_held"),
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
        &lus_testkit::program!("a_branch_that_reads_through_a_whole_access_gives_it_back"),
        &[],
    );
}
