//! A token found by a number (`lang.md` 4.6), from source: an argument of
//! type `Natural` or `Integer` that a request fixes is the candidate's own when
//! 3.2 and 3.1 prove the two equal where the statement stands, and the
//! token is cast along the proof. One that is not proved equal is another
//! token.
//!
//! `Tok` and `Count` are tokens over a number, declared here with a call
//! that gives one and a call that takes it.

use crate::std_lib;
use std_lib::{Out, accepted, refused};

const FILE: &str = "elab_tokens_numbers";

fn passes(name: &str, text: &str) -> Out {
    accepted(FILE, name, text)
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, text)
}

/// `same` says that `a` is `b`, so the token over `a` answers the request
/// for one over `b`, cast along the equation.
#[test]
fn a_nat_that_an_equation_proves_equal_answers_the_request() {
    let out = passes(
        "a_nat_that_an_equation_proves_equal_answers_the_request",
        &lus_testkit::program!("a_nat_that_an_equation_proves_equal_answers_the_request"),
    );
    assert!(out.dump.contains("cast(Natural, a, b,"), "{}", out.dump);
}

/// No equation is in scope: two bounds prove `a` and `b` equal by 3.1.
#[test]
fn a_nat_that_arithmetic_proves_equal_answers_the_request() {
    let out = passes(
        "a_nat_that_arithmetic_proves_equal_answers_the_request",
        &lus_testkit::program!("a_nat_that_arithmetic_proves_equal_answers_the_request"),
    );
    assert!(out.dump.contains("cast(Natural, a, b,"), "{}", out.dump);
}

/// An `Integer` is compared the same way.
#[test]
fn an_int_that_an_equation_proves_equal_answers_the_request() {
    let out = passes(
        "an_int_that_an_equation_proves_equal_answers_the_request",
        &lus_testkit::program!("an_int_that_an_equation_proves_equal_answers_the_request"),
    );
    assert!(out.dump.contains("cast(Integer, x, y,"), "{}", out.dump);
}

/// Of the tokens over `a` and over `c`, only the first is proved the one
/// over `b`: it answers, and the other is left for the second call.
#[test]
fn a_nat_not_proved_equal_is_another_token() {
    passes(
        "a_nat_not_proved_equal_is_another_token",
        &lus_testkit::program!("a_nat_not_proved_equal_is_another_token"),
    );
}

/// Nothing says that `a` is `b`: no token answers (LUS4018).
#[test]
fn a_nat_with_no_proof_answers_nothing() {
    let out = fails(
        "a_nat_with_no_proof_answers_nothing",
        "LUS4018",
        &lus_testkit::program!("a_nat_with_no_proof_answers_nothing"),
    );
    assert!(out.text.contains("no `Tok(b)`"), "{}", out.text);
}

/// Both tokens are proved the one over `b`: the search does not choose
/// (LUS4020).
#[test]
fn two_nats_proved_equal_are_two_answers() {
    fails(
        "two_nats_proved_equal_are_two_answers",
        "LUS4020",
        &lus_testkit::program!("two_nats_proved_equal_are_two_answers"),
    );
}
