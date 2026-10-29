//! A token found by a number (`lang.md` 4.6), from source: an argument of
//! type `Nat` or `Int` that a request fixes is the candidate's own when
//! 3.2 and 3.1 prove the two equal where the statement stands, and the
//! token is cast along the proof. One that is not proved equal is another
//! token.
//!
//! `Tok` and `Count` are tokens over a number, declared here with a call
//! that gives one and a call that takes it.

use crate::std_lib;
use std_lib::{Out, accepted, refused};

const FILE: &str = "elab_tokens_numbers";

/// The declarations every program here starts with.
const TOKENS: &str = "\
pub extern Tok: function (n: Nat) -> tracked Type;
pub extern make: tracked function (n: Nat) -> (tok: Tok(n));
pub extern take: tracked function (n: Nat, tok: Tok(n)) -> Unit;
pub extern Count: function (x: Int) -> tracked Type;
pub extern count: tracked function (x: Int) -> (tok: Count(x));
pub extern uncount: tracked function (x: Int, tok: Count(x)) -> Unit;
";

fn passes(name: &str, text: &str) -> Out {
    accepted(FILE, name, &format!("{TOKENS}{text}"))
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, &format!("{TOKENS}{text}"))
}

/// `same` says that `a` is `b`, so the token over `a` answers the request
/// for one over `b`, cast along the equation.
#[test]
fn a_nat_that_an_equation_proves_equal_answers_the_request() {
    let out = passes(
        "a_nat_that_an_equation_proves_equal_answers_the_request",
        "pub f = tracked function (a: Nat, b: Nat, same: Eq(a, b)) -> Unit {\n\
         \x20   make(n = a);\n\
         \x20   take(n = b)\n\
         };\n",
    );
    assert!(out.dump.contains("cast(Nat, a, b,"), "{}", out.dump);
}

/// No equation is in scope: two bounds prove `a` and `b` equal by 3.1.
#[test]
fn a_nat_that_arithmetic_proves_equal_answers_the_request() {
    let out = passes(
        "a_nat_that_arithmetic_proves_equal_answers_the_request",
        "pub f = tracked function (a: Nat, b: Nat, up: Le(a, b), down: Le(b, a)) -> Unit {\n\
         \x20   make(n = a);\n\
         \x20   take(n = b)\n\
         };\n",
    );
    assert!(out.dump.contains("cast(Nat, a, b,"), "{}", out.dump);
}

/// An `Int` is compared the same way.
#[test]
fn an_int_that_an_equation_proves_equal_answers_the_request() {
    let out = passes(
        "an_int_that_an_equation_proves_equal_answers_the_request",
        "pub f = tracked function (x: Int, y: Int, same: Eq(x, y)) -> Unit {\n\
         \x20   count(x = x);\n\
         \x20   uncount(x = y)\n\
         };\n",
    );
    assert!(out.dump.contains("cast(Int, x, y,"), "{}", out.dump);
}

/// Of the tokens over `a` and over `c`, only the first is proved the one
/// over `b`: it answers, and the other is left for the second call.
#[test]
fn a_nat_not_proved_equal_is_another_token() {
    passes(
        "a_nat_not_proved_equal_is_another_token",
        "pub f = tracked function (a: Nat, b: Nat, c: Nat, same: Eq(a, b)) -> Unit {\n\
         \x20   make(n = a);\n\
         \x20   make(n = c);\n\
         \x20   take(n = b);\n\
         \x20   take(n = c)\n\
         };\n",
    );
}

/// Nothing says that `a` is `b`: no token answers (LUS4018).
#[test]
fn a_nat_with_no_proof_answers_nothing() {
    let out = fails(
        "a_nat_with_no_proof_answers_nothing",
        "LUS4018",
        "pub f = tracked function (a: Nat, b: Nat) -> Unit {\n\
         \x20   make(n = a);\n\
         \x20   take(n = b)\n\
         };\n",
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
        "pub f = tracked function (a: Nat, b: Nat, c: Nat, one: Eq(a, b), other: Eq(c, b))\n\
         \x20   -> Unit {\n\
         \x20   make(n = a);\n\
         \x20   make(n = c);\n\
         \x20   take(n = b)\n\
         };\n",
    );
}
