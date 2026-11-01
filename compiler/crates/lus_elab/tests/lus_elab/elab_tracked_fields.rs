//! A value held `tracked` holds its fields by the table of `lang.md` 2.4: a
//! field declared `*` is held at `0`, so what is given to it is only
//! mentioned, and a field declared `1` is held `tracked`, so what is given
//! to it is used. A tracked function holds its binders and the fields of
//! its result the same way (`lang.md` 1.2). Each program is written over
//! `std/` as it is.

use crate::std_lib;
use std_lib::{Out, run};

/// A pair of a number and a token: in the program it is of class `1`.
fn pair(n: &str, text: &str) -> String {
    format!("pub extern Tok: tracked Type;\npub Pair = type {{ Pair(n: {n}, t: Tok) }};\n{text}")
}

fn accepted(text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    out
}

/// `k` is used once: the `*` field of the pair held `tracked` only
/// mentions it.
#[test]
fn a_field_declared_many_of_a_value_held_tracked_mentions_what_it_is_given() {
    accepted(&pair(
        "u64",
        "runs = function (k: 1 u64, t: Tok) -> (k, p: tracked Pair) {\n\
         \x20   (k, p = .Pair(n = k, t = t))\n\
         };\n\
         tracks = tracked function (k: 1 u64, t: Tok) -> (k, p: Pair) {\n\
         \x20   (k, p = .Pair(n = k, t = t))\n\
         };\n",
    ));
}

/// A binding written `tracked` holds the pair so too. Only the checker is
/// asked here: the kernel counts `k` in the value of such a binding, and
/// refuses it with `Marks`.
#[test]
fn a_binding_written_tracked_holds_a_field_declared_many_at_zero() {
    let out = run(&pair(
        "u64",
        "bound = function (k: 1 u64, t: Tok) -> (k, p: tracked Pair) {\n\
         \x20   p: tracked Pair = .Pair(n = k, t = t);\n\
         \x20   (k, p = p)\n\
         };\n",
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The same pair held at `1` is in the program, and its `*` field copies
/// `k`: `k` is counted `*` there (`lang.md` 1.1).
#[test]
fn a_field_declared_many_of_a_value_in_the_program_copies_what_it_is_given() {
    let out = run(&pair(
        "u64",
        "runs = function (k: 1 u64, t: Tok) -> (k, p: Pair) {\n\
         \x20   (k, p = .Pair(n = k, t = t))\n\
         };\n",
    ));
    assert_eq!(out.codes, vec!["LUS4001".to_string()], "{}", out.text);
    assert!(
        out.text.contains("`k` is used more than once"),
        "{}",
        out.text
    );
}

/// A field declared `1` of a value held `tracked` is held `tracked`, so
/// `k` is used there and in the result: twice.
#[test]
fn a_field_declared_one_of_a_value_held_tracked_uses_what_it_is_given() {
    for text in [
        "runs = function (k: 1 u64, t: Tok) -> (k, p: tracked Pair) {\n\
         \x20   (k, p = .Pair(n = k, t = t))\n\
         };\n",
        "tracks = tracked function (k: 1 u64, t: Tok) -> (k, p: Pair) {\n\
         \x20   (k, p = .Pair(n = k, t = t))\n\
         };\n",
    ] {
        let out = run(&pair("1 u64", text));
        assert_eq!(out.codes, vec!["LUS4001".to_string()], "{}", out.text);
        assert!(out.text.contains("is used more than once"), "{}", out.text);
    }
}
