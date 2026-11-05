//! A value held `tracked` holds its fields by the table of `lang.md` 2.4: a
//! field declared `free` is held at `ghost`, so what is given to it is only
//! mentioned, and a field declared `linear` is held `tracked`, so what is given
//! to it is used. A tracked function holds its binders and the fields of
//! its result the same way (`lang.md` 1.2). Each program is written over
//! `std/` as it is.

use crate::std_lib;
use std_lib::{Out, run};

/// A pair of a number and a token: in the program it is of class `linear`.
fn pair(n: &str, text: &str) -> String {
    format!(
        "public external Tok: tracked Type;\npublic Pair = type {{ Pair(n: {n}, t: Tok) }};\n{text}"
    )
}

fn accepted(text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    out
}

/// `k` is used once: the `free` field of the pair held `tracked` only
/// mentions it.
#[test]
fn a_field_declared_many_of_a_value_held_tracked_mentions_what_it_is_given() {
    accepted(&pair(
        "u64",
        "runs = function (k: linear u64, t: Tok) -> (k, p: tracked Pair) {\n\
         \x20   (k, p = .Pair(n = k, t = t))\n\
         };\n\
         tracks = tracked function (k: linear u64, t: Tok) -> (k, p: Pair) {\n\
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
        "bound = function (k: linear u64, t: Tok) -> (k, p: tracked Pair) {\n\
         \x20   p: tracked Pair = .Pair(n = k, t = t);\n\
         \x20   (k, p = p)\n\
         };\n",
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The same pair held at `linear` is in the program, and its `free` field copies
/// `k`: `k` is counted `free` there (`lang.md` 1.1).
#[test]
fn a_field_declared_many_of_a_value_in_the_program_copies_what_it_is_given() {
    let out = run(&pair(
        "u64",
        "runs = function (k: linear u64, t: Tok) -> (k, p: Pair) {\n\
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

/// A field declared `linear` of a value held `tracked` is held `tracked`, so
/// `k` is used there and in the result: twice.
#[test]
fn a_field_declared_one_of_a_value_held_tracked_uses_what_it_is_given() {
    for text in [
        "runs = function (k: linear u64, t: Tok) -> (k, p: tracked Pair) {\n\
         \x20   (k, p = .Pair(n = k, t = t))\n\
         };\n",
        "tracks = tracked function (k: linear u64, t: Tok) -> (k, p: Pair) {\n\
         \x20   (k, p = .Pair(n = k, t = t))\n\
         };\n",
    ] {
        let out = run(&pair("linear u64", text));
        assert_eq!(out.codes, vec!["LUS4001".to_string()], "{}", out.text);
        assert!(out.text.contains("is used more than once"), "{}", out.text);
    }
}
