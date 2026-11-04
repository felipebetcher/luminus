//! A key is a closed value in each copy of its definition (`lang.md` 2.15):
//! a `match` on it is decided there, and a literal at a sign or a width that
//! is a key is one literal for each value of it (`lang.md` 2.11). Each
//! program is checked by the elaborator and then by the kernel.
//!
//! The library is the one of `std/` at the root of the repository.

use crate::std_lib;
use std_lib::{Out, run_main};

/// Every pass and the kernel accept the program.
fn accepted(text: &str) -> Out {
    let out = run_main(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    out
}

/// A `match` on a key of a type held at `ghost` is no `match` on an erased
/// value: each copy takes one branch.
#[test]
fn a_match_on_a_key_is_decided_in_each_copy() {
    accepted(
        "pub first = function (width: const Width) -> (x: Integer(.Unsigned, width)) {\n\
         \x20   match width {\n\
         \x20       .W8 { (x = 3) }\n\
         \x20       .W16 { (x = 4) }\n\
         \x20       .W32 { (x = 5) }\n\
         \x20       .W64 { (x = 6) }\n\
         \x20   }\n\
         };\n",
    );
}

/// A key's sign and width give the type of a literal: one per copy.
#[test]
fn a_literal_at_the_sign_and_the_width_of_keys_is_one_per_copy() {
    accepted(
        "pub zero = function (sign: const Sign, width: const Width) -> (x: Integer(sign, width)) {\n\
         \x20   (x = 0)\n\
         };\n\
         pub low = function (width: const Width) -> (x: Integer(.Signed, width)) {\n\
         \x20   (x = -100)\n\
         };\n",
    );
}

/// The literal fits each type the keys can give, or it is LUS2015 at the
/// first it does not fit.
#[test]
fn a_literal_at_a_key_fits_every_type_the_key_gives() {
    let out = run_main(
        "pub big = function (width: const Width) -> (x: Integer(.Unsigned, width)) {\n\
         \x20   (x = 300)\n\
         };\n",
    );
    assert_eq!(out.codes, vec!["LUS2015".to_string()], "{}", out.text);
    assert!(out.text.contains("does not fit `u8`"), "{}", out.text);
    let out = run_main(
        "pub minus = function (sign: const Sign) -> (x: Integer(sign, .W32)) {\n\
         \x20   (x = -1)\n\
         };\n",
    );
    assert_eq!(out.codes, vec!["LUS2015".to_string()], "{}", out.text);
    assert!(out.text.contains("does not fit `u32`"), "{}", out.text);
}

/// A sign or a width that is no key and no constructor still gives no type.
#[test]
fn a_literal_at_a_sign_that_is_no_key_cannot_be_typed() {
    let out = run_main(
        "pub zero = function (sign: Sign) -> (x: ghost Integer(sign, .W32)) {\n\
         \x20   (x = 0)\n\
         };\n",
    );
    assert_eq!(out.codes, vec!["LUS2002".to_string()], "{}", out.text);
}

/// `.ref` of a key is the address of its value in read-only static data,
/// read through its `Frozen` (`lang.md` 2.15). Two of one key are one
/// address.
#[test]
fn the_address_of_a_key_holds_its_value() {
    accepted(
        "(Ref) = std.memory;\n\
         pub read = function (n: const u64) -> (got: u64, same: Eq(got, n)) {\n\
         \x20   p = n.ref;\n\
         \x20   (got = p.deref)\n\
         };\n\
         pub twice = function (n: const u64) -> u64 {\n\
         \x20   p = n.ref;\n\
         \x20   q = n.ref;\n\
         \x20   one: Eq(p, q) = .Refl;\n\
         \x20   p.deref\n\
         };\n",
    );
}

/// A local constant is a constant too, and so is a field of a key.
#[test]
fn the_address_of_a_local_constant_and_of_a_field_of_a_key() {
    accepted(
        "(Ref) = std.memory;\n\
         pub local = function (a: u64) -> (got: u64, same: Eq(got, 40)) {\n\
         \x20   k: const u64 = 40;\n\
         \x20   q = k.ref;\n\
         \x20   (got = q.deref)\n\
         };\n\
         pub right = function (pair: const (left: u64, right: u64)) -> (got: u64, same: Eq(got, pair.right)) {\n\
         \x20   q = pair.right.ref;\n\
         \x20   (got = q.deref)\n\
         };\n",
    );
}
