//! Closed numbers compute in binary in both checkers (`lang.md` 2.11):
//! `mul`, `div` and `rem` of numbers far past a machine word are one step,
//! a `Nat` literal has no bound, and a `const` of large operands computes
//! its value. Each program is written over `std/` as it is.

mod std_lib;

use std_lib::run;

/// `2^64` squared, and the division and the remainder that undo it, past
/// any machine word.
#[test]
fn mul_div_and_rem_of_numbers_past_a_word_compute() {
    let out = run(
        "product: Eq(mul(18446744073709551616, 18446744073709551616), \
         340282366920938463463374607431768211456) = .Refl;\n\
         quotient: Eq(div(340282366920938463463374607431768211457, 18446744073709551616), \
         18446744073709551616) = .Refl;\n\
         remainder: Eq(rem(340282366920938463463374607431768211457, 18446744073709551616), 1) \
         = .Refl;\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A wrong product is refused.
#[test]
fn a_wrong_product_past_a_word_is_refused() {
    let out = run(
        "product: Eq(mul(18446744073709551616, 18446744073709551616), \
         340282366920938463463374607431768211457) = .Refl;\n",
    );
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// A `const` whose product, quotient and remainder are near the top of
/// `u64` computes each, and both checkers agree on the value.
#[test]
fn a_const_of_large_operands_computes() {
    let out = run(
        "big: u64 = 4294967295;\n\
         top: u64 = 18446744073709551615;\n\
         product: u64 = const { big * 4294967295 };\n\
         quotient: u64 = const { top / big };\n\
         remainder: u64 = const { top % 1000000007 };\n\
         product_is: Eq(nat(product), 18446744065119617025) = .Refl;\n\
         quotient_is: Eq(nat(quotient), 4294967297) = .Refl;\n\
         remainder_is: Eq(nat(remainder), 582344007) = .Refl;\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}
