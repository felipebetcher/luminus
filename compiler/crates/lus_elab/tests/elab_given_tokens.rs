//! A token the program names at a call (`lang.md` 3.4 and 4.6): it is
//! checked in its place, and where an address the call writes before it is
//! proved the same as its own, it is cast to that address as a token the
//! search finds is.

mod std_lib;

use std_lib::run;

#[test]
fn a_token_given_by_name_is_cast_along_a_proof_of_its_address() {
    let out = run(
        "pub extern take4: function (p: Ref(u64), a: Access(p, .Init(4))) -> (a);\n\
         pub named = function (base: Ref(Array(u64, 2)), left: Ref(u64), same: Eq(left, at_cell(base, 0)),\n\
         \x20                    a: Access(at_cell(base, 0), .Init(4))) -> (a: Access(left, .Init(4))) {\n\
         \x20   take4(p = left, a = a);\n\
         };\n\
         pub found = function (base: Ref(Array(u64, 2)), left: Ref(u64), same: Eq(left, at_cell(base, 0)),\n\
         \x20                    a: Access(at_cell(base, 0), .Init(4))) -> (a: Access(left, .Init(4))) {\n\
         \x20   take4(p = left);\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A hypothesis in scope that only leaves an equation waiting with what a
/// call asks is no answer: the proof is a hole of 3.1.
#[test]
fn a_test_on_a_local_bound_to_a_match_is_no_proof_of_a_sum() {
    let out = run(
        "pub f = function (x: u64) -> u64 {\n\
         \x20   v: u64 = match x < 100 { .Yes { x + 5 } .No { x } };\n\
         \x20   match v < 1000 { .Yes { v + 7 } .No { v } }\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}
