//! An erased definition and where it may be mentioned (`lang.md` 1.3 and 2.2):
//! what the passes over the core report for a lemma called from runtime code.

mod elab_lib;

/// A lemma that matches on an erased value of a type with two constructors is
/// erased. Its result is a subsingleton, so a pattern binding of that result
/// reads nothing at runtime (`lang.md` 1.3, rule 5): the call stands in an
/// erased position, like the same call bound to a name.
#[test]
#[ignore = "LATER: K2b"]
fn a_pattern_binding_of_a_lemma_result_is_no_runtime_use_of_the_lemma() {
    let out = elab_lib::main(
        "Wrap = type Wrap { wrap(inside: Nat); };\n\
         Two = type Two { left; right(x: Nat); };\n\
         lemma = function (t: Two, n: Nat) -> Wrap {\n\
         \x20   match t { left => wrap(n), right(x) => wrap(x), };\n\
         };\n\
         pub by_pattern = function (t: Two, n: Nat, * v: Nat) -> Nat {\n\
         \x20   wrap(inside) = lemma(t, n);\n\
         \x20   v;\n\
         };\n\
         pub by_name = function (t: Two, n: Nat, * v: Nat) -> Nat {\n\
         \x20   w = lemma(t, n);\n\
         \x20   v;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), Vec::<String>::new());
}

/// The same lemma, when its result has a runtime field, is taken apart by a
/// runtime `match`: the binding is used, and the lemma is mentioned at runtime
/// by a function that is written to run (its `* v` says so, `lang.md` 1.3).
#[test]
#[ignore = "LATER: K2b"]
fn a_pattern_binding_that_reads_a_runtime_field_is_a_runtime_use_of_the_lemma() {
    let out = elab_lib::main(
        "Box = type Box { boxed(* inside: Nat); };\n\
         Two = type Two { left; right(x: Nat); };\n\
         lemma = function (t: Two, n: Nat) -> Box {\n\
         \x20   match t { left => boxed(n), right(x) => boxed(x), };\n\
         };\n\
         pub by_pattern = function (t: Two, n: Nat, * v: Nat) -> Nat {\n\
         \x20   boxed(inside) = lemma(t, n);\n\
         \x20   inside;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), vec!["LUS4002".to_string()]);
}
