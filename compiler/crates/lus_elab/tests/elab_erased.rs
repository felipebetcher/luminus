//! An erased definition and where it may be mentioned (`lang.md` 1.2, 1.3
//! and 2.2), what a runtime `match` on an erased value may take apart, and
//! what a lambda may capture (`lang.md` 2.5): what the passes over the core
//! report, from source.

mod elab_lib;

/// A lemma whose result is of class `0` is erased by its type. A pattern
/// binding of its result reads nothing at runtime (`lang.md` 1.3, rule 5):
/// the call stands in an erased position, like the same call bound to a
/// name.
#[test]
fn a_binding_of_a_lemma_result_is_no_runtime_use_of_the_lemma() {
    let out = elab_lib::main(
        "Wrap = type { Wrap(inside: Nat) };\n\
         Two = type { Left, Right(x: Nat) };\n\
         lemma = function (t: Two, n: Nat) -> Wrap {\n\
         \x20   match t { .Left { .Wrap(n) } .Right(x) { .Wrap(x) } }\n\
         };\n\
         by_name = function (t: Two, n: Nat, v: u64) -> u64 {\n\
         \x20   w = lemma(t, n);\n\
         \x20   v\n\
         };\n\
         by_match = function (t: Two, n: Nat, v: u64) -> u64 {\n\
         \x20   match lemma(t, n) { .Wrap(inside) { v } }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), Vec::<String>::new());
}

/// A definition whose result has a runtime field runs, so a `match` in it
/// on an erased value of two constructors is reported where it stands, and
/// the definition is not erased without a word (`lang.md` 1.2).
#[test]
fn a_definition_whose_result_runs_reports_its_match_on_an_erased_value() {
    let out = elab_lib::main(
        "Box = type { Box(inside: u64) };\n\
         Two = type { Left, Right(x: u64) };\n\
         pick = function (t: 0 Two, n: u64) -> Box {\n\
         \x20   match t { .Left { .Box(inside = n) } .Right(x) { .Box(inside = x) } }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), vec!["LUS4003".to_string()]);
}

/// `x: 0 Box1` has one constructor, so a runtime `match` on it binds `n` as a
/// ghost, though a `u64` is of class `*` (`lang.md` 1.3, rule 5). A runtime
/// use of `n` is then the use of a ghost at runtime.
#[test]
fn a_runtime_match_on_an_erased_value_of_one_constructor_binds_ghosts() {
    let good = elab_lib::main(
        "Box1 = type { B(n: u64) };\n\
         good = function (x: 0 Box1, k: u64) -> u64 {\n\
         \x20   match x { .B(n) { k } }\n\
         };\n",
    );
    assert_eq!(good.codes(), Vec::<String>::new(), "{:?}", good.messages());
    assert_eq!(good.pass_codes(), Vec::<String>::new());
    let bad = elab_lib::main(
        "Box1 = type { B(n: u64) };\n\
         bad = function (x: 0 Box1) -> u64 {\n\
         \x20   match x { .B(n) { n } }\n\
         };\n",
    );
    assert_eq!(bad.codes(), Vec::<String>::new(), "{:?}", bad.messages());
    assert_eq!(bad.pass_codes(), vec!["LUS4001".to_string()]);
}

/// A lambda captures erased variables only (`lang.md` 2.5): `k` has bits,
/// so its mention in the body is LUS4004, and nothing else is reported.
#[test]
fn a_lambda_that_mentions_a_runtime_variable_outside_it_is_refused() {
    let out = elab_lib::main(
        "apply = function (f: function (y: u64) -> u64, v: u64) -> u64 { f(y = v) };\n\
         captures = function (k: u64) -> u64 {\n\
         \x20   apply(f = function (y) { k }, v = k)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), vec!["LUS4004".to_string()]);
}

/// A `0 function` produces no code: called in runtime code it is nothing,
/// and it may be called there when nothing it hands over has a size
/// (`lang.md` 2.2). `Token` is owned and has no size, so `touch` moves it
/// and costs nothing.
#[test]
fn a_zero_function_of_tokens_is_called_at_runtime() {
    let out = elab_lib::main(
        "Token = 1 type { Token };\n\
         extern touch: 0 function (t: Token) -> Token;\n\
         use_it = function (t: Token) -> Token { touch(t) };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert_eq!(out.pass_codes(), Vec::<String>::new());
}
