//! What an add in place owes of the rule of its cell (`lang.md` 4.10), from
//! source: `read_modify_write` asks that the state is `.Open` and that no value of the
//! rule is `.Held`. A counter, whose rule is `.Open` at every value,
//! proves the second by a lemma. The flag of a mutex, `.Open` at 0 and
//! `.Held` elsewhere, has no such lemma, so an add on it is refused.

use crate::std_lib;
use lus_testkit::snapshot;
use std_lib::{Out, run_beside, snapshot_path};

const FILE: &str = "elab_atomic_add";

/// One program over `std/`, with the modules of `lib/` of this file's
/// programs beside it.
fn run(text: &str) -> Out {
    run_beside(&std_lib::beside(&lus_testkit::suite_dir!(), text))
}

fn passes(name: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    snapshot(&snapshot_path(FILE, &format!("{name}.core")), &out.dump);
    out
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(FILE, &format!("{name}.txt")), &out.text);
    out
}

/// No value of the rule of a counter is `.Held`: the lemma refutes the
/// equation at any value, and the add takes it by name. The kernel accepts
/// the lemma and the call.
#[test]
fn an_add_on_a_counter_is_accepted() {
    let out = passes(
        "an_add_on_a_counter_is_accepted",
        &lus_testkit::program!("an_add_on_a_counter_is_accepted"),
    );
    assert!(
        out.dump.contains("count_rule_is_never_held"),
        "{}",
        out.dump
    );
}

/// An add on the flag of a mutex, at 0, which is `.Open`. The call proves
/// `open` and gives nothing for `count_rule_is_never_held`. The checker does not refute
/// an equation between phases by itself (`lang.md` 3.2): the premise is
/// left unproved, and the call is refused.
#[test]
fn an_add_on_the_flag_of_a_mutex_is_refused() {
    fails(
        "an_add_on_the_flag_of_a_mutex_is_refused",
        "LUS3002",
        &lus_testkit::program!("an_add_on_the_flag_of_a_mutex_is_refused"),
    );
}

/// The lemma that the add asks has no proof on the rule of the flag: a
/// value that is not 0 is `.Held`, so the equation holds there and the
/// `match` with no case is refused.
#[test]
fn no_lemma_says_that_the_flag_of_a_mutex_is_never_held() {
    fails(
        "no_lemma_says_that_the_flag_of_a_mutex_is_never_held",
        "LUS2014",
        &lus_testkit::program!("no_lemma_says_that_the_flag_of_a_mutex_is_never_held"),
    );
}
