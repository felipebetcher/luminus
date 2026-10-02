//! A read through a `Frozen` (`lang.md` 4.6), from source: a request for an
//! access that its call gives back, where only the fact is in scope, is
//! answered by `thaw` in front of the call, and what the call gives back is
//! frozen again by `freeze` after it.
//!
//! Where the kernel refuses a program here that the elaborator and the
//! passes over the core accept, what it says is written beside it.

mod memory_lib;

use memory_lib::{Out, accepted_but, refused};

const FILE: &str = "elab_tokens_frozen";

fn passes(name: &str, text: &str, refusals: &[&str]) -> Out {
    accepted_but(FILE, name, text, refusals)
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, text)
}

/// How many times `what` stands in `text`.
fn count(text: &str, what: &str) -> usize {
    text.matches(what).count()
}

/// A string literal has `Frozen(literal, bytes)` (`lang.md` 2.11), and
/// `puts` asks an access of any part that it gives back: `thaw` gives one
/// from the fact, and what `puts` gives back is frozen again.
#[test]
fn a_string_literal_is_read_through_its_frozen() {
    let out = passes(
        "a_string_literal_is_read_through_its_frozen",
        "pub say = function (host: Host) -> (host) {\n\
         \x20   puts(text = \"hello\");\n\
         };\n",
        &[],
    );
    assert_eq!(count(&out.dump, "thaw("), 1, "{}", out.dump);
    assert_eq!(count(&out.dump, "freeze("), 1, "{}", out.dump);
}

/// A `Frozen` is a fact, so a read through it leaves it in scope: the same
/// literal is read twice, by one `thaw` and one `freeze` each time.
#[test]
fn the_same_literal_is_read_twice() {
    let out = passes(
        "the_same_literal_is_read_twice",
        "pub say = function (host: Host) -> (host) {\n\
         \x20   text = \"hello\";\n\
         \x20   puts(text);\n\
         \x20   puts(text);\n\
         };\n",
        &[],
    );
    assert_eq!(count(&out.dump, "thaw("), 2, "{}", out.dump);
    assert_eq!(count(&out.dump, "freeze("), 2, "{}", out.dump);
}

/// A `Frozen` that a binder holds answers as the one of a literal does.
#[test]
fn a_frozen_that_is_a_binder_answers_a_read() {
    let out = passes(
        "a_frozen_that_is_a_binder_answers_a_read",
        "pub say = function (host: Host, text: Ref(Str), bytes: 0 Str, pinned: Frozen(text, bytes))\n\
         \x20   -> (host) {\n\
         \x20   puts(text);\n\
         };\n",
        &[],
    );
    assert_eq!(count(&out.dump, "thaw("), 1, "{}", out.dump);
    assert_eq!(count(&out.dump, "freeze("), 1, "{}", out.dump);
}

/// A cell of a machine integer is read through its `Frozen` too: a read is
/// a call that gives its access back (`lang.md` 2.10).
#[test]
fn a_cell_is_read_through_a_frozen() {
    let out = passes(
        "a_cell_is_read_through_a_frozen",
        "pub get = function (cell: Ref(u64), held: 0 u64, pinned: Frozen(cell, held))\n\
         \x20   -> (got: u64, same: Eq(got, held)) {\n\
         \x20   value = cell.deref;\n\
         \x20   (got = value, same = .Refl)\n\
         };\n",
        &[],
    );
    assert_eq!(count(&out.dump, "thaw("), 1, "{}", out.dump);
    assert_eq!(count(&out.dump, "freeze("), 1, "{}", out.dump);
}

/// A write changes what it takes, so no `Frozen` answers it: there is no
/// access (LUS4018, `lang.md` 4.6).
#[test]
fn a_write_through_a_frozen_is_refused() {
    let out = fails(
        "a_write_through_a_frozen_is_refused",
        "LUS4018",
        "pub poke = function (cell: Ref(u64), held: 0 u64, pinned: Frozen(cell, held)) {\n\
         \x20   mut cell.deref = 7;\n\
         };\n",
    );
    assert!(out.text.contains("there is no access"), "{}", out.text);
}
