//! What a request takes of the parts of an `Allocation`, a `Stake` and a `Seen`
//! (`lang.md` 4.6), from source. Each is split and joined by part as an
//! access is, by its own declaration: a fixed part takes exactly that and
//! leaves the rest, two requests of any part in one call take a half each,
//! and parts are joined when more is asked than one of them has.

use crate::std_lib;
use lus_testkit::snapshot;
use std_lib::{Out, run_beside, snapshot_path};

const FILE: &str = "elab_tokens_stakes";

/// The `Stake` of an invariant with its two moves, as `invariant.lus`
/// declares them, and three functions that ask one: a half that is kept,
/// any part that comes back, and the whole.
const INVARIANT: &str = "\
(Part, part_sum) = std.memory;
public external Name: ghost Type;
public external Stake: function (name: Name, part: Part) -> tracked Type;
public external split_stake: tracked function (name: Name, p: Part, q: Part,
    stake: Stake(name, part_sum(p, q))) -> (left: Stake(name, p), right: Stake(name, q));
public external join_stake: tracked function (name: Name, p: Part, q: Part,
    left: Stake(name, p), right: Stake(name, q)) -> (stake: Stake(name, part_sum(p, q)));
public external keep_half: tracked function (name: Name, stake: Stake(name, 1/2));
public external open: tracked function (name: Name, stake: Stake(name, _)) -> (stake);
public external cancel: tracked function (name: Name, stake: Stake(name, 1));
public external send: tracked function (name: Name, state: (count: Natural, stake: Stake(name, 1/2)));
";

/// The `Seen` of an atomic cell with its two moves, as `atomic.lus` declares
/// them, a function that asks any part of it twice, and one that asks it
/// whole.
const ATOMIC: &str = "\
(Pointer, Part, part_sum) = std.memory;
(Name) = std.invariant;
public external Seen: function (at: Pointer(u64), id: Name, part: Part) -> tracked Type;
public external split_seen: tracked function (at: Pointer(u64), id: Name, p: Part, q: Part,
    seen: Seen(at, id, part_sum(p, q))) -> (left: Seen(at, id, p), right: Seen(at, id, q));
public external join_seen: tracked function (at: Pointer(u64), id: Name, p: Part, q: Part,
    left: Seen(at, id, p), right: Seen(at, id, q)) -> (seen: Seen(at, id, part_sum(p, q)));
public external twice: tracked function (at: Pointer(u64), id: Name, one: Seen(at, id, _),
    other: Seen(at, id, _)) -> (one, other);
public external unshare: tracked function (at: Pointer(u64), id: Name, seen: Seen(at, id, 1));
";

/// The names a test writes bare.
const NAMES: &str = "\
(Name, Stake, keep_half, open, cancel, send) = std.invariant;
(Seen, twice, unshare) = std.atomic;
public external keep_alloc: tracked function (at: Pointer(u64), half: Allocation(at, part = 1/2));
";

fn run(text: &str) -> Out {
    run_beside(
        &[("lib/invariant.lus", INVARIANT), ("lib/atomic.lus", ATOMIC)],
        &format!("{NAMES}{text}"),
    )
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

/// A request of a fixed part of a `Stake` takes exactly that part and
/// leaves the rest (`lang.md` 4.6 and 4.8): the whole is split, `keep_half`
/// keeps a half, and the result is the other.
#[test]
fn a_half_of_a_whole_stake_is_split_off() {
    let out = passes(
        "a_half_of_a_whole_stake_is_split_off",
        "public halve = tracked function (name: Name, stake: Stake(name, 1)) -> (rest: Stake(name, 1/2)) {\n\
         \x20   keep_half(name = name);\n\
         };\n",
    );
    assert!(
        out.dump.contains("split_stake(name, 1/2, 1/2,"),
        "{}",
        out.dump
    );
}

/// A record with a token field is built from the tokens in scope
/// (`lang.md` 2.10): the field asks a half of the `Stake`, the whole one in
/// scope is split for it, and the other half still opens the invariant.
#[test]
fn a_field_of_a_record_that_is_built_takes_a_half_of_the_stake() {
    let out = passes(
        "a_field_of_a_record_that_is_built_takes_a_half_of_the_stake",
        "public share = tracked function (name: Name, stake: Stake(name, 1)) -> (rest: Stake(name, 1/2)) {\n\
         \x20   send(name = name, state = (count = 0));\n\
         \x20   open(name = name);\n\
         };\n",
    );
    assert!(
        out.dump.contains("split_stake(name, 1/2, 1/2,"),
        "{}",
        out.dump
    );
}

/// Two parts of one `Stake` are joined when more is asked than one of them
/// has (`lang.md` 4.6): `cancel` asks the whole.
#[test]
fn two_halves_of_a_stake_are_joined_for_the_whole() {
    let out = passes(
        "two_halves_of_a_stake_are_joined_for_the_whole",
        "public end = tracked function (name: Name, left: Stake(name, 1/2), right: Stake(name, 1/2)) {\n\
         \x20   cancel(name = name);\n\
         };\n",
    );
    assert!(
        out.dump.contains("join_stake(name, 1/2, 1/2,"),
        "{}",
        out.dump
    );
}

/// A request of an open part takes all that is held (`lang.md` 4.6): two
/// parts of one `Stake` are joined first, and what comes back is their sum.
#[test]
fn a_request_of_any_part_of_a_stake_takes_all_the_parts() {
    let out = passes(
        "a_request_of_any_part_of_a_stake_takes_all_the_parts",
        "public look = tracked function (name: Name, one: Stake(name, 1/4), other: Stake(name, 1/2))\n\
         \x20   -> (all: Stake(name, 3/4)) {\n\
         \x20   open(name = name);\n\
         };\n",
    );
    assert!(
        out.dump.contains("join_stake(name, 1/4, 1/2,"),
        "{}",
        out.dump
    );
}

/// The `Stake` of another invariant is another token: it is neither split
/// nor joined for a request of this one.
#[test]
fn the_stake_of_another_invariant_is_not_taken() {
    let out = passes(
        "the_stake_of_another_invariant_is_not_taken",
        "public halve = tracked function (name: Name, other: Name, mine: Stake(name, 1), theirs: Stake(other, 1/2))\n\
         \x20   -> (rest: Stake(name, 1/2), theirs) {\n\
         \x20   keep_half(name = name);\n\
         };\n",
    );
    assert!(
        out.dump.contains("split_stake(name, 1/2, 1/2,"),
        "{}",
        out.dump
    );
    assert!(!out.dump.contains("split_stake(other"), "{}", out.dump);
}

/// Two requests of any part of one `Seen`, in one call, take a half each,
/// and the two halves that come back are joined where the whole is asked
/// (`lang.md` 4.6 and 4.10).
#[test]
fn two_requests_of_any_part_of_a_seen_take_a_half_each() {
    let out = passes(
        "two_requests_of_any_part_of_a_seen_take_a_half_each",
        "public look = tracked function (at: Pointer(u64), id: Name, seen: Seen(at, id, 1)) {\n\
         \x20   twice(at, id = id);\n\
         \x20   unshare(at, id = id);\n\
         };\n",
    );
    assert!(
        out.dump.contains("split_seen(at, id, 1/2, 1/2,"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("join_seen(at, id, 1/2, 1/2,"),
        "{}",
        out.dump
    );
}

/// An `Allocation` is split the same way, by `split_allocation` of `memory.lus`.
#[test]
fn a_half_of_a_whole_alloc_is_split_off() {
    let out = passes(
        "a_half_of_a_whole_alloc_is_split_off",
        "public halve = tracked function (p: Pointer(u64), allocation: Allocation(p)) -> (rest: Allocation(p, part = 1/2)) {\n\
         \x20   keep_alloc(at = p);\n\
         };\n",
    );
    assert!(out.dump.contains("split_allocation("), "{}", out.dump);
}

// ---- what is refused ------------------------------------------------------------

/// The whole `Stake` is asked and a half went away (`lang.md` 4.6): the
/// error says what is here and where the other part went (LUS4019).
#[test]
fn the_whole_stake_with_a_half_gone_is_refused() {
    let out = fails(
        "the_whole_stake_with_a_half_gone_is_refused",
        "LUS4019",
        "public end = tracked function (name: Name, stake: Stake(name, 1)) {\n\
         \x20   keep_half(name = name);\n\
         \x20   cancel(name = name);\n\
         };\n",
    );
    assert!(
        out.text
            .contains("needs part 1: 1/2 is here, 1/2 went to `keep_half`"),
        "{}",
        out.text
    );
}

/// A part that is more than what is held is not split off: a half is held
/// and three quarters are asked (LUS4019).
#[test]
fn more_than_the_part_held_is_refused() {
    fails(
        "more_than_the_part_held_is_refused",
        "LUS4019",
        "public external keep_most: tracked function (name: Name, stake: Stake(name, 3/4));\n\
         public halve = tracked function (name: Name, stake: Stake(name, 1/2)) {\n\
         \x20   keep_most(name = name);\n\
         };\n",
    );
}

/// The half of a part that is a variable is split off as a literal is
/// (`lang.md` 4.6): what is held is the sum of its two halves, which the
/// arithmetic of 3.1 proves, and the other half is the rest.
#[test]
fn a_half_of_a_part_that_is_a_variable_is_split_off() {
    let out = passes(
        "a_half_of_a_part_that_is_a_variable_is_split_off",
        "public external keep: tracked function (name: Name, q: Part, stake: Stake(name, q));\n\
         public halve = tracked function (name: Name, mine: Part, stake: Stake(name, mine))\n\
         \x20   -> (rest: Stake(name, memory.part_half(mine))) {\n\
         \x20   keep(name = name, q = memory.part_half(mine));\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("split_stake(name, part_half(mine), part_half(mine),"),
        "{}",
        out.dump
    );
}

/// A part that the call does not write and that another of its tokens fixes
/// is split off as a written one is (`lang.md` 4.6), as in `clone` of
/// `arc.lus`. `q` of `.Held` is fixed by the `Ticket`, and the `Stake` at `q`
/// is a half of the one held. The split stands in front of the statement,
/// which is elaborated again under it, where the unknown of `q` is solved
/// no more: the part split off is `part_half(mine)` and not that unknown,
/// which stood for nothing there (LUS9003).
#[test]
fn a_part_that_another_token_fixes_is_split_off_in_front_of_its_statement() {
    let out = passes(
        "a_part_that_another_token_fixes_is_split_off_in_front_of_its_statement",
        "public external Ticket: function (part: Part) -> tracked Type;\n\
         public Held = tracked type (name: Name) {\n\
         \x20   public Held(q: Part, ticket: Ticket(q), stake: Stake(name, q)),\n\
         };\n\
         public halve = tracked function (name: Name, mine: Part,\n\
         \x20   ticket: Ticket(memory.part_half(mine)), stake: Stake(name, mine))\n\
         \x20   -> (held: Held(name), rest: Stake(name, memory.part_half(mine))) {\n\
         \x20   (held = .Held(ticket = ticket))\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("split_stake(name, part_half(mine), part_half(mine),"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("Held(name, part_half(mine), ticket, name'1)"),
        "{}",
        out.dump
    );
}

/// The value of a loop takes a captured token in two halves (`lang.md`
/// 2.14): the checker splits the `Stake` for the two fields, both halves go
/// into the value, and the exit leaves nothing of it.
#[test]
fn the_value_of_a_loop_takes_a_captured_stake_in_two_halves() {
    let out = passes(
        "the_value_of_a_loop_takes_a_captured_stake_in_two_halves",
        "public two_halves_sum_to_whole = function (name: Name, n: u64, stake: Stake(name, 1))\n\
         \x20   -> (count: u64, one: Stake(name, 1/2), other: Stake(name, 1/2)) {\n\
         \x20   loop (i: u64 = n) unbounded {\n\
         \x20       match std.machine.equal(a = i, b = 0) {\n\
         \x20           .Yes { (count = i) }\n\
         \x20           .No { self(i = 0) }\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
    assert!(
        out.dump.contains("split_stake(name, 1/2, 1/2,"),
        "{}",
        out.dump
    );
}
