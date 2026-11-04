//! What an add in place owes of the rule of its cell (`lang.md` 4.10), from
//! source: `rmw` asks that the state is `.Open` and that no value of the
//! rule is `.Held`. A counter, whose rule is `.Open` at every value,
//! proves the second by a lemma. The flag of a mutex, `.Open` at 0 and
//! `.Held` elsewhere, has no such lemma, so an add on it is refused.

use crate::std_lib;
use lus_testkit::snapshot;
use std_lib::{Out, run_beside, snapshot_path};

const FILE: &str = "elab_atomic_add";

/// A cell under a rule and `rmw`, with the premises that `atomic.lus`
/// declares on the rule and on the state.
const ATOMIC: &str = "\
(Ref) = std.memory;
pub extern Name: ghost Type;
pub Phase = ghost type { pub Open, pub Held, pub Final };
pub extern Cell: function (
    at: Ref(u64),
    id: Name,
    rule: function (value: u64) -> Phase,
    value: u64,
) -> tracked Type;
pub Rmw = ghost type { pub Add, pub Sub };
pub rmw_value = function (op: Rmw, value: Nat, by: Nat) -> Nat {
    match op {
        .Add { add(value, by) }
        .Sub { sub(value, by) }
    }
};
pub RmwFits = function (op: Rmw, value: Nat, by: Nat) -> ghost Type {
    match op {
        .Add { Lt(add(value, by), pow2(64)) }
        .Sub { Le(by, value) }
    }
};
pub extern rmw: function (
    at: Ref(u64),
    by: u64,
    op: const Rmw,
    id: Name,
    rule: function (value: u64) -> Phase,
    value: ghost u64,
    open: Eq(rule(value), .Open),
    never_held: function (any: u64) -> Not(Eq(rule(any), .Held)),
    fits: RmwFits(op, nat(value), nat(by)),
    cell: Cell(at, id, rule, value),
) -> (
    old: u64,
    same: Eq(old, value),
    new: ghost u64,
    updated: Eq(nat(new), rmw_value(op, nat(value), nat(by))),
    cell: Cell(at, id, rule, new),
);
";

/// The names a test writes bare, and the two rules: the one of a counter,
/// and the one of the flag of a mutex, stated on the decision so that a
/// proof takes its two cases.
const NAMES: &str = "\
atomic = std.atomic;
(Name, Phase, Cell) = std.atomic;

pub counter = function (value: u64) -> Phase { .Open };

pub flag_of = function (value: u64, zero: Dec(Eq(value, 0))) -> Phase {
    match zero {
        .Yes { .Open }
        .No { .Held }
    }
};

pub flag = function (value: u64) -> Phase {
    flag_of(eq(a = value, b = 0))
};

flag_open = function (value: u64, zero: Dec(Eq(value, 0)), clear: Eq(value, 0))
    -> Eq(flag_of(zero), .Open) {
    match zero {
        .Yes { .Refl }
        .No(refutation = taken) { match taken(clear) { } }
    }
};
";

fn run(text: &str) -> Out {
    run_beside(&[("lib/atomic.lus", ATOMIC)], &format!("{NAMES}{text}"))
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
        "never_held = function (value: u64) -> Not(Eq(counter(value), .Held)) {\n\
         \x20   function (held: Eq(counter(value), .Held)) -> Empty {\n\
         \x20       match held { }\n\
         \x20   }\n\
         };\n\
         \n\
         pub bump = function (\n\
         \x20   at: Ref(u64),\n\
         \x20   id: Name,\n\
         \x20   value: ghost u64,\n\
         \x20   room: Lt(add(nat(value), 1), pow2(64)),\n\
         \x20   cell: Cell(at, id, counter, value),\n\
         ) -> (old: u64, new: ghost u64, cell: Cell(at, id, counter, new)) {\n\
         \x20   (old, new = after) = atomic.rmw(\n\
         \x20       at,\n\
         \x20       by = 1,\n\
         \x20       op = .Add,\n\
         \x20       open = .Refl,\n\
         \x20       never_held = never_held,\n\
         \x20       fits = room,\n\
         \x20   );\n\
         \x20   (old, new = after)\n\
         };\n",
    );
    assert!(out.dump.contains("never_held"), "{}", out.dump);
}

/// An add on the flag of a mutex, at 0, which is `.Open`. The call proves
/// `open` and gives nothing for `never_held`. The checker does not refute
/// an equation between phases by itself (`lang.md` 3.2): the premise is
/// left unproved, and the call is refused.
#[test]
fn an_add_on_the_flag_of_a_mutex_is_refused() {
    fails(
        "an_add_on_the_flag_of_a_mutex_is_refused",
        "LUS3002",
        "pub bump = function (\n\
         \x20   at: Ref(u64),\n\
         \x20   id: Name,\n\
         \x20   cell: Cell(at, id, flag, 0),\n\
         ) -> (old: u64, new: ghost u64, cell: Cell(at, id, flag, new)) {\n\
         \x20   (old, new = after) = atomic.rmw(\n\
         \x20       at,\n\
         \x20       by = 1,\n\
         \x20       op = .Add,\n\
         \x20       open = flag_open(eq(a = 0, b = 0, sign = .Unsigned, width = .W64), .Refl),\n\
         \x20   );\n\
         \x20   (old, new = after)\n\
         };\n",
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
        "not_held = function (value: u64, zero: Dec(Eq(value, 0)), held: Eq(flag_of(zero), .Held))\n\
         \x20   -> Empty {\n\
         \x20   match zero {\n\
         \x20       .Yes { match held { } }\n\
         \x20       .No { match held { } }\n\
         \x20   }\n\
         };\n",
    );
}
