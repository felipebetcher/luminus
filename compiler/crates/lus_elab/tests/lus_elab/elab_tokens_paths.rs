//! Tokens where paths of control meet (`lang.md` 2.6, 2.14 and 4.6), from
//! source: what the branches of a `match` leave, what a binding with exits
//! leaves, and what a loop leaves of the tokens it captures.
//!
//! Every test runs over one small library, the module `std.tokens`: a
//! declared token type and one with an argument, functions that make one,
//! take one and give one back, a function that never returns, and a
//! `tracked type` with two constructors.
//!
//! A program that passes leaves the dump of its core beside this file, and a
//! program that is refused leaves the text of its error: the code, the
//! message, the place and what the row of the code shows.

use crate::elab_lib;
use std::path::PathBuf;

use lus_diag::text::render_text;
use lus_elab::{dump, passes, top};
use lus_testkit::{repo_root, snapshot};

/// The prelude, as the library writes it.
const PRELUDE: &str = "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
     public Unit = free type { public Unit };\n\
     public Bool = free type { public False, public True };\n\
     public Empty = type { };\n\
     public Content = ghost type (T: Type) { public Uninitialized, public Initialized(value: T) };\n\
     public Equal = type (T: Type = _, left: T, right: T) { public Reflexivity: Self(left, left) };\n";

/// The machine: `u64` and one value of it, a number that runs, which a
/// loop counts down, and a type with three constructors.
const MACHINE: &str = crate::machine!(
    "public one: u64 = 1;\n\
     public Count = free type { public Done, public More(rest: Self) };\n\
     public Three = free type { public A, public B, public C };\n"
);

/// The library of tokens.
///
/// `Token` is a declared type of class `tracked`, and `Stake(n)` one with
/// an argument. `make` gives a token and `take` uses one up, both tracked.
/// `say` runs and gives back the token it takes, as an effect does. `spend`
/// runs and uses the token up, `keep` gives it back beside a value, and
/// `halt` takes it and never returns. `decide` is a test that runs.
///
/// `stake` gives a `Stake(n)`, `claim` takes one, and `raise` takes one and
/// gives the next. `Maybe` is a `tracked type` with two constructors, of
/// which one holds a token, and `drop_maybe` takes one.
///
/// `Slot(id, content)` is a token whose type says what a cell holds, as an
/// access does. `fill` takes one with any content and gives it back full,
/// `drain` takes one with any content, `full_of_zero` one that holds zero
/// and `not_full` one that holds nothing.
const TOKENS: &str = "public external Token: tracked Type;\n\
     public external Stake: function (n: Natural) -> tracked Type;\n\
     public external make: tracked function () -> (token: Token);\n\
     public external take: tracked function (token: Token);\n\
     public external say: function (token: Token, x: u64) -> (token);\n\
     public external spend: function (token: Token, x: u64) -> u64;\n\
     public external keep: function (x: u64, token: Token) -> (got: u64, token);\n\
     public external halt: function (token: Token) -> Empty;\n\
     public external decide: function (x: u64) -> Bool;\n\
     public external stake: tracked function (n: Natural) -> (stake: Stake(n));\n\
     public external claim: tracked function (n: Natural, stake: Stake(n));\n\
     public external raise: tracked function (n: Natural, stake: Stake(n)) -> (stake: Stake(.Successor(n)));\n\
     public Maybe = tracked type { public No, public Yes(token: Token) };\n\
     public external drop_maybe: tracked function (maybe: Maybe);\n\
     public external Slot: function (id: Natural, content: Content(Natural)) -> tracked Type;\n\
     public external fill: tracked function (id: Natural, was: Content(Natural), slot: Slot(id, was), value: Natural)\n\
     \x20   -> (slot: Slot(id, .Initialized(value)));\n\
     public external drain: tracked function (id: Natural, was: Content(Natural), slot: Slot(id, was));\n\
     public external full_of_zero: tracked function (id: Natural, slot: Slot(id, .Initialized(.Zero)));\n\
     public external not_full: tracked function (id: Natural, slot: Slot(id, .Uninitialized));\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Token, Stake, make, take, say, spend, keep, halt, decide, stake, claim, raise, \
     Maybe, drop_maybe, Slot, fill, drain, full_of_zero, not_full) = std.tokens;\n\
     (one, Count, Three) = std.machine;\n";

/// What one run left.
struct Out {
    /// The code of each error, the ones of the elaborator and then the ones
    /// of the passes over the core.
    codes: Vec<String>,
    /// The errors as a reader sees them, in the same order.
    text: String,
    /// The dump of the core of `main.lus`.
    dump: String,
}

/// Elaborates one file over the library and runs the passes over its core.
fn run(text: &str) -> Out {
    let main = format!("{NAMES}{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/tokens.lus", TOKENS),
        ("main.lus", &main),
    ]);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    Out {
        codes: diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect(),
        text: diagnostics
            .iter()
            .map(|diag| render_text(diag, &session.sources))
            .collect::<Vec<String>>()
            .join("\n"),
        dump,
    }
}

/// Where the snapshots of this file live.
fn snapshot_path(name: &str) -> PathBuf {
    repo_root()
        .join("compiler/crates/lus_elab/tests/snapshots/elab_tokens_paths")
        .join(name)
}

/// A program that elaborates and that every pass accepts. Its core is the
/// snapshot `name.core`.
fn accepted(name: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.core")), &out.dump);
    out
}

/// A program with one error, of that code. What the error prints is the
/// snapshot `name.txt`.
fn refused(name: &str, code: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.txt")), &out.text);
    out
}

// ---- what passes ----------------------------------------------------------------

/// Each branch takes the token and gives one back (`lang.md` 2.6): the
/// branches leave it in their tuple, and the call after the `match` finds
/// it there.
#[test]
fn two_branches_that_use_a_token_give_it_back() {
    let out = accepted(
        "two_branches_that_use_a_token_give_it_back",
        "both = function (x: u64, token: Token) -> (token) {\n\
         \x20   match decide(x) {\n\
         \x20       .True { say(x); }\n\
         \x20       .False { say(x); say(x); }\n\
         \x20   };\n\
         \x20   say(x);\n\
         };\n",
    );
    assert!(
        out.dump.contains("return (_'1: Unit, token'1: Token)"),
        "{}",
        out.dump
    );
}

/// A branch that does not touch a token the other one uses leaves it as it
/// found it: it gives the token of the scope around the `match`.
#[test]
fn a_branch_that_leaves_a_token_alone_gives_it_as_it_was() {
    accepted(
        "a_branch_that_leaves_a_token_alone_gives_it_as_it_was",
        "maybe = function (x: u64, token: Token) -> (token) {\n\
         \x20   match decide(x) {\n\
         \x20       .True { }\n\
         \x20       .False { say(x); }\n\
         \x20   };\n\
         \x20   say(x);\n\
         };\n",
    );
}

/// A token that a branch makes leaves it in the value of the branch
/// (`lang.md` 2.6): the tuple value finds the field it leaves out, and the
/// token is found after the `match` as a field of `held`.
#[test]
fn a_branch_gives_the_token_it_makes_in_its_value() {
    let out = accepted(
        "a_branch_gives_the_token_it_makes_in_its_value",
        "fresh = function (x: u64) -> u64 {\n\
         \x20   held: (got: u64, token: Token) = match decide(x) {\n\
         \x20       .True { make(); (got = x) }\n\
         \x20       .False { make(); (got = one) }\n\
         \x20   };\n\
         \x20   take();\n\
         \x20   held.got\n\
         };\n",
    );
    assert!(out.dump.contains("take(held.token)"), "{}", out.dump);
}

/// A token that the branches make and leave with no name is a token of
/// the scope after the `match`: every branch leaves one.
#[test]
fn a_token_every_branch_makes_is_in_scope_after_the_match() {
    accepted(
        "a_token_every_branch_makes_is_in_scope_after_the_match",
        "fresh = function (x: u64) -> u64 {\n\
         \x20   match decide(x) {\n\
         \x20       .True { make(); }\n\
         \x20       .False { make(); }\n\
         \x20   };\n\
         \x20   spend(x)\n\
         };\n",
    );
}

/// A `match` with no branch never lets control past it, so the branch that
/// ends in one leaves nothing and agrees with the one that falls through
/// (`lang.md` 2.6).
#[test]
fn a_branch_that_never_returns_agrees_with_one_that_falls_through() {
    accepted(
        "a_branch_that_never_returns_agrees_with_one_that_falls_through",
        "stop = function (x: u64, token: Token) -> (token) {\n\
         \x20   match decide(x) {\n\
         \x20       .True { say(x); }\n\
         \x20       .False { match halt() { } }\n\
         \x20   };\n\
         \x20   say(x);\n\
         };\n",
    );
}

/// A branch that ends in `self` is a turn of the loop, and the one beside
/// it leaves the loop (`lang.md` 2.14): each gives what its own end asks.
#[test]
fn a_branch_that_ends_in_self_stands_beside_one_that_leaves() {
    accepted(
        "a_branch_that_ends_in_self_stands_beside_one_that_leaves",
        "turns = function (n: Count, x: u64, token: Token) -> (token) {\n\
         \x20   loop (n) {\n\
         \x20       match n {\n\
         \x20           .Done { say(x); }\n\
         \x20           .More(rest) { self(n = rest) }\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
}

/// The branch after `else` of a binding with exits is a branch like any
/// other (`lang.md` 2.7): it uses the token up, and so does the rest of the
/// block.
#[test]
fn an_exit_of_a_binding_uses_a_token_up() {
    accepted(
        "an_exit_of_a_binding_uses_a_token_up",
        "early = function (x: u64, token: Token) -> u64 {\n\
         \x20   .True = decide(x) else {\n\
         \x20       .False { spend(x) }\n\
         \x20   };\n\
         \x20   say(x);\n\
         \x20   spend(x)\n\
         };\n",
    );
}

/// A binding with exits inside a branch ends that branch twice: each end
/// leaves the token the branches leave.
#[test]
fn a_branch_with_an_exit_of_its_own_leaves_the_token_at_each_end() {
    accepted(
        "a_branch_with_an_exit_of_its_own_leaves_the_token_at_each_end",
        "twice = function (x: u64, token: Token) -> (token) {\n\
         \x20   match decide(x) {\n\
         \x20       .True {\n\
         \x20           .True = decide(x) else {\n\
         \x20               .False { say(x); }\n\
         \x20           };\n\
         \x20           say(x);\n\
         \x20           say(x);\n\
         \x20       }\n\
         \x20       .False { }\n\
         \x20   };\n\
         \x20   say(x);\n\
         };\n",
    );
}

/// A loop captures a token its body uses (`lang.md` 2.14): `say` takes it
/// and gives it back at every turn, so it is at the `self` what it was at
/// the entry. The exit gives it back beside the value of the loop, and the
/// call after the loop finds it.
#[test]
fn a_loop_reads_through_a_captured_token_at_every_turn() {
    let out = accepted(
        "a_loop_reads_through_a_captured_token_at_every_turn",
        "each = function (n: Count, x: u64, token: Token) -> (token) {\n\
         \x20   loop (n) {\n\
         \x20       match n {\n\
         \x20           .Done { }\n\
         \x20           .More(rest) { say(x); self(n = rest) }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   say(x);\n\
         };\n",
    );
    // The token is a state of the loop, given at the entry.
    assert!(
        out.dump.contains("loop _(n'2: Count, token'2: Token)"),
        "{}",
        out.dump
    );
}

/// A token that changes is a state with no start value (`lang.md` 2.14):
/// it is found at the entry and at every `self`, where its type is the one
/// the body left, and it leaves the loop in the loop's value.
#[test]
fn a_loop_carries_a_token_that_changes_as_a_state() {
    accepted(
        "a_loop_carries_a_token_that_changes_as_a_state",
        "climb = tracked function (n: Natural, held: Stake(.Zero)) -> (top: Natural, stake: Stake(top)) {\n\
         \x20   loop (n, level: Natural, stake: Stake(level)) {\n\
         \x20       match n {\n\
         \x20           .Zero { }\n\
         \x20           .Successor(rest) { raise(); self(n = rest) }\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
}

/// At an exit the value of the loop is made first, and finds its `tracked`
/// field among the tokens in scope, the captured one included
/// (`lang.md` 2.14): the loop gives that value and nothing beside it.
#[test]
fn the_value_of_a_loop_takes_a_captured_token_at_its_exits() {
    accepted(
        "the_value_of_a_loop_takes_a_captured_token_at_its_exits",
        "count = function (n: Count, x: u64, token: Token) -> (token) {\n\
         \x20   loop (n) {\n\
         \x20       match n {\n\
         \x20           .Done { }\n\
         \x20           .More(rest) { say(x); self(n = rest) }\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
}

/// A loop with no exit fits any tokens (`lang.md` 2.14): control never
/// gets past it, so the token it captures comes back from nowhere.
#[test]
fn a_loop_with_no_exit_fits_any_tokens() {
    accepted(
        "a_loop_with_no_exit_fits_any_tokens",
        "spin = function (x: u64, token: Token) -> Empty {\n\
         \x20   loop () unbounded {\n\
         \x20       say(x);\n\
         \x20       self()\n\
         \x20   }\n\
         };\n",
    );
}

/// A `match` in the body of a loop leaves the captured token as its
/// branches leave any token: the `self` after it finds the one the `match`
/// left.
#[test]
fn a_match_in_a_loop_leaves_the_captured_token() {
    accepted(
        "a_match_in_a_loop_leaves_the_captured_token",
        "nest = function (n: Count, x: u64, token: Token) -> (token) {\n\
         \x20   loop (n) {\n\
         \x20       match n {\n\
         \x20           .Done { }\n\
         \x20           .More(rest) {\n\
         \x20               match decide(x) {\n\
         \x20                   .True { say(x); }\n\
         \x20                   .False { }\n\
         \x20               };\n\
         \x20               self(n = rest)\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
}

/// A token that only a branch that never returns uses is still there after
/// the `match`: the branch that falls through leaves it as it found it.
#[test]
fn a_token_only_a_branch_that_never_returns_uses_is_left() {
    let out = accepted(
        "a_token_only_a_branch_that_never_returns_uses_is_left",
        "stop = function (x: u64, token: Token) -> (token) {\n\
         \x20   match decide(x) {\n\
         \x20       .True { }\n\
         \x20       .False { match halt() { } }\n\
         \x20   };\n\
         \x20   say(x);\n\
         };\n",
    );
    assert!(out.dump.contains("say(_.token, x)"), "{}", out.dump);
}

/// A token held in a value of one constructor, and a function that takes two
/// tokens and never returns.
const HELD: &str = "Held = tracked type { Held(inner: Token) };\n\
     clash = function (left: Token, right: Token) -> Empty {\n\
     \x20   match halt(token = left) { }\n\
     };\n";

/// The one branch of a `match` takes the scrutinee apart and ends in a
/// `match` with no branch on a call that takes the field and a parameter.
/// No path falls through, so the `match` never returns and nothing leaves
/// it: the token of the field is used once, in its branch, and the result
/// is owed to no one (`lang.md` 2.6).
#[test]
fn a_match_whose_every_branch_never_returns_leaves_no_token() {
    accepted(
        "a_match_whose_every_branch_never_returns_leaves_no_token",
        &format!(
            "{HELD}\
             both = function (held: Held, mine: Token) -> (kept: Token) {{\n\
             \x20   match held {{ .Held(inner = other) {{ match clash(left = other, right = mine) {{ }} }} }}\n\
             }};\n"
        ),
    );
}

/// A branch that ends in a `match` whose one branch takes a value apart and
/// ends in a `match` with no branch on a call that takes its field, beside a
/// branch that falls through: that one leaves
/// the token as it found it, at its own path, though another of its type is
/// in scope (`lang.md` 2.6). After the `match` the program names one, and
/// the call that asks a token finds the other.
#[test]
fn a_branch_that_never_returns_after_a_take_apart_agrees_with_one_that_falls_through() {
    let out = accepted(
        "a_branch_that_never_returns_after_a_take_apart_agrees_with_one_that_falls_through",
        &format!(
            "{HELD}\
             pick = function (x: u64, held: Held, token: Token) {{\n\
             \x20   match decide(x) {{\n\
             \x20       .True {{ }}\n\
             \x20       .False {{\n\
             \x20           match held {{ .Held(inner = other) {{ match halt(token = other) {{ }} }} }}\n\
             \x20       }}\n\
             \x20   }};\n\
             \x20   take(token = token);\n\
             \x20   take();\n\
             }};\n"
        ),
    );
    assert!(out.dump.contains("take(token)"), "{}", out.dump);
}

/// The branches give a value and leave a token: the tuple holds both, and
/// the binding names the value.
#[test]
fn branches_give_a_value_and_leave_a_token() {
    let out = accepted(
        "branches_give_a_value_and_leave_a_token",
        "pick = function (x: u64, token: Token) -> (got: u64, token) {\n\
         \x20   y: u64 = match decide(x) {\n\
         \x20       .True { say(x); x }\n\
         \x20       .False { one }\n\
         \x20   };\n\
         \x20   say(x = y);\n\
         \x20   (got = y)\n\
         };\n",
    );
    assert!(
        out.dump.contains("return (_'1: u64, token'1: Token)"),
        "{}",
        out.dump
    );
}

/// A `match` that is the last expression of a body whose result is found:
/// each branch ends the body, and finds the result where it ends
/// (`lang.md` 2.5). Nothing is left to leave.
#[test]
fn the_branches_of_a_last_match_each_find_the_result() {
    accepted(
        "the_branches_of_a_last_match_each_find_the_result",
        "last = function (x: u64, token: Token) -> (token) {\n\
         \x20   match decide(x) {\n\
         \x20       .True { say(x); }\n\
         \x20       .False { }\n\
         \x20   }\n\
         };\n",
    );
}

/// A binding with exits in the body of a loop: the exit leaves the loop
/// and gives the captured token back, and the rest of the body goes on to
/// the `self`.
#[test]
fn an_exit_of_a_binding_leaves_a_loop_with_its_captured_token() {
    accepted(
        "an_exit_of_a_binding_leaves_a_loop_with_its_captured_token",
        "each = function (n: Count, x: u64, token: Token) -> (token) {\n\
         \x20   loop (n) {\n\
         \x20       .More(rest) = n else {\n\
         \x20           .Done { }\n\
         \x20       };\n\
         \x20       say(x);\n\
         \x20       self(n = rest)\n\
         \x20   };\n\
         \x20   say(x);\n\
         };\n",
    );
}

/// A loop bound to a name gives its value and the token it captured: the
/// token is found after it as a field of what the loop gave
/// (`lang.md` 4.6).
#[test]
fn a_loop_bound_to_a_name_gives_its_captured_token_back() {
    let out = accepted(
        "a_loop_bound_to_a_name_gives_its_captured_token_back",
        "sum = function (n: Count, x: u64, token: Token) -> (got: u64, token) {\n\
         \x20   last: u64 = loop (n, y: u64 = x) {\n\
         \x20       match n {\n\
         \x20           .Done { y }\n\
         \x20           .More(rest) { (got = z) = keep(x = y); self(n = rest, y = z) }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   say(x = last);\n\
         \x20   (got = last)\n\
         };\n",
    );
    assert!(
        out.dump.contains("-> (_: u64, token'3: Token)"),
        "{}",
        out.dump
    );
}

/// A loop that captures a token and has a token in its value gives the two
/// in a hidden tuple, and its binding takes the value out of it
/// (`lang.md` 2.7 and 2.14). A token of the value is then found as a field
/// of the binding, and only there (`lang.md` 4.6): `.Kept` finds
/// `done.stake`, and `say` the captured token.
#[test]
fn a_token_in_the_value_of_a_loop_that_captures_is_found_under_its_binding() {
    let out = accepted(
        "a_token_in_the_value_of_a_loop_that_captures_is_found_under_its_binding",
        "Kept = tracked type { Kept(stake: Stake(.Zero)) };\n\
         hold = function (n: Count, x: u64, token: Token, kept: Kept) -> (token, kept) {\n\
         \x20   .Kept = kept;\n\
         \x20   done: (stake: Stake(.Zero)) = loop (n, stake: Stake(.Zero)) {\n\
         \x20       match n {\n\
         \x20           .Done { }\n\
         \x20           .More(rest) { say(x); self(n = rest) }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   say(x);\n\
         \x20   (kept = .Kept)\n\
         };\n",
    );
    assert!(out.dump.contains("Kept(done.stake)"), "{}", out.dump);
}

/// A loop in the body of a loop captures the token the outer one captured:
/// the inner loop gives it back, and the outer `self` finds it.
#[test]
fn a_loop_in_a_loop_passes_the_captured_token_on() {
    accepted(
        "a_loop_in_a_loop_passes_the_captured_token_on",
        "grid = function (n: Count, m: Count, x: u64, token: Token) -> (token) {\n\
         \x20   loop (n) {\n\
         \x20       match n {\n\
         \x20           .Done { }\n\
         \x20           .More(rest) {\n\
         \x20               loop (m) {\n\
         \x20                   match m {\n\
         \x20                       .Done { }\n\
         \x20                       .More(rest = left) { say(x); self(m = left) }\n\
         \x20                   }\n\
         \x20               };\n\
         \x20               self(n = rest)\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
}

/// A token that is a field of a local record is captured as that field.
#[test]
fn a_loop_captures_a_token_that_is_a_field_of_a_record() {
    let out = accepted(
        "a_loop_captures_a_token_that_is_a_field_of_a_record",
        "held = function (n: Count, x: u64, token: Token) -> (got: u64, token) {\n\
         \x20   kept = keep(x);\n\
         \x20   loop (n) {\n\
         \x20       match n {\n\
         \x20           .Done { }\n\
         \x20           .More(rest) { say(x); self(n = rest) }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   (got = kept.got)\n\
         };\n",
    );
    assert!(out.dump.contains("= kept.token;"), "{}", out.dump);
}

/// The branches rebind a local and leave a token: both leave in the tuple
/// of the `match` (`lang.md` 2.6 and 2.7).
#[test]
fn branches_rebind_a_local_and_leave_a_token() {
    accepted(
        "branches_rebind_a_local_and_leave_a_token",
        "both = function (x: u64, token: Token) -> (got: u64, token) {\n\
         \x20   y = x;\n\
         \x20   match decide(x) {\n\
         \x20       .True { say(x); mutable y = one; }\n\
         \x20       .False { }\n\
         \x20   };\n\
         \x20   (got = y)\n\
         };\n",
    );
}

/// One branch fills the slot and the other leaves it as it was: the
/// content after the `match` is the `match` of the scrutinee over what each
/// branch left (`lang.md` 2.6), which the type of the token says.
#[test]
fn branches_that_leave_two_contents_leave_the_token() {
    let out = accepted(
        "branches_that_leave_two_contents_leave_the_token",
        "set = tracked function (flag: Bool, slot: Slot(.Zero, .Uninitialized)) {\n\
         \x20   match flag {\n\
         \x20       .True { fill(value = .Zero); }\n\
         \x20       .False { }\n\
         \x20   };\n\
         \x20   drain();\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("slot'1: Slot(0, match flag as _'1 return Content(Natural) {"),
        "{}",
        out.dump
    );
}

/// A scrutinee that is a call is no name a later `match` could take apart
/// again: the content each branch left is a field of the tuple of the
/// `match`, which the type of the token names.
#[test]
fn branches_on_a_call_leave_two_contents_in_the_tuple() {
    let out = accepted(
        "branches_on_a_call_leave_two_contents_in_the_tuple",
        "set = function (x: u64, slot: Slot(.Zero, .Uninitialized)) -> u64 {\n\
         \x20   match decide(x) {\n\
         \x20       .True { fill(value = .Zero); }\n\
         \x20       .False { }\n\
         \x20   };\n\
         \x20   drain();\n\
         \x20   x\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("content: ghost Content(Natural), slot'1: Slot(0, content)"),
        "{}",
        out.dump
    );
}

/// A later `match` on the same scrutinee reads the content back
/// (`lang.md` 2.6): in each branch the slot holds what that branch of the
/// first `match` left.
#[test]
fn a_later_match_reads_back_the_content_each_branch_left() {
    accepted(
        "a_later_match_reads_back_the_content_each_branch_left",
        "back = tracked function (flag: Bool, slot: Slot(.Zero, .Uninitialized)) {\n\
         \x20   match flag {\n\
         \x20       .True { fill(value = .Zero); }\n\
         \x20       .False { }\n\
         \x20   };\n\
         \x20   match flag {\n\
         \x20       .True { full_of_zero(); }\n\
         \x20       .False { not_full(); }\n\
         \x20   };\n\
         };\n",
    );
}

/// A loop that is the last expression of a branch ends the branch where it
/// leaves: the token the branches leave is asked at the exit of the loop,
/// of the tokens the loop holds, and the loop gives nothing back itself.
#[test]
fn a_loop_that_ends_a_branch_leaves_the_token_of_the_branch() {
    let out = accepted(
        "a_loop_that_ends_a_branch_leaves_the_token_of_the_branch",
        "last = function (n: Count, x: u64, token: Token) -> (got: u64, token) {\n\
         \x20   y: u64 = match decide(x) {\n\
         \x20       .True {\n\
         \x20           loop (n) {\n\
         \x20               match n {\n\
         \x20                   .Done { x }\n\
         \x20                   .More(rest) { say(x); self(n = rest) }\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\
         \x20       .False { one }\n\
         \x20   };\n\
         \x20   (got = y)\n\
         };\n",
    );
    assert!(out.dump.contains("=> (x, token'2)"), "{}", out.dump);
}

/// A catch-all refines nothing (`lang.md` 2.6), so a later `match` could
/// not read the content back under it: the content each branch left is a
/// field of the tuple of the `match`.
#[test]
fn branches_with_a_catch_all_leave_two_contents_in_the_tuple() {
    let out = accepted(
        "branches_with_a_catch_all_leave_two_contents_in_the_tuple",
        "set = tracked function (which: Three, slot: Slot(.Zero, .Uninitialized)) {\n\
         \x20   match which {\n\
         \x20       .A { fill(value = .Zero); }\n\
         \x20       _ { }\n\
         \x20   };\n\
         \x20   drain();\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("content: ghost Content(Natural), slot'1: Slot(0, content)"),
        "{}",
        out.dump
    );
}

/// A name that stands for another value is not refined by a branch on it,
/// so the content is a field of the tuple there too.
#[test]
fn branches_on_a_name_bound_to_a_value_leave_two_contents_in_the_tuple() {
    accepted(
        "branches_on_a_name_bound_to_a_value_leave_two_contents_in_the_tuple",
        "set = tracked function (start: Bool, slot: Slot(.Zero, .Uninitialized)) {\n\
         \x20   flag = start;\n\
         \x20   match flag {\n\
         \x20       .True { fill(value = .Zero); }\n\
         \x20       .False { }\n\
         \x20   };\n\
         \x20   drain();\n\
         };\n",
    );
}

/// A loop that ends a loop that ends a branch: the exit of the inner loop
/// is the end of the branch, and leaves the token of the branch.
#[test]
fn a_loop_in_a_loop_that_ends_a_branch_leaves_the_token_of_the_branch() {
    accepted(
        "a_loop_in_a_loop_that_ends_a_branch_leaves_the_token_of_the_branch",
        "deep = function (n: Count, m: Count, x: u64, token: Token) -> (token) {\n\
         \x20   match decide(x) {\n\
         \x20       .True {\n\
         \x20           loop (n) {\n\
         \x20               match n {\n\
         \x20                   .Done { }\n\
         \x20                   .More(rest) {\n\
         \x20                       loop (m) {\n\
         \x20                           match m {\n\
         \x20                               .Done { }\n\
         \x20                               .More(rest = left) { say(x); self(m = left) }\n\
         \x20                           }\n\
         \x20                       }\n\
         \x20                   }\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\
         \x20       .False { }\n\
         \x20   };\n\
         \x20   say(x);\n\
         };\n",
    );
}

/// An inner loop that continues the outer one by its label and also leaves
/// both: its exit is an exit of the outer loop, which gives the captured
/// token back (`lang.md` 2.14).
#[test]
fn a_loop_that_jumps_out_and_leaves_passes_the_captured_token_on() {
    accepted(
        "a_loop_that_jumps_out_and_leaves_passes_the_captured_token_on",
        "rows = function (n: Count, m: Count, x: u64, token: Token) -> (token) {\n\
         \x20   loop outer (n) {\n\
         \x20       match n {\n\
         \x20           .Done { }\n\
         \x20           .More(rest) {\n\
         \x20               loop (m) {\n\
         \x20                   match m {\n\
         \x20                       .Done { outer(n = rest) }\n\
         \x20                       .More(rest = left) {\n\
         \x20                           match decide(x) {\n\
         \x20                               .True { say(x); self(m = left) }\n\
         \x20                               .False { }\n\
         \x20                           }\n\
         \x20                       }\n\
         \x20                   }\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   say(x);\n\
         };\n",
    );
}

// ---- what is refused ------------------------------------------------------------

/// A `match` whose every branch never returns still counts what each branch
/// uses before it ends: a token used twice there is refused (LUS4001),
/// though nothing leaves the `match` (`lang.md` 2.6).
#[test]
fn a_token_used_twice_in_a_branch_that_never_returns_is_refused() {
    refused(
        "a_token_used_twice_in_a_branch_that_never_returns_is_refused",
        "LUS4001",
        &format!(
            "{HELD}\
             both = function (held: Held, mine: Token) -> (kept: Token) {{\n\
             \x20   match held {{\n\
             \x20       .Held(inner = other) {{\n\
             \x20           take(token = other);\n\
             \x20           match clash(left = other, right = mine) {{ }}\n\
             \x20       }}\n\
             \x20   }}\n\
             }};\n"
        ),
    );
}

/// The first branch uses the token up and the second leaves it: the second
/// leaves a token the first does not (LUS4023).
#[test]
fn a_branch_that_leaves_a_token_the_first_used_up_is_refused() {
    let out = refused(
        "a_branch_that_leaves_a_token_the_first_used_up_is_refused",
        "LUS4023",
        "half = function (x: u64, token: Token) -> u64 {\n\
         \x20   match decide(x) {\n\
         \x20       .True { take(); }\n\
         \x20       .False { }\n\
         \x20   };\n\
         \x20   x\n\
         };\n",
    );
    assert!(
        out.text.contains("this branch leaves `token`, a `Token`, which the branch that ends at line 5 does not leave: `token` went to `take` at line 5"),
        "{}",
        out.text
    );
}

/// The first branch leaves the token and the second uses it up: the second
/// does not leave what the first leaves (LUS4023), and the error says where
/// the token went.
#[test]
fn a_branch_that_uses_up_a_token_the_first_leaves_is_refused() {
    let out = refused(
        "a_branch_that_uses_up_a_token_the_first_leaves_is_refused",
        "LUS4023",
        "half = function (x: u64, token: Token) -> u64 {\n\
         \x20   match decide(x) {\n\
         \x20       .True { }\n\
         \x20       .False { take(); }\n\
         \x20   };\n\
         \x20   x\n\
         };\n",
    );
    assert!(
        out.text.contains("this branch does not leave `token`, a `Token`, which the branch that ends at line 5 leaves: `token` went to `take` at line 6"),
        "{}",
        out.text
    );
}

/// A branch that makes a token and leaves it, beside one that makes none
/// (LUS4023): the first branch that falls through gives the tokens the
/// others have to leave.
#[test]
fn a_branch_that_leaves_a_token_the_other_does_not_is_refused() {
    let out = refused(
        "a_branch_that_leaves_a_token_the_other_does_not_is_refused",
        "LUS4023",
        "more = function (x: u64) -> u64 {\n\
         \x20   match decide(x) {\n\
         \x20       .True { make(); }\n\
         \x20       .False { }\n\
         \x20   };\n\
         \x20   x\n\
         };\n",
    );
    assert!(
        out.text.contains(
            "this branch does not leave `make().token`, a `Token`, which the branch that ends at line 5 leaves"
        ),
        "{}",
        out.text
    );
}

/// A token whose type names a variable of its branch is no token of the
/// scope after the `match` (LUS4023): it leaves in the value of the branch.
#[test]
fn a_token_whose_type_names_its_branch_is_refused() {
    let out = refused(
        "a_token_whose_type_names_its_branch_is_refused",
        "LUS4023",
        "bound = tracked function (n: Natural) {\n\
         \x20   match n {\n\
         \x20       .Zero { }\n\
         \x20       .Successor(rest) { stake(n = rest); }\n\
         \x20   };\n\
         };\n",
    );
    assert!(
        out.text.contains("give it in the value of the branch"),
        "{}",
        out.text
    );
}

/// A captured token that the body leaves with another type is no token the
/// loop found (LUS4023): it is a state.
#[test]
fn a_loop_that_changes_a_captured_token_is_refused() {
    let out = refused(
        "a_loop_that_changes_a_captured_token_is_refused",
        "LUS4023",
        "climb = tracked function (n: Natural, held: Stake(.Zero)) {\n\
         \x20   loop (n) {\n\
         \x20       match n {\n\
         \x20           .Zero { }\n\
         \x20           .Successor(rest) { raise(); self(n = rest) }\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
    assert!(out.text.contains("carry it as a state"), "{}", out.text);
}

/// A loop in tail position of a branch ends the branch where it leaves, and
/// still leaves a captured token as it found it at each exit (LUS4023): the
/// other branch using the token up is no excuse (`lang.md` 2.14).
#[test]
fn a_loop_in_tail_position_of_a_branch_that_uses_a_captured_token_is_refused() {
    let out = refused(
        "a_loop_in_tail_position_of_a_branch_that_uses_a_captured_token_is_refused",
        "LUS4023",
        "pick = function (n: Count, x: u64, token: Token) -> u64 {\n\
         \x20   match decide(x) {\n\
         \x20       .True {\n\
         \x20           loop (n) {\n\
         \x20               match n {\n\
         \x20                   .Done { spend(x) }\n\
         \x20                   .More(rest) { self(n = rest) }\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\
         \x20       .False { spend(x) }\n\
         \x20   }\n\
         };\n",
    );
    assert!(out.text.contains("carry it as a state"), "{}", out.text);
}

/// A call at an exit of a loop is the value of the loop. It may take a
/// captured token only as a `tracked` field of that value (`lang.md` 2.14):
/// `spend` gives a `u64` and uses the token up, as the body would.
#[test]
fn a_call_at_an_exit_that_uses_a_captured_token_up_is_refused() {
    let out = refused(
        "a_call_at_an_exit_that_uses_a_captured_token_up_is_refused",
        "LUS4023",
        "pick = function (n: Count, x: u64, token: Token) -> u64 {\n\
         \x20   y: u64 = loop (n) {\n\
         \x20       match n {\n\
         \x20           .Done { spend(x) }\n\
         \x20           .More(rest) { self(n = rest) }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   y\n\
         };\n",
    );
    assert!(out.text.contains("carry it as a state"), "{}", out.text);
}

/// The same loop with the token as a state uses it at its exit.
#[test]
fn a_loop_in_tail_position_of_a_branch_uses_a_token_it_carries() {
    accepted(
        "a_loop_in_tail_position_of_a_branch_uses_a_token_it_carries",
        "pick = function (n: Count, x: u64, token: Token) -> u64 {\n\
         \x20   match decide(x) {\n\
         \x20       .True {\n\
         \x20           loop (n, token: Token) {\n\
         \x20               match n {\n\
         \x20                   .Done { spend(x) }\n\
         \x20                   .More(rest) { self(n = rest) }\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\
         \x20       .False { spend(x) }\n\
         \x20   }\n\
         };\n",
    );
}

/// One exit gives the captured token in the value of the loop and the
/// other leaves it in scope (LUS4023): every exit takes the same tokens.
#[test]
fn two_exits_that_take_different_tokens_are_refused() {
    let out = refused(
        "two_exits_that_take_different_tokens_are_refused",
        "LUS4023",
        "pick = function (n: Count, x: u64, token: Token) -> u64 {\n\
         \x20   got: Maybe = loop (n) {\n\
         \x20       match n {\n\
         \x20           .Done { .No }\n\
         \x20           .More(rest) {\n\
         \x20               match decide(x) {\n\
         \x20                   .True { .Yes }\n\
         \x20                   .False { self(n = rest) }\n\
         \x20               }\n\
         \x20           }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   drop_maybe(maybe = got);\n\
         \x20   x\n\
         };\n",
    );
    assert!(
        out.text.contains("every exit takes the same tokens"),
        "{}",
        out.text
    );
}

/// A content that names a variable of its branch is no content of the
/// scope after the `match` (LUS4023).
#[test]
fn a_content_that_names_its_branch_is_refused() {
    let out = refused(
        "a_content_that_names_its_branch_is_refused",
        "LUS4023",
        "bound = tracked function (n: Natural, slot: Slot(.Zero, .Uninitialized)) {\n\
         \x20   match n {\n\
         \x20       .Zero { }\n\
         \x20       .Successor(rest) { fill(value = rest); }\n\
         \x20   };\n\
         \x20   drain();\n\
         };\n",
    );
    assert!(
        out.text.contains("give it in the value of the branch"),
        "{}",
        out.text
    );
}
