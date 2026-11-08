//! A write in an erased position writes a local bound in that position only
//! (`lang.md` 2.7, LUS4030). In the core a write is a binding, and a binding
//! inside an erased value is in scope there alone, so a change made there
//! reaches a local that runs only through the erased value itself: a local
//! of the program bound to it, or to a part of it. That is an erased value
//! used where the program runs (1.1), `Why::Marks`, whatever made the
//! change: a block, a `match` or a loop. Beside each, the same program with
//! the value in the program passes.

use lus_kernel::Why;
use lus_term::ids::Mark;
use lus_term::term::{Unfold, Written};

use crate::fixture::{Case, Fx};

/// What makes the changed value, under `[a, b, c, x]`.
#[derive(Clone, Copy)]
enum Change {
    /// `{ x: u64 = b; x }`.
    Block,
    /// `match c { .Yes { b } .No { x } }`.
    Match,
    /// `loop (i: u64 = b) { i }`.
    Loop,
}

/// `f = function (a: u64, b: u64, c: Bool) -> u64 { x: u64 = a; p: T = E;
/// y: u64 = p; y }`, with `T` written `ghost` where `erased`, and `E` the change
/// that gives `x` the value of `b`. The read of `p` stands at `HERE`.
fn carried(change: Change, erased: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let boolean = fx.b.type_con(fx.boolean);
    let a = fx.many("a", u64);
    let b = fx.many("b", u64);
    let c = fx.many("c", boolean);
    // Under [a, b, c, x].
    let made = match change {
        Change::Block => {
            let b_var = fx.var(2);
            let inner = fx.var(0);
            fx.binding("x", Written::from_mark(Mark::Many), u64, b_var, inner)
        }
        Change::Match => {
            let scrutinee = fx.var(1);
            let b_var = fx.var(2);
            let x_var = fx.var(0);
            let (yes, no) = (fx.yes, fx.no);
            let matched =
                fx.b.match_on(scrutinee, fx.boolean, u64, &[(yes, b_var), (no, x_var)]);
            fx.with_eq(matched, boolean)
        }
        Change::Loop => {
            let i = fx.many("i", u64);
            // Under [a, b, c, x, i, the loop's name].
            let state = fx.var(1);
            let looped = fx.loop_fix("again", &[i], u64, state, Unfold::Transparent);
            let b_var = fx.var(2);
            fx.b.app(looped, &[b_var])
        }
    };
    let mark = if erased { Mark::Erased } else { Mark::Many };
    // Under [a, b, c, x, p, y].
    let y_var = fx.var(0);
    // Under [a, b, c, x, p].
    let p_var = fx.var(0);
    let read = fx.here(p_var);
    let read_out = fx.binding("y", Written::from_mark(Mark::Many), u64, read, y_var);
    let carried = fx.binding("p", Written::from_mark(mark), u64, made, read_out);
    // Under [a, b, c].
    let a_var = fx.var(2);
    let body = fx.binding("x", Written::from_mark(Mark::Many), u64, a_var, carried);
    let ty = fx.b.pi(&[a, b, c], u64);
    let value = fx.b.lam(&[a, b, c], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_change_a_block_makes_in_an_erased_value_reaches_no_local_that_runs() {
    carried(Change::Block, true).refused(Why::Marks);
}

#[test]
fn a_change_a_block_makes_in_a_value_of_the_program_reaches_one() {
    carried(Change::Block, false).accepted();
}

#[test]
fn a_change_a_match_makes_in_an_erased_value_reaches_no_local_that_runs() {
    carried(Change::Match, true).refused(Why::Marks);
}

#[test]
fn a_change_a_match_makes_in_a_value_of_the_program_reaches_one() {
    carried(Change::Match, false).accepted();
}

#[test]
fn a_change_a_loop_makes_in_an_erased_value_reaches_no_local_that_runs() {
    carried(Change::Loop, true).refused(Why::Marks);
}

#[test]
fn a_change_a_loop_makes_in_a_value_of_the_program_reaches_one() {
    carried(Change::Loop, false).accepted();
}
