//! The state given to `spawn` mentions no `Mask` or `Opened`, and `spawn`
//! owes it as `plain: NoMask(S)` (`lang.md` 4.8). A hole of it is decided at
//! a type the checker looks at; a generic caller takes the fact as a
//! parameter. Each program is written over `std/` as it
//! is, so `spawn` is the one of `std/threads.lus`.

use crate::std_lib;
use std_lib::{Out, run};

const NAMES: &str = "\
threads = std.threads;
(ThreadId, Mask) = std.invariant;
(Blocking) = std.effects;
";

/// `go` hands its state to `spawn`, whatever its type, with `facts` among
/// its binders after the state.
fn go(facts: &str) -> String {
    format!(
        "{NAMES}\
         go = function (\n\
         \x20   S: Type,\n\
         \x20   R: function (state: S) -> Type,\n\
         \x20   state: S,\n\
         {facts}\
         \x20   done: List(Event),\n\
         \x20   host: Host(done),\n\
         \x20   run: function (state: S, thread: ThreadId, done: List(Event), host: Host(done), root: Mask(thread, .Top), may: Blocking)\n\
         \x20       -> (host: Host(append(_, done)), root, may, result: R(state)),\n\
         ) -> (host: Host(append(_, done)), made: Result(threads.Thread(R(state)), (back: S, same: Eq(back, state)))) {{\n\
         \x20   (made) = threads.spawn(state, run);\n\
         \x20   (made)\n\
         }};\n"
    )
}

/// The program is refused with LUS4025, and the error says each of `said`.
fn stored(out: &Out, said: &[&str]) {
    assert_eq!(out.codes, vec!["LUS4025".to_string()], "{}", out.text);
    for one in said {
        assert!(out.text.contains(one), "`{one}` in\n{}", out.text);
    }
}

#[test]
fn a_generic_state_with_no_fact_is_refused() {
    let out = run(&go(""));
    stored(&out, &["a fact `NoMask(S)`"]);
}

#[test]
fn a_generic_state_with_its_fact_is_accepted() {
    let out = run(&go("    plain: NoMask(S),\n"));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

#[test]
fn a_state_that_holds_a_mask_is_refused() {
    let out = run(&format!(
        "{NAMES}\
         Kept = function (thread: ThreadId) -> Type {{ (count: u64, mask: Mask(thread, .At(0))) }};\n\
         Back = function (thread: ThreadId, state: Kept(thread)) -> Type {{ u64 }};\n\
         start = function (\n\
         \x20   thread: ThreadId,\n\
         \x20   state: Kept(thread),\n\
         \x20   done: List(Event),\n\
         \x20   host: Host(done),\n\
         \x20   run: function (state: Kept(thread), t: ThreadId, done: List(Event), host: Host(done), root: Mask(t, .Top), may: Blocking)\n\
         \x20       -> (host: Host(append(_, done)), root, may, result: Back(thread, state)),\n\
         ) -> (host: Host(append(_, done)), made: Result(threads.Thread(Back(thread, state)), (back: Kept(thread), same: Eq(back, state)))) {{\n\
         \x20   (made) = threads.spawn(state, run);\n\
         \x20   (made)\n\
         }};\n"
    ));
    stored(&out, &["Mask(thread, At(0))"]);
}
