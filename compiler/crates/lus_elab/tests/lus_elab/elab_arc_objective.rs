//! An `Arc` shares its value with every thread that holds a handle, so
//! `arc.new` owes `Objective(T)` (`lang.md` 3.8). A call at a known `T`
//! leaves it to the checker; a generic caller takes it as a parameter.
//! Each program is written over `std/` as it is.

use crate::std_lib;
use std_lib::run;

/// A generic function over `arc.new`, with `facts` among its binders.
fn wrap(facts: &str) -> String {
    format!(
        "arc = std.arc;\n\
         (ThreadId, Bound, Below, Mask) = std.invariant;\n\
         wrap = function (\n\
         \x20   T: free Type,\n\
         \x20   value: T,\n\
         \x20   state: Heap,\n\
         \x20   thread: ThreadId,\n\
         \x20   bound: Bound,\n\
         \x20   shallow: Lt(depth(T), 1),\n\
         \x20   plain: NoMask(T),\n\
         {facts}\
         \x20   above: Below(1, bound),\n\
         \x20   mask: Mask(thread, bound),\n\
         ) -> (state, mask, made: Option(arc.Arc(value))) {{\n\
         \x20   arc.new(value, above = above)\n\
         }};\n"
    )
}

#[test]
fn a_generic_caller_with_no_fact_of_objective_is_refused() {
    let out = run(&wrap(""));
    assert_eq!(out.codes, vec!["LUS3007".to_string()], "{}", out.text);
    assert!(out.text.contains("a fact `Objective(T)`"), "{}", out.text);
}

#[test]
fn a_generic_caller_that_takes_the_fact_is_accepted() {
    let out = run(&wrap("    objective: Objective(T),\n"));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

#[test]
fn a_call_at_a_known_type_writes_no_fact() {
    let out = run("arc = std.arc;\n\
         (ThreadId, Bound, Below, Mask) = std.invariant;\n\
         make = function (state: Heap, thread: ThreadId, bound: Bound, above: Below(1, bound),\n\
         \x20   mask: Mask(thread, bound)) -> (state, mask, made: Option(arc.Arc(7, T = u64))) {\n\
         \x20   arc.new(value = 7, T = u64, above = above)\n\
         };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}
