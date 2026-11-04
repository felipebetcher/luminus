//! A block, a `match` or a loop inside an expression (`lang.md` 2.6, 2.7,
//! 2.14): where it changes a local from outside it, uses a token or gives a
//! new value, it is bound in front of its statement, and what it changed
//! and the tokens it leaves are bound after it. A block is a `match` of one
//! branch, so a plain block statement leaves its tokens as a branch does.
//!
//! Each program runs through the elaborator, the passes over the core and
//! the kernel, and every one of them accepts it.

use crate::std_lib;
use std_lib::{Out, run};

/// What one program gives: no error of the checker, and no refusal of the
/// kernel.
fn accepted(text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    out
}

const EXIT: &str = "(exit, Exited) = std.effects;\nextern halt: function (done: List(Event), host: Host(done)) -> Empty;\n";

#[test]
fn a_plain_block_statement_leaves_the_token_it_used() {
    accepted(&format!(
        "{EXIT}main = function (host: Host(.Nil)) -> (host: Host(_)) {{ {{ puts(text = \"a\"); }}; puts(text = \"b\"); }};\n"
    ));
}

#[test]
fn a_match_inside_an_argument_threads_the_host() {
    accepted(&format!(
        "{EXIT}main = function (done: List(Event), host: Host(done), c: u64) -> Exited {{\n    \
         exit(status = match c == 1 {{ .Yes {{ puts(text = \"a\"); 1 }} .No {{ 2 }} }})\n}};\n"
    ));
}

#[test]
fn a_loop_inside_an_argument_gives_the_host_back() {
    accepted(&format!(
        "{EXIT}main = function (host: Host(.Nil)) -> Exited {{\n    \
         exit(status = loop (i: u64 = 0, ran: List(Event) = .Nil, host: Host(append(ran, .Nil))) {{ .Yes = i < 3 else {{ .No {{ i }} }}; puts(text = \"x\"); self(i = i + 1) }})\n}};\n"
    ));
}

#[test]
fn a_block_inside_an_expression_writes_a_local_read_beside_it() {
    accepted(
        "pub after = function (a: u64) -> u64 { x: u64 = 1; y: u64 = xor(a = { mut x = a; x }, b = x).result; y };\n\
         pub before = function (a: u64) -> u64 { x: u64 = 1; y: u64 = xor(a = x, b = { mut x = a; x }).result; xor(a = y, b = x).result };\n",
    );
}

/// The content after the `match` is `.Init` of the `match` of the scrutinee
/// over what each branch wrote, and a read of the cell reads it (`lang.md`
/// 4.6).
#[test]
fn a_cell_that_each_branch_fills_is_full_after_the_match() {
    accepted(
        "pub filled = function (buf: Ref(u64), access: Access(buf, .Uninit), p: Option(u64))\n    \
         -> (x: u64, access: Access(buf, .Uninit)) {\n    \
         match p { .Some { mut buf.deref = 1; } .None { mut buf.deref = 3; } };\n    \
         x = buf.deref;\n    \
         (x)\n};\n",
    );
}

/// The same `match` inside a branch of a second one: the content that the
/// inner `match` leaves names only its scrutinee, which is in scope around
/// the outer one, so it leaves the outer branch, and after the outer `match`
/// the content is the `match` of its scrutinee over what each branch left
/// (`lang.md` 2.6).
#[test]
fn a_cell_that_each_branch_of_a_nested_match_fills_is_full_after_the_outer_one() {
    accepted(
        "pub filled = function (buf: Ref(u64), access: Access(buf, .Uninit), p: Option(u64),\n    \
         q: Option(u64)) -> (x: u64, access: Access(buf, .Uninit)) {\n    \
         match q {\n        \
         .Some { match p { .Some { mut buf.deref = 1; } .None { mut buf.deref = 3; } }; }\n        \
         .None { mut buf.deref = 5; }\n    \
         };\n    \
         x = buf.deref;\n    \
         (x)\n};\n",
    );
}

/// The same with the cell from `allocate`, freed after the read.
#[test]
fn a_cell_from_alloc_that_each_branch_of_a_nested_match_fills_is_full_after_it() {
    accepted(
        "pub filled = function (state: Heap, p: Option(u64), q: Option(u64)) -> (x: u64, state) {\n    \
         .Some(value = (at = buf)) = memory.allocate(T = u64).made else { .None { (x = 0) } };\n    \
         match q {\n        \
         .Some { match p { .Some { mut buf.deref = 1; } .None { mut buf.deref = 3; } }; }\n        \
         .None { mut buf.deref = 5; }\n    \
         };\n    \
         x = buf.deref;\n    \
         memory.deallocate(at = buf);\n    \
         (x)\n};\n",
    );
}

/// The same `match` nested in a block: a plain block statement, and a block
/// whose value is bound, inside a branch of a second `match` too. A block is
/// a `match` of one branch, so it leaves the content as the branches left
/// it (`lang.md` 2.6 and 2.7).
#[test]
fn a_cell_that_each_branch_fills_inside_a_block_is_full_after_it() {
    accepted(
        "pub plain = function (state: Heap, p: Option(u64), q: Option(u64)) -> (x: u64, state) {\n    \
         .Some(value = (at = buf)) = memory.allocate(T = u64).made else { .None { (x = 0) } };\n    \
         {\n        \
         match q {\n            \
         .Some { { match p { .Some { mut buf.deref = 1; } .None { mut buf.deref = 3; } }; }; }\n            \
         .None { mut buf.deref = 5; }\n        \
         };\n    \
         };\n    \
         x = buf.deref;\n    \
         memory.deallocate(at = buf);\n    \
         (x)\n};\n\
         pub valued = function (buf: Ref(u64), access: Access(buf, .Uninit), p: Option(u64))\n    \
         -> (x: u64, access: Access(buf, .Uninit)) {\n    \
         y: u64 = { match p { .Some { mut buf.deref = 1; } .None { mut buf.deref = 3; } }; buf.deref };\n    \
         x = buf.deref;\n    \
         (x = xor(a = x, b = y).result)\n};\n",
    );
}

#[test]
fn a_match_whose_branches_never_return_owes_no_token() {
    accepted(&format!(
        "{EXIT}main = function (done: List(Event), host: Host(done), c: Dec(Unit)) -> (host: Host(append(_, done))) {{\n    \
         puts(text = \"b\");\n    \
         match c {{ .Yes {{ match halt() {{ }} }} .No {{ match halt() {{ }} }} }}\n}};\n"
    ));
    accepted(&format!(
        "{EXIT}main = function (done: List(Event), host: Host(done), c: Dec(Unit)) -> (host: Host(append(_, done))) {{\n    \
         match c {{ .Yes {{ match halt() {{ }} }} .No {{ puts(text = \"n\"); }} }};\n    \
         puts(text = \"b\");\n}};\n"
    ));
}

/// A block that binds a call through a function value gives a new value
/// (`lang.md` 2.7): the binding of the block has no definition, so its
/// two fields are two values the checker cannot see equal, and a mention of
/// it is no copy of the call.
#[test]
fn a_block_that_binds_a_call_that_is_no_term_is_a_new_value() {
    let opaque = run(
        "probe = function (g: function (x: u64) -> u64) -> u64 {\n    \
         p: (left: u64, right: u64) = { a = g(x = 1); (left = a, right = a) };\n    \
         same: Eq(p.left, p.right) = .Refl;\n    \
         p.left\n};\n",
    );
    assert_eq!(opaque.codes, vec!["LUS2001".to_string()], "{}", opaque.text);
    accepted(
        "probe = function (g: function (x: u64) -> u64) -> u64 {\n    \
         p: (left: u64, right: u64) = { a = g(x = 1); (left = a, right = a) };\n    \
         xor(a = p.left, b = p.right).result\n};\n",
    );
}

/// The same for a branch that binds one: the binding is one value, so two
/// mentions of it are equal.
#[test]
fn a_match_whose_branch_binds_a_call_that_is_no_term_is_a_new_value() {
    accepted(
        "probe = function (g: function (x: u64) -> u64) -> u64 {\n    \
         p: (left: u64, right: u64) = match g(x = 0) == 1 {\n        \
         .Yes { a = g(x = 1); (left = a, right = a) }\n        \
         .No { (left = 0, right = 0) }\n    \
         };\n    \
         same: Eq(p, p) = .Refl;\n    \
         p.left\n};\n",
    );
}

// ---- a block that changes a local from outside it ---------------------------

/// A block whose write to a local from outside it has a value that runs:
/// the operator is bound in front of the write, inside the block, and what
/// it binds around the rest of the block is of the type the block makes,
/// the tuple of its value and of that local (`lang.md` 2.7, 2.12). The
/// second one owes the hole of the sum, and the kernel took it as a term of
/// the wrong type.
#[test]
fn a_block_that_writes_an_outer_local_with_a_value_that_runs() {
    accepted(
        "pub xored = function (a: u64, b: u64) -> u64 {\n    \
         x: u64 = 0;\n    \
         { mut x = xor(a, b).result; };\n    \
         x\n};\n\
         pub summed = function (a: u64, b: u64, ok: Lt(add(nat(a), nat(b)), pow2(64))) -> u64 {\n    \
         x: u64 = 0;\n    \
         { mut x = a + b; };\n    \
         x\n};\n",
    );
}

/// A `match` inside a block whose branch writes a local from outside both,
/// read after the block, with the block a statement, the value of a
/// binding, or the last expression. The block reads the local from the
/// tuple the `match` left, and the `match` is not written again where the
/// program reads the local (`lang.md` 2.6, 2.7): it was an error inside the
/// compiler.
#[test]
fn a_match_in_a_block_that_writes_an_outer_local_is_read_after_the_block() {
    accepted(
        "pub statement = function (c: Option(u64), a: u64) -> u64 {\n    \
         x: u64 = 0;\n    \
         { match c { .Some { mut x = a; } .None { } }; };\n    \
         x\n};\n\
         pub bound = function (c: Option(u64), a: u64) -> u64 {\n    \
         x: u64 = 0;\n    \
         y: u64 = { match c { .Some { mut x = a; } .None { } }; 3 };\n    \
         xor(a = x, b = y).result\n};\n\
         pub last = function (c: Option(u64), a: u64) -> u64 {\n    \
         x: u64 = 0;\n    \
         { match c { .Some { mut x = a; } .None { mut x = 2; } }; x }\n};\n",
    );
}

/// A `match` inside an expression whose one branch writes a local from
/// outside it and whose other ends in an operator: the operator is bound
/// in front of that branch's value, around the tuple the branch gives
/// (`lang.md` 2.6, 2.12).
#[test]
fn a_match_inside_an_expression_whose_other_branch_ends_in_an_operator() {
    accepted(
        "pub mixed = function (c: Option(u64), a: u64) -> u64 {\n    \
         x: u64 = 1;\n    \
         y: u64 = xor(a = match c { .Some { mut x = a; a } .None { xor(a, b = 5).result } }, b = x).result;\n    \
         y\n};\n",
    );
}

/// A block with a binding with exits that writes a local from outside it:
/// each branch after `else` ends the block with a value of it, so it leaves
/// the local as that path left it, as the last expression does (`lang.md`
/// 2.7).
#[test]
fn a_block_with_a_binding_with_exits_writes_an_outer_local() {
    accepted(
        "pub statement = function (c: Option(u64), a: u64) -> u64 {\n    \
         x: u64 = a;\n    \
         { .Some(value = v) = c else { .None { } }; mut x = v; };\n    \
         x\n};\n\
         pub bound = function (c: Option(u64), a: u64) -> u64 {\n    \
         x: u64 = a;\n    \
         y: u64 = { .Some(value = v) = c else { .None { xor(a, b = 1).result } }; mut x = v; xor(a = v, b = 2).result };\n    \
         xor(a = x, b = y).result\n};\n",
    );
}

/// A type whose argument is a number of the program, so that a write may
/// change the type of a local of it (`lang.md` 2.7).
const HOLDS: &str = "Holds = type (k: Nat) { Holds(v: u64, same: Eq(nat(v), k)) };\n";

/// A block, a `match` and a block whose write stands in a branch of a
/// binding each change the type of a local from outside them: the local
/// leaves with the type the write gave it, and its proof says so after
/// (`lang.md` 2.6, 2.7).
#[test]
fn a_write_that_changes_the_type_of_an_outer_local_leaves_with_that_type() {
    accepted(&format!(
        "{HOLDS}\
         pub block = function (a: u64, b: u64) -> u64 {{\n    \
         q = Holds.Holds(v = a, same = .Refl);\n    \
         {{ mut q = Holds.Holds(v = b, same = .Refl); }};\n    \
         known: Eq(nat(q.v), nat(b)) = q.same;\n    \
         q.v\n}};\n\
         pub inside = function (a: u64, b: u64) -> u64 {{\n    \
         q = Holds.Holds(v = a, same = .Refl);\n    \
         y: u64 = xor(a = 1, b = {{ mut q = Holds.Holds(v = b, same = .Refl); b }}).result;\n    \
         known: Eq(nat(q.v), nat(b)) = q.same;\n    \
         xor(a = y, b = q.v).result\n}};\n\
         pub branches = function (a: u64, b: u64) -> u64 {{\n    \
         q = Holds.Holds(v = a, same = .Refl);\n    \
         match a == 1 {{\n        \
         .Yes {{ mut q = Holds.Holds(v = b, same = .Refl); }}\n        \
         .No {{ mut q = Holds.Holds(v = b, same = .Refl); }}\n    \
         }};\n    \
         known: Eq(nat(q.v), nat(b)) = q.same;\n    \
         q.v\n}};\n\
         pub after_a_pattern = function (a: u64, b: u64, c: Option(u64)) -> u64 {{\n    \
         q = Holds.Holds(v = a, same = .Refl);\n    \
         {{ .Some(value = v) = c else {{ .None {{ mut q = Holds.Holds(v = b, same = .Refl); }} }}; \
         mut q = Holds.Holds(v = b, same = .Refl); }};\n    \
         known: Eq(nat(q.v), nat(b)) = q.same;\n    \
         q.v\n}};\n"
    ));
}

/// A write that gives an outer local a type that names a value of the
/// block does not leave the block: "give it in the value of the branch"
/// (`lang.md` 2.6, LUS4023).
#[test]
fn a_type_that_names_a_local_of_the_block_does_not_leave_it() {
    let out = run(&format!(
        "{HOLDS}\
         pub f = function (a: u64, c: Option(u64)) -> u64 {{\n    \
         q = Holds.Holds(v = a, same = .Refl);\n    \
         {{ .Some(value = n) = c else {{ .None {{ }} }}; mut q = Holds.Holds(v = n, same = .Refl); }};\n    \
         q.v\n}};\n"
    ));
    assert_eq!(out.codes, vec!["LUS4023".to_string()], "{}", out.text);
    assert!(
        out.text
            .contains("`q` leaves with a type that names what only the branch has"),
        "{}",
        out.text
    );
}

/// Branches that leave a local with two types disagree: each is checked
/// against the type the first leaves it with (`lang.md` 2.6).
#[test]
fn branches_that_leave_a_local_with_two_types_are_refused() {
    let out = run(&format!(
        "{HOLDS}\
         pub f = function (a: u64, b: u64) -> u64 {{\n    \
         q = Holds.Holds(v = a, same = .Refl);\n    \
         match a == 1 {{\n        \
         .Yes {{ mut q = Holds.Holds(v = b, same = .Refl); }}\n        \
         .No {{ }}\n    \
         }};\n    \
         q.v\n}};\n"
    ));
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// The same with a token in scope: the branch after `else` is an end of the
/// block and a branch of the binding's `match`, which is one `match`, so it
/// leaves the block's tuple once (`lang.md` 2.6, 2.7).
#[test]
fn a_block_with_a_binding_with_exits_writes_an_outer_local_beside_a_token() {
    accepted(
        "pub Mark = tracked type { Mark };\n\
         pub f = function (a: u64, b: u64, c: Option(u64), mark: Mark) -> (got: u64, mark: Mark) {\n    \
         x: u64 = a;\n    \
         { .Some(value = v) = c else { .None { mut x = xor(a = b, b = 2).result; } }; mut x = xor(a = v, b = 3).result; };\n    \
         (got = x)\n};\n",
    );
}

/// In an erased position a write changes a local bound there, and a
/// `match` or a block that changes one, inside a block or inside an
/// argument, is bound in front of its statement there as anywhere
/// (`lang.md` 2.7).
#[test]
fn a_change_inside_an_erased_value_is_bound_in_front_there() {
    accepted(
        "id = function (n: u64) -> u64 { n };\n\
         some: Option(u64) = .Some(value = 5);\n\
         pub f = function (a: u64, b: u64, c: Option(u64)) -> u64 {\n    \
         p: ghost u64 = { y: u64 = a; mut y = b; y };\n    \
         same: Eq(p, b) = .Refl;\n    \
         q: ghost u64 = { y: u64 = 7; match some { .Some(value = v) { mut y = v; } .None { } }; y };\n    \
         five: Eq(q, 5) = .Refl;\n    \
         r: ghost u64 = { y: u64 = a; z: u64 = id(n = match c { .Some(value = v) { mut y = v; v } .None { a } }); y };\n    \
         s: ghost u64 = { y: u64 = a; z: u64 = id(n = { mut y = 3; y }); y };\n    \
         a\n};\n",
    );
}

/// An operator in a statement of a block in an erased position is bound in
/// front of that statement, which is erased too, so nothing runs: in the
/// value of a binding written `ghost`, and in a block inside a type
/// (`lang.md` 2.12).
#[test]
fn an_operator_in_a_statement_of_an_erased_block_is_bound_in_front_of_it() {
    accepted(
        "pub f = function (a: u64, b: u64) -> u64 {\n    \
         p: ghost u64 = { z: u64 = xor(a, b).result; xor(a = z, b = 1).result };\n    \
         q: Eq({ z: u64 = xor(a, b = 1).result; z }, { y: u64 = xor(a, b = 1).result; y }) = .Refl;\n    \
         a\n};\n",
    );
}
