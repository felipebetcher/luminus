//! A block, a `match` or a loop inside an expression (`lang.md` 2.6, 2.7,
//! 2.14): where it changes a local from outside it, uses a token or gives a
//! new value, it is bound in front of its statement, and what it changed
//! and the tokens it leaves are bound after it. A block is a `match` of one
//! branch, so a plain block statement leaves its tokens as a branch does.
//!
//! Each program runs through the elaborator, the passes over the core and
//! the kernel, and every one of them accepts it.

mod std_lib;

use std_lib::{Out, run};

/// What one program gives: no error of the checker, and no refusal of the
/// kernel.
fn accepted(text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    out
}

const EXIT: &str = "(exit, abort) = std.effects;\n";

#[test]
fn a_plain_block_statement_leaves_the_token_it_used() {
    accepted(&format!(
        "{EXIT}main = function (host: Host) -> (host) {{ {{ puts(text = \"a\"); }}; puts(text = \"b\"); }};\n"
    ));
}

#[test]
fn a_match_inside_an_argument_threads_the_host() {
    accepted(&format!(
        "{EXIT}main = function (host: Host, c: u64) -> (host) {{\n    \
         exit(status = match c == 1 {{ .Yes {{ puts(text = \"a\"); 1 }} .No {{ 2 }} }});\n}};\n"
    ));
}

#[test]
fn a_loop_inside_an_argument_gives_the_host_back() {
    accepted(&format!(
        "{EXIT}main = function (host: Host) -> (host) {{\n    \
         exit(status = loop (i: u64 = 0) {{ .Yes = i < 3 else {{ .No {{ i }} }}; puts(text = \"x\"); self(i = i + 1) }});\n}};\n"
    ));
}

#[test]
fn a_block_inside_an_expression_writes_a_local_read_beside_it() {
    accepted(
        "pub after = function (a: u64) -> u64 { x: u64 = 1; y: u64 = { mut x = a; x } ^ x; y };\n\
         pub before = function (a: u64) -> u64 { x: u64 = 1; y: u64 = x ^ { mut x = a; x }; y ^ x };\n",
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

/// The same with the cell from `alloc`, freed after the read.
#[test]
fn a_cell_from_alloc_that_each_branch_of_a_nested_match_fills_is_full_after_it() {
    accepted(
        "pub filled = function (state: Heap, p: Option(u64), q: Option(u64)) -> (x: u64, state) {\n    \
         .Some(value = (at = buf)) = memory.alloc(T = u64).made else { .None { (x = 0) } };\n    \
         match q {\n        \
         .Some { match p { .Some { mut buf.deref = 1; } .None { mut buf.deref = 3; } }; }\n        \
         .None { mut buf.deref = 5; }\n    \
         };\n    \
         x = buf.deref;\n    \
         memory.free(at = buf);\n    \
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
         .Some(value = (at = buf)) = memory.alloc(T = u64).made else { .None { (x = 0) } };\n    \
         {\n        \
         match q {\n            \
         .Some { { match p { .Some { mut buf.deref = 1; } .None { mut buf.deref = 3; } }; }; }\n            \
         .None { mut buf.deref = 5; }\n        \
         };\n    \
         };\n    \
         x = buf.deref;\n    \
         memory.free(at = buf);\n    \
         (x)\n};\n\
         pub valued = function (buf: Ref(u64), access: Access(buf, .Uninit), p: Option(u64))\n    \
         -> (x: u64, access: Access(buf, .Uninit)) {\n    \
         y: u64 = { match p { .Some { mut buf.deref = 1; } .None { mut buf.deref = 3; } }; buf.deref };\n    \
         x = buf.deref;\n    \
         (x = x ^ y)\n};\n",
    );
}

#[test]
fn a_match_whose_branches_never_return_owes_no_token() {
    accepted(&format!(
        "{EXIT}main = function (host: Host, c: Dec(Unit)) -> (host) {{\n    \
         match c {{ .Yes {{ match abort(status = 1) {{ }} }} .No {{ match abort(status = 2) {{ }} }} }};\n    \
         puts(text = \"b\");\n}};\n"
    ));
    accepted(&format!(
        "{EXIT}main = function (host: Host, c: Dec(Unit)) -> (host) {{\n    \
         match c {{ .Yes {{ match abort(status = 1) {{ }} }} .No {{ puts(text = \"n\"); }} }};\n    \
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
         p.left ^ p.right\n};\n",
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
