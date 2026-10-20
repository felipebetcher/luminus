//! The closed computations of `lang.md` 2.15, on terms made by hand with
//! `lus_core::testing`.
//!
//! Each test builds the value of one definition on the fixture of tokens,
//! asks the walk for its closed computations, and reads where each one is
//! written. Every term a test asserts on is given an origin of its own.

use lus_core::check::closed::{Table, closed_computations};
use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::term::{LetData, Term, Written};
use lus_core::testing::Tokens;

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// `echo = function (x: u64) -> u64 { x }`: a definition that reduces.
fn echo(t: &mut Tokens) -> GlobalId {
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let ty = t.b.pi(&[x], t.u64_ty);
    let given = t.b.var(0);
    let body = t.b.lam(&[x], given);
    t.b.define("echo", ty, body)
}

/// A call of a global, written at `origin`.
fn call_at(t: &mut Tokens, origin: u32, id: GlobalId, args: &[TermId]) -> TermId {
    let head = t.b.global(id);
    let range = t.b.store.add_terms(args);
    t.b.add_at(Term::App(head, range), Origin(origin))
}

/// `function (n: u64) -> u64 { body }`: the value of a definition, whose
/// body does not read `n`.
fn function_of(t: &mut Tokens, body: TermId) -> TermId {
    let n = t.b.written(Written::None, "n", t.u64_ty);
    t.b.lam(&[n], body)
}

/// Where the closed computations of a definition's value are written.
fn found(mut t: Tokens, value: TermId) -> Vec<Origin> {
    let mut levels = t.b.level_graph();
    let mut cx = t.b.take_cx();
    let mut table = Table::new();
    let skip = |_: Origin| false;
    let found = ok(closed_computations(
        &mut cx,
        &mut levels,
        &mut table,
        value,
        &skip,
    ));
    found.iter().map(|computation| computation.origin).collect()
}

/// A call that is no term is never a closed computation (`lang.md` 2.15):
/// a call of an action runs as written, whatever it is given (rule 6 of
/// `lang.md` 1.3). The same call of a definition that is no action is one.
#[test]
fn a_call_of_an_action_on_closed_arguments_is_no_closed_computation() {
    // function (n: u64) -> u64 { echo(1) }
    let computations = |action: bool| {
        let mut t = Tokens::new();
        let echo = echo(&mut t);
        if action {
            ok(t.b.signature.set_action(echo));
        }
        let one = t.b.u64_lit(1);
        let body = call_at(&mut t, 2, echo, &[one]);
        let value = function_of(&mut t, body);
        found(t, value)
    };
    assert_eq!(computations(false), vec![Origin(2)]);
    assert_eq!(computations(true), Vec::new());
}

/// A call of an action that gives a token runs, though what it gives is no
/// value of the program (rule 6 of `lang.md` 1.3): a block that makes the
/// token is no closed computation, and the closed call after it is one of
/// its own (`lang.md` 2.15).
#[test]
fn a_block_that_makes_a_token_by_an_action_is_no_closed_computation() {
    // extern mint: function (x: u64) -> Heap;
    // function (n: u64) -> u64 { made = mint(1); echo(2) }
    let mut t = Tokens::new();
    let echo = echo(&mut t);
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let ty = t.b.pi(&[x], t.heap_ty);
    let mint = t.b.declare("mint", ty);
    // It gives a token, so it is an action.
    ok(t.b.signature.set_action(mint));
    let one = t.b.u64_lit(1);
    let made = call_at(&mut t, 2, mint, &[one]);
    let two = t.b.u64_lit(2);
    let rest = call_at(&mut t, 3, echo, &[two]);
    let name = t.b.name("made");
    let id = t.b.store.add_let(LetData {
        name,
        ty: t.heap_ty,
        written: Written::None,
        value: made,
        body: rest,
    });
    let block = t.b.add_at(Term::Let(id), Origin(4));
    let value = function_of(&mut t, block);
    assert_eq!(found(t, value), vec![Origin(3)]);
}
