//! Whether every cell of every array in a value is full (`lang.md` 3.1,
//! "`Filled`"), on types built by hand with `lus_core::testing`, where no
//! source writes them.

use lus_core::class::Locals;
use lus_core::error::CoreError;
use lus_core::eval::eval;
use lus_core::filled::{Filled, filled};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Unfold};
use lus_core::testing::Memory;
use lus_core::value::Env;

/// The answer, or a test that fails saying what the core said.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// A type that stays a name, a definition that is not unfolded, has no
/// layout that is known: it may be an array, and here it is one. Nothing is
/// decided of a value of it without a fact. A declared type holds none.
#[test]
fn a_type_that_is_not_unfolded_may_hold_an_array() {
    let mut m = Memory::new();
    let two = m.b.nat_lit(2);
    let body = m.b.array(m.u64_ty, two);
    let many = m.b.sort_of(SortClass::Many);
    let hidden =
        m.b.declare_global("Hidden", many, Some(body), Unfold::Opaque, GlobalKind::Def);
    let hidden = m.b.global(hidden);
    let cells = m.b.declare("cells", hidden);
    let cells = m.b.global(cells);
    let word = m.b.declare("word", m.u64_ty);
    let word = m.b.global(word);
    let u64_ty = m.u64_ty;
    let mut levels = m.b.level_graph();
    let mut cx = m.b.take_cx();
    let env = Env::empty();
    let (hidden, cells) = (ok(eval(&cx, &env, hidden)), ok(eval(&cx, &env, cells)));
    let (u64_ty, word) = (ok(eval(&cx, &env, u64_ty)), ok(eval(&cx, &env, word)));
    let answer = ok(filled(
        &mut cx,
        &mut levels,
        Locals::closed(),
        &[],
        &hidden,
        &cells,
        &[],
    ));
    assert!(matches!(answer, Filled::No(_)), "{answer:?}");
    let answer = ok(filled(
        &mut cx,
        &mut levels,
        Locals::closed(),
        &[],
        &u64_ty,
        &word,
        &[],
    ));
    assert!(matches!(answer, Filled::Yes), "{answer:?}");
}
