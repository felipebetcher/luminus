//! The closed computations of runtime code (`lang.md` 2.15, LUS2028): a call
//! that depends on nothing and stands where code runs is found, and a call
//! that reads a variable of the program is not, on terms built by hand with
//! `lus_core::testing`.

use lus_core::check::closed::{Table, closed_computations};
use lus_core::error::CoreError;
use lus_core::ids::{Mark, TermId};
use lus_core::level::LevelGraph;
use lus_core::testing::Builder;

/// Unwraps what the core answers: no test here expects a core error.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core failed: {error:?}"),
    }
}

/// `same = function (x: u64) -> u64 { x }`, and a function of one `u64`
/// whose body is `body`, built by `make` from `same` and the parameter.
fn program(make: impl FnOnce(&mut Builder, TermId, TermId) -> TermId) -> (Builder, TermId) {
    let mut b = Builder::new();
    let u64_id = b.integers();
    let word = b.global(u64_id);
    let x = b.binder(Mark::Many, "x", word);
    let same_ty = b.pi(&[x], word);
    let body = b.var(0);
    let same_body = b.lam(&[x], body);
    let same_id = b.define("same", same_ty, same_body);
    let same = b.global(same_id);
    let parameter = b.var(0);
    let body = make(&mut b, same, parameter);
    let y = b.binder(Mark::Many, "y", word);
    let value = b.lam(&[y], body);
    (b, value)
}

/// How many closed computations the search finds in `value`.
fn found(mut b: Builder, value: TermId) -> usize {
    let mut cx = b.take_cx();
    let mut levels = LevelGraph::new();
    let mut table = Table::new();
    let found = ok(closed_computations(
        &mut cx,
        &mut levels,
        &mut table,
        value,
        &|_| false,
    ));
    found.len()
}

#[test]
fn a_call_of_literals_in_runtime_code_is_a_closed_computation() {
    let (b, value) = program(|b, same, _| {
        let five = b.u64_lit(5);
        b.app(same, &[five])
    });
    assert_eq!(found(b, value), 1);
}

#[test]
fn a_call_that_reads_a_parameter_is_no_closed_computation() {
    let (b, value) = program(|b, same, parameter| b.app(same, &[parameter]));
    assert_eq!(found(b, value), 0);
}
