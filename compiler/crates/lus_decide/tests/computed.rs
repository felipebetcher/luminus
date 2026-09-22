//! How the closure reads a call before it goes in (`lang.md` 3.2: both sides
//! and every hypothesis are brought to normal form first).
//!
//! Every test is written against the `Nat` and `add` of the core's fixture,
//! with `add` an ordinary definition that matches on its first argument, and
//! against small definitions that call one another. The values stand under
//! two variables, `x` at level 0 and `r` at level 1.

use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::eval::{Cx, eval};
use lus_core::ids::{GlobalId, Lvl, Mark, TermId};
use lus_core::quote::{QuoteMode, quote};
use lus_core::testing::Prelude;
use lus_core::value::{Env, Head, UnfoldHead, Value};
use lus_decide::proof::computed;

/// How many variables every value of these tests stands under.
const DEPTH: u32 = 2;

/// The value, or a test that fails saying what the core said.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// `name = function (x: Nat) -> Nat { body };`, where `body` is written
/// under `x` alone.
fn one_place(p: &mut Prelude, name: &str, body: impl Fn(&mut Prelude) -> TermId) -> GlobalId {
    let nat = p.nat_ty;
    let x = p.b.binder(Mark::Many, "x", nat);
    let ty = p.b.pi(&[x], nat);
    let inner = body(p);
    let x = p.b.binder(Mark::Many, "x", nat);
    let value = p.b.lam(&[x], inner);
    p.b.define(name, ty, value)
}

/// `name = function (x: Nat) -> Nat { next(x) };`
fn forward(p: &mut Prelude, name: &str, next: GlobalId) -> GlobalId {
    one_place(p, name, |p| {
        let x = p.b.var(0);
        p.call(next, &[x])
    })
}

/// A chain of `links` definitions, each of which calls the next with its
/// argument, and the last of which gives `succ(x)`. It gives the first.
fn chain(p: &mut Prelude, links: u32) -> GlobalId {
    let succ = p.succ;
    let mut next = one_place(p, "last", |p| {
        let x = p.b.var(0);
        let head = p.b.ctor(succ);
        p.b.app(head, &[x])
    });
    for link in 1..links {
        next = forward(p, &format!("link{link}"), next);
    }
    next
}

/// The fixture moved into a context, and the value of a term under the two
/// variables.
struct Run {
    p: Prelude,
    cx: Cx,
}

impl Run {
    fn of(mut p: Prelude) -> Run {
        let cx = p.b.take_cx();
        Run { p, cx }
    }

    fn value(&self, term: TermId) -> Value {
        let env = (0..DEPTH).fold(Env::empty(), |env, level| env.push(Value::var(Lvl(level))));
        ok(eval(&self.cx, &env, term))
    }

    /// What the closure reads the value as.
    fn computed(&self, term: TermId) -> Result<Value, CoreError> {
        computed(&self.cx, self.value(term), 0)
    }

    /// A value written out, to compare with what a test expects.
    fn show(&mut self, value: &Value) -> String {
        let term = ok(quote(&mut self.cx, Lvl(DEPTH), value, QuoteMode::Folded));
        self.p.b.print_in(&self.cx, term)
    }
}

#[test]
fn a_chain_of_calls_is_read_to_the_constructor_at_its_end() {
    // `link2(x)` is `link1(x)`, which is `last(x)`, which is `succ(x)`.
    let mut p = Prelude::new(false);
    let first = chain(&mut p, 3);
    let x = p.b.var(DEPTH - 1);
    let call = p.call(first, &[x]);
    let mut run = Run::of(p);
    let read = ok(run.computed(call));
    assert!(matches!(read, Value::Ctor(..)), "{read:?}");
    let written = run.show(&read);
    assert!(written.starts_with("succ("), "{written}");
}

#[test]
fn a_call_that_computes_to_a_variable_is_read_as_the_variable() {
    // `add(zero, r)` matches on `zero` and gives `r`, as `append(nil, r)`
    // gives `r`: the call is `r` and nothing else.
    let mut p = Prelude::new(false);
    let zero = p.b.ctor(p.zero);
    let r = p.b.var(0);
    let add = p.add;
    let call = p.call(add, &[zero, r]);
    let run = Run::of(p);
    let read = ok(run.computed(call));
    assert!(
        matches!(&read, Value::Rigid(Head::Var(Lvl(1)), spine) if spine.is_empty()),
        "{read:?}"
    );
}

#[test]
fn a_call_that_unfolds_to_a_match_on_a_variable_stays_as_it_was_written() {
    // `twice(x) = add(x, x)`: `add` waits on `x`, which is open, so the way
    // ends stuck and the last call met on it stands for the value.
    let mut p = Prelude::new(false);
    let add = p.add;
    let twice = one_place(&mut p, "twice", |p| {
        let (x, again) = (p.b.var(0), p.b.var(0));
        p.call(add, &[x, again])
    });
    let x = p.b.var(DEPTH - 1);
    let call = p.call(twice, &[x]);
    let mut run = Run::of(p);
    let read = ok(run.computed(call));
    assert!(
        matches!(&read, Value::Unfold(UnfoldHead::Global(id), ..) if *id == add),
        "{read:?}"
    );
    // `x` stands at level 0 of two, so it is written as index 1.
    assert_eq!(run.show(&read), "add(#1, #1)");
}

#[test]
fn sixty_four_unfoldings_are_the_budget() {
    // A chain of 64 links takes 64 unfoldings and reaches its constructor.
    let mut p = Prelude::new(false);
    let first = chain(&mut p, 64);
    let x = p.b.var(DEPTH - 1);
    let call = p.call(first, &[x]);
    let run = Run::of(p);
    let read = ok(run.computed(call));
    assert!(matches!(read, Value::Ctor(..)), "{read:?}");

    // One link more, and the budget runs out on the way: the last call met
    // stands for the value, and it is a call of a link and not `succ`.
    let mut p = Prelude::new(false);
    let first = chain(&mut p, 65);
    let x = p.b.var(DEPTH - 1);
    let call = p.call(first, &[x]);
    let run = Run::of(p);
    let read = ok(run.computed(call));
    assert!(
        matches!(&read, Value::Unfold(UnfoldHead::Global(_), ..)),
        "{read:?}"
    );
}

#[test]
fn a_call_that_goes_too_deep_is_an_error_and_not_a_value() {
    // The closure leaves such a value out, or reads the whole run again
    // folded, so the call is never kept here as written.
    let mut p = Prelude::new(false);
    let first = chain(&mut p, 3);
    let x = p.b.var(DEPTH - 1);
    let call = p.call(first, &[x]);
    let run = Run::of(p);
    let value = run.value(call);
    assert_eq!(
        computed(&run.cx, value, MAX_DEPTH).err(),
        Some(CoreError::TooDeep)
    );
}
