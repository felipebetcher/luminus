//! `depth` (`lang.md` 3.6) on types built by hand with
//! `lus_core::testing`: what each kind of type reaches.

use lus_core::class::Locals;
use lus_core::depth::{Reach, reaches};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{Lvl, Mark, TermId};
use lus_core::level::LevelGraph;
use lus_core::library::{Found, Known};
use lus_core::term::SortClass;
use lus_core::testing::Builder;
use lus_core::value::{Env, Value};

/// Unwraps what the core answers: no test here expects a core error.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core failed: {error:?}"),
    }
}

/// What a type reaches, under variables of the given types.
fn reached<'r>(cx: &mut Cx<'r>, types: &[TermId], ty: TermId) -> Vec<Reach<'r>> {
    let mut env = Env::empty();
    let mut values = Vec::new();
    for (level, &written) in types.iter().enumerate() {
        values.push(ok(eval(cx, &env, written)));
        env = env.push(
            cx.region(),
            Value::var(Lvl(u32::try_from(level).unwrap_or(u32::MAX))),
        );
    }
    let value = ok(eval(cx, &env, ty));
    ok(reaches(
        cx,
        &mut LevelGraph::new(),
        Locals::Types(&values),
        &value,
        &[],
    ))
    .0
}

/// The library a test needs: `Natural`, `depth`, a thread, `Bound` with `.At`,
/// `Mask`, `Invariant` and a token. It gives the terms of `Mask(thread,
/// bound)` at a bound, of `Invariant(P)` at a content, and of the token.
struct Library {
    mask: TermId,
    invariant: TermId,
    thread: TermId,
    token: TermId,
    at: TermId,
}

impl Library {
    /// `Mask(thread, .At(level))`.
    fn mask_at(&self, b: &mut Builder, level: TermId) -> TermId {
        let bound = b.app(self.at, &[level]);
        b.app(self.mask, &[self.thread, bound])
    }
}

fn library(b: &mut Builder) -> Library {
    let erased = b.sort_of(SortClass::Zero);
    let nat = b.declare("Natural", erased);
    let nat = b.global(nat);
    let any = b.sort();
    let of = b.erased("P", any);
    let depth_ty = b.pi(&[of], nat);
    let depth = b.declare("depth", depth_ty);
    let erased = b.sort_of(SortClass::Zero);
    let thread_ty = b.declare("ThreadId", erased);
    let thread_ty = b.global(thread_ty);
    let thread = b.declare("first", thread_ty);
    let thread = b.global(thread);
    let bound_ty = b.declare_type("Bound", &[], &[]);
    let level = b.erased("level", nat);
    let at = b.declare_ctor(bound_ty, "At", &[level], &[]);
    let bound_ty = b.type_con(bound_ty);
    let who = b.erased("thread", thread_ty);
    let bound = b.erased("bound", bound_ty);
    let tracked = b.sort_of(SortClass::Tracked);
    let mask_ty = b.pi(&[who, bound], tracked);
    let mask = b.declare("Mask", mask_ty);
    let tracked = b.sort_of(SortClass::Tracked);
    let content = b.erased("P", tracked);
    let erased = b.sort_of(SortClass::Zero);
    let invariant_ty = b.pi(&[content], erased);
    let invariant = b.declare("Invariant", invariant_ty);
    let tracked = b.sort_of(SortClass::Tracked);
    let token = b.declare("Heap", tracked);
    let builtins = b.signature.builtins_mut();
    builtins.set(Known::PreludeDepth, Found::Global(depth));
    builtins.set(Known::InvariantMask, Found::Global(mask));
    builtins.set(Known::InvariantBoundCtorAt, Found::Ctor(at));
    builtins.set(Known::InvariantInvariant, Found::Global(invariant));
    Library {
        mask: b.global(mask),
        invariant: b.global(invariant),
        thread,
        token: b.global(token),
        at: b.ctor(at),
    }
}

#[test]
fn a_mask_reaches_its_bound_and_a_token_nothing() {
    let mut b = Builder::new();
    let lib = library(&mut b);
    let two = b.nat_lit(2);
    let mask = lib.mask_at(&mut b, two);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    let found = reached(&mut cx, &[], mask);
    assert_eq!(found.len(), 1);
    assert!(found.iter().all(|reach| reach.computed));
    assert!(reached(&mut cx, &[], lib.token).is_empty());
}

#[test]
fn a_tuple_type_reaches_what_its_fields_reach() {
    let mut b = Builder::new();
    let lib = library(&mut b);
    let two = b.nat_lit(2);
    let mask = lib.mask_at(&mut b, two);
    let first = b.binder(Mark::Many, "token", lib.token);
    let second = b.binder(Mark::Many, "mask", mask);
    let both = b.tuple_ty(&[first, second]);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    let found = reached(&mut cx, &[], both);
    assert_eq!(found.len(), 1);
    let reach = found.first().expect("one reach");
    assert_eq!(reach.path.len(), 1);
    assert_eq!(reach.under.len(), 1);
}

#[test]
fn the_fact_of_an_invariant_reaches_nothing() {
    let mut b = Builder::new();
    let lib = library(&mut b);
    let two = b.nat_lit(2);
    let mask = lib.mask_at(&mut b, two);
    let fact = b.app(lib.invariant, &[mask]);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    assert!(reached(&mut cx, &[], fact).is_empty());
}

#[test]
fn a_type_variable_reaches_depth_of_itself() {
    let mut b = Builder::new();
    library(&mut b);
    let tracked = b.sort_of(SortClass::Tracked);
    let variable = b.var(0);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    let found = reached(&mut cx, &[tracked], variable);
    assert_eq!(found.len(), 1);
    assert!(found.iter().all(|reach| !reach.computed));
}

#[test]
fn a_tracked_function_type_reaches_what_its_binders_reach() {
    let mut b = Builder::new();
    let lib = library(&mut b);
    let two = b.nat_lit(2);
    let mask = lib.mask_at(&mut b, two);
    let taken = b.binder(Mark::Many, "mask", mask);
    let kept = b.tracked_pi(&[taken], lib.token);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    assert_eq!(reached(&mut cx, &[], kept).len(), 1);
}
