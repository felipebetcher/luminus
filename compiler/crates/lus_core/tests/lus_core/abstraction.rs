//! `abstraction`: closing binders over locals of the elaborator, on terms
//! built by hand with `lus_core::testing`.
//!
//! A closed term is printed under a lambda that binds the locals it was
//! closed over, next to the term written with indices by hand: the two have
//! to read the same.

use lus_core::abstraction::{abstract_locals, abstract_telescope, overwrite};
use lus_core::error::CoreError;
use lus_core::eval::Cx;
use lus_core::ids::{Ix, LevelId, LocalId, Mark, Name, Origin, TermId, TypeConId};
use lus_core::meta::{MetaMode, MetaScope};
use lus_core::region::Region;
use lus_core::term::{Binder, ScopeArg, SortClass, Term};
use lus_core::testing::Builder;
use lus_core::value::Value;

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// `Nat`, and `Box(n: Nat)`, a type with a parameter a binder's type can
/// name.
struct Fixture {
    b: Builder,
    nat_ty: TermId,
    boxed: TypeConId,
}

impl Fixture {
    fn new() -> Fixture {
        let mut b = Builder::new();
        let nat = b.declare_type("Nat", &[], &[]);
        let nat_ty = b.type_con(nat);
        let n = b.binder(Mark::Many, "n", nat_ty);
        let boxed = b.declare_type("Box", &[n], &[]);
        Fixture { b, nat_ty, boxed }
    }

    /// A binder of `Nat`.
    fn nat_binder(&mut self, name: &str) -> Binder {
        let ty = self.nat_ty;
        self.b.binder(Mark::Many, name, ty)
    }

    /// `Box(arg)`.
    fn boxed(&mut self, arg: TermId) -> TermId {
        let head = self.b.type_con(self.boxed);
        self.b.app(head, &[arg])
    }

    /// The pair `(first, second)` of two `Nat`.
    fn pair(&mut self, first: TermId, second: TermId) -> TermId {
        let a = self.nat_binder("a");
        let b = self.nat_binder("b");
        let ty = self.b.tuple_ty(&[a, b]);
        self.b.tuple(ty, &[first, second])
    }
}

/// `term` under a lambda that binds `scope`.
fn under(cx: &mut Cx, scope: &[Binder], term: TermId) -> TermId {
    let telescope = cx.store_mut().add_telescope(scope);
    cx.store_mut()
        .add(Term::Lam(telescope, term), Origin::CHECKER)
}

/// An unknown whose scope is the locals `scope`, outermost first, each one a
/// solution may name.
fn unknown_over(cx: &mut Cx, scope: &[LocalId]) -> lus_core::ids::MetaId {
    let ty = Value::Sort(LevelId::new(0), SortClass::Any);
    let mut node = None;
    for &local in scope {
        node = Some(
            cx.metas_mut()
                .push_scope(node, local, Name(0), ty, Mark::Many, None),
        );
    }
    let scope = MetaScope {
        node,
        ..MetaScope::default()
    };
    cx.metas_mut()
        .fresh_in(ty, MetaMode::Runtime, Origin::CHECKER, scope)
}

#[test]
fn a_local_under_a_binder_becomes_the_index_of_its_binder() {
    let mut f = Fixture::new();
    // function (y: Nat) { (x, y) }, with `x` the local 0: under `y`, `x` is
    // index 1 once a binder of `x` is put around the function.
    let x = f.nat_binder("x");
    let y = f.nat_binder("y");
    let free = f.b.free(0);
    let own = f.b.var(0);
    let pair = f.pair(free, own);
    let term = f.b.lam(&[y], pair);
    let outer = f.b.var(1);
    let own = f.b.var(0);
    let written = f.pair(outer, own);
    let written = f.b.lam(&[y], written);
    let expected = f.b.lam(&[x], written);
    let region = Region::new();
    let mut cx = f.b.take_cx(&region);
    let closed = ok(abstract_locals(&mut cx, term, &[LocalId(0)]));
    let whole = under(&mut cx, &[x], closed);
    assert_eq!(f.b.print_in(&cx, whole), f.b.print_in(&cx, expected));
}

#[test]
fn a_term_that_names_none_of_the_locals_is_the_same_id() {
    let mut f = Fixture::new();
    let y = f.nat_binder("y");
    let own = f.b.var(0);
    let boxed = f.boxed(own);
    let no_local = f.b.lam(&[y], boxed);
    // It names local 0, and the binder closes local 5, made after it.
    let free = f.b.free(0);
    let older = f.boxed(free);
    let region = Region::new();
    let mut cx = f.b.take_cx(&region);
    let count = cx.store().term_count();
    assert_eq!(
        abstract_locals(&mut cx, no_local, &[LocalId(0)]),
        Ok(no_local)
    );
    assert_eq!(abstract_locals(&mut cx, older, &[LocalId(5)]), Ok(older));
    assert_eq!(cx.store().term_count(), count);
}

#[test]
fn a_binder_of_a_telescope_is_closed_over_the_binders_before_it() {
    let mut f = Fixture::new();
    // (n: Nat, v: Box(n)), with `n` the local 0 and `v` the local 1.
    let n = f.nat_binder("n");
    let free = f.b.free(0);
    let boxed = f.boxed(free);
    let v = f.b.binder(Mark::Many, "v", boxed);
    let region = Region::new();
    let mut cx = f.b.take_cx(&region);
    let closed = ok(abstract_telescope(
        &mut cx,
        &[n, v],
        &[LocalId(0), LocalId(1)],
    ));
    let [first, second] = closed.as_slice() else {
        panic!("a telescope of two binders gave {closed:?}");
    };
    assert_eq!(first.ty, f.nat_ty);
    let Some(Term::App(_, args)) = cx.store().term(second.ty) else {
        panic!("`Box(n)` is no call");
    };
    let n_here = cx.store_mut().add(Term::Var(Ix(0)), Origin::CHECKER);
    assert_eq!(cx.store().terms(args), &[n_here]);
}

#[test]
fn an_unknown_that_keeps_a_local_is_given_its_variable() {
    let mut f = Fixture::new();
    let y = f.nat_binder("y");
    let region = Region::new();
    let mut cx = f.b.take_cx(&region);
    let x = LocalId(0);
    // function (y: Nat) { ?m }, with `x` in the scope of `?m`.
    let meta = unknown_over(&mut cx, &[x]);
    let hole = cx.store_mut().add(Term::Meta(meta), Origin::CHECKER);
    let term = under(&mut cx, &[y], hole);
    let closed = ok(abstract_locals(&mut cx, term, &[x]));
    let Some(Term::Lam(_, body)) = cx.store().term(closed) else {
        panic!("the function is not one");
    };
    let Some(Term::MetaIn(found, args)) = cx.store().term(body) else {
        panic!("the unknown is given nothing");
    };
    assert_eq!(found, meta);
    let x_here = cx.store_mut().add(Term::Var(Ix(1)), Origin::CHECKER);
    let given = [ScopeArg {
        local: x,
        term: x_here,
    }];
    assert_eq!(cx.store().scope_args(args), &given);
    // One whose scope does not hold `x` stays as it is.
    let alone = unknown_over(&mut cx, &[]);
    let hole = cx.store_mut().add(Term::Meta(alone), Origin::CHECKER);
    assert_eq!(abstract_locals(&mut cx, hole, &[x]), Ok(hole));
}

#[test]
fn what_overwrites_a_node_made_apart_is_closed_as_the_node_was() {
    let mut f = Fixture::new();
    let y = f.nat_binder("y");
    let region = Region::new();
    let mut cx = f.b.take_cx(&region);
    let x = LocalId(0);
    // function (y: Nat) { _ }, where `_` is written later and names `x`.
    let stand_in = cx
        .store_mut()
        .add_apart(Term::Free(LocalId(9)), Origin::CHECKER);
    let term = under(&mut cx, &[y], stand_in);
    let closed = ok(abstract_locals(&mut cx, term, &[x]));
    let Some(Term::Lam(_, body)) = cx.store().term(closed) else {
        panic!("the function is not one");
    };
    // The closed term holds a copy; the node stays where it was made.
    assert_ne!(body, stand_in);
    let written = cx.store_mut().add(Term::Free(x), Origin::CHECKER);
    assert_eq!(
        overwrite(&mut cx, stand_in, written, Origin::CHECKER),
        Ok(true)
    );
    assert_eq!(cx.store().term(stand_in), Some(Term::Free(x)));
    assert_eq!(cx.store().term(body), Some(Term::Var(Ix(1))));
}
