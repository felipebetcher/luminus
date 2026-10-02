//! Evaluation, quoting and the metavariables, on terms built by hand with
//! `lus_core::testing`.
//!
//! The snapshots are under `tests/snapshots/eval/`. Run the tests with
//! `LUS_BLESS=1` to write them.

use std::path::PathBuf;

use lus_core::class::{Class4, ClassFormula, Locals, class_of, formula};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, apply, eval, force};
use lus_core::ids::{CtorId, GlobalId, Ix, Lvl, Mark, Origin, PlaceId, TermId, TypeConId};
use lus_core::meta::MetaMode;
use lus_core::nat::BigUint;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::GlobalKind;
use lus_core::term::{FixKind, LendKind, PiClass, Place, SortClass, Term, Unfold};
use lus_core::testing::{Arm, Builder, Memory};
use lus_core::value::{Args, Elim, Env, Head, MemoryHead, PlaceValue, Value};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// A small number as the big integer a closed `Nat` is kept in.
fn big(value: u64) -> BigUint {
    BigUint::from(value)
}

/// An environment of `depth` variables: the context a value is quoted in.
fn context(depth: u32) -> Env {
    (0..depth).fold(Env::empty(), |env, level| env.push(Value::var(Lvl(level))))
}

// ---- the fixture -----------------------------------------------------------

/// The pieces of `prelude.lus` and `machine.lus` the tests are written
/// against. With `binary` the checker knows them by name, so the rules of
/// `lang.md` 2.11 fire; without it they are ordinary definitions and the same
/// programs compute on `zero` and `succ`.
struct Prelude {
    b: Builder,
    nat: TypeConId,
    nat_ty: TermId,
    zero: CtorId,
    succ: CtorId,
    add: GlobalId,
    sub: GlobalId,
    half: GlobalId,
    nat_of_u64: GlobalId,
    pair: TypeConId,
    pair_of: CtorId,
}

impl Prelude {
    fn new(binary: bool) -> Prelude {
        let mut b = Builder::new();

        // Nat = type Nat { zero; succ(* pred: Nat); };
        let nat = b.declare_type("Nat", &[], &[]);
        let nat_ty = b.type_con(nat);
        let zero = b.declare_ctor(nat, "zero", &[], &[]);
        let pred = b.binder(Mark::Many, "pred", nat_ty);
        let succ = b.declare_ctor(nat, "succ", &[pred], &[]);

        let add = define_add(&mut b, nat, zero, succ, nat_ty);
        let sub = define_sub(&mut b, nat, zero, succ, nat_ty);
        let half = define_half(&mut b, nat, zero, succ, nat_ty);

        // machine.lus: `extern u64: Type;` and `axiom nat: function (x: u64) -> Nat;`
        let sort = b.sort();
        let u64_global =
            b.declare_global("u64", sort, None, Unfold::Transparent, GlobalKind::Extern);
        let u64_ty = b.global(u64_global);
        let x = b.binder(Mark::Many, "x", u64_ty);
        let nat_of_u64_ty = b.pi(&[x], nat_ty);
        let nat_of_u64 = b.declare("nat", nat_of_u64_ty);

        // Pair = type Pair(A: Type, B: Type) { pair(first: A, second: B); };
        // One constructor whose result is the type applied to its parameters,
        // so `v.first` is allowed on it (`lang.md` 2.10).
        let sort = b.sort();
        let a_param = b.erased("A", sort);
        let sort = b.sort();
        let b_param = b.erased("B", sort);
        let pair = b.declare_type("Pair", &[a_param, b_param], &[]);
        // The fields stand under the parameters: `A` is index 1 under [A, B],
        // and `B` is index 1 again under [A, B, first].
        let a_var = b.var(1);
        let first = b.binder(Mark::Many, "first", a_var);
        let b_var = b.var(1);
        let second = b.binder(Mark::Many, "second", b_var);
        let pair_of = b.declare_ctor(pair, "pair", &[first, second], &[]);

        if binary {
            let builtins = b.signature.builtins_mut();
            builtins.nat = Some(nat);
            builtins.zero = Some(zero);
            builtins.succ = Some(succ);
            builtins.add = Some(add);
            builtins.sub = Some(sub);
            builtins.half = Some(half);
            builtins.u64_type = Some(u64_global);
            builtins.nat_of_u64 = Some(nat_of_u64);
        }

        Prelude {
            b,
            nat,
            nat_ty,
            zero,
            succ,
            add,
            sub,
            half,
            nat_of_u64,
            pair,
            pair_of,
        }
    }

    /// `succ(succ(...zero))`, the number written out.
    fn unary(&mut self, value: u64) -> TermId {
        let mut term = self.b.ctor(self.zero);
        for _ in 0..value {
            let head = self.b.ctor(self.succ);
            term = self.b.app(head, &[term]);
        }
        term
    }

    /// A call of a global with every argument.
    fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        let head = self.b.global(global);
        self.b.app(head, args)
    }

    /// The term of a value, written in the surface syntax.
    fn show(&self, cx: &mut Cx, value: &Value, mode: QuoteMode) -> String {
        let term = ok(quote(cx, Lvl(0), value, mode));
        self.b.print_in(cx, term)
    }

    /// Quotes a value, evaluates the term that came out under `depth` fresh
    /// variables, quotes that again, and says the two are written the same. A
    /// term the core wrote has to mean what the value it was written from
    /// meant; conversion is built on that.
    fn round_trip(&self, cx: &mut Cx, value: &Value, depth: u32, mode: QuoteMode) -> String {
        let first = ok(quote(cx, Lvl(depth), value, mode));
        let text = self.b.print_in(cx, first);
        let again = ok(eval(cx, &context(depth), first));
        let second = ok(quote(cx, Lvl(depth), &again, mode));
        assert_eq!(text, self.b.print_in(cx, second), "it did not come back");
        text
    }

    /// What a number value stands for, on the binary form and on the unary one
    /// alike. It forces as it goes, so a glued call is computed here.
    fn number(&self, cx: &Cx, value: Value) -> Option<BigUint> {
        let mut total = BigUint::ZERO;
        let mut current = force(cx, value).ok()?;
        loop {
            match current {
                Value::Nat(number) => return Some(total + number),
                Value::Ctor(ctor, ref args) if ctor == self.zero && args.is_empty() => {
                    return Some(total);
                }
                Value::Ctor(ctor, ref args) if ctor == self.succ && args.len() == 1 => {
                    total += 1u32;
                    current = force(cx, args.first()?.clone()).ok()?;
                }
                _ => return None,
            }
        }
    }
}

/// `add` as `prelude.lus` writes it: a global whose value is a local function
/// that calls itself. The de Bruijn indices only make sense read together.
fn define_add(
    b: &mut Builder,
    nat: TypeConId,
    zero: CtorId,
    succ: CtorId,
    nat_ty: TermId,
) -> GlobalId {
    let a = b.binder(Mark::Many, "a", nat_ty);
    let second = b.binder(Mark::Many, "b", nat_ty);
    let ty = b.pi(&[a, second], nat_ty);
    // Inside the body the scope is [a, b, add]: the body stands under the
    // binders and then the function, which is index 0.
    let scrutinee = b.var(2);
    let zero_body = b.var(1);
    // succ(a1) => succ(add(a1, b)); the scope is [a, b, add, a1].
    let itself = b.var(1);
    let a1 = b.var(0);
    let b_in_branch = b.var(2);
    let recursive = b.app(itself, &[a1, b_in_branch]);
    let head = b.ctor(succ);
    let succ_body = b.app(head, &[recursive]);
    let body = b.match_on(
        scrutinee,
        nat,
        nat_ty,
        &[(zero, zero_body), (succ, succ_body)],
    );
    let value = b.fix("add", &[a, second], nat_ty, body, Unfold::Transparent);
    b.define("add", ty, value)
}

/// `sub` as `prelude.lus` writes it: the recursion is on the second argument.
fn define_sub(
    b: &mut Builder,
    nat: TypeConId,
    zero: CtorId,
    succ: CtorId,
    nat_ty: TermId,
) -> GlobalId {
    let a = b.binder(Mark::Many, "a", nat_ty);
    let second = b.binder(Mark::Many, "b", nat_ty);
    let ty = b.pi(&[a, second], nat_ty);
    // The scope is [a, b, sub]: `match b { zero => a, succ(b1) => ... }`.
    let outer_scrutinee = b.var(1);
    let outer_zero = b.var(2);
    // Under [a, b, sub, b1]: `match a { zero => zero, succ(a1) => sub(a1, b1) }`.
    let inner_scrutinee = b.var(3);
    let inner_zero = b.ctor(zero);
    // Under [a, b, sub, b1, a1].
    let itself = b.var(2);
    let a1 = b.var(0);
    let b1 = b.var(1);
    let recursive = b.app(itself, &[a1, b1]);
    let inner = b.match_on(
        inner_scrutinee,
        nat,
        nat_ty,
        &[(zero, inner_zero), (succ, recursive)],
    );
    let body = b.match_on(
        outer_scrutinee,
        nat,
        nat_ty,
        &[(zero, outer_zero), (succ, inner)],
    );
    let value = b.fix("sub", &[a, second], nat_ty, body, Unfold::Transparent);
    b.define("sub", ty, value)
}

/// `half` as `prelude.lus` writes it: two steps at a time.
fn define_half(
    b: &mut Builder,
    nat: TypeConId,
    zero: CtorId,
    succ: CtorId,
    nat_ty: TermId,
) -> GlobalId {
    let n = b.binder(Mark::Many, "n", nat_ty);
    let ty = b.pi(&[n], nat_ty);
    // The scope is [n, half].
    let outer_scrutinee = b.var(1);
    let outer_zero = b.ctor(zero);
    // Under [n, half, n1].
    let inner_scrutinee = b.var(0);
    let inner_zero = b.ctor(zero);
    // Under [n, half, n1, n2].
    let itself = b.var(2);
    let n2 = b.var(0);
    let recursive = b.app(itself, &[n2]);
    let head = b.ctor(succ);
    let succ_body = b.app(head, &[recursive]);
    let inner = b.match_on(
        inner_scrutinee,
        nat,
        nat_ty,
        &[(zero, inner_zero), (succ, succ_body)],
    );
    let body = b.match_on(
        outer_scrutinee,
        nat,
        nat_ty,
        &[(zero, outer_zero), (succ, inner)],
    );
    let value = b.fix("half", &[n], nat_ty, body, Unfold::Transparent);
    b.define("half", ty, value)
}

// ---- functions, bindings and literals ---------------------------------------

#[test]
fn the_identity_function_gives_its_argument_back() {
    let mut p = Prelude::new(true);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let body = p.b.var(0);
    let identity = p.b.lam(&[x], body);
    let three = p.b.nat_lit(3);
    let term = p.b.app(identity, &[three]);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "3");
}

#[test]
fn a_constant_function_drops_its_argument() {
    let mut p = Prelude::new(true);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let y = p.b.binder(Mark::Many, "y", p.nat_ty);
    let body = p.b.var(1);
    let constant = p.b.lam(&[x, y], body);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let term = p.b.app(constant, &[one, two]);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "1");
}

#[test]
fn a_function_with_the_wrong_number_of_arguments_is_an_arity_error() {
    let mut p = Prelude::new(true);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let body = p.b.var(0);
    let identity = p.b.lam(&[x], body);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let term = p.b.app(identity, &[one, two]);
    let cx = p.b.take_cx();
    assert_eq!(eval(&cx, &Env::empty(), term).err(), Some(CoreError::Arity));
}

#[test]
fn a_let_binds_its_value_and_leaves_no_trace() {
    let mut p = Prelude::new(true);
    // { x: Nat = 3; succ(x); }
    let three = p.b.nat_lit(3);
    let x = p.b.var(0);
    let head = p.b.ctor(p.succ);
    let body = p.b.app(head, &[x]);
    let term = p.b.let_in("x", p.nat_ty, three, body);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "4");
}

// ---- match -----------------------------------------------------------------

#[test]
fn a_match_takes_the_branch_of_its_constructor() {
    // The builtins are not set, so the scrutinee stays `succ(zero)` and the
    // branch is picked by the constructor itself.
    let mut p = Prelude::new(false);
    let one = p.unary(1);
    let zero_body = p.b.nat_lit(100);
    let pred = p.b.var(0);
    let term =
        p.b.match_on(one, p.nat, p.nat_ty, &[(p.zero, zero_body), (p.succ, pred)]);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "zero");
}

#[test]
fn a_match_on_a_variable_is_stuck_and_keeps_its_branches() {
    let mut p = Prelude::new(false);
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let scrutinee = p.b.var(0);
    let zero_body = p.b.ctor(p.zero);
    let pred = p.b.var(0);
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, zero_body), (p.succ, pred)],
    );
    let term = p.b.lam(&[n], body);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    // The branches are not evaluated until a constructor arrives, and quoting
    // writes them all back out.
    assert_eq!(
        p.show(&mut cx, &value, QuoteMode::Folded),
        "function (n: Nat) { match n { zero => zero, succ(pred) => pred, }; }"
    );
}

#[test]
fn a_constructor_with_no_branch_takes_the_catch_all() {
    let mut p = Prelude::new(false);
    let one = p.unary(1);
    let zero_body = p.b.nat_lit(100);
    let default = p.b.nat_lit(7);
    let term = p.b.match_full(
        one,
        Some(p.nat),
        "n",
        p.nat_ty,
        &[Arm {
            ctor: Some(p.zero),
            names: &[],
            body: zero_body,
        }],
        Some(default),
    );
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "7");
}

#[test]
fn a_match_on_a_tuple_binds_every_field() {
    let mut p = Prelude::new(true);
    let first = p.b.binder(Mark::Many, "first", p.nat_ty);
    let second = p.b.binder(Mark::Many, "second", p.nat_ty);
    let ty = p.b.tuple_ty(&[first, second]);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let value = p.b.tuple(ty, &[one, two]);
    // match (1, 2) { (first, second) => second, }
    let body = p.b.var(0);
    let term = p.b.match_full(
        value,
        None,
        "pair",
        p.nat_ty,
        &[Arm {
            ctor: None,
            names: &["first", "second"],
            body,
        }],
        None,
    );
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "2");
}

#[test]
fn a_match_with_no_branch_for_the_constructor_and_no_catch_all_is_an_error() {
    let mut p = Prelude::new(false);
    let one = p.unary(1);
    let zero_body = p.b.nat_lit(100);
    let term = p.b.match_full(
        one,
        Some(p.nat),
        "n",
        p.nat_ty,
        &[Arm {
            ctor: Some(p.zero),
            names: &[],
            body: zero_body,
        }],
        None,
    );
    let cx = p.b.take_cx();
    assert_eq!(
        eval(&cx, &Env::empty(), term).err(),
        Some(CoreError::Malformed)
    );
}

#[test]
fn a_projection_of_a_number_is_a_term_that_cannot_be() {
    let mut p = Prelude::new(true);
    let three = p.b.nat_lit(3);
    let term = p.b.proj(three, 0, "first");
    let cx = p.b.take_cx();
    assert_eq!(
        eval(&cx, &Env::empty(), term).err(),
        Some(CoreError::Malformed)
    );
}

// ---- projection ------------------------------------------------------------

#[test]
fn a_projection_of_a_tuple_is_that_field() {
    let mut p = Prelude::new(true);
    let first = p.b.binder(Mark::Many, "first", p.nat_ty);
    let second = p.b.binder(Mark::Many, "second", p.nat_ty);
    let ty = p.b.tuple_ty(&[first, second]);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let tuple = p.b.tuple(ty, &[one, two]);
    let term = p.b.proj(tuple, 1, "second");
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "2");
}

#[test]
fn a_projection_of_a_one_constructor_value_skips_the_parameters() {
    let mut p = Prelude::new(true);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let head = p.b.ctor(p.pair_of);
    let a_ty = p.b.type_con(p.nat);
    let b_ty = p.b.type_con(p.nat);
    // pair(Nat, Nat, 1, 2).first is 1: the parameters come first and are no
    // field.
    let value = p.b.app(head, &[a_ty, b_ty, one, two]);
    let term = p.b.proj(value, 0, "first");
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "1");
}

#[test]
fn a_projection_of_a_variable_is_stuck() {
    let mut p = Prelude::new(true);
    let pair_ty = p.b.type_con(p.pair);
    let nat = p.b.type_con(p.nat);
    let applied = p.b.app(pair_ty, &[nat, nat]);
    let v = p.b.binder(Mark::Many, "v", applied);
    let base = p.b.var(0);
    let body = p.b.proj(base, 0, "first");
    let term = p.b.lam(&[v], body);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(
        p.show(&mut cx, &value, QuoteMode::Folded),
        "function (v: Pair(Nat, Nat)) { v.first; }"
    );
}

// ---- globals and local functions -------------------------------------------

#[test]
fn a_recursive_global_computes_on_unary_numbers() {
    let mut p = Prelude::new(false);
    let two = p.unary(2);
    let three = p.unary(3);
    let term = p.call(p.add, &[two, three]);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    // Folded, the call is still the call that was written.
    assert_eq!(
        p.show(&mut cx, &value, QuoteMode::Folded),
        "add(succ(succ(zero)), succ(succ(succ(zero))))"
    );
    assert_eq!(p.number(&cx, value), Some(big(5)));
}

#[test]
fn a_folded_quote_does_not_force_what_it_writes() {
    let mut p = Prelude::new(true);
    // A global whose body mentions a variable that its own environment does
    // not hold: evaluating it is an error, and a folded quote never does.
    let body = p.b.var(0);
    let broken = p.b.define("broken", p.nat_ty, body);
    let term = p.b.global(broken);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "broken");
    // Forcing it, or quoting it unfolded, does reach the body.
    assert_eq!(force(&cx, value.clone()).err(), Some(CoreError::BadId));
    assert_eq!(
        quote(&mut cx, Lvl(0), &value, QuoteMode::Unfolded).err(),
        Some(CoreError::BadId)
    );
}

#[test]
fn an_opaque_global_stays_rigid() {
    let mut p = Prelude::new(true);
    let three = p.b.nat_lit(3);
    let slow = p.b.declare_global(
        "slow",
        p.nat_ty,
        Some(three),
        Unfold::Opaque,
        GlobalKind::Def,
    );
    let term = p.b.global(slow);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    let forced = ok(force(&cx, value));
    assert!(
        matches!(forced, Value::Rigid(Head::Global(_), _)),
        "{forced:?}"
    );
    // Its body is never reached, however hard a caller looks.
    assert_eq!(p.show(&mut cx, &forced, QuoteMode::Unfolded), "slow");
}

#[test]
fn a_global_with_no_body_stays_rigid() {
    let mut p = Prelude::new(true);
    let seven = p.b.u64_lit(7);
    let term = p.call(p.nat_of_u64, &[seven]);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    // The builtin rule fires here, because `nat` of `machine.lus` is one.
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "7");
}

#[test]
fn a_transparent_fix_computes() {
    let mut p = Prelude::new(false);
    // double = function double(* n: Nat) -> Nat {
    //     match n { zero => zero, succ(n1) => succ(succ(double(n1))) };
    // };
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    // The scope of the body is [n, double].
    let scrutinee = p.b.var(1);
    let zero_body = p.b.ctor(p.zero);
    let itself = p.b.var(1);
    let n1 = p.b.var(0);
    let recursive = p.b.app(itself, &[n1]);
    let head = p.b.ctor(p.succ);
    let once = p.b.app(head, &[recursive]);
    let head = p.b.ctor(p.succ);
    let twice = p.b.app(head, &[once]);
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, zero_body), (p.succ, twice)],
    );
    let double = p.b.fix("double", &[n], p.nat_ty, body, Unfold::Transparent);
    let three = p.unary(3);
    let term = p.b.app(double, &[three]);
    let cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.number(&cx, value), Some(big(6)));
}

#[test]
fn an_unapplied_local_function_is_a_value() {
    // A local function that has no arguments yet has nothing to compute, so
    // forcing it gives it back. Calling it is what runs its body, because the
    // body stands under the binders and then the function.
    let mut p = Prelude::new(false);
    // next = function next(* n: Nat) -> Nat { succ(n); };
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let head = p.b.ctor(p.succ);
    let argument = p.b.var(1);
    let body = p.b.app(head, &[argument]);
    let term = p.b.fix("next", &[n], p.nat_ty, body, Unfold::Transparent);
    let cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    let forced = ok(force(&cx, value));
    assert!(matches!(forced, Value::Unfold(..)), "{forced:?}");

    let zero = Value::Ctor(p.zero, Args::from(Vec::new()));
    let called = ok(apply(&cx, forced, Args::from(vec![zero])));
    assert_eq!(p.number(&cx, called), Some(big(1)));
}

#[test]
fn a_local_function_of_no_parameter_waits_for_its_call() {
    // `function now() -> Nat { succ(zero); }` is a function (`lang.md` 2.3):
    // forcing it gives it back, and `now()` runs its body.
    let mut p = Prelude::new(false);
    let head = p.b.ctor(p.succ);
    let zero = p.b.ctor(p.zero);
    let body = p.b.app(head, &[zero]);
    let fix = p.b.fix("now", &[], p.nat_ty, body, Unfold::Transparent);
    let call = p.b.app(fix, &[]);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), fix));
    let forced = ok(force(&cx, value.clone()));
    assert!(matches!(forced, Value::Unfold(..)), "{forced:?}");
    assert_eq!(p.number(&cx, value.clone()), None);
    assert_eq!(
        p.show(&mut cx, &forced, QuoteMode::Unfolded),
        "function now() -> Nat { succ(zero); }"
    );
    let called = ok(eval(&cx, &Env::empty(), call));
    assert_eq!(p.number(&cx, called), Some(big(1)));
    let applied = ok(apply(&cx, forced, Args::from(Vec::new())));
    assert_eq!(p.number(&cx, applied), Some(big(1)));
}

#[test]
fn a_loop_of_no_state_is_its_call_already() {
    // A `loop` of no state is called where it is written (`lang.md` 2.14):
    // its value is what its body gives, and one more `()` adds nothing.
    let mut p = Prelude::new(false);
    let head = p.b.ctor(p.succ);
    let zero = p.b.ctor(p.zero);
    let body = p.b.app(head, &[zero]);
    let looped = p.b.fix_of_kind(
        "now",
        FixKind::Loop,
        &[],
        p.nat_ty,
        body,
        Unfold::Transparent,
    );
    let call = p.b.app(looped, &[]);
    let cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), looped));
    assert_eq!(p.number(&cx, value), Some(big(1)));
    let called = ok(eval(&cx, &Env::empty(), call));
    assert_eq!(p.number(&cx, called), Some(big(1)));
}

#[test]
fn an_opaque_fix_stays_rigid() {
    let mut p = Prelude::new(false);
    // An `unbounded` loop: its body would run for ever, and nothing unfolds it.
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    // The scope of the body is [n, spin].
    let itself = p.b.var(0);
    let argument = p.b.var(1);
    let body = p.b.app(itself, &[argument]);
    let spin = p.b.fix("spin", &[n], p.nat_ty, body, Unfold::Opaque);
    let zero = p.b.ctor(p.zero);
    let term = p.b.app(spin, &[zero]);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    let forced = ok(force(&cx, value));
    assert!(
        matches!(forced, Value::Rigid(Head::Fix(..), _)),
        "{forced:?}"
    );
    assert_eq!(
        p.show(&mut cx, &forced, QuoteMode::Unfolded),
        "(function spin(n: Nat) -> Nat unbounded { spin(n); })(zero)"
    );
}

#[test]
fn a_term_that_loops_stops_at_the_depth_limit() {
    // The chain of unfoldings is what goes deep here, so the test runs on a
    // big stack.
    let error = lus_testkit::with_big_stack(|| {
        let mut p = Prelude::new(false);
        let n = p.b.binder(Mark::Many, "n", p.nat_ty);
        let itself = p.b.var(0);
        let argument = p.b.var(1);
        let body = p.b.app(itself, &[argument]);
        let spin = p.b.fix("spin", &[n], p.nat_ty, body, Unfold::Transparent);
        let zero = p.b.ctor(p.zero);
        let term = p.b.app(spin, &[zero]);
        let cx = p.b.take_cx();
        let value = eval(&cx, &Env::empty(), term);
        force(&cx, value.unwrap_or(Value::U64(0))).err()
    });
    assert_eq!(error, Some(CoreError::TooDeep));
}

// ---- local definitions and metavariables -----------------------------------

#[test]
fn force_sees_a_local_definition_until_it_is_popped() {
    let mut p = Prelude::new(false);
    let one = p.unary(1);
    let mut cx = p.b.take_cx();
    let definition = ok(eval(&cx, &Env::empty(), one));
    // `n` is a variable of the context: nothing is known about it yet.
    let n = Value::var(Lvl(0));
    let before = ok(force(&cx, n.clone()));
    assert!(
        matches!(before, Value::Rigid(Head::Var(_), _)),
        "{before:?}"
    );

    // Entering the branch for `succ(k)` teaches that `n` is `succ(k)`.
    cx.push_def(Lvl(0), definition);
    let inside = ok(force(&cx, n.clone()));
    assert_eq!(p.show(&mut cx, &inside, QuoteMode::Folded), "succ(zero)");

    // Leaving it forgets that again, and the value made before still forces.
    assert!(cx.pop_def());
    let after = ok(force(&cx, n));
    assert!(matches!(after, Value::Rigid(Head::Var(_), _)), "{after:?}");
}

#[test]
fn force_sees_through_a_solved_meta() {
    let mut p = Prelude::new(true);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let body = p.b.var(0);
    let identity = p.b.lam(&[x], body);
    let mut cx = p.b.take_cx();
    let solution = ok(eval(&cx, &Env::empty(), identity));
    let ty = Value::Sort(lus_core::ids::LevelId::new(0), SortClass::Any);
    let meta = cx.metas_mut().fresh(ty, MetaMode::Runtime, Origin::CHECKER);

    // `?m(3)` is stuck while nothing has solved `?m`.
    let value = Value::Flex(meta, vec![Elim::App(Args::from(vec![Value::Nat(big(3))]))]);
    let stuck = ok(force(&cx, value.clone()));
    assert!(matches!(stuck, Value::Flex(..)), "{stuck:?}");
    assert_eq!(p.show(&mut cx, &stuck, QuoteMode::Folded), "?0(3)");

    // Once it is solved, forcing applies the solution to the spine.
    assert!(cx.metas_mut().solve(meta, solution).is_ok());
    let forced = ok(force(&cx, value.clone()));
    assert_eq!(p.show(&mut cx, &forced, QuoteMode::Folded), "3");

    // Quoting writes the solution too, in either mode: `?0` never reaches a
    // term that something else will read.
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "3");
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Unfolded), "3");

    // A meta is solved once only.
    assert_eq!(
        cx.metas_mut().solve(meta, Value::Nat(big(4))).err(),
        Some(CoreError::AlreadySolved)
    );
}

// ---- the binary rules for closed numbers -----------------------------------

/// How far the rules are checked against the unary computation.
const UP_TO: u64 = 20;

#[test]
fn the_zero_rule_gives_the_number_zero() {
    let mut binary = Prelude::new(true);
    let term = binary.b.ctor(binary.zero);
    let cx = binary.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert!(matches!(value, Value::Nat(_)), "{value:?}");
    assert_eq!(binary.number(&cx, value), Some(big(0)));

    // Without the builtin the same term is the constructor itself.
    let mut unary = Prelude::new(false);
    let term = unary.b.ctor(unary.zero);
    let cx = unary.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert!(matches!(value, Value::Ctor(..)), "{value:?}");
    assert_eq!(unary.number(&cx, value), Some(big(0)));
}

#[test]
fn the_succ_rule_agrees_with_the_unary_one() {
    let mut binary = Prelude::new(true);
    let mut terms = Vec::new();
    for number in 0..=UP_TO {
        let literal = binary.b.nat_lit(number);
        let head = binary.b.ctor(binary.succ);
        terms.push(binary.b.app(head, &[literal]));
    }
    let cx = binary.b.take_cx();
    for (number, term) in terms.into_iter().enumerate() {
        let value = ok(eval(&cx, &Env::empty(), term));
        assert!(matches!(value, Value::Nat(_)), "{value:?}");
        assert_eq!(binary.number(&cx, value), Some(big(number as u64 + 1)));
    }

    let mut unary = Prelude::new(false);
    let mut terms = Vec::new();
    for number in 0..=UP_TO {
        let written = unary.unary(number);
        let head = unary.b.ctor(unary.succ);
        terms.push(unary.b.app(head, &[written]));
    }
    let cx = unary.b.take_cx();
    for (number, term) in terms.into_iter().enumerate() {
        let value = ok(eval(&cx, &Env::empty(), term));
        assert_eq!(unary.number(&cx, value), Some(big(number as u64 + 1)));
    }
}

#[test]
fn the_match_rule_agrees_with_the_unary_one() {
    // `match n { zero => zero, succ(k) => k }` on every number up to the limit.
    let mut binary = Prelude::new(true);
    let mut terms = Vec::new();
    for number in 0..=UP_TO {
        let literal = binary.b.nat_lit(number);
        let zero_body = binary.b.ctor(binary.zero);
        let k = binary.b.var(0);
        terms.push(binary.b.match_on(
            literal,
            binary.nat,
            binary.nat_ty,
            &[(binary.zero, zero_body), (binary.succ, k)],
        ));
    }
    let cx = binary.b.take_cx();
    for (number, term) in terms.into_iter().enumerate() {
        let value = ok(eval(&cx, &Env::empty(), term));
        let expected = big(number.saturating_sub(1) as u64);
        assert_eq!(binary.number(&cx, value), Some(expected), "at {number}");
    }

    let mut unary = Prelude::new(false);
    let mut terms = Vec::new();
    for number in 0..=UP_TO {
        let written = unary.unary(number);
        let zero_body = unary.b.ctor(unary.zero);
        let k = unary.b.var(0);
        terms.push(unary.b.match_on(
            written,
            unary.nat,
            unary.nat_ty,
            &[(unary.zero, zero_body), (unary.succ, k)],
        ));
    }
    let cx = unary.b.take_cx();
    for (number, term) in terms.into_iter().enumerate() {
        let value = ok(eval(&cx, &Env::empty(), term));
        let expected = big(number.saturating_sub(1) as u64);
        assert_eq!(unary.number(&cx, value), Some(expected), "at {number}");
    }
}

/// Runs a global of two arguments on every pair up to the limit, once on
/// closed numbers and once on `zero` and `succ`, and says the two agree with
/// `expected`.
fn two_arguments(pick: impl Fn(&Prelude) -> GlobalId, expected: impl Fn(u64, u64) -> u64) {
    let mut binary = Prelude::new(true);
    let global = pick(&binary);
    let mut terms = Vec::new();
    for left in 0..=UP_TO {
        for right in 0..=UP_TO {
            let a = binary.b.nat_lit(left);
            let b = binary.b.nat_lit(right);
            terms.push((left, right, binary.call(global, &[a, b])));
        }
    }
    let cx = binary.b.take_cx();
    for (left, right, term) in terms {
        let value = ok(eval(&cx, &Env::empty(), term));
        // The rule answers at once: the call never unfolds.
        assert!(matches!(value, Value::Nat(_)), "{left} {right}: {value:?}");
        assert_eq!(
            binary.number(&cx, value),
            Some(big(expected(left, right))),
            "{left} {right}"
        );
    }

    let mut unary = Prelude::new(false);
    let global = pick(&unary);
    let mut terms = Vec::new();
    for left in 0..=UP_TO {
        for right in 0..=UP_TO {
            let a = unary.unary(left);
            let b = unary.unary(right);
            terms.push((left, right, unary.call(global, &[a, b])));
        }
    }
    let cx = unary.b.take_cx();
    for (left, right, term) in terms {
        let value = ok(eval(&cx, &Env::empty(), term));
        assert_eq!(
            unary.number(&cx, value),
            Some(big(expected(left, right))),
            "{left} {right}"
        );
    }
}

#[test]
fn the_add_rule_agrees_with_the_unary_one() {
    two_arguments(|p| p.add, |left, right| left + right);
}

#[test]
fn the_sub_rule_agrees_with_the_unary_one() {
    two_arguments(|p| p.sub, |left, right| left.saturating_sub(right));
}

#[test]
fn the_half_rule_agrees_with_the_unary_one() {
    let mut binary = Prelude::new(true);
    let mut terms = Vec::new();
    for number in 0..=UP_TO {
        let literal = binary.b.nat_lit(number);
        terms.push(binary.call(binary.half, &[literal]));
    }
    let cx = binary.b.take_cx();
    for (number, term) in terms.into_iter().enumerate() {
        let value = ok(eval(&cx, &Env::empty(), term));
        assert!(matches!(value, Value::Nat(_)), "{value:?}");
        assert_eq!(binary.number(&cx, value), Some(big(number as u64 / 2)));
    }

    let mut unary = Prelude::new(false);
    let mut terms = Vec::new();
    for number in 0..=UP_TO {
        let written = unary.unary(number);
        terms.push(unary.call(unary.half, &[written]));
    }
    let cx = unary.b.take_cx();
    for (number, term) in terms.into_iter().enumerate() {
        let value = ok(eval(&cx, &Env::empty(), term));
        assert_eq!(unary.number(&cx, value), Some(big(number as u64 / 2)));
    }
}

#[test]
fn the_nat_of_u64_rule_reads_a_machine_integer_as_a_number() {
    let mut binary = Prelude::new(true);
    let mut terms = Vec::new();
    for number in 0..=UP_TO {
        let literal = binary.b.u64_lit(number);
        terms.push(binary.call(binary.nat_of_u64, &[literal]));
    }
    let biggest = binary.b.u64_lit(u64::MAX);
    let last = binary.call(binary.nat_of_u64, &[biggest]);
    let cx = binary.b.take_cx();
    for (number, term) in terms.into_iter().enumerate() {
        let value = ok(eval(&cx, &Env::empty(), term));
        assert_eq!(binary.number(&cx, value), Some(big(number as u64)));
    }
    let value = ok(eval(&cx, &Env::empty(), last));
    assert_eq!(binary.number(&cx, value), Some(big(u64::MAX)));

    // Without the builtin, `nat` is the axiom it was declared as and the call
    // is stuck.
    let mut unary = Prelude::new(false);
    let seven = unary.b.u64_lit(7);
    let term = unary.call(unary.nat_of_u64, &[seven]);
    let mut cx = unary.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert!(
        matches!(value, Value::Rigid(Head::Global(_), _)),
        "{value:?}"
    );
    assert_eq!(unary.show(&mut cx, &value, QuoteMode::Folded), "nat(7)");
}

#[test]
fn numbers_past_the_machine_word_compute_in_binary() {
    let mut p = Prelude::new(true);
    let two_to_64 = big(1) << 64u32;
    let big_term = p.b.big_nat_lit(two_to_64.clone());
    let other = p.b.big_nat_lit(two_to_64.clone());
    let sum = p.call(p.add, &[big_term, other]);

    let big_term = p.b.big_nat_lit(two_to_64.clone());
    let one = p.b.nat_lit(1);
    let difference = p.call(p.sub, &[big_term, one]);

    let big_term = p.b.big_nat_lit(two_to_64.clone());
    let halved = p.call(p.half, &[big_term]);

    let big_term = p.b.big_nat_lit(two_to_64.clone());
    let head = p.b.ctor(p.succ);
    let next = p.b.app(head, &[big_term]);

    // `match 2^64 { zero => 0, succ(k) => k }` is one step, not 2^64 of them.
    let big_term = p.b.big_nat_lit(two_to_64.clone());
    let zero_body = p.b.nat_lit(0);
    let k = p.b.var(0);
    let taken = p.b.match_on(
        big_term,
        p.nat,
        p.nat_ty,
        &[(p.zero, zero_body), (p.succ, k)],
    );

    let mut cx = p.b.take_cx();
    let show = |cx: &mut Cx, term: TermId| {
        let value = ok(eval(cx, &Env::empty(), term));
        let term = ok(quote(cx, Lvl(0), &value, QuoteMode::Folded));
        lus_core::print::print_term(cx.store(), cx.signature(), &|_| "?".to_string(), term)
    };
    assert_eq!(show(&mut cx, sum), "36893488147419103232");
    assert_eq!(show(&mut cx, difference), "18446744073709551615");
    assert_eq!(show(&mut cx, halved), "9223372036854775808");
    assert_eq!(show(&mut cx, next), "18446744073709551617");
    assert_eq!(show(&mut cx, taken), "18446744073709551615");
}

#[test]
fn a_power_of_two_at_a_closed_width_is_a_closed_number() {
    // `pow2` of the prelude calls itself twice at each step, so its body is
    // never run on a closed width: `pow2(64)` is the literal (`lang.md`
    // 2.11). On an open width it stays the call.
    let mut p = Prelude::new(true);
    let w = p.b.binder(Mark::Many, "w", p.nat_ty);
    let ty = p.b.pi(&[w], p.nat_ty);
    let pow2 = p.b.declare("pow2", ty);
    p.b.signature.builtins_mut().pow2 = Some(pow2);
    let width = p.b.nat_lit(64);
    let closed = p.call(pow2, &[width]);
    let one = p.b.nat_lit(1);
    let below = p.call(p.sub, &[closed, one]);
    let open = p.b.var(0);
    let stuck = p.call(pow2, &[open]);

    let mut cx = p.b.take_cx();
    let show = |cx: &mut Cx, depth: u32, term: TermId| {
        let value = ok(eval(cx, &context(depth), term));
        let term = ok(quote(cx, Lvl(depth), &value, QuoteMode::Folded));
        lus_core::print::print_term(cx.store(), cx.signature(), &|_| "?".to_string(), term)
    };
    assert_eq!(show(&mut cx, 0, closed), "18446744073709551616");
    assert_eq!(show(&mut cx, 0, below), "18446744073709551615");
    let stuck = show(&mut cx, 1, stuck);
    assert_eq!(stuck, "?(#0)");
}

#[test]
fn an_evaluation_past_the_calls_allowed_is_cut_short() {
    let mut p = Prelude::new(true);
    let left = p.b.nat_lit(3);
    let right = p.b.nat_lit(4);
    let sum = p.call(p.add, &[left, right]);
    let cx = p.b.take_cx();
    assert_eq!(cx.set_work(0), u64::MAX);
    assert_eq!(
        eval(&cx, &Env::empty(), sum).err(),
        Some(CoreError::TooDeep)
    );
    assert_eq!(cx.set_work(8), 0);
    assert!(eval(&cx, &Env::empty(), sum).is_ok());
    assert!(cx.work_left() < 8);
}

#[test]
fn a_glued_argument_is_forced_before_the_binary_rule() {
    let mut p = Prelude::new(true);
    let two_to_64 = big(1) << 64u32;
    let literal = p.b.big_nat_lit(two_to_64.clone());
    // `pow2_64` of the prelude: a global, so its uses arrive glued.
    let pow2_64 = p.b.define("pow2_64", p.nat_ty, literal);

    let base = p.b.global(pow2_64);
    let one = p.b.nat_lit(1);
    let difference = p.call(p.sub, &[base, one]);

    let base = p.b.global(pow2_64);
    let head = p.b.ctor(p.succ);
    let next = p.b.app(head, &[base]);

    let base = p.b.global(pow2_64);
    let halved = p.call(p.half, &[base]);

    let mut cx = p.b.take_cx();
    // Each of these unfolds `pow2_64` once and then does one step of
    // arithmetic. Counting down in unary would be 2^64 steps, so the count is
    // what the test is about: the answer alone would not tell them apart.
    let cases = [
        (difference, "18446744073709551615"),
        (next, "18446744073709551617"),
        (halved, "9223372036854775808"),
    ];
    for (term, expected) in cases {
        let before = cx.forces();
        let value = ok(eval(&cx, &Env::empty(), term));
        let forces = cx.forces().saturating_sub(before);
        assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), expected);
        assert_eq!(forces, 1, "{expected}");
    }
}

#[test]
fn a_call_on_a_variable_unfolds_as_any_global_does() {
    // The rule looks at the forced arguments, and what the spine keeps is the
    // arguments as they were written.
    let mut p = Prelude::new(true);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let argument = p.b.var(0);
    let one = p.b.nat_lit(1);
    let call = p.call(p.add, &[argument, one]);
    let term = p.b.lam(&[x], call);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(
        p.show(&mut cx, &value, QuoteMode::Folded),
        "function (x: Nat) { add(x, 1); }"
    );
}

#[test]
fn a_builtin_that_is_not_set_fires_no_rule() {
    let mut p = Prelude::new(false);
    let three = p.b.nat_lit(3);
    let four = p.b.nat_lit(4);
    let term = p.call(p.add, &[three, four]);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    // The call is glued, and nothing computed it: `add` is an ordinary
    // definition here.
    assert!(matches!(value, Value::Unfold(..)), "{value:?}");
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "add(3, 4)");

    // With the same term and the builtin set, the rule answers at once.
    let mut p = Prelude::new(true);
    let three = p.b.nat_lit(3);
    let four = p.b.nat_lit(4);
    let term = p.call(p.add, &[three, four]);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert!(matches!(value, Value::Nat(_)), "{value:?}");
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "7");
}

// ---- what a cache rests on --------------------------------------------------

#[test]
fn a_glued_value_does_not_keep_what_a_local_definition_made_it() {
    // A cache is an inference rule. `g(n, m)` is built before
    // anything is known about `n` and `m`, forced inside a branch that says
    // they are 3 and 4, and forced again once that branch is left.
    let mut p = Prelude::new(true);
    // g = function (* a: Nat, * b: Nat) -> Nat { add(a, b); };
    let a = p.b.binder(Mark::Many, "a", p.nat_ty);
    let second = p.b.binder(Mark::Many, "b", p.nat_ty);
    let ty = p.b.pi(&[a, second], p.nat_ty);
    let left = p.b.var(1);
    let right = p.b.var(0);
    let sum = p.call(p.add, &[left, right]);
    let body = p.b.lam(&[a, second], sum);
    let g = p.b.define("g", ty, body);
    // g(n, m), with `n` and `m` two variables of the context.
    let n = p.b.var(1);
    let m = p.b.var(0);
    let term = p.call(g, &[n, m]);
    let cx = p.b.take_cx();
    let mut cx = cx;
    let value = ok(eval(&cx, &context(2), term));

    // Inside the branch: `n` is 3 and `m` is 4.
    cx.push_def(Lvl(0), Value::Nat(big(3)));
    cx.push_def(Lvl(1), Value::Nat(big(4)));
    assert_eq!(p.number(&cx, value.clone()), Some(big(7)));

    // Outside it the same value is stuck again: what it was computed with is
    // gone, so the work runs again.
    cx.truncate_defs(0);
    assert_eq!(p.number(&cx, value.clone()), None);
    let forced = ok(force(&cx, value.clone()));
    assert!(
        matches!(forced, Value::Rigid(Head::Var(_), _)),
        "{forced:?}"
    );

    // In another branch that says the same, it is 7 again.
    cx.push_def(Lvl(0), Value::Nat(big(3)));
    cx.push_def(Lvl(1), Value::Nat(big(4)));
    assert_eq!(p.number(&cx, value), Some(big(7)));
}

#[test]
fn a_cache_is_right_under_saved_definitions_that_come_back() {
    // An equation that waits keeps the definitions it was made under
    // and is tried again under them, from some other branch. The
    // same glued value is forced under each stack in turn.
    let mut p = Prelude::new(true);
    let a = p.b.binder(Mark::Many, "a", p.nat_ty);
    let second = p.b.binder(Mark::Many, "b", p.nat_ty);
    let ty = p.b.pi(&[a, second], p.nat_ty);
    let left = p.b.var(1);
    let right = p.b.var(0);
    let sum = p.call(p.add, &[left, right]);
    let body = p.b.lam(&[a, second], sum);
    let g = p.b.define("g", ty, body);
    let n = p.b.var(1);
    let m = p.b.var(0);
    let term = p.call(g, &[n, m]);
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &context(2), term));

    // The first branch: `n` is 3 and `m` is 4. An equation is put aside here.
    cx.push_def(Lvl(0), Value::Nat(big(3)));
    cx.push_def(Lvl(1), Value::Nat(big(4)));
    assert_eq!(p.number(&cx, value.clone()), Some(big(7)));
    let first = cx.save_defs();
    assert_eq!(first.len(), 2);
    cx.truncate_defs(0);

    // Another branch, with as many definitions at the same places.
    cx.push_def(Lvl(0), Value::Nat(big(10)));
    cx.push_def(Lvl(1), Value::Nat(big(20)));
    assert_eq!(p.number(&cx, value.clone()), Some(big(30)));

    // The equation is tried again under its own definitions, and the branch
    // goes on under its own afterwards.
    let second_branch = cx.swap_defs(first);
    assert_eq!(p.number(&cx, value.clone()), Some(big(7)));
    let first = cx.swap_defs(second_branch);
    assert_eq!(first.len(), 2);
    assert_eq!(p.number(&cx, value.clone()), Some(big(30)));
    cx.truncate_defs(0);
    assert_eq!(p.number(&cx, value), None);
}

#[test]
fn saved_definitions_know_when_another_stack_only_adds_to_them() {
    let p = Prelude::new(true);
    let mut p = p;
    let mut cx = p.b.take_cx();
    let none = cx.save_defs();
    cx.push_def(Lvl(0), Value::Nat(big(3)));
    let outer = cx.save_defs();
    cx.push_def(Lvl(1), Value::Nat(big(4)));
    let inner = cx.save_defs();
    assert!(none.is_prefix_of(&outer) && none.is_prefix_of(&inner));
    assert!(outer.is_prefix_of(&inner) && outer.is_prefix_of(&outer));
    assert!(!inner.is_prefix_of(&outer));
    // The same value pushed again, in another branch, is another definition.
    cx.truncate_defs(0);
    cx.push_def(Lvl(0), Value::Nat(big(3)));
    let again = cx.save_defs();
    assert!(!outer.is_prefix_of(&again) && !again.is_prefix_of(&inner));
}

#[test]
fn a_unary_sum_of_four_thousand_is_quick() {
    // A clone of a value is one step. While a constructor held a
    // `Vec` of fields this took seconds and grew fourfold at every doubling.
    let (seconds, answer) = lus_testkit::with_big_stack(|| {
        let mut p = Prelude::new(false);
        let left = p.unary(4000);
        let right = p.unary(4000);
        let term = p.call(p.add, &[left, right]);
        let cx = p.b.take_cx();
        let start = std::time::Instant::now();
        let answer = eval(&cx, &Env::empty(), term)
            .ok()
            .and_then(|value| p.number(&cx, value));
        (start.elapsed().as_secs_f64(), answer)
    });
    assert_eq!(answer, Some(big(8000)));
    // The bound is generous: what it must not be is the seconds a quadratic
    // clone took.
    assert!(seconds < 2.0, "{seconds} seconds");
}

// ---- terms that cannot be ---------------------------------------------------

#[test]
fn a_constructor_with_more_than_it_takes_is_a_term_that_cannot_be() {
    let mut p = Prelude::new(false);
    let head = p.b.ctor(p.succ);
    let eleven = p.b.nat_lit(11);
    let twenty_two = p.b.nat_lit(22);
    // succ(11, 22): `succ` has one field, so there is no saying what the
    // second value is.
    let term = p.b.app(head, &[eleven, twenty_two]);
    let cx = p.b.take_cx();
    assert_eq!(
        eval(&cx, &Env::empty(), term).err(),
        Some(CoreError::Malformed)
    );
}

#[test]
fn a_number_with_no_builtin_takes_the_catch_all() {
    // The branches are looked at before the builtins are asked for: a
    // catch-all takes every constructor, whatever they are.
    let mut p = Prelude::new(false);
    let three = p.b.nat_lit(3);
    let five = p.b.nat_lit(5);
    let term =
        p.b.match_full(three, Some(p.nat), "n", p.nat_ty, &[], Some(five));
    let mut cx = p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "5");
}

#[test]
fn a_number_with_no_builtin_and_no_catch_all_is_a_term_that_cannot_be() {
    let mut p = Prelude::new(false);
    let three = p.b.nat_lit(3);
    let five = p.b.nat_lit(5);
    let term = p.b.match_full(
        three,
        Some(p.nat),
        "n",
        p.nat_ty,
        &[Arm {
            ctor: Some(p.zero),
            names: &[],
            body: five,
        }],
        None,
    );
    let cx = p.b.take_cx();
    assert_eq!(
        eval(&cx, &Env::empty(), term).err(),
        Some(CoreError::Malformed)
    );
}

// ---- quoting ---------------------------------------------------------------

/// What one snapshot file holds: a label and the text for each case.
#[derive(Default)]
struct Cases {
    out: String,
}

impl Cases {
    fn new() -> Self {
        Cases::default()
    }

    fn add(&mut self, label: &str, text: &str) {
        self.out.push_str("-- ");
        self.out.push_str(label);
        self.out.push('\n');
        self.out.push_str(text);
        self.out.push_str("\n\n");
    }

    fn check(&self, name: &str) {
        let path: PathBuf = lus_testkit::repo_root()
            .join("compiler/crates/lus_core/tests/snapshots/eval")
            .join(format!("{name}.txt"));
        lus_testkit::snapshot(&path, &self.out);
    }
}

#[test]
fn what_quoting_writes_back_out() {
    let mut p = Prelude::new(false);
    let mut cases = Cases::new();

    // A function with a stuck `match` in it.
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let one = p.unary(1);
    let head = p.b.global(p.add);
    let body = p.b.var(0);
    let call = p.b.app(head, &[one, body]);
    let folded = p.b.lam(&[n], call);

    // A local function, which quoting builds again binder by binder.
    let m = p.b.binder(Mark::Many, "m", p.nat_ty);
    let itself = p.b.var(0);
    let argument = p.b.var(1);
    let recursive = p.b.app(itself, &[argument]);
    let local =
        p.b.fix("again", &[m], p.nat_ty, recursive, Unfold::Transparent);

    // A tuple keeps the type it was written with.
    let first = p.b.binder(Mark::Many, "first", p.nat_ty);
    let second = p.b.binder(Mark::Many, "second", p.nat_ty);
    let tuple_ty = p.b.tuple_ty(&[first, second]);
    let a = p.unary(1);
    let b = p.unary(2);
    let tuple = p.b.tuple(tuple_ty, &[a, b]);

    // A stuck `match` with a catch-all: its body stands under no binder, and
    // its name is the scrutinee itself (`lang.md` 2.6).
    let k = p.b.binder(Mark::Many, "k", p.nat_ty);
    let scrutinee = p.b.var(0);
    let zero_body = p.b.ctor(p.zero);
    let default_body = p.b.var(0);
    let caught = p.b.match_full(
        scrutinee,
        Some(p.nat),
        "k",
        p.nat_ty,
        &[Arm {
            ctor: Some(p.zero),
            names: &[],
            body: zero_body,
        }],
        Some(default_body),
    );
    let catch_all = p.b.lam(&[k], caught);

    // A stuck `match` whose branches compute: unfolded, each branch is
    // evaluated under a fresh variable for every field it binds.
    let j = p.b.binder(Mark::Many, "j", p.nat_ty);
    let scrutinee = p.b.var(0);
    let left = p.unary(1);
    let right = p.unary(1);
    let head = p.b.global(p.add);
    let zero_body = p.b.app(head, &[left, right]);
    let pred = p.b.var(0);
    let inside = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, zero_body), (p.succ, pred)],
    );
    let branches = p.b.lam(&[j], inside);

    // A function type whose second binder mentions the first: quoting walks
    // the telescope binder by binder, each type under the ones before it.
    let sort = p.b.sort();
    let t = p.b.erased("T", sort);
    let t_var = p.b.var(0);
    let x = p.b.binder(Mark::One, "x", t_var);
    let result = p.b.var(1);
    let dependent = p.b.pi(&[t, x], result);

    // The global `add` itself, which folded is the name and nothing else.
    let global = p.b.global(p.add);

    let mut cx = p.b.take_cx();

    // Every case here is quoted, evaluated again and quoted again: what the
    // snapshot holds is a term that means what its value meant.
    let value = ok(eval(&cx, &Env::empty(), folded));
    cases.add(
        "a call under a binder, folded",
        &p.round_trip(&mut cx, &value, 0, QuoteMode::Folded),
    );
    cases.add(
        "the same, unfolded",
        &p.round_trip(&mut cx, &value, 0, QuoteMode::Unfolded),
    );

    let value = ok(eval(&cx, &Env::empty(), local));
    cases.add(
        "a local function, folded",
        &p.round_trip(&mut cx, &value, 0, QuoteMode::Folded),
    );

    let value = ok(eval(&cx, &Env::empty(), catch_all));
    cases.add(
        "a stuck match with a catch-all",
        &p.round_trip(&mut cx, &value, 0, QuoteMode::Folded),
    );

    // A tuple keeps its type, which the surface never writes, so the case
    // shows the type term the quoted tuple carries as well.
    let value = ok(eval(&cx, &Env::empty(), tuple));
    let term = ok(quote(&mut cx, Lvl(0), &value, QuoteMode::Folded));
    cases.add("a tuple", &p.b.print_in(&cx, term));
    let ty = match cx.store().term(term) {
        Some(lus_core::term::Term::Tuple(ty, _)) => ty,
        other => panic!("a tuple quoted as {other:?}"),
    };
    cases.add("the type that tuple carries", &p.b.print_in(&cx, ty));

    let value = ok(eval(&cx, &Env::empty(), branches));
    cases.add(
        "a stuck match whose branches compute, unfolded",
        &p.round_trip(&mut cx, &value, 0, QuoteMode::Unfolded),
    );

    let value = ok(eval(&cx, &Env::empty(), dependent));
    cases.add(
        "a function type whose result is its own binder",
        &p.round_trip(&mut cx, &value, 0, QuoteMode::Folded),
    );

    let value = ok(eval(&cx, &Env::empty(), global));
    cases.add(
        "a transparent global, folded",
        &p.round_trip(&mut cx, &value, 0, QuoteMode::Folded),
    );

    cases.check("values");
}

#[test]
fn a_value_applied_by_hand_quotes_as_the_call_it_is() {
    let mut p = Prelude::new(true);
    let term = p.b.global(p.add);
    let mut cx = p.b.take_cx();
    let head = ok(eval(&cx, &Env::empty(), term));
    let value = ok(apply(
        &cx,
        head,
        Args::from(vec![Value::Nat(big(3)), Value::Nat(big(4))]),
    ));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "7");
}

#[test]
fn succ_of_a_sum_with_an_unknown_is_one_step_and_not_a_million() {
    // `add` recurses on its first argument, so the body of `add(1000000, x)`
    // is `succ(add(999999, x))`. `succ` does not run that call to see whether
    // it is a number, or it would run a million of them (`lang.md` 2.11).
    let mut binary = Prelude::new(true);
    let million = binary.b.nat_lit(1_000_000);
    let x = binary.b.var(0);
    let sum = binary.call(binary.add, &[million, x]);
    let head = binary.b.ctor(binary.succ);
    let term = binary.b.app(head, &[sum]);
    let cx = binary.b.take_cx();
    let value = ok(eval(&cx, &context(1), term));
    let Value::Ctor(id, args) = value else {
        panic!("succ of a stuck sum is the constructor: {value:?}");
    };
    assert_eq!(id, binary.succ);
    // Forcing the call is one unfolding too.
    let inner = ok(force(&cx, args.first().cloned().unwrap_or(Value::U64(0))));
    assert!(
        matches!(&inner, Value::Ctor(id, _) if *id == binary.succ),
        "{inner:?}"
    );
}

#[test]
fn succ_of_a_sum_of_numbers_is_a_number() {
    // The builtin rule gives `add(1000000, 1)` in binary, and `succ` of it is
    // a number, as is `succ` of `succ` of one.
    let mut binary = Prelude::new(true);
    let million = binary.b.nat_lit(1_000_000);
    let one = binary.b.nat_lit(1);
    let sum = binary.call(binary.add, &[million, one]);
    let head = binary.b.ctor(binary.succ);
    let once = binary.b.app(head, &[sum]);
    let head = binary.b.ctor(binary.succ);
    let twice = binary.b.app(head, &[once]);
    let cx = binary.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), twice));
    assert!(
        matches!(&value, Value::Nat(n) if *n == big(1_000_003)),
        "{value:?}"
    );
}

// ---- the memory terms ------------------------------------------------------

/// The fixture moved into a context. Terms are built before this and read
/// after.
fn memory_cx(m: &mut Memory) -> Cx {
    m.b.take_cx()
}

/// The value of a term under `depth` variables, forced.
fn forced(cx: &Cx, depth: u32, term: TermId) -> Value {
    let value = ok(eval(cx, &context(depth), term));
    ok(force(cx, value))
}

/// The field of `.Init(v)` at `Cell(T)`, when the value is one.
fn inside_init(m: &Memory, value: &Value) -> Option<Value> {
    match value {
        Value::Ctor(id, args) if *id == m.init => args.get(1).cloned(),
        _ => None,
    }
}

/// The memory operation a value is stuck on, when it is one.
fn stuck_memory(value: &Value) -> Option<MemoryHead> {
    match value {
        Value::Rigid(Head::Memory(stuck), spine) if spine.is_empty() => {
            Some(MemoryHead::clone(stuck))
        }
        _ => None,
    }
}

#[test]
fn the_content_of_a_pointer_is_its_twin() {
    // In the scope [p]: `{ p.val = .Init(5); p.val }`, the twin a binding.
    let mut m = Memory::new();
    let cell_ty = m.cell_of(m.u64_ty);
    let five = m.b.u64_lit(5);
    let full = m.init_of(m.u64_ty, five);
    let p = m.b.cell(1);
    let content = m.b.val(p);
    let p_before = m.b.cell(0);
    let twin_of = Place::Val(p_before);
    let term = m.b.twin_let(twin_of, cell_ty, full, content);
    let cx = memory_cx(&mut m);
    let value = forced(&cx, 1, term);
    assert!(matches!(inside_init(&m, &value), Some(Value::U64(5))));
}

#[test]
fn the_content_of_a_pointer_with_no_twin_is_stuck() {
    let mut m = Memory::new();
    let p = m.b.cell(0);
    let content = m.b.val(p);
    let mut cx = memory_cx(&mut m);
    let value = forced(&cx, 1, content);
    assert!(matches!(
        stuck_memory(&value),
        Some(MemoryHead::Val(PlaceValue::Cell(Lvl(0))))
    ));
    // It is written back as it was.
    let back = ok(quote(&mut cx, Lvl(1), &value, QuoteMode::Folded));
    let Some(Term::Val(place)) = cx.store().term(back) else {
        panic!("the content is not written back as `p.val`");
    };
    assert_eq!(cx.store().place(place), Some(Place::Cell(Ix(0))));
}

#[test]
fn the_innermost_twin_is_the_content_now() {
    // In the scope [p]: `p.val` bound to `.Init(1)`, then to `.Init(2)`.
    let mut m = Memory::new();
    let cell_ty = m.cell_of(m.u64_ty);
    let one = m.b.u64_lit(1);
    let first = m.init_of(m.u64_ty, one);
    let two = m.b.u64_lit(2);
    let second = m.init_of(m.u64_ty, two);
    let p_inner = m.b.cell(2);
    let content = m.b.val(p_inner);
    let p_middle = m.b.cell(1);
    let inner = m.b.twin_let(Place::Val(p_middle), cell_ty, second, content);
    let p_outer = m.b.cell(0);
    let term = m.b.twin_let(Place::Val(p_outer), cell_ty, first, inner);
    let cx = memory_cx(&mut m);
    let value = forced(&cx, 1, term);
    assert!(matches!(inside_init(&m, &value), Some(Value::U64(2))));
}

#[test]
fn the_twin_of_another_pointer_is_not_this_content() {
    // In the scope [p, q]: a twin of `q.val`, and then `p.val`.
    let mut m = Memory::new();
    let cell_ty = m.cell_of(m.u64_ty);
    let one = m.b.u64_lit(1);
    let full = m.init_of(m.u64_ty, one);
    let p = m.b.cell(2);
    let content = m.b.val(p);
    let q = m.b.cell(0);
    let term = m.b.twin_let(Place::Val(q), cell_ty, full, content);
    let cx = memory_cx(&mut m);
    let value = forced(&cx, 2, term);
    assert!(matches!(
        stuck_memory(&value),
        Some(MemoryHead::Val(PlaceValue::Cell(Lvl(0))))
    ));
}

#[test]
fn a_twin_parameter_is_the_content_in_the_body() {
    // function (p: Ptr(u64, heap, whole, a), p_in: 0 Cell(u64)) { p.val }
    // in the scope [a], where p_in is the twin of `p.val`.
    let mut m = Memory::new();
    let alloc = m.b.var(0);
    let ptr_ty = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = m.b.binder(Mark::Many, "p", ptr_ty);
    let cell_ty = m.cell_of(m.u64_ty);
    let p_place = m.b.cell(0);
    let p_in = m.b.twin("p_in", cell_ty, Place::Val(p_place));
    let p_body = m.b.cell(1);
    let body = m.b.val(p_body);
    let function = m.b.lam(&[p, p_in], body);
    let three = m.b.u64_lit(3);
    let full = m.init_of(m.u64_ty, three);
    let address = m.b.u64_lit(64);
    let call = m.b.app(function, &[address, full]);
    let cx = memory_cx(&mut m);
    let value = forced(&cx, 1, call);
    assert!(matches!(inside_init(&m, &value), Some(Value::U64(3))));
}

#[test]
fn a_read_of_a_full_twin_is_the_value_inside() {
    let mut m = Memory::new();
    let cell_ty = m.cell_of(m.u64_ty);
    let seven = m.b.u64_lit(7);
    let full = m.init_of(m.u64_ty, seven);
    let p = m.b.cell(1);
    let content = m.b.val_place(p);
    let read = m.b.read(content);
    let p_before = m.b.cell(0);
    let term = m.b.twin_let(Place::Val(p_before), cell_ty, full, read);
    let cx = memory_cx(&mut m);
    assert!(matches!(forced(&cx, 1, term), Value::U64(7)));
}

#[test]
fn a_read_of_an_empty_twin_is_stuck() {
    let mut m = Memory::new();
    let cell_ty = m.cell_of(m.u64_ty);
    let empty = m.uninit_of(m.u64_ty);
    let p = m.b.cell(1);
    let content = m.b.val_place(p);
    let read = m.b.read(content);
    let p_before = m.b.cell(0);
    let term = m.b.twin_let(Place::Val(p_before), cell_ty, empty, read);
    let cx = memory_cx(&mut m);
    assert!(matches!(
        stuck_memory(&forced(&cx, 1, term)),
        Some(MemoryHead::ReadAt(PlaceValue::Val(_), _))
    ));
}

#[test]
fn a_read_of_an_array_cell_reads_the_twin_of_the_array() {
    // In the scope [p]: `p.val` bound to `[.Init(1), .Init(2)]`, then `p[1]`.
    let mut m = Memory::new();
    let cell_ty = m.cell_of(m.u64_ty);
    let content_ty = m.list_of(cell_ty);
    let one = m.b.u64_lit(1);
    let first = m.init_of(m.u64_ty, one);
    let two = m.b.u64_lit(2);
    let second = m.init_of(m.u64_ty, two);
    let cells = m.list_ctors(cell_ty, &[first, second]);
    let p = m.b.cell(1);
    let array = m.b.val_place(p);
    let index = m.b.nat_lit(1);
    let at = m.b.index_place(array, index);
    let read = m.b.read(at);
    let p_before = m.b.cell(0);
    let term = m.b.twin_let(Place::Val(p_before), content_ty, cells, read);
    let cx = memory_cx(&mut m);
    assert!(matches!(forced(&cx, 1, term), Value::U64(2)));
}

#[test]
fn a_write_and_a_lend_are_stuck_and_written_back() {
    let mut m = Memory::new();
    let p = m.b.cell(0);
    let content = m.b.val_place(p);
    let five = m.b.u64_lit(5);
    let write = m.b.write(content, five);
    let lend = m.b.lend(LendKind::Mut, content);
    let mut cx = memory_cx(&mut m);
    let written = forced(&cx, 1, write);
    assert!(matches!(
        stuck_memory(&written),
        Some(MemoryHead::Write(_, Value::U64(5)))
    ));
    let lent = forced(&cx, 1, lend);
    assert!(matches!(
        stuck_memory(&lent),
        Some(MemoryHead::Lend(LendKind::Mut, _))
    ));
    let back = ok(quote(&mut cx, Lvl(1), &written, QuoteMode::Folded));
    assert!(matches!(cx.store().term(back), Some(Term::Write(..))));
    let back = ok(quote(&mut cx, Lvl(1), &lent, QuoteMode::Folded));
    assert!(matches!(
        cx.store().term(back),
        Some(Term::Lend(LendKind::Mut, _))
    ));
}

#[test]
fn a_list_literal_is_the_list_of_the_prelude() {
    let mut m = Memory::new();
    let one = m.b.u64_lit(1);
    let two = m.b.u64_lit(2);
    let literal = m.b.list(m.u64_ty, &[one, two]);
    let cx = memory_cx(&mut m);
    let value = forced(&cx, 0, literal);
    let Value::Ctor(first, outer) = &value else {
        panic!("a list literal is no constructor");
    };
    assert_eq!(*first, m.cons);
    assert!(matches!(outer.get(1), Some(Value::U64(1))));
    let Some(Value::Ctor(second, inner)) = outer.get(2) else {
        panic!("the tail is no constructor");
    };
    assert_eq!(*second, m.cons);
    assert!(matches!(inner.get(1), Some(Value::U64(2))));
    assert!(matches!(inner.get(2), Some(Value::Ctor(id, _)) if *id == m.nil));
}

#[test]
fn a_repeat_literal_is_replicate() {
    let mut m = Memory::new();
    let nine = m.b.u64_lit(9);
    let three = m.b.nat_lit(3);
    let literal = m.b.repeat(m.u64_ty, nine, three);
    let cx = memory_cx(&mut m);
    let value = forced(&cx, 0, literal);
    let Value::Rigid(Head::Global(id), spine) = &value else {
        panic!("`replicate` is an extern here, so its call stays");
    };
    assert_eq!(*id, m.replicate);
    let [Elim::App(args)] = spine.as_slice() else {
        panic!("one call of `replicate`");
    };
    assert!(matches!(args.get(1), Some(Value::Nat(count)) if *count == big(3)));
    assert!(matches!(args.get(2), Some(Value::U64(9))));
}

#[test]
fn a_const_is_its_value_form() {
    let mut m = Memory::new();
    let written = m.b.u64_lit(2);
    let value_form = m.b.u64_lit(5);
    let term = m.b.const_of(written, value_form);
    let cx = memory_cx(&mut m);
    assert!(matches!(forced(&cx, 0, term), Value::U64(5)));
}

/// The class of a type under one variable of type `Place`.
fn class_under_a_place(cx: &Cx, m: &Memory, ty: TermId) -> Class4 {
    let place = ok(eval(cx, &Env::empty(), m.place_ty));
    let value = ok(eval(cx, &context(1), ty));
    ok(class_of(cx, Locals::Types(&[place]), &value))
}

#[test]
fn the_class_of_each_memory_type() {
    let mut m = Memory::new();
    let three = m.b.nat_lit(3);
    let none = m.b.nat_lit(0);
    let u64_array = m.b.array(m.u64_ty, three);
    let heap_array = m.b.array(m.heap_ty, three);
    let empty_heap_array = m.b.array(m.heap_ty, none);
    let cell = m.b.abstract_place(0);
    let reader = m.b.ref_ty(m.heap_ty, cell);
    let owner = m.b.mut_ty(m.heap_ty, cell);
    let alloc = m.b.var(0);
    let into_static = m.ptr_of(m.u64_ty, m.static_region, alloc);
    let into_heap = m.ptr_of(m.u64_ty, m.heap, alloc);
    let string = m.b.global(m.str_type);
    let proof = m.b.sort_of(SortClass::Zero);
    let x = m.b.binder(Mark::Many, "x", m.u64_ty);
    let writes = m.b.pi_of(&[x], proof, PiClass::Runs);
    let cx = memory_cx(&mut m);
    let class = |ty| class_under_a_place(&cx, &m, ty);
    assert_eq!(class(u64_array), Class4::Many);
    assert_eq!(class(heap_array), Class4::One);
    assert_eq!(class(empty_heap_array), Class4::Many);
    assert_eq!(class(reader), Class4::Many);
    assert_eq!(class(owner), Class4::One);
    assert_eq!(class(into_static), Class4::Many);
    assert_eq!(class(into_heap), Class4::One);
    assert_eq!(class(string), Class4::Many);
    assert_eq!(class(writes), Class4::Many);
}

#[test]
fn a_term_stays_sixteen_bytes_with_the_memory_terms() {
    assert_eq!(size_of::<Term>(), 16);
    assert!(size_of::<Place>() <= size_of::<Term>());
}

/// A read at `query` in a scope of `depth` variables, after the twin bound
/// first and then the one bound second: each is a place, read under the scope
/// as it stands at its binder, and the value the twin holds.
fn read_after_two_twins(
    m: &mut Memory,
    depth: u32,
    first: (Place, TermId),
    second: (Place, TermId),
    query: TermId,
) -> Value {
    let cell_ty = m.cell_of(m.u64_ty);
    let inner = m.b.twin_let(second.0, cell_ty, second.1, query);
    let term = m.b.twin_let(first.0, cell_ty, first.1, inner);
    let cx = memory_cx(m);
    forced(&cx, depth, term)
}

#[test]
fn a_newer_twin_of_a_pointer_hides_the_older_twin_of_what_it_pointed_to() {
    // In the scope [pp, q0, q1]: `pp.val` is `.Init(q0)`, then the cell that
    // pointer holds is `.Init(7)`, then `pp.val` is `.Init(q1)`. The cell
    // `pp.val.val` is not known any more: the pointer is another one.
    let mut m = Memory::new();
    let q0 = m.b.var(1);
    let holds_q0 = m.init_of(m.u64_ty, q0);
    let pp = m.b.cell(2);
    let seven = m.b.u64_lit(7);
    let holds_seven = m.init_of(m.u64_ty, seven);
    let pp_again = m.b.cell(3);
    let pointee = m.b.val_place(pp_again);
    let q1 = m.b.var(2);
    let holds_q1 = m.init_of(m.u64_ty, q1);
    let pp_last = m.b.cell(4);
    // At the read the scope is [pp, q0, q1, twin, twin, twin].
    let pp_read = m.b.cell(5);
    let pointer = m.b.val_place(pp_read);
    let pointee_read = m.b.val_place(pointer);
    let query = m.b.read(pointee_read);
    let cell_ty = m.cell_of(m.u64_ty);
    let last = m.b.twin_let(Place::Val(pp_last), cell_ty, holds_q1, query);
    let middle =
        m.b.twin_let(Place::Val(pointee), cell_ty, holds_seven, last);
    let term = m.b.twin_let(Place::Val(pp), cell_ty, holds_q0, middle);
    let cx = memory_cx(&mut m);
    let value = forced(&cx, 3, term);
    assert!(matches!(stuck_memory(&value), Some(MemoryHead::ReadAt(..))));
}

#[test]
fn a_newer_twin_of_an_array_hides_the_older_twin_of_what_a_cell_of_it_pointed_to() {
    // In the scope [p]: the cell the pointer in `p[0]` points to is
    // `.Init(7)`, then the array itself is written.
    let mut m = Memory::new();
    let p = m.b.cell(0);
    let array = m.b.val_place(p);
    let zero = m.b.nat_lit(0);
    let first = m.b.index_place(array, zero);
    let seven = m.b.u64_lit(7);
    let holds_seven = m.init_of(m.u64_ty, seven);
    let p_again = m.b.cell(1);
    let cell_ty = m.cell_of(m.u64_ty);
    let cells = m.list_ctors(cell_ty, &[]);
    // At the read the scope is [p, twin, twin].
    let p_read = m.b.cell(2);
    let array_read = m.b.val_place(p_read);
    let zero_read = m.b.nat_lit(0);
    let first_read = m.b.index_place(array_read, zero_read);
    let pointee_read = m.b.val_place(first_read);
    let query = m.b.read(pointee_read);
    let array_ty = m.list_of(cell_ty);
    let outer = m.b.twin_let(Place::Val(p_again), array_ty, cells, query);
    let term = m.b.twin_let(Place::Val(first), cell_ty, holds_seven, outer);
    let cx = memory_cx(&mut m);
    let value = forced(&cx, 1, term);
    assert!(matches!(stuck_memory(&value), Some(MemoryHead::ReadAt(..))));
}

#[test]
fn a_newer_twin_of_a_pointee_hides_the_older_twin_of_a_field_of_it() {
    // In the scope [p]: the pointer field `f` of the pointee of `p` has a
    // pointee that is `.Init(7)`, then the whole pointee is written.
    let mut m = Memory::new();
    let p = m.b.cell(0);
    let pointee = m.b.val_place(p);
    let field = m.b.proj_place(pointee, 0, "f");
    let seven = m.b.u64_lit(7);
    let holds_seven = m.init_of(m.u64_ty, seven);
    let p_again = m.b.cell(1);
    let cell_ty = m.cell_of(m.u64_ty);
    let unknown = m.b.var(0);
    let whole = m.init_of(m.u64_ty, unknown);
    // At the read the scope is [p, twin, twin].
    let p_read = m.b.cell(2);
    let pointee_read = m.b.val_place(p_read);
    let field_read = m.b.proj_place(pointee_read, 0, "f");
    let behind = m.b.val_place(field_read);
    let query = m.b.read(behind);
    let outer = m.b.twin_let(Place::Val(p_again), cell_ty, whole, query);
    let term = m.b.twin_let(Place::Val(field), cell_ty, holds_seven, outer);
    let cx = memory_cx(&mut m);
    let value = forced(&cx, 1, term);
    assert!(matches!(stuck_memory(&value), Some(MemoryHead::ReadAt(..))));
}

#[test]
fn an_older_twin_of_a_place_the_newer_one_does_not_cover_is_kept() {
    // The twin of `q.val` is not hidden by a newer twin of `p.val`.
    let mut m = Memory::new();
    let q = m.b.cell(0);
    let one = m.b.u64_lit(1);
    let holds_one = m.init_of(m.u64_ty, one);
    let p = m.b.cell(2);
    let two = m.b.u64_lit(2);
    let holds_two = m.init_of(m.u64_ty, two);
    let q_read = m.b.cell(2);
    let content = m.b.val(q_read);
    let value = read_after_two_twins(
        &mut m,
        2,
        (Place::Val(q), holds_one),
        (Place::Val(p), holds_two),
        content,
    );
    assert!(matches!(inside_init(&m, &value), Some(Value::U64(1))));
}

/// The cell `p[i]`, where `p` is the cell at index `p_ix` and `i` the
/// variable at index `i_ix`: the array is what the pointer `p` points to.
fn element_at(m: &mut Memory, p_ix: u32, i_ix: u32) -> PlaceId {
    let p = m.b.cell(p_ix);
    let array = m.b.val_place(p);
    let index = m.b.var(i_ix);
    m.b.index_place(array, index)
}

#[test]
fn a_newer_twin_of_an_array_hides_the_older_twin_of_a_cell_at_a_variable_index() {
    // In the scope [p, i]: the cell the pointer in `p[i]` points to is
    // `.Init(7)`, then the array itself is written. `i` is unknown, so the
    // twin of `p[i]` cannot be told from what the new array holds there.
    let mut m = Memory::new();
    let seven = m.b.u64_lit(7);
    let holds_seven = m.init_of(m.u64_ty, seven);
    let older = element_at(&mut m, 1, 0);
    // The second twin is placed under [p, i, twin].
    let p_again = m.b.cell(2);
    let cell_ty = m.cell_of(m.u64_ty);
    let cells = m.list_ctors(cell_ty, &[]);
    let array_ty = m.list_of(cell_ty);
    // At the read the scope is [p, i, twin, twin].
    let element = element_at(&mut m, 3, 2);
    let pointee = m.b.val_place(element);
    let query = m.b.read(pointee);
    let outer = m.b.twin_let(Place::Val(p_again), array_ty, cells, query);
    let term = m.b.twin_let(Place::Val(older), cell_ty, holds_seven, outer);
    let cx = memory_cx(&mut m);
    let value = forced(&cx, 2, term);
    assert!(matches!(stuck_memory(&value), Some(MemoryHead::ReadAt(..))));
}

#[test]
fn the_twin_of_a_cell_at_a_variable_index_is_read_when_nothing_hides_it() {
    // The same twin with no write of the array after it: a read at the same
    // variable finds it.
    let mut m = Memory::new();
    let seven = m.b.u64_lit(7);
    let holds_seven = m.init_of(m.u64_ty, seven);
    let older = element_at(&mut m, 1, 0);
    let element = element_at(&mut m, 2, 1);
    let pointee = m.b.val_place(element);
    let query = m.b.read(pointee);
    let cell_ty = m.cell_of(m.u64_ty);
    let term = m.b.twin_let(Place::Val(older), cell_ty, holds_seven, query);
    let cx = memory_cx(&mut m);
    assert!(matches!(forced(&cx, 2, term), Value::U64(7)));
}

/// A read at the variable at index `query` of the scope `[p, i, j, k]` and the
/// two twins bound there: the cell that `p[i]` points to holds 7, and then the
/// cell that `p[j]` points to holds 8.
fn read_beside_two_indices(query: u32) -> Value {
    let mut m = Memory::new();
    let cell_ty = m.cell_of(m.u64_ty);
    let seven = m.b.u64_lit(7);
    let holds_seven = m.init_of(m.u64_ty, seven);
    let eight = m.b.u64_lit(8);
    let holds_eight = m.init_of(m.u64_ty, eight);
    // A twin is placed under the scope at its binder: [p, i, j, k] for the
    // first and one variable more for the second.
    let at_i = element_at(&mut m, 3, 2);
    let at_j = element_at(&mut m, 4, 2);
    // At the read the scope is [p, i, j, k, twin, twin].
    let element = element_at(&mut m, 5, query);
    let pointee = m.b.val_place(element);
    let read = m.b.read(pointee);
    let inner = m.b.twin_let(Place::Val(at_j), cell_ty, holds_eight, read);
    let term = m.b.twin_let(Place::Val(at_i), cell_ty, holds_seven, inner);
    let cx = memory_cx(&mut m);
    forced(&cx, 4, term)
}

#[test]
fn the_twin_of_a_cell_at_a_variable_index_is_kept_beside_the_twin_of_another_index() {
    // `i`, `j` and `k` are three variables. A read at `i` and a read at `j`
    // each find their own twin; a read at `k` finds neither.
    assert!(matches!(read_beside_two_indices(4), Value::U64(7)));
    assert!(matches!(read_beside_two_indices(3), Value::U64(8)));
    let at_k = read_beside_two_indices(2);
    assert!(matches!(stuck_memory(&at_k), Some(MemoryHead::ReadAt(..))));
}

#[test]
fn a_cell_is_its_binder_and_not_the_value_it_holds() {
    // In the scope [x, y] where `y = x;`: the two cells hold one value, and
    // `ref y` is written back as a lend of `y`, not of `x`.
    let mut m = Memory::new();
    let x = m.b.cell(1);
    let y = m.b.cell(0);
    let of_x = m.b.lend(LendKind::Ref, x);
    let of_y = m.b.lend(LendKind::Ref, y);
    let mut cx = memory_cx(&mut m);
    let env = Env::empty()
        .push(Value::var(Lvl(0)))
        .push(Value::var(Lvl(0)));
    let mut written = Vec::new();
    for term in [of_x, of_y] {
        let value = ok(eval(&cx, &env, term));
        let back = ok(quote(&mut cx, Lvl(2), &value, QuoteMode::Folded));
        let Some(Term::Lend(_, place)) = cx.store().term(back) else {
            panic!("a lend is written back as a lend");
        };
        written.push(cx.store().place(place));
    }
    assert_eq!(
        written,
        vec![Some(Place::Cell(Ix(1))), Some(Place::Cell(Ix(0)))]
    );
}

#[test]
fn a_cell_that_holds_a_literal_is_written_back_as_the_cell() {
    // In the scope [x] where `x = 5;`: `ref x` is a lend of `x`.
    let mut m = Memory::new();
    let x = m.b.cell(0);
    let lend = m.b.lend(LendKind::Ref, x);
    let mut cx = memory_cx(&mut m);
    let env = Env::empty().push(Value::U64(5));
    let value = ok(eval(&cx, &env, lend));
    let back = ok(quote(&mut cx, Lvl(1), &value, QuoteMode::Folded));
    let Some(Term::Lend(_, place)) = cx.store().term(back) else {
        panic!("a lend is written back as a lend");
    };
    assert_eq!(cx.store().place(place), Some(Place::Cell(Ix(0))));
}

#[test]
fn an_erased_read_far_into_a_list_is_a_value() {
    // In the scope [p]: `p.val` is a list of more cells than a recursion may
    // go deep, and the read is at the last of them.
    let mut m = Memory::new();
    let cell_ty = m.cell_of(m.u64_ty);
    let count = 10_500u64;
    let items: Vec<TermId> = (0..count)
        .map(|at| {
            let item = m.b.u64_lit(at);
            m.init_of(m.u64_ty, item)
        })
        .collect();
    let content_ty = m.list_of(cell_ty);
    let cells = m.b.list(cell_ty, &items);
    let p = m.b.cell(1);
    let array = m.b.val_place(p);
    let index = m.b.nat_lit(count - 1);
    let at = m.b.index_place(array, index);
    let read = m.b.read(at);
    let p_before = m.b.cell(0);
    let term = m.b.twin_let(Place::Val(p_before), content_ty, cells, read);
    let cx = memory_cx(&mut m);
    assert!(matches!(forced(&cx, 1, term), Value::U64(last) if last == count - 1));
}

#[test]
fn an_erased_read_past_the_end_of_a_list_is_stuck() {
    let mut m = Memory::new();
    let cell_ty = m.cell_of(m.u64_ty);
    let one = m.b.u64_lit(1);
    let full = m.init_of(m.u64_ty, one);
    let cells = m.b.list(cell_ty, &[full]);
    let content_ty = m.list_of(cell_ty);
    let p = m.b.cell(1);
    let array = m.b.val_place(p);
    let index = m.b.nat_lit(5);
    let at = m.b.index_place(array, index);
    let read = m.b.read(at);
    let p_before = m.b.cell(0);
    let term = m.b.twin_let(Place::Val(p_before), content_ty, cells, read);
    let cx = memory_cx(&mut m);
    assert!(matches!(
        stuck_memory(&forced(&cx, 1, term)),
        Some(MemoryHead::ReadAt(..))
    ));
}

/// `Box = type { Box(p: u64, 0 p_in: Cell(u64)) }` with `p_in` the twin of
/// `p.val`, and `match s { .Box(p, p_in) { p.val } }` under the one variable
/// `s`.
fn box_match(m: &mut Memory) -> (TypeConId, CtorId, TermId) {
    let boxed = m.b.declare_type("Box", &[], &[]);
    let p = m.b.binder(Mark::Many, "p", m.u64_ty);
    let cell_ty = m.cell_of(m.u64_ty);
    let pointer = m.b.cell(0);
    let p_in = m.b.twin("p_in", cell_ty, Place::Val(pointer));
    let ctor = m.b.declare_ctor(boxed, "Box", &[p, p_in], &[]);
    // In the body `p` is the first of two fields, at index 1.
    let pointer = m.b.cell(1);
    let body = m.b.val(pointer);
    let scrutinee = m.b.var(0);
    let motive = m.cell_of(m.u64_ty);
    let term = m.b.match_on(scrutinee, boxed, motive, &[(ctor, body)]);
    (boxed, ctor, term)
}

#[test]
fn a_twin_field_bound_by_a_branch_is_a_twin() {
    // match .Box(64, .Init(3)) { .Box(p, p_in) { p.val } } is `.Init(3)`, as
    // a function over the same fields is.
    let mut m = Memory::new();
    let (boxed, ctor, _) = box_match(&mut m);
    let address = m.b.u64_lit(64);
    let three = m.b.u64_lit(3);
    let full = m.init_of(m.u64_ty, three);
    let head = m.b.ctor(ctor);
    let scrutinee = m.b.app(head, &[address, full]);
    let pointer = m.b.cell(1);
    let body = m.b.val(pointer);
    let motive = m.cell_of(m.u64_ty);
    let term = m.b.match_on(scrutinee, boxed, motive, &[(ctor, body)]);
    let cx = memory_cx(&mut m);
    let value = forced(&cx, 0, term);
    assert!(matches!(inside_init(&m, &value), Some(Value::U64(3))));
}

#[test]
fn a_twin_field_of_a_stuck_match_is_written_back_as_the_field() {
    // Under [s]: the body `p.val` of the branch of a stuck match is `p_in`.
    let mut m = Memory::new();
    let (_, _, term) = box_match(&mut m);
    let mut cx = memory_cx(&mut m);
    let value = forced(&cx, 1, term);
    let back = ok(quote(&mut cx, Lvl(1), &value, QuoteMode::Folded));
    let Some(Term::Match(id)) = cx.store().term(back) else {
        panic!("a stuck match is written back as a match");
    };
    let Some(data) = cx.store().match_data(id) else {
        panic!("the store lost the match");
    };
    let Some(branch) = cx.store().branches(data.branches).first().copied() else {
        panic!("the match has no branch");
    };
    // Under [s, p, p_in] the twin is the innermost variable.
    assert_eq!(cx.store().term(branch.body), Some(Term::Var(Ix(0))));
}

#[test]
fn a_concrete_place_is_a_term_of_place_that_names_its_cell() {
    let mut m = Memory::new();
    let p = m.b.cell(0);
    let pointee = m.b.val_place(p);
    let term = m.b.place_term(pointee);
    let mut cx = memory_cx(&mut m);
    let value = forced(&cx, 1, term);
    let Value::Place(place) = &value else {
        panic!("a place term is a place");
    };
    assert!(
        matches!(&**place, PlaceValue::Val(inner) if matches!(&**inner, PlaceValue::Cell(Lvl(0))))
    );
    let back = ok(quote(&mut cx, Lvl(1), &value, QuoteMode::Folded));
    let Some(Term::Place(id)) = cx.store().term(back) else {
        panic!("a place is written back as a place term");
    };
    let Some(Place::Val(inner)) = cx.store().place(id) else {
        panic!("its path is kept");
    };
    assert_eq!(cx.store().place(inner), Some(Place::Cell(Ix(0))));
}

#[test]
fn an_abstract_place_that_stands_for_a_concrete_one_is_that_place() {
    // Under [x, a] with `a` given the place of `x`: `ref u64` over `a` is a
    // reader of the cell of `x`.
    let mut m = Memory::new();
    let a = m.b.abstract_place(0);
    let reader = m.b.ref_ty(m.u64_ty, a);
    let x = m.b.cell(0);
    let concrete = m.b.place_term(x);
    let cx = memory_cx(&mut m);
    let concrete = ok(eval(&cx, &context(1), concrete));
    let env = context(1).push(concrete);
    let Value::Lent(LendKind::Ref, parts) = ok(eval(&cx, &env, reader)) else {
        panic!("a reader is a lend type");
    };
    assert!(matches!(parts.1, PlaceValue::Cell(Lvl(0))));
}

/// `Buf = type (T: 1 Type, n: Nat) { Buf(items: [T; n]) }`.
fn buf(m: &mut Memory) -> TypeConId {
    let one = m.b.sort_of(SortClass::One);
    let t = m.b.binder(Mark::Erased, "T", one);
    let n = m.b.binder(Mark::Erased, "n", m.nat_ty);
    let buf = m.b.declare_type("Buf", &[t, n], &[]);
    let elem = m.b.var(1);
    let len = m.b.var(0);
    let items_ty = m.b.array(elem, len);
    let items = m.b.binder(Mark::Many, "items", items_ty);
    m.b.declare_ctor(buf, "Buf", &[items], &[]);
    buf
}

#[test]
fn the_class_of_a_type_that_holds_an_array_reads_the_length_at_the_instance() {
    let mut m = Memory::new();
    let buf = buf(&mut m);
    let head = m.b.type_con(buf);
    let three = m.b.nat_lit(3);
    let none = m.b.nat_lit(0);
    let full = m.b.app(head, &[m.heap_ty, three]);
    let empty = m.b.app(head, &[m.heap_ty, none]);
    let words = m.b.app(head, &[m.u64_ty, none]);
    let cx = memory_cx(&mut m);
    let class = |ty| {
        let value = ok(eval(&cx, &Env::empty(), ty));
        ok(class_of(&cx, Locals::closed(), &value))
    };
    assert_eq!(class(full), Class4::One);
    // `[Heap; 0]` holds nothing, so it is `*`, and so is a `Buf` of it.
    assert_eq!(class(empty), Class4::Many);
    assert_eq!(class(words), Class4::Many);
    assert_eq!(
        ok(formula(&cx, buf)),
        ClassFormula::NonEmpty(1, Box::new(ClassFormula::Param(0)))
    );
}

// ---- the equations of the machine externs in evaluation --------------------

/// Each closed term forced, after the fixture moved into a context.
fn all_forced(fx: &mut machine::Fx, terms: &[TermId]) -> Vec<Value> {
    let cx = fx.p.b.take_cx();
    terms
        .iter()
        .map(|&term| ok(force(&cx, ok(eval(&cx, &Env::empty(), term)))))
        .collect()
}

/// The machine integer a value is, if it is one.
fn word_of(value: &Value) -> Option<u64> {
    match value {
        Value::U64(number) => Some(*number),
        _ => None,
    }
}

/// The constructor at the head of a value, and its last argument: the field
/// of `.Yes`, `.No`, `.Ok` or `.Error`.
fn ctor_of(value: &Value) -> Option<(CtorId, Value)> {
    match value {
        Value::Ctor(id, args) => Some((*id, args.last()?.clone())),
        _ => None,
    }
}

/// True when a value is a call of `global` that no rule computed, or a field
/// of one.
fn stuck_at(value: &Value, global: GlobalId) -> bool {
    matches!(value, Value::Rigid(Head::Global(id), _) if *id == global)
}

#[test]
fn add_u64_computes_up_to_the_largest_word_and_no_further() {
    let mut fx = machine::Fx::new();
    let add = fx.add_u64;
    let cases = [(4000, 96), (0, 0), (u64::MAX - 1, 1), (0, u64::MAX)];
    let mut terms: Vec<TermId> = cases
        .iter()
        .map(|&(a, b)| {
            let call = fx.call3(add, a, b);
            fx.first(call)
        })
        .collect();
    let over = fx.call3(add, u64::MAX, 1);
    let over = fx.first(over);
    let call = fx.call3(add, 4000, 96);
    let equation = fx.p.b.proj(call, 1, "eq");
    terms.extend([over, equation]);
    let refl = fx.refl;
    let values = all_forced(&mut fx, &terms);
    let words: Vec<Option<u64>> = values.iter().take(4).map(word_of).collect();
    assert_eq!(
        words,
        vec![Some(4096), Some(0), Some(u64::MAX), Some(u64::MAX)]
    );
    assert!(stuck_at(&values[4], add), "{:?}", values[4]);
    assert!(matches!(values[5], Value::Ctor(id, _) if id == refl));
}

#[test]
fn sub_u64_computes_down_to_zero_and_no_further() {
    let mut fx = machine::Fx::new();
    let sub = fx.sub_u64;
    let cases = [
        (10, 3),
        (3, 3),
        (0, 0),
        (u64::MAX, u64::MAX),
        (3, 4),
        (0, 1),
    ];
    let terms: Vec<TermId> = cases
        .iter()
        .map(|&(a, b)| {
            let call = fx.call3(sub, a, b);
            fx.first(call)
        })
        .collect();
    let values = all_forced(&mut fx, &terms);
    let words: Vec<Option<u64>> = values.iter().take(4).map(word_of).collect();
    assert_eq!(words, vec![Some(7), Some(0), Some(0), Some(0)]);
    assert!(stuck_at(&values[4], sub));
    assert!(stuck_at(&values[5], sub));
}

#[test]
fn half_u64_and_succ_u64_compute_at_every_edge() {
    let mut fx = machine::Fx::new();
    let (half, succ) = (fx.half_u64, fx.succ_u64);
    let mut terms = Vec::new();
    for x in [9, 0, 1, u64::MAX] {
        let call = fx.call1(half, x, false);
        terms.push(fx.first(call));
    }
    for x in [0, u64::MAX - 1, u64::MAX] {
        let call = fx.call1(succ, x, true);
        terms.push(fx.first(call));
    }
    let values = all_forced(&mut fx, &terms);
    let words: Vec<Option<u64>> = values.iter().take(6).map(word_of).collect();
    assert_eq!(
        words,
        vec![
            Some(4),
            Some(0),
            Some(0),
            Some(u64::MAX / 2),
            Some(1),
            Some(u64::MAX)
        ]
    );
    assert!(stuck_at(&values[6], succ));
}

#[test]
fn lt_u64_decides_at_every_edge() {
    let mut fx = machine::Fx::new();
    let lt = fx.lt_u64;
    let cases = [
        (3, 4),
        (4, 3),
        (3, 3),
        (0, u64::MAX),
        (u64::MAX - 1, u64::MAX),
        (u64::MAX, u64::MAX),
    ];
    let terms: Vec<TermId> = cases.iter().map(|&(a, b)| fx.call2(lt, a, b)).collect();
    let (yes, no) = (fx.yes, fx.no);
    let values = all_forced(&mut fx, &terms);
    let heads: Vec<Option<CtorId>> = values
        .iter()
        .map(|value| ctor_of(value).map(|(id, _)| id))
        .collect();
    assert_eq!(
        heads,
        vec![
            Some(yes),
            Some(no),
            Some(no),
            Some(yes),
            Some(yes),
            Some(no)
        ]
    );
    // The proof in each is the decided hole of the equation, applied to the
    // literals.
    for value in &values {
        let proof = ctor_of(value).map(|(_, proof)| proof);
        assert!(
            matches!(proof, Some(Value::Rigid(Head::Decided(_), _))),
            "{proof:?}"
        );
    }
}

#[test]
fn eq_u64_decides_and_an_equality_holds_by_refl() {
    let mut fx = machine::Fx::new();
    let eq = fx.eq_u64;
    let cases = [(5, 5), (5, 6), (u64::MAX, u64::MAX), (0, u64::MAX)];
    let terms: Vec<TermId> = cases.iter().map(|&(a, b)| fx.call2(eq, a, b)).collect();
    let (yes, no, refl) = (fx.yes, fx.no, fx.refl);
    let values = all_forced(&mut fx, &terms);
    let found: Vec<Option<(CtorId, bool)>> = values
        .iter()
        .map(|value| {
            ctor_of(value)
                .map(|(id, proof)| (id, matches!(proof, Value::Ctor(made, _) if made == refl)))
        })
        .collect();
    assert_eq!(
        found,
        vec![
            Some((yes, true)),
            Some((no, false)),
            Some((yes, true)),
            Some((no, false))
        ]
    );
}

#[test]
fn add_u64_checked_is_ok_when_the_sum_fits_and_an_error_when_not() {
    let mut fx = machine::Fx::new();
    let checked = fx.checked;
    let cases = [(1, 2), (u64::MAX, 0), (u64::MAX, 1), (u64::MAX, u64::MAX)];
    let terms: Vec<TermId> = cases
        .iter()
        .map(|&(a, b)| fx.call2(checked, a, b))
        .collect();
    let (ok_ctor, error) = (fx.ok, fx.error);
    let values = all_forced(&mut fx, &terms);
    let found: Vec<Option<(CtorId, Option<u64>)>> = values
        .iter()
        .map(|value| {
            ctor_of(value).map(|(id, field)| {
                let sum = match field {
                    Value::Tuple(_, fields) => fields.first().and_then(word_of),
                    _ => None,
                };
                (id, sum)
            })
        })
        .collect();
    assert_eq!(
        found,
        vec![
            Some((ok_ctor, Some(3))),
            Some((ok_ctor, Some(u64::MAX))),
            Some((error, None)),
            Some((error, None))
        ]
    );
}

#[test]
fn no_equation_fires_on_what_is_not_a_literal() {
    // Under `x: u64`: `add_u64(x, 1, _).sum` and `lt_u64(x, x)` stay calls.
    let mut fx = machine::Fx::new();
    let (add, lt) = (fx.add_u64, fx.lt_u64);
    let (x, one, proof) = (fx.p.b.var(0), fx.lit(1), fx.proof());
    let sum = fx.call(add, &[x, one, proof]);
    let sum = fx.first(sum);
    let less = fx.call(lt, &[x, x]);
    let cx = fx.p.b.take_cx();
    let values: Vec<Value> = [sum, less]
        .iter()
        .map(|&term| ok(force(&cx, ok(eval(&cx, &context(1), term)))))
        .collect();
    assert!(stuck_at(&values[0], add));
    assert!(stuck_at(&values[1], lt));
}

#[test]
fn nat_of_the_value_of_an_equation_is_a_closed_number() {
    let mut fx = machine::Fx::new();
    let call = fx.call3(fx.add_u64, 4000, 96);
    let sum = fx.first(call);
    let number = fx.nat_of(sum);
    let values = all_forced(&mut fx, &[number]);
    assert!(matches!(&values[0], Value::Nat(n) if *n == big(4096)));
}

// ---- the equations of the machine externs ---------------------------------

/// `machine.lus` as the checker knows it, apart from the prelude of the rest
/// of this file: `u64`, `nat`, the seven externs of `lang.md` 2.15 and the
/// decided holes of the proofs their equations give.
mod machine {
    use lus_core::ids::{Class, CtorId, DecidedId, GlobalId, Mark, TermId, TypeConId};
    use lus_core::signature::GlobalKind;
    use lus_core::term::{Binder, SortClass, Term, Unfold};
    use lus_core::testing::Prelude;

    /// `Nat` in binary with `add`, `sub` and `half`, and the pieces of
    /// `machine.lus` the equations read: `u64`, `nat`, `Lt`, `Eq`, `Dec`,
    /// `Result`, the seven externs that compute, and the decided holes of the
    /// proofs their equations give on literals.
    pub struct Fx {
        pub p: Prelude,
        pub nat: TermId,
        pub u64: GlobalId,
        pub nat_of: GlobalId,
        pub lt: GlobalId,
        pub not: GlobalId,
        pub eq: TypeConId,
        pub refl: CtorId,
        pub dec: TypeConId,
        pub yes: CtorId,
        pub no: CtorId,
        pub ok: CtorId,
        pub error: CtorId,
        pub add_u64: GlobalId,
        pub sub_u64: GlobalId,
        pub half_u64: GlobalId,
        pub succ_u64: GlobalId,
        pub lt_u64: GlobalId,
        pub eq_u64: GlobalId,
        pub checked: GlobalId,
    }

    impl Fx {
        pub fn new() -> Fx {
            let mut p = Prelude::new(true);
            let nat = p.nat_ty;
            let b = &mut p.b;

            // sub and half, known by name, computed on literals.
            let a = b.binder(Mark::Many, "a", nat);
            let n = b.binder(Mark::Many, "b", nat);
            let two = b.pi(&[a, n], nat);
            let sub = b.declare("sub", two);
            let n = b.binder(Mark::Many, "n", nat);
            let one = b.pi(&[n], nat);
            let half = b.declare("half", one);

            // extern u64: * Type; extern nat: function (x: u64) -> Nat;
            let sort = b.sort_of(SortClass::Many);
            let u64 = b.declare_global("u64", sort, None, Unfold::Transparent, GlobalKind::Extern);
            let word = b.global(u64);
            let x = b.binder(Mark::Many, "x", word);
            let ty = b.pi(&[x], nat);
            let nat_of = b.declare("nat", ty);

            // extern Lt: function (m: Nat, n: Nat) -> 0 Type;
            // extern Not: function (P: Type) -> 0 Type; both are proofs, of
            // class `0`, as the prelude's are.
            let m = b.binder(Mark::Many, "m", nat);
            let n = b.binder(Mark::Many, "n", nat);
            let sort = b.sort_of(SortClass::Zero);
            let ty = b.pi(&[m, n], sort);
            let lt = b.declare("Lt", ty);
            let sort = b.sort();
            let p_binder = b.binder(Mark::Many, "P", sort);
            let sort = b.sort_of(SortClass::Zero);
            let ty = b.pi(&[p_binder], sort);
            let not = b.declare("Not", ty);

            // Eq = type (T: Type, left: T) [right: T] { refl: Eq(T, left, left) };
            let sort = b.sort();
            let t = b.erased("T", sort);
            let t_in_left = b.var(0);
            let left = b.erased("left", t_in_left);
            let t_in_right = b.var(1);
            let right = b.erased("right", t_in_right);
            let eq = b.declare_type("Eq", &[t, left], &[right]);
            let left_in_refl = b.var(0);
            let refl = b.declare_ctor(eq, "refl", &[], &[left_in_refl]);

            // Dec = * type (P: 0 Type) { yes(0 proof: P), no(0 refutation: Not(P)) };
            let sort = b.sort_of(SortClass::Zero);
            let prop = b.erased("P", sort);
            let dec = b.declare_type_of("Dec", &[prop], &[], Some(Class::Many));
            let p_var = b.var(0);
            let proof = b.erased("proof", p_var);
            let yes = b.declare_ctor(dec, "yes", &[proof], &[]);
            let not_head = b.global(not);
            let p_var = b.var(0);
            let not_p = b.app(not_head, &[p_var]);
            let refutation = b.erased("refutation", not_p);
            let no = b.declare_ctor(dec, "no", &[refutation], &[]);

            // Result = type (T: Type, E: Type) { ok(value: T), error(reason: E) };
            let sort = b.sort();
            let t = b.erased("T", sort);
            let sort = b.sort();
            let e = b.erased("E", sort);
            let result = b.declare_type("Result", &[t, e], &[]);
            let t_var = b.var(1);
            let value = b.binder(Mark::Many, "value", t_var);
            let ok = b.declare_ctor(result, "ok", &[value], &[]);
            let e_var = b.var(0);
            let reason = b.binder(Mark::Many, "reason", e_var);
            let error = b.declare_ctor(result, "error", &[reason], &[]);

            let mut fx = Fx {
                p,
                nat,
                u64,
                nat_of,
                lt,
                not,
                eq,
                refl,
                dec,
                yes,
                no,
                ok,
                error,
                add_u64: GlobalId::new(0),
                sub_u64: GlobalId::new(0),
                half_u64: GlobalId::new(0),
                succ_u64: GlobalId::new(0),
                lt_u64: GlobalId::new(0),
                eq_u64: GlobalId::new(0),
                checked: GlobalId::new(0),
            };
            let builtins = fx.p.b.signature.builtins_mut();
            builtins.sub = Some(sub);
            builtins.half = Some(half);
            fx.declare_externs(result);
            let builtins = fx.p.b.signature.builtins_mut();
            builtins.u64_type = Some(u64);
            builtins.nat_of_u64 = Some(nat_of);
            builtins.eq = Some(eq);
            builtins.add_u64 = Some(fx.add_u64);
            builtins.sub_u64 = Some(fx.sub_u64);
            builtins.half_u64 = Some(fx.half_u64);
            builtins.lt_u64 = Some(fx.lt_u64);
            builtins.eq_u64 = Some(fx.eq_u64);
            builtins.succ_u64 = Some(fx.succ_u64);
            builtins.add_u64_checked = Some(fx.checked);
            fx.declare_holes();
            fx
        }

        /// The decided holes of the equations, each of the goal
        /// `function (a: u64, b: u64) -> G`, as the elaborator makes them.
        fn declare_holes(&mut self) {
            let lt = self.lt;
            let lt_yes = self.hole(|fx| fx.on_two(lt, 1, 0));
            let lt_no = self.hole(|fx| {
                let fact = fx.on_two(lt, 1, 0);
                fx.not_of(fact)
            });
            let eq_no = self.hole(|fx| {
                let word = fx.word();
                let (a, b) = (fx.p.b.var(1), fx.p.b.var(0));
                let head = fx.p.b.type_con(fx.eq);
                let fact = fx.p.b.app(head, &[word, a, b]);
                fx.not_of(fact)
            });
            let no_room = self.hole(|fx| fx.on_two(lt, 0, 1));
            let equations = &mut self.p.b.signature.builtins_mut().equations;
            equations.lt_yes = Some(lt_yes);
            equations.lt_no = Some(lt_no);
            equations.eq_no = Some(eq_no);
            equations.no_room = Some(no_room);
        }

        /// A decided hole of the goal `function (a: u64, b: u64) -> goal`.
        fn hole(&mut self, goal: impl FnOnce(&mut Fx) -> TermId) -> DecidedId {
            let binders = self.integers();
            let goal = goal(self);
            let ty = self.p.b.pi(&binders, goal);
            let hole = self.p.b.decided(ty);
            match self.p.b.store.term(hole) {
                Some(Term::Decided(id)) => id,
                _ => panic!("a decided hole is no hole"),
            }
        }

        fn not_of(&mut self, term: TermId) -> TermId {
            let head = self.p.b.global(self.not);
            self.p.b.app(head, &[term])
        }

        pub fn word(&mut self) -> TermId {
            let u64 = self.u64;
            self.p.b.global(u64)
        }

        pub fn nat_of(&mut self, term: TermId) -> TermId {
            let head = self.p.b.global(self.nat_of);
            self.p.b.app(head, &[term])
        }

        fn eq_nat(&mut self, left: TermId, right: TermId) -> TermId {
            let head = self.p.b.type_con(self.eq);
            let nat = self.nat;
            self.p.b.app(head, &[nat, left, right])
        }

        /// `global(nat(a), nat(b))` of two variables.
        fn on_two(&mut self, global: GlobalId, a: u32, b: u32) -> TermId {
            let a = self.p.b.var(a);
            let a = self.nat_of(a);
            let b = self.p.b.var(b);
            let b = self.nat_of(b);
            let head = self.p.b.global(global);
            self.p.b.app(head, &[a, b])
        }

        /// `(value: u64, 0 eq: Eq(Nat, nat(value), sides))`.
        fn pair_type(&mut self, name: &str, sides: impl FnOnce(&mut Fx) -> TermId) -> TermId {
            let word = self.word();
            let value = self.p.b.binder(Mark::Many, name, word);
            let this = self.p.b.var(0);
            let left = self.nat_of(this);
            let right = sides(self);
            let equality = self.eq_nat(left, right);
            let eq = self.p.b.erased("eq", equality);
            self.p.b.tuple_ty(&[value, eq])
        }

        fn declare_externs(&mut self, result: TypeConId) {
            let builtins = *self.p.b.signature.builtins();
            let (Some(add), Some(sub), Some(half), Some(succ)) =
                (builtins.add, builtins.sub, builtins.half, builtins.succ)
            else {
                return;
            };
            let lt = self.lt;

            let binders = self.integers_and_proof(lt);
            let ty = self.pair_type("sum", |fx| fx.on_two(add, 3, 2));
            let ty = self.p.b.pi(&binders, ty);
            self.add_u64 = self.p.b.declare("add_u64", ty);

            let binders = self.integers_and_proof(lt);
            let ty = self.pair_type("diff", |fx| fx.on_two(sub, 3, 2));
            let ty = self.p.b.pi(&binders, ty);
            self.sub_u64 = self.p.b.declare("sub_u64", ty);

            let word = self.word();
            let x = self.p.b.binder(Mark::Many, "x", word);
            let ty = self.pair_type("h", |fx| {
                let x = fx.p.b.var(1);
                let x = fx.nat_of(x);
                let head = fx.p.b.global(half);
                fx.p.b.app(head, &[x])
            });
            let ty = self.p.b.pi(&[x], ty);
            self.half_u64 = self.p.b.declare("half_u64", ty);

            let word = self.word();
            let x = self.p.b.binder(Mark::Many, "x", word);
            let fact = self.on_two(lt, 0, 0);
            let no_overflow = self.p.b.erased("no_overflow", fact);
            let ty = self.pair_type("y", |fx| {
                let x = fx.p.b.var(2);
                let x = fx.nat_of(x);
                let head = fx.p.b.ctor(succ);
                fx.p.b.app(head, &[x])
            });
            let ty = self.p.b.pi(&[x, no_overflow], ty);
            self.succ_u64 = self.p.b.declare("succ_u64", ty);

            let binders = self.integers();
            let fact = self.on_two(lt, 1, 0);
            let head = self.p.b.type_con(self.dec);
            let ty = self.p.b.app(head, &[fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.lt_u64 = self.p.b.declare("lt_u64", ty);

            let binders = self.integers();
            let word = self.word();
            let a = self.p.b.var(1);
            let b = self.p.b.var(0);
            let head = self.p.b.type_con(self.eq);
            let fact = self.p.b.app(head, &[word, a, b]);
            let head = self.p.b.type_con(self.dec);
            let ty = self.p.b.app(head, &[fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.eq_u64 = self.p.b.declare("eq_u64", ty);

            let binders = self.integers();
            let pair = self.pair_type("sum", |fx| fx.on_two(add, 2, 1));
            let fact = self.on_two(lt, 1, 0);
            let head = self.p.b.type_con(result);
            let ty = self.p.b.app(head, &[pair, fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.checked = self.p.b.declare("add_u64_checked", ty);
        }

        /// `(a: u64, b: u64)`.
        fn integers(&mut self) -> Vec<Binder> {
            let word = self.word();
            let a = self.p.b.binder(Mark::Many, "a", word);
            let word = self.word();
            let b = self.p.b.binder(Mark::Many, "b", word);
            vec![a, b]
        }

        /// `(a: u64, b: u64, 0 fact: Lt(nat(a), nat(b)))`.
        fn integers_and_proof(&mut self, lt: GlobalId) -> Vec<Binder> {
            let mut binders = self.integers();
            let fact = self.on_two(lt, 1, 0);
            binders.push(self.p.b.erased("fact", fact));
            binders
        }

        /// A proof the equations never read: a decided hole of a closed goal.
        pub fn proof(&mut self) -> TermId {
            let zero = self.p.b.nat_lit(0);
            let head = self.p.b.global(self.lt);
            let goal = self.p.b.app(head, &[zero, zero]);
            self.p.b.decided(goal)
        }

        pub fn lit(&mut self, value: u64) -> TermId {
            self.p.b.u64_lit(value)
        }

        /// `global(args)`.
        pub fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
            let head = self.p.b.global(global);
            self.p.b.app(head, args)
        }

        /// `global(a, b, proof)` on two literals.
        pub fn call3(&mut self, global: GlobalId, a: u64, b: u64) -> TermId {
            let (a, b) = (self.lit(a), self.lit(b));
            let proof = self.proof();
            self.call(global, &[a, b, proof])
        }

        /// `global(a, b)` on two literals.
        pub fn call2(&mut self, global: GlobalId, a: u64, b: u64) -> TermId {
            let (a, b) = (self.lit(a), self.lit(b));
            self.call(global, &[a, b])
        }

        /// `global(x)`, or `global(x, proof)` when `proof` says so, on a literal.
        pub fn call1(&mut self, global: GlobalId, x: u64, proof: bool) -> TermId {
            let x = self.lit(x);
            if proof {
                let proof = self.proof();
                self.call(global, &[x, proof])
            } else {
                self.call(global, &[x])
            }
        }

        /// The first field of a term: the value of a pair an equation gives.
        pub fn first(&mut self, term: TermId) -> TermId {
            self.p.b.proj(term, 0, "value")
        }
    }
}

// ---- places, in the spelling of places -------------------------------------------

/// A term of `Place` that is a `match` on the list in the scope `[x, y, l]`:
/// the cell of `x` for `.Nil`, the cell of `y` for `.Cons`. Its scrutinee is
/// the variable `l`, the innermost.
fn a_match_of_places(m: &mut Memory) -> TermId {
    let l = m.b.var(0);
    let x = m.b.cell(2);
    let for_nil = m.b.place_term(x);
    // Under the two fields of `.Cons`, `y` is the fourth binder out.
    let y = m.b.cell(3);
    let for_cons = m.b.place_term(y);
    m.b.match_on(
        l,
        m.list,
        m.place_ty,
        &[(m.nil, for_nil), (m.cons, for_cons)],
    )
}

#[test]
fn a_place_given_by_a_match_that_reduces_is_the_place_of_its_branch() {
    let mut m = Memory::new();
    let branches = a_match_of_places(&mut m);
    let id = m.b.place(Place::Term(branches));
    let term = m.b.place_term(id);
    let one = m.b.u64_lit(1);
    let nil = m.list_ctors(m.u64_ty, &[]);
    let cons = m.list_ctors(m.u64_ty, &[one]);
    let cx = memory_cx(&mut m);
    let scope = |list: TermId| {
        let list = ok(eval(&cx, &Env::empty(), list));
        Env::empty()
            .push(Value::var(Lvl(0)))
            .push(Value::var(Lvl(1)))
            .push(list)
    };
    let Value::Place(place) = ok(eval(&cx, &scope(nil), term)) else {
        panic!("a place is a place value");
    };
    assert!(matches!(&*place, PlaceValue::Cell(Lvl(0))));
    let Value::Place(place) = ok(eval(&cx, &scope(cons), term)) else {
        panic!("a place is a place value");
    };
    assert!(matches!(&*place, PlaceValue::Cell(Lvl(1))));
}

#[test]
fn a_place_given_by_a_stuck_match_holds_the_stuck_term() {
    let mut m = Memory::new();
    let branches = a_match_of_places(&mut m);
    let id = m.b.place(Place::Term(branches));
    let term = m.b.place_term(id);
    let cx = memory_cx(&mut m);
    let Value::Place(place) = ok(eval(&cx, &context(3), term)) else {
        panic!("a place is a place value");
    };
    let PlaceValue::Term(stuck) = &*place else {
        panic!("a stuck match stays a term");
    };
    let Value::Rigid(Head::Var(Lvl(2)), spine) = stuck else {
        panic!("the term is the match on the variable");
    };
    assert!(matches!(&spine[..], [Elim::Match(..)]));
}

#[test]
fn a_place_given_by_a_term_is_written_back_as_that_term() {
    let mut m = Memory::new();
    let branches = a_match_of_places(&mut m);
    let id = m.b.place(Place::Term(branches));
    let term = m.b.place_term(id);
    let mut cx = memory_cx(&mut m);
    let value = ok(eval(&cx, &context(3), term));
    let back = ok(quote(&mut cx, Lvl(3), &value, QuoteMode::Folded));
    let Some(Term::Place(place)) = cx.store().term(back) else {
        panic!("a place is written back as a place");
    };
    let Some(Place::Term(written)) = cx.store().place(place) else {
        panic!("a stuck place is written back as the term it holds");
    };
    let Some(Term::Match(id)) = cx.store().term(written) else {
        panic!("the term is a match");
    };
    // The cell of `y` is under the two fields of `.Cons`, where it was.
    let data = cx.store().match_data(id).expect("the match is there");
    let cons = cx.store().branches(data.branches)[1];
    let Some(Term::Place(place)) = cx.store().term(cons.body) else {
        panic!("a branch is a place");
    };
    assert_eq!(cx.store().place(place), Some(Place::Cell(Ix(3))));
}

#[test]
fn a_lend_type_over_a_place_given_by_a_term_keeps_the_term() {
    let mut m = Memory::new();
    let branches = a_match_of_places(&mut m);
    let id = m.b.place(Place::Term(branches));
    let reader = m.b.ref_ty(m.u64_ty, id);
    let mut cx = memory_cx(&mut m);
    let value = ok(eval(&cx, &context(3), reader));
    let Value::Lent(LendKind::Ref, parts) = &value else {
        panic!("a reader is a lend type");
    };
    assert!(matches!(parts.1, PlaceValue::Term(_)));
    let back = ok(quote(&mut cx, Lvl(3), &value, QuoteMode::Folded));
    let Some(Term::Ref(_, place)) = cx.store().term(back) else {
        panic!("a reader is written back as one");
    };
    assert!(matches!(cx.store().place(place), Some(Place::Term(_))));
}

#[test]
fn the_place_of_static_data_evaluates_to_itself_and_is_no_cell() {
    let mut m = Memory::new();
    let fixed = m.b.place(Place::Static);
    let reader = m.b.ref_ty(m.u64_ty, fixed);
    let term = m.b.place_term(fixed);
    let mut cx = memory_cx(&mut m);
    let Value::Place(place) = ok(eval(&cx, &Env::empty(), term)) else {
        panic!("a place is a place value");
    };
    assert!(matches!(&*place, PlaceValue::Static));
    // Static data overlaps nothing: not even itself, as a cell.
    assert!(!place.same_cell(&PlaceValue::Static));
    assert!(!PlaceValue::Static.is_under(&PlaceValue::Cell(Lvl(0))));
    assert!(place.values().is_empty());
    let value = ok(eval(&cx, &Env::empty(), reader));
    let Value::Lent(LendKind::Ref, parts) = &value else {
        panic!("a reader is a lend type");
    };
    assert!(matches!(parts.1, PlaceValue::Static));
    let back = ok(quote(&mut cx, Lvl(0), &value, QuoteMode::Folded));
    let Some(Term::Ref(_, place)) = cx.store().term(back) else {
        panic!("a reader is written back as one");
    };
    assert_eq!(cx.store().place(place), Some(Place::Static));
}

#[test]
fn a_variable_of_type_place_that_stands_for_static_data_is_static_data() {
    // Under [a] with `a` given the place of static data.
    let mut m = Memory::new();
    let a = m.b.abstract_place(0);
    let reader = m.b.ref_ty(m.u64_ty, a);
    let fixed = m.b.place(Place::Static);
    let given = m.b.place_term(fixed);
    let cx = memory_cx(&mut m);
    let given = ok(eval(&cx, &Env::empty(), given));
    let env = Env::empty().push(given);
    let Value::Lent(LendKind::Ref, parts) = ok(eval(&cx, &env, reader)) else {
        panic!("a reader is a lend type");
    };
    assert!(matches!(parts.1, PlaceValue::Static));
}

#[test]
fn the_frozen_reader_is_of_class_many() {
    let mut m = Memory::new();
    let fixed = m.b.place(Place::Static);
    let frozen = m.b.ref_ty(m.u64_ty, fixed);
    let cx = memory_cx(&mut m);
    let frozen = ok(eval(&cx, &Env::empty(), frozen));
    assert_eq!(ok(class_of(&cx, Locals::closed(), &frozen)), Class4::Many);
}

/// The scope `[x, r]` where `r` is a lend of `x`, with the twin of the cell of
/// `x` bound to `7` after them, and the content of the cell `r` points to.
fn a_lend_and_the_twin_of_its_cell(kind: LendKind) -> (Cx, Env, TermId) {
    let mut m = Memory::new();
    let x = m.b.cell(0);
    let lend = m.b.lend(kind, x);
    let r = m.b.cell(1);
    let content = m.b.val(r);
    let cx = memory_cx(&mut m);
    let start = Env::empty().push(Value::var(Lvl(0)));
    let lend = ok(eval(&cx, &start, lend));
    let env = start
        .push(lend)
        .push_twin(Value::U64(7), PlaceValue::Cell(Lvl(0)));
    (cx, env, content)
}

#[test]
fn the_cell_a_lend_points_to_is_the_place_it_names() {
    // In the scope [x, r, x_in] where `r = ref x` and `x_in` is the twin of
    // `x`: the content of the cell `r` points to is `x_in`.
    for kind in [LendKind::Ref, LendKind::Mut] {
        let (cx, env, content) = a_lend_and_the_twin_of_its_cell(kind);
        assert!(matches!(ok(eval(&cx, &env, content)), Value::U64(7)));
    }
}

#[test]
fn the_cell_a_pointer_points_to_stays_the_cell_of_its_pointee() {
    // The same scope, but `r` is a variable that holds no lend: the content
    // of its pointee is not the twin of `x`.
    let (cx, _, content) = a_lend_and_the_twin_of_its_cell(LendKind::Ref);
    let env = Env::empty()
        .push(Value::var(Lvl(0)))
        .push(Value::var(Lvl(1)))
        .push_twin(Value::U64(7), PlaceValue::Cell(Lvl(0)));
    let value = ok(eval(&cx, &env, content));
    assert!(matches!(
        stuck_memory(&value),
        Some(MemoryHead::Val(PlaceValue::Cell(Lvl(1))))
    ));
}

#[test]
fn the_twin_map_finds_the_cell_a_lend_points_to() {
    let (_, env, _) = a_lend_and_the_twin_of_its_cell(LendKind::Ref);
    let through_the_lend = PlaceValue::Val(std::rc::Rc::new(PlaceValue::Cell(Lvl(1))));
    assert!(matches!(env.twin(&through_the_lend), Some(Value::U64(7))));
    // The variable `r` is a cell of its own, and has no twin.
    assert!(env.twin(&PlaceValue::Cell(Lvl(1))).is_none());
}

#[test]
fn a_twin_bound_at_the_deref_of_a_lend_is_the_twin_of_the_cell_it_names() {
    // In the scope [x, r]: a twin bound for `r.deref` is found for `x`.
    let mut m = Memory::new();
    let x = m.b.cell(0);
    let lend = m.b.lend(LendKind::Mut, x);
    let cx = memory_cx(&mut m);
    let start = Env::empty().push(Value::var(Lvl(0)));
    let lend = ok(eval(&cx, &start, lend));
    let pointee = PlaceValue::Val(std::rc::Rc::new(PlaceValue::Cell(Lvl(1))));
    let env = start.push(lend).push_twin(Value::U64(9), pointee);
    assert!(matches!(
        env.twin(&PlaceValue::Cell(Lvl(0))),
        Some(Value::U64(9))
    ));
}

#[test]
fn a_lend_of_a_lend_names_the_variable_that_holds_the_lend() {
    // In the scope [x, r, rr] where `r = ref x` and `rr = ref r`, with the
    // twin of `r` bound to `9` and then the twin of `x` bound to `7`:
    // `rr.deref` is the cell of `r`, and `rr.deref.deref` is the cell of `x`.
    let mut m = Memory::new();
    let x = m.b.cell(0);
    let of_x = m.b.lend(LendKind::Ref, x);
    let r_cell = m.b.cell(0);
    let of_r = m.b.lend(LendKind::Ref, r_cell);
    // Under the two twins, `rr` is the third binder out.
    let rr = m.b.cell(2);
    let once = m.b.val(rr);
    let rr_again = m.b.cell(2);
    let through = m.b.val_place(rr_again);
    let twice = m.b.val(through);
    let mut cx = memory_cx(&mut m);
    let start = Env::empty().push(Value::var(Lvl(0)));
    let r = ok(eval(&cx, &start, of_x));
    let env = start.push(r);
    let rr = ok(eval(&cx, &env, of_r));
    // The lend of `r` is a lend of the variable, not of what `r` lends.
    let back = ok(quote(&mut cx, Lvl(2), &rr, QuoteMode::Folded));
    let Some(Term::Lend(_, place)) = cx.store().term(back) else {
        panic!("a lend is written back as a lend");
    };
    assert_eq!(cx.store().place(place), Some(Place::Cell(Ix(0))));
    let env = env
        .push(rr)
        .push_twin(Value::U64(9), PlaceValue::Cell(Lvl(1)))
        .push_twin(Value::U64(7), PlaceValue::Cell(Lvl(0)));
    assert!(matches!(ok(eval(&cx, &env, once)), Value::U64(9)));
    assert!(matches!(ok(eval(&cx, &env, twice)), Value::U64(7)));
}

// ---- which twin a lookup finds ---------------------------------------------------

/// `p.val` for the pointer bound at level 0.
fn pointee_of_first() -> PlaceValue {
    PlaceValue::Val(std::rc::Rc::new(PlaceValue::Cell(Lvl(0))))
}

/// The cell at `index` of the array `place` holds.
fn element_of(place: PlaceValue, index: Value) -> PlaceValue {
    PlaceValue::Index(std::rc::Rc::new(place), index)
}

#[test]
fn a_newer_twin_of_an_element_hides_an_older_twin_of_the_whole_array() {
    // [p, twin p.val = X, twin p.val[1] = Y]: the whole array is partly `Y`
    // now, which `X` does not hold, so a lookup of `p.val` finds nothing.
    let env = Env::empty()
        .push(Value::var(Lvl(0)))
        .push_twin(Value::U64(10), pointee_of_first())
        .push_twin(
            Value::U64(11),
            element_of(pointee_of_first(), Value::U64(1)),
        );
    assert!(env.twin(&pointee_of_first()).is_none());
    // The element itself is found.
    let element = element_of(pointee_of_first(), Value::U64(1));
    assert!(matches!(env.twin(&element), Some(Value::U64(11))));
}

#[test]
fn a_newer_twin_of_the_whole_array_is_read_past_an_older_twin_of_an_element() {
    // In the scope [p]: `p.val[1]` bound to `.Init(5)`, then `p.val` to
    // `[.Init(1), .Init(2)]`: a read of `p.val[1]` reads the newer twin.
    let mut m = Memory::new();
    let cell_ty = m.cell_of(m.u64_ty);
    let content_ty = m.list_of(cell_ty);
    let five = m.b.u64_lit(5);
    let holds_five = m.init_of(m.u64_ty, five);
    let one = m.b.u64_lit(1);
    let first = m.init_of(m.u64_ty, one);
    let two = m.b.u64_lit(2);
    let second = m.init_of(m.u64_ty, two);
    let cells = m.list_ctors(cell_ty, &[first, second]);
    let p = m.b.cell(2);
    let array = m.b.val_place(p);
    let index = m.b.nat_lit(1);
    let at = m.b.index_place(array, index);
    let read = m.b.read(at);
    let p_twice = m.b.cell(1);
    let inner = m.b.twin_let(Place::Val(p_twice), content_ty, cells, read);
    let p_once = m.b.cell(0);
    let array = m.b.val_place(p_once);
    let index = m.b.nat_lit(1);
    let element = Place::Index(array, index);
    let term = m.b.twin_let(element, cell_ty, holds_five, inner);
    let cx = memory_cx(&mut m);
    assert!(matches!(forced(&cx, 1, term), Value::U64(2)));
}

#[test]
fn a_newer_twin_of_an_array_hides_an_older_twin_keyed_under_an_element_of_it() {
    // [p, i, twin p.val[i].val = X, twin p.val = Y]: the key under the index
    // counts with the twins of the array it indexes, so `Y` hides `X`.
    let under = PlaceValue::Val(std::rc::Rc::new(element_of(
        pointee_of_first(),
        Value::var(Lvl(1)),
    )));
    let env = Env::empty()
        .push(Value::var(Lvl(0)))
        .push(Value::var(Lvl(1)))
        .push_twin(Value::U64(10), under.clone())
        .push_twin(Value::U64(11), pointee_of_first());
    assert!(env.twin(&under).is_none());
}

#[test]
fn a_newer_twin_keyed_at_a_stuck_place_hides_every_older_twin() {
    // A place a stuck `match` gives may be any cell its branches name.
    let env = Env::empty()
        .push(Value::var(Lvl(0)))
        .push(Value::var(Lvl(1)))
        .push_twin(Value::U64(10), pointee_of_first())
        .push_twin(Value::U64(11), PlaceValue::Term(Value::var(Lvl(1))));
    assert!(env.twin(&pointee_of_first()).is_none());
}
