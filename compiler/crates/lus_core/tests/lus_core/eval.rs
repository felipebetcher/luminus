//! Evaluation, quoting and the metavariables, on terms built by hand with
//! `lus_core::testing`.
//!
//! The snapshots are under `tests/snapshots/eval/`. Run the tests with
//! `LUS_BLESS=1` to write them.

use std::path::PathBuf;

use lus_core::class::{Class4, Locals, class_of, formula};
use lus_core::eval::{Cx, apply, eval, force};
use lus_core::meta::MetaMode;
use lus_core::nat::BigUint;
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::testing::{Arm, Builder, Memory};
use lus_core::value::{Elim, Env, Head, Spine, Value};
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Lvl, Mark, Origin, TermId, TypeConId};
use lus_term::integer::IntegerType;
use lus_term::library::{Found, Known};
use lus_term::signature::ClassFormula;
use lus_term::signature::GlobalKind;
use lus_term::term::{FixKind, SortClass, Unfold};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// A small number as the big integer a closed `Natural` is kept in.
fn big(value: u64) -> BigUint {
    BigUint::from(value)
}

/// An environment of `depth` variables: the context a value is quoted in.
fn context(region: &Region, depth: u32) -> Env<'_> {
    (0..depth).fold(Env::empty(), |env, level| {
        env.push(region, Value::var(Lvl(level)))
    })
}

// ---- the fixture -----------------------------------------------------------

/// The pieces of `prelude.lus` and `fixed_integers.lus` the tests are written
/// against. With `binary` the checker knows them by name, so the rules of
/// `lang.md` 2.11 fire; without it they are ordinary definitions and the same
/// programs compute on `zero` and `successor`.
struct Prelude {
    b: Builder,
    nat: TypeConId,
    nat_ty: TermId,
    zero: CtorId,
    succ: CtorId,
    add: GlobalId,
    sub: GlobalId,
    half: GlobalId,
    nat_of: GlobalId,
    pair: TypeConId,
    pair_of: CtorId,
}

impl Prelude {
    fn new(binary: bool) -> Prelude {
        let mut b = Builder::new();

        // Natural = type Natural { zero; succ(free pred: Natural); };
        let nat = b.declare_type("Natural", &[], &[]);
        let nat_ty = b.type_con(nat);
        let zero = b.declare_ctor(nat, "zero", &[], &[]);
        let pred = b.binder(Mark::Many, "predecessor", nat_ty);
        let succ = b.declare_ctor(nat, "successor", &[pred], &[]);

        let add = define_add(&mut b, nat, zero, succ, nat_ty);
        let sub = define_sub(&mut b, nat, zero, succ, nat_ty);
        let half = define_half(&mut b, nat, zero, succ, nat_ty);

        // The integers of `fixed_integers.lus` and its `natural`.
        b.integers();
        let nat_of = b.nat_of_integers(nat_ty);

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
            builtins.set(Known::PreludeNatural, Found::Type(nat));
            builtins.set(Known::PreludeNaturalZero, Found::Ctor(zero));
            builtins.set(Known::PreludeNaturalSuccessor, Found::Ctor(succ));
            builtins.set(Known::PreludeNaturalSum, Found::Global(add));
            builtins.set(Known::PreludeTruncatedDifference, Found::Global(sub));
            builtins.set(Known::PreludeHalf, Found::Global(half));
            builtins.set(Known::FixedIntegersNatural, Found::Global(nat_of));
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
            nat_of,
            pair,
            pair_of,
        }
    }

    /// `successor(successor(...zero))`, the number written out.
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
    fn show<'r>(&self, cx: &mut Cx<'r>, value: &Value<'r>, mode: QuoteMode) -> String {
        let term = ok(quote(cx, Lvl(0), value, mode));
        self.b.print_in(cx, term)
    }

    /// Quotes a value, evaluates the term that came out under `depth` fresh
    /// variables, quotes that again, and says the two are written the same. A
    /// term the core wrote has to mean what the value it was written from
    /// meant; conversion is built on that.
    fn round_trip<'r>(
        &self,
        cx: &mut Cx<'r>,
        value: &Value<'r>,
        depth: u32,
        mode: QuoteMode,
    ) -> String {
        let first = ok(quote(cx, Lvl(depth), value, mode));
        let text = self.b.print_in(cx, first);
        let again = ok(eval(cx, &context(cx.region(), depth), first));
        let second = ok(quote(cx, Lvl(depth), &again, mode));
        assert_eq!(text, self.b.print_in(cx, second), "it did not come back");
        text
    }

    /// What a number value stands for, on the binary form and on the unary one
    /// alike. It forces as it goes, so a glued call is computed here.
    fn number<'r>(&self, cx: &Cx<'r>, value: Value<'r>) -> Option<BigUint> {
        let mut total = BigUint::ZERO;
        let mut current = force(cx, value).ok()?;
        loop {
            match current {
                Value::Nat(number) => return Some(total + &*number),
                Value::Ctor(ctor, ref args, ..) if ctor == self.zero && args.is_empty() => {
                    return Some(total);
                }
                Value::Ctor(ctor, ref args, ..) if ctor == self.succ && args.len() == 1 => {
                    total += 1u32;
                    current = force(cx, *args.first()?).ok()?;
                }
                _ => return None,
            }
        }
    }
}

/// `natural_sum` as `prelude.lus` writes it: a global whose value is a local function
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
    let value = b.fix(
        "natural_sum",
        &[a, second],
        nat_ty,
        body,
        Unfold::Transparent,
    );
    b.define("natural_sum", ty, value)
}

/// `truncated_difference` as `prelude.lus` writes it: the recursion is on the second argument.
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
    // The scope is [a, b, sub]: `match b { zero => a, successor(b1) => ... }`.
    let outer_scrutinee = b.var(1);
    let outer_zero = b.var(2);
    // Under [a, b, sub, b1]: `match a { zero => zero, successor(a1) => truncated_difference(a1, b1) }`.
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
fn a_constant_function_drops_its_argument() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let y = p.b.binder(Mark::Many, "y", p.nat_ty);
    let body = p.b.var(1);
    let constant = p.b.lam(&[x, y], body);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let term = p.b.app(constant, &[one, two]);
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "1");
}

#[test]
fn a_function_with_the_wrong_number_of_arguments_is_an_arity_error() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let body = p.b.var(0);
    let identity = p.b.lam(&[x], body);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let term = p.b.app(identity, &[one, two]);
    let cx = p.b.take_cx(&region);
    assert_eq!(eval(&cx, &Env::empty(), term).err(), Some(CoreError::Arity));
}

#[test]
fn a_let_binds_its_value_and_leaves_no_trace() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    // { x: Natural = 3; succ(x); }
    let three = p.b.nat_lit(3);
    let x = p.b.var(0);
    let head = p.b.ctor(p.succ);
    let body = p.b.app(head, &[x]);
    let term = p.b.let_in("x", p.nat_ty, three, body);
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "4");
}

// ---- match -----------------------------------------------------------------

#[test]
fn a_match_takes_the_branch_of_its_constructor() {
    let region = Region::new();
    // The builtins are not set, so the scrutinee stays `successor(zero)` and the
    // branch is picked by the constructor itself.
    let mut p = Prelude::new(false);
    let one = p.unary(1);
    let zero_body = p.b.nat_lit(100);
    let pred = p.b.var(0);
    let term =
        p.b.match_on(one, p.nat, p.nat_ty, &[(p.zero, zero_body), (p.succ, pred)]);
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "zero");
}

#[test]
fn a_match_on_a_variable_is_stuck_and_keeps_its_branches() {
    let region = Region::new();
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
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    // The branches are not evaluated until a constructor arrives, and quoting
    // writes them all back out.
    assert_eq!(
        p.show(&mut cx, &value, QuoteMode::Folded),
        "function (n: Natural) { match n { zero => zero, successor(predecessor) => predecessor, }; }"
    );
}

#[test]
fn a_constructor_with_no_branch_takes_the_catch_all() {
    let region = Region::new();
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
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "7");
}

#[test]
fn a_match_on_a_tuple_binds_every_field() {
    let region = Region::new();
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
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "2");
}

#[test]
fn a_match_with_no_branch_for_the_constructor_and_no_catch_all_is_an_error() {
    let region = Region::new();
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
    let cx = p.b.take_cx(&region);
    assert_eq!(
        eval(&cx, &Env::empty(), term).err(),
        Some(CoreError::Malformed)
    );
}

#[test]
fn a_projection_of_a_number_is_a_term_that_cannot_be() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let three = p.b.nat_lit(3);
    let term = p.b.proj(three, 0, "first");
    let cx = p.b.take_cx(&region);
    assert_eq!(
        eval(&cx, &Env::empty(), term).err(),
        Some(CoreError::Malformed)
    );
}

// ---- projection ------------------------------------------------------------

#[test]
fn a_projection_of_a_tuple_is_that_field() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let first = p.b.binder(Mark::Many, "first", p.nat_ty);
    let second = p.b.binder(Mark::Many, "second", p.nat_ty);
    let ty = p.b.tuple_ty(&[first, second]);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let tuple = p.b.tuple(ty, &[one, two]);
    let term = p.b.proj(tuple, 1, "second");
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "2");
}

#[test]
fn a_projection_of_a_one_constructor_value_skips_the_parameters() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let head = p.b.ctor(p.pair_of);
    let a_ty = p.b.type_con(p.nat);
    let b_ty = p.b.type_con(p.nat);
    // pair(Natural, Natural, 1, 2).first is 1: the parameters come first and are no
    // field.
    let value = p.b.app(head, &[a_ty, b_ty, one, two]);
    let term = p.b.proj(value, 0, "first");
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "1");
}

#[test]
fn a_projection_of_a_variable_is_stuck() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let pair_ty = p.b.type_con(p.pair);
    let nat = p.b.type_con(p.nat);
    let applied = p.b.app(pair_ty, &[nat, nat]);
    let v = p.b.binder(Mark::Many, "v", applied);
    let base = p.b.var(0);
    let body = p.b.proj(base, 0, "first");
    let term = p.b.lam(&[v], body);
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(
        p.show(&mut cx, &value, QuoteMode::Folded),
        "function (v: Pair(Natural, Natural)) { v.first; }"
    );
}

// ---- globals and local functions -------------------------------------------

#[test]
fn a_recursive_global_computes_on_unary_numbers() {
    let region = Region::new();
    let mut p = Prelude::new(false);
    let two = p.unary(2);
    let three = p.unary(3);
    let term = p.call(p.add, &[two, three]);
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    // Folded, the call is still the call that was written.
    assert_eq!(
        p.show(&mut cx, &value, QuoteMode::Folded),
        "natural_sum(successor(successor(zero)), successor(successor(successor(zero))))"
    );
    assert_eq!(p.number(&cx, value), Some(big(5)));
}

#[test]
fn a_folded_quote_does_not_force_what_it_writes() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    // A global whose body mentions a variable that its own environment does
    // not hold: evaluating it is an error, and a folded quote never does.
    let body = p.b.var(0);
    let broken = p.b.define("broken", p.nat_ty, body);
    let term = p.b.global(broken);
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "broken");
    // Forcing it, or quoting it unfolded, does reach the body.
    assert_eq!(force(&cx, value).err(), Some(CoreError::BadId));
    assert_eq!(
        quote(&mut cx, Lvl(0), &value, QuoteMode::Unfolded).err(),
        Some(CoreError::BadId)
    );
}

#[test]
fn an_opaque_global_stays_rigid() {
    let region = Region::new();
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
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    let forced = ok(force(&cx, value));
    assert!(
        matches!(forced, Value::Rigid(Head::Global(..), _)),
        "{forced:?}"
    );
    // Its body is never reached, however hard a caller looks.
    assert_eq!(p.show(&mut cx, &forced, QuoteMode::Unfolded), "slow");
}

#[test]
fn a_transparent_fix_computes() {
    let region = Region::new();
    let mut p = Prelude::new(false);
    // double = function double(free n: Natural) -> Natural {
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
    let cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.number(&cx, value), Some(big(6)));
}

#[test]
fn an_unapplied_local_function_is_a_value() {
    let region = Region::new();
    // A local function that has no arguments yet has nothing to compute, so
    // forcing it gives it back. Calling it is what runs its body, because the
    // body stands under the binders and then the function.
    let mut p = Prelude::new(false);
    // next = function next(free n: Natural) -> Natural { succ(n); };
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let head = p.b.ctor(p.succ);
    let argument = p.b.var(1);
    let body = p.b.app(head, &[argument]);
    let term = p.b.fix("next", &[n], p.nat_ty, body, Unfold::Transparent);
    let cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    let forced = ok(force(&cx, value));
    assert!(matches!(forced, Value::Unfold(..)), "{forced:?}");

    let zero = Value::own_ctor(p.zero, region.run(Vec::new()));
    let called = ok(apply(&cx, forced, region.run([zero])));
    assert_eq!(p.number(&cx, called), Some(big(1)));
}

#[test]
fn a_local_function_of_no_parameter_waits_for_its_call() {
    let region = Region::new();
    // `function now() -> Natural { successor(zero); }` is a function (`lang.md` 2.3):
    // forcing it gives it back, and `now()` runs its body.
    let mut p = Prelude::new(false);
    let head = p.b.ctor(p.succ);
    let zero = p.b.ctor(p.zero);
    let body = p.b.app(head, &[zero]);
    let fix = p.b.fix("now", &[], p.nat_ty, body, Unfold::Transparent);
    let call = p.b.app(fix, &[]);
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), fix));
    let forced = ok(force(&cx, value));
    assert!(matches!(forced, Value::Unfold(..)), "{forced:?}");
    assert_eq!(p.number(&cx, value), None);
    assert_eq!(
        p.show(&mut cx, &forced, QuoteMode::Unfolded),
        "function now() -> Natural { successor(zero); }"
    );
    let called = ok(eval(&cx, &Env::empty(), call));
    assert_eq!(p.number(&cx, called), Some(big(1)));
    let applied = ok(apply(&cx, forced, region.run(Vec::new())));
    assert_eq!(p.number(&cx, applied), Some(big(1)));
}

#[test]
fn a_loop_of_no_state_is_its_call_already() {
    let region = Region::new();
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
    let cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), looped));
    assert_eq!(p.number(&cx, value), Some(big(1)));
    let called = ok(eval(&cx, &Env::empty(), call));
    assert_eq!(p.number(&cx, called), Some(big(1)));
}

#[test]
fn an_opaque_fix_stays_rigid() {
    let region = Region::new();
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
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    let forced = ok(force(&cx, value));
    assert!(
        matches!(forced, Value::Rigid(Head::Fix(..), _)),
        "{forced:?}"
    );
    assert_eq!(
        p.show(&mut cx, &forced, QuoteMode::Unfolded),
        "(function spin(n: Natural) -> Natural unbounded { spin(n); })(zero)"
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
        let region = Region::new();
        let cx = p.b.take_cx(&region);
        let value = eval(&cx, &Env::empty(), term);
        force(&cx, value.unwrap_or(Value::integer(IntegerType::U64, 0))).err()
    });
    assert_eq!(error, Some(CoreError::TooDeep));
}

// ---- local definitions and metavariables -----------------------------------

#[test]
fn force_sees_a_local_definition_until_it_is_popped() {
    let region = Region::new();
    let mut p = Prelude::new(false);
    let one = p.unary(1);
    let mut cx = p.b.take_cx(&region);
    let definition = ok(eval(&cx, &Env::empty(), one));
    // `n` is a variable of the context: nothing is known about it yet.
    let n = Value::var(Lvl(0));
    let before = ok(force(&cx, n));
    assert!(
        matches!(before, Value::Rigid(Head::Var(_), _)),
        "{before:?}"
    );

    // Entering the branch for `successor(k)` teaches that `n` is `successor(k)`.
    cx.push_def(Lvl(0), definition);
    let inside = ok(force(&cx, n));
    assert_eq!(
        p.show(&mut cx, &inside, QuoteMode::Folded),
        "successor(zero)"
    );

    // Leaving it forgets that again, and the value made before still forces.
    assert!(cx.pop_def());
    let after = ok(force(&cx, n));
    assert!(matches!(after, Value::Rigid(Head::Var(_), _)), "{after:?}");
}

#[test]
fn force_sees_through_a_solved_meta() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let body = p.b.var(0);
    let identity = p.b.lam(&[x], body);
    let mut cx = p.b.take_cx(&region);
    let solution = ok(eval(&cx, &Env::empty(), identity));
    let ty = Value::Sort(lus_term::ids::LevelId::new(0), SortClass::Any);
    let meta = cx.metas_mut().fresh(ty, MetaMode::Runtime, Origin::CHECKER);

    // `?m(3)` is stuck while nothing has solved `?m`.
    let value = Value::Flex(
        meta,
        Spine::one(Elim::App(region.run([Value::Nat(region.nat(big(3)))]))),
    );
    let stuck = ok(force(&cx, value));
    assert!(matches!(stuck, Value::Flex(..)), "{stuck:?}");
    assert_eq!(p.show(&mut cx, &stuck, QuoteMode::Folded), "?0(3)");

    // Once it is solved, forcing applies the solution to the spine.
    assert!(lus_core::meta::solve_with_value(&mut cx, meta, solution).is_ok());
    let forced = ok(force(&cx, value));
    assert_eq!(p.show(&mut cx, &forced, QuoteMode::Folded), "3");

    // Quoting writes the solution too, in either mode: `?0` never reaches a
    // term that something else will read.
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "3");
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Unfolded), "3");

    // A meta is solved once only.
    assert_eq!(
        lus_core::meta::solve_with_value(&mut cx, meta, Value::Nat(region.nat(big(4)))).err(),
        Some(CoreError::AlreadySolved)
    );
}

// ---- the binary rules for closed numbers -----------------------------------

/// How far the rules are checked against the unary computation.
const UP_TO: u64 = 20;

#[test]
fn the_zero_rule_gives_the_number_zero() {
    let region = Region::new();
    let mut binary = Prelude::new(true);
    let term = binary.b.ctor(binary.zero);
    let cx = binary.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert!(matches!(value, Value::Nat(_)), "{value:?}");
    assert_eq!(binary.number(&cx, value), Some(big(0)));

    // Without the builtin the same term is the constructor itself.
    let mut unary = Prelude::new(false);
    let term = unary.b.ctor(unary.zero);
    let cx = unary.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert!(matches!(value, Value::Ctor(..)), "{value:?}");
    assert_eq!(unary.number(&cx, value), Some(big(0)));
}

#[test]
fn the_succ_rule_agrees_with_the_unary_one() {
    let region = Region::new();
    let mut binary = Prelude::new(true);
    let mut terms = Vec::new();
    for number in 0..=UP_TO {
        let literal = binary.b.nat_lit(number);
        let head = binary.b.ctor(binary.succ);
        terms.push(binary.b.app(head, &[literal]));
    }
    let cx = binary.b.take_cx(&region);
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
    let cx = unary.b.take_cx(&region);
    for (number, term) in terms.into_iter().enumerate() {
        let value = ok(eval(&cx, &Env::empty(), term));
        assert_eq!(unary.number(&cx, value), Some(big(number as u64 + 1)));
    }
}

#[test]
fn the_match_rule_agrees_with_the_unary_one() {
    let region = Region::new();
    // `match n { zero => zero, successor(k) => k }` on every number up to the limit.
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
    let cx = binary.b.take_cx(&region);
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
    let cx = unary.b.take_cx(&region);
    for (number, term) in terms.into_iter().enumerate() {
        let value = ok(eval(&cx, &Env::empty(), term));
        let expected = big(number.saturating_sub(1) as u64);
        assert_eq!(unary.number(&cx, value), Some(expected), "at {number}");
    }
}

/// Runs a global of two arguments on every pair up to the limit, once on
/// closed numbers and once on `zero` and `successor`, and says the two agree with
/// `expected`.
fn two_arguments(pick: impl Fn(&Prelude) -> GlobalId, expected: impl Fn(u64, u64) -> u64) {
    let region = Region::new();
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
    let cx = binary.b.take_cx(&region);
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
    let cx = unary.b.take_cx(&region);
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
    let region = Region::new();
    let mut binary = Prelude::new(true);
    let mut terms = Vec::new();
    for number in 0..=UP_TO {
        let literal = binary.b.nat_lit(number);
        terms.push(binary.call(binary.half, &[literal]));
    }
    let cx = binary.b.take_cx(&region);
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
    let cx = unary.b.take_cx(&region);
    for (number, term) in terms.into_iter().enumerate() {
        let value = ok(eval(&cx, &Env::empty(), term));
        assert_eq!(unary.number(&cx, value), Some(big(number as u64 / 2)));
    }
}

#[test]
fn the_nat_of_u64_rule_reads_a_fixed_integer_as_a_number() {
    let region = Region::new();
    let mut binary = Prelude::new(true);
    let mut terms = Vec::new();
    for number in 0..=UP_TO {
        let literal = binary.b.u64_lit(number);
        terms.push(binary.b.nat_of(binary.nat_of, literal));
    }
    let biggest = binary.b.u64_lit(u64::MAX);
    let last = binary.b.nat_of(binary.nat_of, biggest);
    let cx = binary.b.take_cx(&region);
    for (number, term) in terms.into_iter().enumerate() {
        let value = ok(eval(&cx, &Env::empty(), term));
        assert_eq!(binary.number(&cx, value), Some(big(number as u64)));
    }
    let value = ok(eval(&cx, &Env::empty(), last));
    assert_eq!(binary.number(&cx, value), Some(big(u64::MAX)));

    // Without the builtin, `natural` is the axiom it was declared as and the call
    // is stuck.
    let mut unary = Prelude::new(false);
    let seven = unary.b.u64_lit(7);
    let term = unary.b.nat_of(unary.nat_of, seven);
    let mut cx = unary.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert!(
        matches!(value, Value::Rigid(Head::Global(..), _)),
        "{value:?}"
    );
    assert_eq!(
        unary.show(&mut cx, &value, QuoteMode::Folded),
        "natural(Bits64, 7)"
    );
}

#[test]
fn numbers_past_the_machine_word_compute_in_binary() {
    let region = Region::new();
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

    // `match 2^64 { zero => 0, successor(k) => k }` is one step, not 2^64 of them.
    let big_term = p.b.big_nat_lit(two_to_64.clone());
    let zero_body = p.b.nat_lit(0);
    let k = p.b.var(0);
    let taken = p.b.match_on(
        big_term,
        p.nat,
        p.nat_ty,
        &[(p.zero, zero_body), (p.succ, k)],
    );

    let mut cx = p.b.take_cx(&region);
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
    let region = Region::new();
    // `power_of_two` of the prelude calls itself twice at each step, so its body is
    // never run on a closed width: `power_of_two(64)` is the literal (`lang.md`
    // 2.11). On an open width it stays the call.
    let mut p = Prelude::new(true);
    let w = p.b.binder(Mark::Many, "w", p.nat_ty);
    let ty = p.b.pi(&[w], p.nat_ty);
    let pow2 = p.b.declare("pow2", ty);
    p.b.signature
        .builtins_mut()
        .set(Known::PreludePowerOfTwo, Found::Global(pow2));
    let width = p.b.nat_lit(64);
    let closed = p.call(pow2, &[width]);
    let one = p.b.nat_lit(1);
    let below = p.call(p.sub, &[closed, one]);
    let open = p.b.var(0);
    let stuck = p.call(pow2, &[open]);

    let mut cx = p.b.take_cx(&region);
    let show = |cx: &mut Cx, depth: u32, term: TermId| {
        let value = ok(eval(cx, &context(cx.region(), depth), term));
        let term = ok(quote(cx, Lvl(depth), &value, QuoteMode::Folded));
        lus_core::print::print_term(cx.store(), cx.signature(), &|_| "?".to_string(), term)
    };
    assert_eq!(show(&mut cx, 0, closed), "18446744073709551616");
    assert_eq!(show(&mut cx, 0, below), "18446744073709551615");
    let stuck = show(&mut cx, 1, stuck);
    assert_eq!(stuck, "?(#0)");
}

#[test]
fn bitwise_at_a_closed_width_over_an_open_operand_stays_the_call() {
    let region = Region::new();
    // `bitwise` is never computed where its numbers are not all closed
    // (`lang.md` 3.1). Reading the head of a call at the width of a machine
    // word over a variable keeps the call, and unfolds nothing. On closed
    // numbers it unfolds, and so it does at an open width, one step at a time.
    let mut p = Prelude::new(true);
    let binders = ["operation", "w", "a", "b"].map(|name| p.b.binder(Mark::Many, name, p.nat_ty));
    let ty = p.b.pi(&binders, p.nat_ty);
    let zero = p.b.nat_lit(0);
    let body = p.b.lam(&binders, zero);
    let bitwise = p.b.define("bitwise", ty, body);
    p.b.signature
        .builtins_mut()
        .set(Known::PreludeBitwise, Found::Global(bitwise));
    let call = |p: &mut Prelude, args: [Option<u64>; 4]| {
        let args = args.map(|arg| match arg {
            Some(n) => p.b.nat_lit(n),
            None => p.b.var(0),
        });
        p.call(bitwise, &args)
    };
    let open_operand = call(&mut p, [Some(0), Some(64), None, Some(5)]);
    let closed = call(&mut p, [Some(0), Some(64), Some(3), Some(5)]);
    let open_width = call(&mut p, [Some(0), None, Some(3), Some(5)]);

    let cx = p.b.take_cx(&region);
    let forced = |term: TermId| {
        let before = cx.forces();
        let value = ok(force(&cx, ok(eval(&cx, &context(&region, 1), term))));
        (value, cx.forces() - before)
    };
    let (kept, unfolded) = forced(open_operand);
    assert!(matches!(kept, Value::Unfold(..)), "{kept:?}");
    assert_eq!(unfolded, 0, "a call over an open operand was unfolded");
    let (value, _) = forced(closed);
    assert!(matches!(value, Value::Nat(_)), "{value:?}");
    let (value, _) = forced(open_width);
    assert!(matches!(value, Value::Nat(_)), "{value:?}");
}

#[test]
fn an_evaluation_past_the_calls_allowed_is_cut_short() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let left = p.b.nat_lit(3);
    let right = p.b.nat_lit(4);
    let sum = p.call(p.add, &[left, right]);
    let cx = p.b.take_cx(&region);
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
    let region = Region::new();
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

    let mut cx = p.b.take_cx(&region);
    // The first of these unfolds `pow2_64` once and then does one step of
    // arithmetic, and the others reuse the value every mention of the global
    // shares. Counting down in unary would be 2^64 steps, so the count is
    // what the test is about: the answer alone would not tell them apart.
    let cases = [
        (difference, "18446744073709551615", 1),
        (next, "18446744073709551617", 0),
        (halved, "9223372036854775808", 0),
    ];
    for (term, expected, unfolded) in cases {
        let before = cx.forces();
        let value = ok(eval(&cx, &Env::empty(), term));
        let forces = cx.forces().saturating_sub(before);
        assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), expected);
        assert_eq!(forces, unfolded, "{expected}");
    }
}

/// `same(n) = n`: a global whose call is glued, so reading one runs it.
fn define_same(p: &mut Prelude) -> GlobalId {
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let ty = p.b.pi(&[n], p.nat_ty);
    let body = p.b.var(0);
    let value = p.b.lam(&[n], body);
    p.b.define("same", ty, value)
}

#[test]
fn a_rule_on_a_call_fires_when_its_own_call_is_forced() {
    let region = Region::new();
    // Reading `same(3)` runs a call, so making `add(same(3), 4)` tries no
    // rule. Forcing it runs the rule, which reads `same(3)`, and not the
    // body of `add`.
    let mut p = Prelude::new(true);
    let same = define_same(&mut p);
    let three = p.b.nat_lit(3);
    let inner = p.call(same, &[three]);
    let four = p.b.nat_lit(4);
    let sum = p.call(p.add, &[inner, four]);
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), sum));
    assert_eq!(cx.forces(), 0);
    assert_eq!(
        p.show(&mut cx, &value, QuoteMode::Folded),
        "natural_sum(same(3), 4)"
    );
    let forced = ok(force(&cx, value));
    assert!(matches!(forced, Value::Nat(_)), "{forced:?}");
    assert_eq!(p.show(&mut cx, &forced, QuoteMode::Folded), "7");
    // The cell of the call and the cell of `same(3)`.
    assert_eq!(cx.forces(), 2);
}

#[test]
fn a_call_on_a_call_that_gives_no_number_is_made_unfolding_nothing() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let same = define_same(&mut p);
    let x = p.b.var(0);
    let inner = p.call(same, &[x]);
    let one = p.b.nat_lit(1);
    let sum = p.call(p.add, &[inner, one]);
    let cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &context(&region, 1), sum));
    assert!(matches!(value, Value::Unfold(..)), "{value:?}");
    assert_eq!(cx.forces(), 0, "`same(x)` was run to try the rule");
}

#[test]
fn a_call_on_a_variable_unfolds_as_any_global_does() {
    let region = Region::new();
    // The rule looks at the forced arguments, and what the spine keeps is the
    // arguments as they were written.
    let mut p = Prelude::new(true);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let argument = p.b.var(0);
    let one = p.b.nat_lit(1);
    let call = p.call(p.add, &[argument, one]);
    let term = p.b.lam(&[x], call);
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(
        p.show(&mut cx, &value, QuoteMode::Folded),
        "function (x: Natural) { natural_sum(x, 1); }"
    );
}

#[test]
fn a_builtin_that_is_not_set_fires_no_rule() {
    let region = Region::new();
    let mut p = Prelude::new(false);
    let three = p.b.nat_lit(3);
    let four = p.b.nat_lit(4);
    let term = p.call(p.add, &[three, four]);
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    // The call is glued, and nothing computed it: `natural_sum` is an ordinary
    // definition here.
    assert!(matches!(value, Value::Unfold(..)), "{value:?}");
    assert_eq!(
        p.show(&mut cx, &value, QuoteMode::Folded),
        "natural_sum(3, 4)"
    );

    // With the same term and the builtin set, the rule answers at once.
    let mut p = Prelude::new(true);
    let three = p.b.nat_lit(3);
    let four = p.b.nat_lit(4);
    let term = p.call(p.add, &[three, four]);
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert!(matches!(value, Value::Nat(_)), "{value:?}");
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "7");
}

// ---- what a cache rests on --------------------------------------------------

#[test]
fn a_glued_value_does_not_keep_what_a_local_definition_made_it() {
    let region = Region::new();
    // A cache is an inference rule. `g(n, m)` is built before
    // anything is known about `n` and `m`, forced inside a branch that says
    // they are 3 and 4, and forced again once that branch is left.
    let mut p = Prelude::new(true);
    // g = function (free a: Natural, free b: Natural) -> Natural { add(a, b); };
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
    let cx = p.b.take_cx(&region);
    let mut cx = cx;
    let value = ok(eval(&cx, &context(&region, 2), term));

    // Inside the branch: `n` is 3 and `m` is 4.
    cx.push_def(Lvl(0), Value::Nat(region.nat(big(3))));
    cx.push_def(Lvl(1), Value::Nat(region.nat(big(4))));
    assert_eq!(p.number(&cx, value), Some(big(7)));

    // Outside it the same value is stuck again: what it was computed with is
    // gone, so the work runs again.
    cx.truncate_defs(0);
    assert_eq!(p.number(&cx, value), None);
    let forced = ok(force(&cx, value));
    assert!(
        matches!(forced, Value::Rigid(Head::Var(_), _)),
        "{forced:?}"
    );

    // In another branch that says the same, it is 7 again.
    cx.push_def(Lvl(0), Value::Nat(region.nat(big(3))));
    cx.push_def(Lvl(1), Value::Nat(region.nat(big(4))));
    assert_eq!(p.number(&cx, value), Some(big(7)));
}

#[test]
fn a_cache_is_right_under_saved_definitions_that_come_back() {
    let region = Region::new();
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
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &context(&region, 2), term));

    // The first branch: `n` is 3 and `m` is 4. An equation is put aside here.
    cx.push_def(Lvl(0), Value::Nat(region.nat(big(3))));
    cx.push_def(Lvl(1), Value::Nat(region.nat(big(4))));
    assert_eq!(p.number(&cx, value), Some(big(7)));
    let first = cx.save_defs();
    assert_eq!(first.len(), 2);
    cx.truncate_defs(0);

    // Another branch, with as many definitions at the same places.
    cx.push_def(Lvl(0), Value::Nat(region.nat(big(10))));
    cx.push_def(Lvl(1), Value::Nat(region.nat(big(20))));
    assert_eq!(p.number(&cx, value), Some(big(30)));

    // The equation is tried again under its own definitions, and the branch
    // goes on under its own afterwards.
    let second_branch = cx.swap_defs(first);
    assert_eq!(p.number(&cx, value), Some(big(7)));
    let first = cx.swap_defs(second_branch);
    assert_eq!(first.len(), 2);
    assert_eq!(p.number(&cx, value), Some(big(30)));
    cx.truncate_defs(0);
    assert_eq!(p.number(&cx, value), None);
}

#[test]
fn saved_definitions_know_when_another_stack_only_adds_to_them() {
    let region = Region::new();
    let p = Prelude::new(true);
    let mut p = p;
    let mut cx = p.b.take_cx(&region);
    let none = cx.save_defs();
    cx.push_def(Lvl(0), Value::Nat(region.nat(big(3))));
    let outer = cx.save_defs();
    cx.push_def(Lvl(1), Value::Nat(region.nat(big(4))));
    let inner = cx.save_defs();
    assert!(none.is_prefix_of(&outer) && none.is_prefix_of(&inner));
    assert!(outer.is_prefix_of(&inner) && outer.is_prefix_of(&outer));
    assert!(!inner.is_prefix_of(&outer));
    // The same value pushed again, in another branch, is another definition.
    cx.truncate_defs(0);
    cx.push_def(Lvl(0), Value::Nat(region.nat(big(3))));
    let again = cx.save_defs();
    assert!(!outer.is_prefix_of(&again) && !again.is_prefix_of(&inner));
}

#[test]
fn a_unary_sum_of_four_thousand_is_quick() {
    // A clone of a value is one step. While a constructor held a
    // `ArrayList` of fields this took seconds and grew fourfold at every doubling.
    let (seconds, answer) = lus_testkit::with_big_stack(|| {
        let mut p = Prelude::new(false);
        let left = p.unary(4000);
        let right = p.unary(4000);
        let term = p.call(p.add, &[left, right]);
        let region = Region::new();
        let cx = p.b.take_cx(&region);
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
    let region = Region::new();
    let mut p = Prelude::new(false);
    let head = p.b.ctor(p.succ);
    let eleven = p.b.nat_lit(11);
    let twenty_two = p.b.nat_lit(22);
    // succ(11, 22): `successor` has one field, so there is no saying what the
    // second value is.
    let term = p.b.app(head, &[eleven, twenty_two]);
    let cx = p.b.take_cx(&region);
    assert_eq!(
        eval(&cx, &Env::empty(), term).err(),
        Some(CoreError::Malformed)
    );
}

#[test]
fn a_number_with_no_builtin_takes_the_catch_all() {
    let region = Region::new();
    // The branches are looked at before the builtins are asked for: a
    // catch-all takes every constructor, whatever they are.
    let mut p = Prelude::new(false);
    let three = p.b.nat_lit(3);
    let five = p.b.nat_lit(5);
    let term =
        p.b.match_full(three, Some(p.nat), "n", p.nat_ty, &[], Some(five));
    let mut cx = p.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), term));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "5");
}

#[test]
fn a_number_with_no_builtin_and_no_catch_all_is_a_term_that_cannot_be() {
    let region = Region::new();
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
    let cx = p.b.take_cx(&region);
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
    let region = Region::new();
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

    // The global `natural_sum` itself, which folded is the name and nothing else.
    let global = p.b.global(p.add);

    let mut cx = p.b.take_cx(&region);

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
        Some(lus_term::term::Term::Tuple(ty, _)) => ty,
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
    let region = Region::new();
    let mut p = Prelude::new(true);
    let term = p.b.global(p.add);
    let mut cx = p.b.take_cx(&region);
    let head = ok(eval(&cx, &Env::empty(), term));
    let value = ok(apply(
        &cx,
        head,
        region.run([
            Value::Nat(region.nat(big(3))),
            Value::Nat(region.nat(big(4))),
        ]),
    ));
    assert_eq!(p.show(&mut cx, &value, QuoteMode::Folded), "7");
}

#[test]
fn succ_of_a_sum_with_an_unknown_is_one_step_and_not_a_million() {
    let region = Region::new();
    // `natural_sum` recurses on its first argument, so the body of `natural_sum(1000000, x)`
    // is `successor(natural_sum(999999, x))`. `successor` does not run that call to see whether
    // it is a number, or it would run a million of them (`lang.md` 2.11).
    let mut binary = Prelude::new(true);
    let million = binary.b.nat_lit(1_000_000);
    let x = binary.b.var(0);
    let sum = binary.call(binary.add, &[million, x]);
    let head = binary.b.ctor(binary.succ);
    let term = binary.b.app(head, &[sum]);
    let cx = binary.b.take_cx(&region);
    let value = ok(eval(&cx, &context(&region, 1), term));
    let Value::Ctor(id, args, ..) = value else {
        panic!("successor of a stuck sum is the constructor: {value:?}");
    };
    assert_eq!(id, binary.succ);
    // Forcing the call is one unfolding too.
    let inner = ok(force(
        &cx,
        args.first()
            .copied()
            .unwrap_or(Value::integer(IntegerType::U64, 0)),
    ));
    assert!(
        matches!(&inner, Value::Ctor(id, _, ..) if *id == binary.succ),
        "{inner:?}"
    );
}

#[test]
fn succ_of_a_sum_of_numbers_is_a_number() {
    let region = Region::new();
    // The builtin rule gives `natural_sum(1000000, 1)` in binary, and `successor` of it is
    // a number, as is `successor` of `successor` of one.
    let mut binary = Prelude::new(true);
    let million = binary.b.nat_lit(1_000_000);
    let one = binary.b.nat_lit(1);
    let sum = binary.call(binary.add, &[million, one]);
    let head = binary.b.ctor(binary.succ);
    let once = binary.b.app(head, &[sum]);
    let head = binary.b.ctor(binary.succ);
    let twice = binary.b.app(head, &[once]);
    let cx = binary.b.take_cx(&region);
    let value = ok(eval(&cx, &Env::empty(), twice));
    assert!(
        matches!(&value, Value::Nat(n) if **n == big(1_000_003)),
        "{value:?}"
    );
}

// ---- the memory terms ------------------------------------------------------

/// The fixture moved into a context. Terms are built before this and read
/// after.
fn memory_cx<'r>(region: &'r Region, m: &mut Memory) -> Cx<'r> {
    m.b.take_cx(region)
}

/// The value of a term under `depth` variables, forced.
fn forced<'r>(cx: &Cx<'r>, depth: u32, term: TermId) -> Value<'r> {
    let value = ok(eval(cx, &context(cx.region(), depth), term));
    ok(force(cx, value))
}

#[test]
fn a_list_literal_is_the_list_of_the_prelude() {
    let region = Region::new();
    let mut m = Memory::new();
    let one = m.b.u64_lit(1);
    let two = m.b.u64_lit(2);
    let literal = m.b.list(m.u64_ty, &[one, two]);
    let cx = memory_cx(&region, &mut m);
    let value = forced(&cx, 0, literal);
    let Value::Ctor(first, outer, ..) = &value else {
        panic!("a list literal is no constructor");
    };
    assert_eq!(*first, m.cons);
    assert!(matches!(
        outer.get(1).and_then(Value::as_integer),
        Some((IntegerType::U64, 1))
    ));
    let Some(Value::Ctor(second, inner, ..)) = outer.get(2) else {
        panic!("the tail is no constructor");
    };
    assert_eq!(*second, m.cons);
    assert!(matches!(
        inner.get(1).and_then(Value::as_integer),
        Some((IntegerType::U64, 2))
    ));
    assert!(matches!(inner.get(2), Some(Value::Ctor(id, _, ..)) if *id == m.nil));
}

#[test]
fn a_repeat_literal_is_replicate() {
    let region = Region::new();
    let mut m = Memory::new();
    let nine = m.b.u64_lit(9);
    let three = m.b.nat_lit(3);
    let literal = m.b.repeat(m.u64_ty, nine, three);
    let cx = memory_cx(&region, &mut m);
    let value = forced(&cx, 0, literal);
    let Value::Rigid(Head::Global(id, ..), spine) = &value else {
        panic!("`replicate` is an external here, so its call stays");
    };
    assert_eq!(*id, m.replicate);
    let [Elim::App(args)] = spine.as_slice() else {
        panic!("one call of `replicate`");
    };
    assert!(matches!(args.get(1), Some(Value::Nat(count)) if **count == big(3)));
    assert!(matches!(
        args.get(2).and_then(Value::as_integer),
        Some((IntegerType::U64, 9))
    ));
}

/// `replicate` and `update` with bodies, as the prelude has them: a call of
/// either is glued, and the checker reads it as written. What the bodies
/// compute is never read.
fn writes_over_a_repeat(m: &mut Memory) -> (GlobalId, GlobalId) {
    let sort = m.b.sort();
    let t = m.b.implicit(Mark::Erased, "T", sort);
    let count = m.b.binder(Mark::Many, "count", m.nat_ty);
    let item_ty = m.b.var(1);
    let item = m.b.binder(Mark::Many, "item", item_ty);
    let list_head = m.b.type_con(m.list);
    let elem = m.b.var(2);
    let result = m.b.app(list_head, &[elem]);
    let ty = m.b.pi(&[t, count, item], result);
    let nil = m.b.ctor(m.nil);
    let body = m.b.lam(&[t, count, item], nil);
    let replicate = m.b.define("replicate_glued", ty, body);
    let sort = m.b.sort();
    let t = m.b.implicit(Mark::Erased, "T", sort);
    let list_head = m.b.type_con(m.list);
    let elem = m.b.var(0);
    let items_ty = m.b.app(list_head, &[elem]);
    let items = m.b.binder(Mark::Many, "items", items_ty);
    let index = m.b.binder(Mark::Many, "index", m.nat_ty);
    let item_ty = m.b.var(2);
    let item = m.b.binder(Mark::Many, "item", item_ty);
    let list_head = m.b.type_con(m.list);
    let elem = m.b.var(3);
    let result = m.b.app(list_head, &[elem]);
    let ty = m.b.pi(&[t, items, index, item], result);
    let given = m.b.var(2);
    let body = m.b.lam(&[t, items, index, item], given);
    let update = m.b.define("update_glued", ty, body);
    let builtins = m.b.signature.builtins_mut();
    builtins.set(Known::PreludeReplicate, Found::Global(replicate));
    builtins.set(Known::PreludeUpdate, Found::Global(update));
    (replicate, update)
}

#[test]
fn the_cells_of_writes_over_a_repeat_are_read_as_written() {
    let region = Region::new();
    let mut m = Memory::new();
    let (replicate, update) = writes_over_a_repeat(&mut m);
    let call = |m: &mut Memory, global: GlobalId, args: &[TermId]| {
        let head = m.b.global(global);
        m.b.app(head, args)
    };
    let u64_ty = m.u64_ty;
    let nine = m.b.u64_lit(9);
    let four = m.b.nat_lit(4);
    let repeat = call(&mut m, replicate, &[u64_ty, four, nine]);
    let (one, five) = (m.b.nat_lit(1), m.b.u64_lit(5));
    let first = call(&mut m, update, &[u64_ty, repeat, one, five]);
    let (three, six) = (m.b.nat_lit(3), m.b.u64_lit(6));
    let second = call(&mut m, update, &[u64_ty, first, three, six]);
    // A write at an index that is a variable is no cell anyone can read.
    let open = m.b.var(0);
    let at_open = call(&mut m, update, &[u64_ty, repeat, open, six]);
    let cx = memory_cx(&region, &mut m);
    let value = ok(eval(&cx, &Env::empty(), second));
    let Some(cells) = ok(lus_core::eval::cells_of(&cx, &value, 0)) else {
        panic!("two writes over a repeat of a closed count have cells");
    };
    assert_eq!(cells.count, big(4));
    assert!(matches!(
        cells.item.as_integer(),
        Some((IntegerType::U64, 9))
    ));
    let writes: Vec<_> = cells
        .writes
        .iter()
        .map(|(at, content)| (at.clone(), literal_bits(content)))
        .collect();
    assert_eq!(writes, vec![(big(3), Some(6)), (big(1), Some(5))]);
    let value = ok(eval(&cx, &Env::empty(), repeat));
    let cells = ok(lus_core::eval::cells_of(&cx, &value, 0));
    assert!(cells.is_some_and(|cells| cells.writes.is_empty() && cells.count == big(4)));
    let value = ok(eval(&cx, &context(&region, 1), at_open));
    assert!(ok(lus_core::eval::cells_of(&cx, &value, 0)).is_none());
}

/// The bits of an integer literal, or `None` for any other value.
fn literal_bits(value: &Value) -> Option<u64> {
    value.as_integer().map(|(_, bits)| bits)
}

#[test]
fn a_const_is_its_value_form() {
    let region = Region::new();
    let mut m = Memory::new();
    let written = m.b.u64_lit(2);
    let value_form = m.b.u64_lit(5);
    let term = m.b.const_of(written, value_form);
    let cx = memory_cx(&region, &mut m);
    assert!(matches!(
        forced(&cx, 0, term).as_integer(),
        Some((IntegerType::U64, 5))
    ));
}

/// `Buf = type (T: linear Type, n: Natural) { Buf(items: [T; n]) }`.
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
    let region = Region::new();
    let mut m = Memory::new();
    let buf = buf(&mut m);
    let head = m.b.type_con(buf);
    let three = m.b.nat_lit(3);
    let none = m.b.nat_lit(0);
    let full = m.b.app(head, &[m.heap_ty, three]);
    let empty = m.b.app(head, &[m.heap_ty, none]);
    let words = m.b.app(head, &[m.u64_ty, none]);
    let cx = memory_cx(&region, &mut m);
    let class = |ty| {
        let value = ok(eval(&cx, &Env::empty(), ty));
        ok(class_of(&cx, Locals::closed(), &value))
    };
    assert_eq!(class(full), Class4::One);
    // `[Heap; 0]` holds nothing, so it is `free`, and so is a `Buf` of it.
    assert_eq!(class(empty), Class4::Many);
    assert_eq!(class(words), Class4::Many);
    assert_eq!(
        ok(formula(&cx, buf)),
        ClassFormula::NonEmpty(1, Box::new(ClassFormula::Param(0)))
    );
}

// ---- the equations of the machine externs in evaluation --------------------

/// Each closed term forced, after the fixture moved into a context.
fn all_forced<'r>(region: &'r Region, fx: &mut machine::Fx, terms: &[TermId]) -> Vec<Value<'r>> {
    let cx = fx.p.b.take_cx(region);
    terms
        .iter()
        .map(|&term| ok(force(&cx, ok(eval(&cx, &Env::empty(), term)))))
        .collect()
}

/// The fixed integer a value is, if it is one.
fn word_of(value: &Value) -> Option<u64> {
    match value.as_integer() {
        Some((IntegerType::U64, number)) => Some(number),
        _ => None,
    }
}

/// The constructor at the head of a value, and its last argument: the field
/// of `.Yes`, `.No`, `.Ok` or `.Error`.
fn ctor_of<'r>(value: &Value<'r>) -> Option<(CtorId, Value<'r>)> {
    match value {
        Value::Ctor(id, args, ..) => Some((*id, *args.last()?)),
        _ => None,
    }
}

/// True when a value is a call of `global` that no rule computed, or a field
/// of one.
fn stuck_at(value: &Value, global: GlobalId) -> bool {
    matches!(value, Value::Rigid(Head::Global(id, ..), _) if *id == global)
}

#[test]
fn add_exact_computes_up_to_the_largest_word_and_no_further() {
    let region = Region::new();
    let mut fx = machine::Fx::new();
    let add = fx.add_exact;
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
    let equation = fx.p.b.proj(call, 1, "equal");
    terms.extend([over, equation]);
    let refl = fx.refl;
    let values = all_forced(&region, &mut fx, &terms);
    let words: Vec<Option<u64>> = values.iter().take(4).map(word_of).collect();
    assert_eq!(
        words,
        vec![Some(4096), Some(0), Some(u64::MAX), Some(u64::MAX)]
    );
    assert!(stuck_at(&values[4], add), "{:?}", values[4]);
    assert!(matches!(values[5], Value::Ctor(id, _, ..) if id == refl));
}

#[test]
fn sub_exact_computes_down_to_zero_and_no_further() {
    let region = Region::new();
    let mut fx = machine::Fx::new();
    let sub = fx.sub_exact;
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
    let values = all_forced(&region, &mut fx, &terms);
    let words: Vec<Option<u64>> = values.iter().take(4).map(word_of).collect();
    assert_eq!(words, vec![Some(7), Some(0), Some(0), Some(0)]);
    assert!(stuck_at(&values[4], sub));
    assert!(stuck_at(&values[5], sub));
}

#[test]
fn lt_decides_at_every_edge() {
    let region = Region::new();
    let mut fx = machine::Fx::new();
    let lt = fx.lt_op;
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
    let values = all_forced(&region, &mut fx, &terms);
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
fn eq_decides_and_an_equality_holds_by_refl() {
    let region = Region::new();
    let mut fx = machine::Fx::new();
    let eq = fx.eq_op;
    let cases = [(5, 5), (5, 6), (u64::MAX, u64::MAX), (0, u64::MAX)];
    let terms: Vec<TermId> = cases.iter().map(|&(a, b)| fx.call2(eq, a, b)).collect();
    let (yes, no, refl) = (fx.yes, fx.no, fx.refl);
    let values = all_forced(&region, &mut fx, &terms);
    let found: Vec<Option<(CtorId, bool)>> = values
        .iter()
        .map(|value| {
            ctor_of(value).map(|(id, proof)| {
                (
                    id,
                    matches!(proof, Value::Ctor(made, _, ..) if made == refl),
                )
            })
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
fn add_checked_is_ok_when_the_sum_fits_and_an_error_when_not() {
    let region = Region::new();
    let mut fx = machine::Fx::new();
    let checked = fx.add_checked;
    let cases = [(1, 2), (u64::MAX, 0), (u64::MAX, 1), (u64::MAX, u64::MAX)];
    let terms: Vec<TermId> = cases
        .iter()
        .map(|&(a, b)| fx.call2(checked, a, b))
        .collect();
    let (ok_ctor, error) = (fx.ok, fx.error);
    let values = all_forced(&region, &mut fx, &terms);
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
    let region = Region::new();
    // Under `x: u64`: `(x + 1).sum` and `x < x` stay calls.
    let mut fx = machine::Fx::new();
    let (add, lt) = (fx.add_exact, fx.lt_op);
    let (x, one, proof) = (fx.p.b.var(0), fx.lit(1), fx.proof());
    let sum = fx.call(add, x, one, &[proof]);
    let sum = fx.first(sum);
    let less = fx.call(lt, x, x, &[]);
    let cx = fx.p.b.take_cx(&region);
    let values: Vec<Value> = [sum, less]
        .iter()
        .map(|&term| ok(force(&cx, ok(eval(&cx, &context(&region, 1), term)))))
        .collect();
    assert!(stuck_at(&values[0], add));
    assert!(stuck_at(&values[1], lt));
}

#[test]
fn nat_of_the_value_of_an_equation_is_a_closed_number() {
    let region = Region::new();
    let mut fx = machine::Fx::new();
    let call = fx.call3(fx.add_exact, 4000, 96);
    let sum = fx.first(call);
    let number = fx.nat_of(sum);
    let values = all_forced(&region, &mut fx, &[number]);
    assert!(matches!(&values[0], Value::Nat(n) if **n == big(4096)));
}

// ---- the equations of the machine externs ---------------------------------

/// `fixed_integers.lus` as the checker knows it, apart from the prelude of the rest
/// of this file: `u64`, `natural`, the keys `Sign` and `Width`, the operations
/// `fixed_integer_sum`, `fixed_integer_difference`, `less` and `equal`, the checked form `checked_sum`,
/// and the decided holes of the proofs their equations give (`lang.md` 2.11,
/// 2.12 and 2.15).
mod machine {
    use lus_core::testing::Prelude;
    use lus_term::ids::{Class, CtorId, DecidedId, GlobalId, Mark, TermId, TypeConId};
    use lus_term::integer::Operation;
    use lus_term::library::{Found, Known};
    use lus_term::term::{Binder, SortClass, Term};

    /// `Natural` in binary with `natural_sum` and `truncated_difference`, and the pieces of `fixed_integers.lus`
    /// the equations read: `u64`, `natural`, `NaturalLess`, `Equal`, `Decision`, `Result`, `Sign`,
    /// `Width`, the five externs that compute, and the decided holes of the
    /// proofs their equations give on literals. The operands are of `u64`:
    /// the rules read the literals and never the type of an operand.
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
        pub sign: TypeConId,
        pub unsigned: CtorId,
        pub width: TypeConId,
        pub w64: CtorId,
        pub add_exact: GlobalId,
        pub sub_exact: GlobalId,
        pub lt_op: GlobalId,
        pub eq_op: GlobalId,
        pub add_checked: GlobalId,
    }

    impl Fx {
        pub fn new() -> Fx {
            let mut p = Prelude::new(true);
            let nat = p.nat_ty;
            let b = &mut p.b;

            // sub, known by name, computed on literals.
            let a = b.binder(Mark::Many, "a", nat);
            let n = b.binder(Mark::Many, "b", nat);
            let two = b.pi(&[a, n], nat);
            let sub = b.declare("sub", two);

            // `Sign`, `Width`, `FixedInteger`, `u64` and `natural` of `fixed_integers.lus`.
            let u64 = b.integers();
            let nat_of = b.nat_of_integers(nat);
            let builtins = *b.signature.builtins();
            let (Some(sign), Some(unsigned), Some(width), Some(w64)) = (
                builtins.type_con(Known::FixedIntegersSign),
                builtins.ctor(Known::FixedIntegersSignUnsigned),
                builtins.type_con(Known::FixedIntegersWidth),
                builtins.ctor(Known::FixedIntegersWidthBits64),
            ) else {
                unreachable!("the integers set their builtins");
            };

            // extern NaturalLess: function (m: Natural, n: Natural) -> ghost Type;
            // extern Not: function (P: Type) -> ghost Type; both are proofs, of
            // class `ghost`, as the prelude's are.
            let m = b.binder(Mark::Many, "m", nat);
            let n = b.binder(Mark::Many, "n", nat);
            let sort = b.sort_of(SortClass::Zero);
            let ty = b.pi(&[m, n], sort);
            let lt = b.declare("NaturalLess", ty);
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
            let eq = b.declare_type("Equal", &[t, left], &[right]);
            let left_in_refl = b.var(0);
            let refl = b.declare_ctor(eq, "refl", &[], &[left_in_refl]);

            // Dec = free type (P: ghost Type) { yes(ghost proof: P), no(ghost refutation: Not(P)) };
            let sort = b.sort_of(SortClass::Zero);
            let prop = b.erased("P", sort);
            let dec = b.declare_type_of("Decision", &[prop], &[], Some(Class::Many));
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
                sign,
                unsigned,
                width,
                w64,
                add_exact: GlobalId::new(0),
                sub_exact: GlobalId::new(0),
                lt_op: GlobalId::new(0),
                eq_op: GlobalId::new(0),
                add_checked: GlobalId::new(0),
            };
            let builtins = fx.p.b.signature.builtins_mut();
            builtins.set(Known::PreludeTruncatedDifference, Found::Global(sub));
            fx.declare_externs(result);
            let builtins = fx.p.b.signature.builtins_mut();
            builtins.set(Known::FixedIntegersNatural, Found::Global(nat_of));
            builtins.set(Known::PreludeEqual, Found::Type(eq));
            builtins.set(Operation::Add.known(), Found::Global(fx.add_exact));
            builtins.set(Operation::Sub.known(), Found::Global(fx.sub_exact));
            builtins.set(Operation::Lt.known(), Found::Global(fx.lt_op));
            builtins.set(Operation::Eq.known(), Found::Global(fx.eq_op));
            builtins.set(
                Known::FixedIntegersCheckedSum,
                Found::Global(fx.add_checked),
            );
            fx.declare_holes();
            fx
        }

        /// The decided holes of the equations, each of the goal
        /// `function (sign: Sign, width: Width, a: u64, b: u64) -> G`, as the
        /// elaborator makes them.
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
            let add_misses = self.hole(|fx| fx.on_two(lt, 0, 1));
            let equations = &mut self.p.b.signature.builtins_mut().equations_mut();
            equations.lt_yes = Some(lt_yes);
            equations.lt_no = Some(lt_no);
            equations.eq_no = Some(eq_no);
            equations.misses[0] = Some(add_misses);
        }

        /// A decided hole of the goal `function (sign: Sign, width: Width, a:
        /// u64, b: u64) -> goal`.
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
            let nat_of = self.nat_of;
            self.p.b.nat_of(nat_of, term)
        }

        fn eq_nat(&mut self, left: TermId, right: TermId) -> TermId {
            let head = self.p.b.type_con(self.eq);
            let nat = self.nat;
            self.p.b.app(head, &[nat, left, right])
        }

        /// `global(natural(a), natural(b))` of two variables.
        fn on_two(&mut self, global: GlobalId, a: u32, b: u32) -> TermId {
            let a = self.p.b.var(a);
            let a = self.nat_of(a);
            let b = self.p.b.var(b);
            let b = self.nat_of(b);
            let head = self.p.b.global(global);
            self.p.b.app(head, &[a, b])
        }

        /// `(value: u64, ghost equal: Equal(Natural, natural(value), sides))`.
        fn pair_type(&mut self, name: &str, sides: impl FnOnce(&mut Fx) -> TermId) -> TermId {
            let word = self.word();
            let value = self.p.b.binder(Mark::Many, name, word);
            let this = self.p.b.var(0);
            let left = self.nat_of(this);
            let right = sides(self);
            let equality = self.eq_nat(left, right);
            let eq = self.p.b.erased("equal", equality);
            self.p.b.tuple_ty(&[value, eq])
        }

        fn declare_externs(&mut self, result: TypeConId) {
            let builtins = *self.p.b.signature.builtins();
            let (Some(add), Some(sub)) = (
                builtins.global(Known::PreludeNaturalSum),
                builtins.global(Known::PreludeTruncatedDifference),
            ) else {
                return;
            };
            let lt = self.lt;

            let binders = self.integers_and_proof(lt);
            let ty = self.pair_type("sum", |fx| fx.on_two(add, 3, 2));
            let ty = self.p.b.pi(&binders, ty);
            self.add_exact = self.p.b.declare("fixed_integer_sum", ty);

            let binders = self.integers_and_proof(lt);
            let ty = self.pair_type("diff", |fx| fx.on_two(sub, 3, 2));
            let ty = self.p.b.pi(&binders, ty);
            self.sub_exact = self.p.b.declare("fixed_integer_difference", ty);

            let binders = self.integers();
            let fact = self.on_two(lt, 1, 0);
            let head = self.p.b.type_con(self.dec);
            let ty = self.p.b.app(head, &[fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.lt_op = self.p.b.declare("less", ty);

            let binders = self.integers();
            let word = self.word();
            let a = self.p.b.var(1);
            let b = self.p.b.var(0);
            let head = self.p.b.type_con(self.eq);
            let fact = self.p.b.app(head, &[word, a, b]);
            let head = self.p.b.type_con(self.dec);
            let ty = self.p.b.app(head, &[fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.eq_op = self.p.b.declare("equal", ty);

            let binders = self.integers();
            let pair = self.pair_type("sum", |fx| fx.on_two(add, 2, 1));
            let fact = self.on_two(lt, 1, 0);
            let head = self.p.b.type_con(result);
            let ty = self.p.b.app(head, &[pair, fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.add_checked = self.p.b.declare("add_checked", ty);
        }

        /// `(ghost sign: Sign, ghost width: Width, a: u64, b: u64)`: the keys are
        /// erased, and read all the same (`lang.md` 2.11).
        fn integers(&mut self) -> Vec<Binder> {
            let sign_ty = self.p.b.type_con(self.sign);
            let sign = self.p.b.erased("sign", sign_ty);
            let width_ty = self.p.b.type_con(self.width);
            let width = self.p.b.erased("width", width_ty);
            let word = self.word();
            let a = self.p.b.binder(Mark::Many, "a", word);
            let word = self.word();
            let b = self.p.b.binder(Mark::Many, "b", word);
            vec![sign, width, a, b]
        }

        /// `(ghost sign: Sign, ghost width: Width, a: u64, b: u64, ghost fact:
        /// NaturalLess(natural(a), natural(b)))`.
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

        /// `global(.Unsigned, .Bits64, a, b)`, and the proofs after them.
        pub fn call(
            &mut self,
            global: GlobalId,
            a: TermId,
            b: TermId,
            proofs: &[TermId],
        ) -> TermId {
            let sign = self.p.b.ctor(self.unsigned);
            let width = self.p.b.ctor(self.w64);
            let mut args = vec![sign, width, a, b];
            args.extend_from_slice(proofs);
            let head = self.p.b.global(global);
            self.p.b.app(head, &args)
        }

        /// `global(.Unsigned, .Bits64, a, b, proof)` on two literals.
        pub fn call3(&mut self, global: GlobalId, a: u64, b: u64) -> TermId {
            let (a, b) = (self.lit(a), self.lit(b));
            let proof = self.proof();
            self.call(global, a, b, &[proof])
        }

        /// `global(.Unsigned, .Bits64, a, b)` on two literals.
        pub fn call2(&mut self, global: GlobalId, a: u64, b: u64) -> TermId {
            let (a, b) = (self.lit(a), self.lit(b));
            self.call(global, a, b, &[])
        }

        /// The first field of a term: the value of a pair an equation gives.
        pub fn first(&mut self, term: TermId) -> TermId {
            self.p.b.proj(term, 0, "value")
        }
    }
}
