//! Evaluation, conversion and typing of the kernel on core terms written by
//! hand. Each rule of typing has a term it accepts and one it refuses.

use lus_core::testing::{Arm, Builder, Prelude};
use lus_kernel::conv::conv;
use lus_kernel::eval::{self, eval, whnf};
use lus_kernel::typing::{
    Context, Local, check, check_ctor, check_global, check_type_con, type_of,
};
use lus_kernel::value::{Elim, Env, Value, ValueKind};
use lus_kernel::{Kernel, Refusal, Why};
use lus_term::check::CheckInfo;
use lus_term::ids::{Class, GlobalId, Lvl, Mark, Origin, TermId};
use lus_term::integer::IntegerType;
use lus_term::library::{Found, Known};
use lus_term::signature::GlobalKind;
use lus_term::term::{FixKind, PiClass, SortClass, Term, Unfold, Written};
use num_bigint::BigUint;

// ---- helpers -------------------------------------------------------------------

/// The prelude of the tests, with `Natural` known in binary, and `truncated_difference`, `half`
/// and `u64` known by name as well.
struct Fixture {
    p: Prelude,
    sub: GlobalId,
    half: GlobalId,
    machine: GlobalId,
}

impl Fixture {
    fn new() -> Fixture {
        let mut p = Prelude::new(true);
        let nat = p.nat_ty;
        let a = p.b.binder(Mark::Many, "a", nat);
        let b = p.b.binder(Mark::Many, "b", nat);
        let two = p.b.pi(&[a, b], nat);
        let sub = p.b.declare("sub", two);
        let n = p.b.binder(Mark::Many, "n", nat);
        let one = p.b.pi(&[n], nat);
        let half = p.b.declare("half", one);
        // u64 = FixedInteger(.Unsigned, .Bits64), as `fixed_integers.lus` has it.
        let machine = p.b.integers();
        let builtins = p.b.signature.builtins_mut();
        builtins.set(Known::PreludeTruncatedDifference, Found::Global(sub));
        builtins.set(Known::PreludeHalf, Found::Global(half));
        Fixture {
            p,
            sub,
            half,
            machine,
        }
    }

    fn b(&mut self) -> &mut Builder {
        &mut self.p.b
    }

    fn nat(&self) -> TermId {
        self.p.nat_ty
    }

    /// `u64`, the runtime data of a record in memory: a `Natural` is of class
    /// `ghost` and occupies no cell (`lang.md` 2.10).
    fn word(&mut self) -> TermId {
        let machine = self.machine;
        self.b().global(machine)
    }

    /// `Pair(Natural, Natural)`.
    fn pair_of_nats(&mut self) -> TermId {
        let (pair, nat) = (self.p.pair, self.p.nat_ty);
        let head = self.b().type_con(pair);
        self.b().app(head, &[nat, nat])
    }

    /// `pair(first, second)` of two numbers.
    fn pair_value(&mut self, first: u64, second: u64) -> TermId {
        let (pair_of, nat) = (self.p.pair_of, self.p.nat_ty);
        let head = self.b().ctor(pair_of);
        let first = self.b().nat_lit(first);
        let second = self.b().nat_lit(second);
        self.b().app(head, &[nat, nat, first, second])
    }
}

fn kernel<'a>(b: &'a Builder, info: &'a CheckInfo) -> Kernel<'a> {
    Kernel::new(&b.store, &b.signature, info)
}

/// The weak head normal form of a closed term.
fn normal(kernel: &mut Kernel, term: TermId) -> Result<Value, Refusal> {
    let value = eval(kernel, &Env::new(), term)?;
    whnf(kernel, &value)
}

/// The number a value is, when it is a `Natural` literal.
fn number(value: &Value) -> Option<u64> {
    match value.kind() {
        ValueKind::Nat(n) => u64::try_from(n).ok(),
        _ => None,
    }
}

fn why<T: std::fmt::Debug>(result: Result<T, Refusal>) -> Option<Why> {
    result.err().map(|refusal| refusal.why)
}

/// True when two closed terms are convertible.
fn convertible(kernel: &mut Kernel, one: TermId, other: TermId) -> bool {
    let left = eval(kernel, &Env::new(), one);
    let right = eval(kernel, &Env::new(), other);
    match (left, right) {
        (Ok(left), Ok(right)) => conv(kernel, Lvl(0), &left, &right) == Ok(true),
        _ => false,
    }
}

/// True when the type of a closed term converts with the closed type `ty`.
fn has_type(kernel: &mut Kernel, term: TermId, ty: TermId) -> bool {
    let expected = match eval(kernel, &Env::new(), ty) {
        Ok(value) => value,
        Err(_) => return false,
    };
    check(kernel, &Context::new(), term, &expected).is_ok()
}

// ---- evaluation ----------------------------------------------------------------

#[test]
fn a_function_called_substitutes_its_argument() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let x = f.b().binder(Mark::Many, "x", nat);
    let var = f.b().var(0);
    let body = f.p.successor(var);
    let lam = f.b().lam(&[x], body);
    let two = f.b().nat_lit(2);
    let call = f.b().app(lam, &[two]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(normal(&mut k, call).ok().as_ref().and_then(number), Some(3));
}

#[test]
fn a_let_puts_its_value_in_the_body() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let two = f.b().nat_lit(2);
    let var = f.b().var(0);
    let body = f.p.successor(var);
    let term = f.b().let_in("x", nat, two, body);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(normal(&mut k, term).ok().as_ref().and_then(number), Some(3));
}

#[test]
fn a_projection_of_a_tuple_picks_the_field() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let a = f.b().binder(Mark::Many, "a", nat);
    let b = f.b().binder(Mark::Many, "b", nat);
    let ty = f.b().tuple_ty(&[a, b]);
    let one = f.b().nat_lit(1);
    let two = f.b().nat_lit(2);
    let tuple = f.b().tuple(ty, &[one, two]);
    let second = f.b().proj(tuple, 1, "b");
    let first = f.b().proj(tuple, 0, "a");
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(
        normal(&mut k, second).ok().as_ref().and_then(number),
        Some(2)
    );
    assert_eq!(
        normal(&mut k, first).ok().as_ref().and_then(number),
        Some(1)
    );
}

#[test]
fn a_projection_of_a_record_picks_the_field_after_the_parameters() {
    let mut f = Fixture::new();
    let value = f.pair_value(4, 5);
    let second = f.b().proj(value, 1, "second");
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(
        normal(&mut k, second).ok().as_ref().and_then(number),
        Some(5)
    );
}

#[test]
fn a_match_on_a_constructor_takes_its_branch_with_the_fields() {
    let mut f = Fixture::new();
    let (pair, pair_of, nat) = (f.p.pair, f.p.pair_of, f.nat());
    let value = f.pair_value(1, 2);
    // Under the fields [first, second], `second` is index 0.
    let second = f.b().var(0);
    let term = f.b().match_on(value, pair, nat, &[(pair_of, second)]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(normal(&mut k, term).ok().as_ref().and_then(number), Some(2));
}

#[test]
fn a_match_on_a_literal_sees_zero_and_succ() {
    let mut f = Fixture::new();
    let (nat_con, zero, succ, nat) = (f.p.nat, f.p.zero, f.p.succ, f.nat());
    let three = f.b().nat_lit(3);
    let zero_body = f.b().nat_lit(100);
    let pred = f.b().var(0);
    let term = f
        .b()
        .match_on(three, nat_con, nat, &[(zero, zero_body), (succ, pred)]);
    let nothing = f.b().nat_lit(0);
    let zero_body = f.b().nat_lit(100);
    let pred = f.b().var(0);
    let on_zero = f
        .b()
        .match_on(nothing, nat_con, nat, &[(zero, zero_body), (succ, pred)]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(normal(&mut k, term).ok().as_ref().and_then(number), Some(2));
    assert_eq!(
        normal(&mut k, on_zero).ok().as_ref().and_then(number),
        Some(100)
    );
}

#[test]
fn a_match_with_no_branch_for_its_constructor_is_refused() {
    let mut f = Fixture::new();
    let (nat_con, succ, nat) = (f.p.nat, f.p.succ, f.nat());
    let zero = f.b().nat_lit(0);
    let pred = f.b().var(0);
    let term = f.b().match_on(zero, nat_con, nat, &[(succ, pred)]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(why(normal(&mut k, term)), Some(Why::NoBranch));
}

#[test]
fn a_catch_all_takes_the_constructors_with_no_branch() {
    let mut f = Fixture::new();
    let (nat_con, nat) = (f.p.nat, f.nat());
    let scrutinee = f.b().nat_lit(7);
    let default = f.b().nat_lit(1);
    let term = f
        .b()
        .match_full(scrutinee, Some(nat_con), "n", nat, &[], Some(default));
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(normal(&mut k, term).ok().as_ref().and_then(number), Some(1));
}

#[test]
fn succ_of_a_literal_is_the_next_literal() {
    let mut f = Fixture::new();
    let two = f.b().nat_lit(2);
    let term = f.p.successor(two);
    let unary = f.p.unary(4);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(normal(&mut k, term).ok().as_ref().and_then(number), Some(3));
    assert_eq!(
        normal(&mut k, unary).ok().as_ref().and_then(number),
        Some(4)
    );
}

#[test]
fn add_sub_and_half_of_literals_compute_in_binary() {
    let mut f = Fixture::new();
    let (add, sub, half) = (f.p.add, f.sub, f.half);
    let (two, three) = (f.b().nat_lit(2), f.b().nat_lit(3));
    let sum = f.p.call(add, &[two, three]);
    let (two, five) = (f.b().nat_lit(2), f.b().nat_lit(5));
    let truncated = f.p.call(sub, &[two, five]);
    let (nine, four) = (f.b().nat_lit(9), f.b().nat_lit(4));
    let difference = f.p.call(sub, &[nine, four]);
    let seven = f.b().nat_lit(7);
    let halved = f.p.call(half, &[seven]);
    let huge = f.b().big_nat_lit(num_bigint::BigUint::from(1u32) << 64u32);
    let one = f.b().nat_lit(1);
    let below = f.p.call(sub, &[huge, one]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(normal(&mut k, sum).ok().as_ref().and_then(number), Some(5));
    assert_eq!(
        normal(&mut k, truncated).ok().as_ref().and_then(number),
        Some(0)
    );
    assert_eq!(
        normal(&mut k, difference).ok().as_ref().and_then(number),
        Some(5)
    );
    assert_eq!(
        normal(&mut k, halved).ok().as_ref().and_then(number),
        Some(3)
    );
    // One step, not 2^64 of them.
    assert_eq!(
        normal(&mut k, below).ok().as_ref().and_then(number),
        Some(u64::MAX)
    );
}

#[test]
fn add_of_a_literal_and_a_variable_unfolds_in_unary() {
    let mut f = Fixture::new();
    let add = f.p.add;
    let two = f.b().nat_lit(2);
    let x = f.b().var(0);
    let call = f.p.call(add, &[two, x]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let env = Env::new().push(Value::var(Lvl(0)));
    let value = eval(&mut k, &env, call).and_then(|value| whnf(&mut k, &value));
    // add(2, x) is succ(add(1, x)): a constructor with a call inside.
    assert!(matches!(
        value.map(|v| v.kind().to_owned_shape()),
        Ok(Shape::Ctor)
    ));
}

/// The shape of a value, for tests that need only its head.
#[derive(Debug, PartialEq)]
enum Shape {
    Ctor,
    Fix,
    Other,
}

trait ShapeOf {
    fn to_owned_shape(&self) -> Shape;
}

impl ShapeOf for ValueKind {
    fn to_owned_shape(&self) -> Shape {
        match self {
            ValueKind::Ctor(..) => Shape::Ctor,
            ValueKind::Fix(..) => Shape::Fix,
            _ => Shape::Other,
        }
    }
}

#[test]
fn a_transparent_global_unfolds() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let two = f.b().nat_lit(2);
    let global = f.b().define("two", nat, two);
    let term = f.b().global(global);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let first = normal(&mut k, term);
    assert_eq!(first.as_ref().ok().and_then(number), Some(2));
    // The body was computed once for this global and is kept: the second
    // mention gives the same value, not an equal one.
    let second = normal(&mut k, term);
    assert!(matches!((&first, &second), (Ok(one), Ok(two)) if one.same(two)));
}

#[test]
fn an_opaque_global_is_stuck() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let two = f.b().nat_lit(2);
    let global = f
        .b()
        .declare_global("two", nat, Some(two), Unfold::Opaque, GlobalKind::Def);
    let term = f.b().global(global);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let value = normal(&mut k, term);
    assert!(matches!(
        value.as_ref().map(Value::kind),
        Ok(ValueKind::Global(id, ..)) if *id == global
    ));
}

/// `f(x) = f(x)` as a local function, applied to `linear`.
fn spin(f: &mut Fixture, unfold: Unfold) -> TermId {
    let nat = f.nat();
    let x = f.b().binder(Mark::Many, "x", nat);
    // The body stands under [x, spin]: `spin` is 0, `x` is 1.
    let itself = f.b().var(0);
    let arg = f.b().var(1);
    let body = f.b().app(itself, &[arg]);
    let fix = f
        .b()
        .fix_of_kind("spin", FixKind::Loop, &[x], nat, body, unfold);
    let one = f.b().nat_lit(1);
    f.b().app(fix, &[one])
}

#[test]
fn an_opaque_fix_is_stuck() {
    let mut f = Fixture::new();
    let term = spin(&mut f, Unfold::Opaque);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let value = normal(&mut k, term);
    assert_eq!(
        value.map(|v| v.kind().to_owned_shape()).ok(),
        Some(Shape::Fix)
    );
}

#[test]
fn a_fix_of_no_binder_is_its_result() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let three = f.b().nat_lit(3);
    let fix = f
        .b()
        .fix_of_kind("once", FixKind::Loop, &[], nat, three, Unfold::Transparent);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(normal(&mut k, fix).ok().as_ref().and_then(number), Some(3));
}

#[test]
fn unfolding_past_the_limit_is_refused() {
    let mut f = Fixture::new();
    let term = spin(&mut f, Unfold::Transparent);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(why(normal(&mut k, term)), Some(Why::Limit));
}

#[test]
fn a_term_nested_past_the_depth_limit_is_refused() {
    let mut f = Fixture::new();
    let mut term = f.b().nat_lit(0);
    for _ in 0..(eval::MAX_DEPTH + 10) {
        term = f.p.successor(term);
    }
    let info = CheckInfo::default();
    let refused = lus_testkit::with_big_stack(|| {
        let mut k = kernel(&f.p.b, &info);
        why(eval(&mut k, &Env::new(), term))
    });
    assert_eq!(refused, Some(Why::Limit));
}

// ---- conversion ----------------------------------------------------------------

#[test]
fn a_function_is_its_own_eta_expansion() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let x = f.b().binder(Mark::Many, "x", nat);
    let ty = f.b().pi(&[x], nat);
    let fun = f.b().declare("fun", ty);
    let head = f.b().global(fun);
    let var = f.b().var(0);
    let body = f.b().app(head, &[var]);
    let x = f.b().binder(Mark::Many, "x", nat);
    let expanded = f.b().lam(&[x], body);
    let bare = f.b().global(fun);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, expanded, bare));
    assert!(convertible(&mut k, bare, expanded));
}

/// A value of a tuple type is the tuple of its fields (`lang.md` 1.5), so
/// `(p.0, p.1)` is `p`, and `(p.1, p.0)` is not.
#[test]
fn a_tuple_is_its_own_eta_expansion() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let a = f.b().binder(Mark::Many, "a", nat);
    let b = f.b().binder(Mark::Many, "b", nat);
    let ty = f.b().tuple_ty(&[a, b]);
    let var = f.b().var(0);
    let first = f.b().proj(var, 0, "a");
    let second = f.b().proj(var, 1, "b");
    let expanded = f.b().tuple(ty, &[first, second]);
    let var = f.b().var(0);
    let swapped = f.b().tuple(ty, &[second, first]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let env = Env::new().push(Value::var(Lvl(0)));
    let (Ok(expanded), Ok(var), Ok(swapped)) = (
        eval(&mut k, &env, expanded),
        eval(&mut k, &env, var),
        eval(&mut k, &env, swapped),
    ) else {
        panic!("the terms evaluate");
    };
    assert_eq!(conv(&mut k, Lvl(1), &expanded, &var), Ok(true));
    assert_eq!(conv(&mut k, Lvl(1), &var, &expanded), Ok(true));
    assert_eq!(conv(&mut k, Lvl(1), &swapped, &var), Ok(false));
    assert_eq!(conv(&mut k, Lvl(1), &var, &swapped), Ok(false));
    // A tuple is still equal to a tuple of the same fields.
    assert_eq!(conv(&mut k, Lvl(1), &expanded, &expanded.clone()), Ok(true));
}

/// A value of a `type` of one constructor that refines no index is that
/// constructor applied to its fields (`lang.md` 1.5), so `pair(p.0, p.1)` is
/// `p`; `pair(p.1, p.0)` is not.
#[test]
fn a_record_is_its_own_eta_expansion() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let pair = f.p.pair_of;
    let var = f.b().var(0);
    let first = f.b().proj(var, 0, "first");
    let second = f.b().proj(var, 1, "second");
    let head = f.b().ctor(pair);
    let expanded = f.b().app(head, &[nat, nat, first, second]);
    let head = f.b().ctor(pair);
    let swapped = f.b().app(head, &[nat, nat, second, first]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let env = Env::new().push(Value::var(Lvl(0)));
    let (Ok(expanded), Ok(var), Ok(swapped)) = (
        eval(&mut k, &env, expanded),
        eval(&mut k, &env, var),
        eval(&mut k, &env, swapped),
    ) else {
        panic!("the terms evaluate");
    };
    assert_eq!(conv(&mut k, Lvl(1), &expanded, &var), Ok(true));
    assert_eq!(conv(&mut k, Lvl(1), &var, &expanded), Ok(true));
    assert_eq!(conv(&mut k, Lvl(1), &swapped, &var), Ok(false));
}

/// Cast-Reflexivity (`lang.md` 1.5): a `cast` between two types that convert is
/// its value, on either side of a comparison and under what waits on it;
/// one between two types that do not is not. Two casts that stay are one
/// where their types and values are.
#[test]
fn a_cast_between_types_that_convert_is_its_value() {
    let f = Fixture::new();
    let nat = f.nat();
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let nat = match eval(&mut k, &Env::new(), nat) {
        Ok(nat) => nat,
        Err(refusal) => panic!("Natural evaluates: {refusal:?}"),
    };
    let two = Value::new(ValueKind::Nat(BigUint::from(2u32)));
    let three = Value::new(ValueKind::Nat(BigUint::from(3u32)));
    let x = Value::var(Lvl(0));
    let cast = |from: &Value, to: &Value, value: &Value| {
        Value::new(ValueKind::cast(
            from.clone(),
            to.clone(),
            value.clone(),
            Default::default(),
        ))
    };
    let same = cast(&nat, &nat, &two);
    assert_eq!(conv(&mut k, Lvl(1), &same, &two), Ok(true));
    assert_eq!(conv(&mut k, Lvl(1), &three, &same), Ok(false));
    // A cast to a type that does not convert stays, and is not its value.
    let elsewhere = Value::new(ValueKind::Integer(lus_term::integer::IntegerType::U64, 0));
    let other = cast(&nat, &elsewhere, &x);
    assert_eq!(conv(&mut k, Lvl(1), &other, &x), Ok(false));
    assert_eq!(conv(&mut k, Lvl(1), &other, &other.clone()), Ok(true));
    let again = cast(&nat, &elsewhere, &x);
    assert_eq!(conv(&mut k, Lvl(1), &other, &again), Ok(true));
    // `whnf` drops a cast whose types convert.
    let dropped = whnf(&mut k, &same);
    assert!(matches!(
        dropped.as_ref().map(|value| value.kind()),
        Ok(ValueKind::Nat(_))
    ));
}

/// A cast between two function types that do not convert is the function
/// that casts its argument back and its result forward; a cast of a
/// constructor between two applications of its type is that constructor
/// with its fields cast (`lang.md` 1.5).
#[test]
fn a_cast_computes_on_the_structure_of_its_types() {
    let mut f = Fixture::new();
    let nat = f.nat();
    // Under [A, B]: `function (x: Natural) -> A` and `function (x: Natural) -> B`.
    let x = f.b().binder(Mark::Many, "x", nat);
    let a = f.b().var(2);
    let from = f.b().pi(&[x], a);
    let x = f.b().binder(Mark::Many, "x", nat);
    let b = f.b().var(1);
    let to = f.b().pi(&[x], b);
    // `Pair(Natural, A)` and `Pair(Natural, B)`, and `pair(Natural, A, 1, a)` with `a`
    // the third variable.
    let (pair, pair_of) = (f.p.pair, f.p.pair_of);
    let head = f.b().type_con(pair);
    let a = f.b().var(2);
    let pair_from = f.b().app(head, &[nat, a]);
    let head = f.b().type_con(pair);
    let b = f.b().var(1);
    let pair_to = f.b().app(head, &[nat, b]);
    let head = f.b().ctor(pair_of);
    let (a, one, value) = (f.b().var(2), f.b().nat_lit(1), f.b().var(0));
    let made = f.b().app(head, &[nat, a, one, value]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let env = Env::new()
        .push(Value::var(Lvl(0)))
        .push(Value::var(Lvl(1)))
        .push(Value::var(Lvl(2)));
    let mut read = |term| match eval(&mut k, &env, term) {
        Ok(value) => value,
        Err(refusal) => panic!("the term evaluates: {refusal:?}"),
    };
    let (from, to, pair_from, pair_to, made) = (
        read(from),
        read(to),
        read(pair_from),
        read(pair_to),
        read(made),
    );
    let function = Value::var(Lvl(2));
    let cast = |from: &Value, to: &Value, value: &Value| {
        Value::new(ValueKind::cast(
            from.clone(),
            to.clone(),
            value.clone(),
            Default::default(),
        ))
    };
    let cast_function = cast(&from, &to, &function);
    assert!(matches!(
        whnf(&mut k, &cast_function).map(|value| matches!(value.kind(), ValueKind::Lam(..))),
        Ok(true)
    ));
    let cast_pair = cast(&pair_from, &pair_to, &made);
    let Ok(normal) = whnf(&mut k, &cast_pair) else {
        panic!("the cast computes");
    };
    let ValueKind::Ctor(ctor, args, ..) = normal.kind() else {
        panic!("a cast of a constructor is that constructor");
    };
    assert_eq!(*ctor, f.p.pair_of);
    assert_eq!(args.len(), 4);
    // The second parameter is now `B`, and the first field, cast from `Natural`
    // to `Natural`, is the number it was.
    assert_eq!(
        conv(&mut k, Lvl(3), &args[1], &Value::var(Lvl(1))),
        Ok(true)
    );
    let one = Value::new(ValueKind::Nat(BigUint::from(1u32)));
    assert_eq!(conv(&mut k, Lvl(3), &args[2], &one), Ok(true));
}

#[test]
fn a_literal_converts_with_its_succ_chain() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let three = f.b().nat_lit(3);
    let unary = f.p.unary(3);
    let four = f.b().nat_lit(4);
    let two = f.b().nat_lit(2);
    let global = f.b().define("two", nat, two);
    let head = f.b().global(global);
    // succ(two) with `two` a global: the literal is peeled, then `two`
    // unfolds.
    let wrapped = f.p.successor(head);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, three, unary));
    assert!(convertible(&mut k, three, wrapped));
    assert!(convertible(&mut k, wrapped, three));
    assert!(!convertible(&mut k, four, wrapped));
}

#[test]
fn two_decided_holes_with_convertible_goals_are_one() {
    let mut f = Fixture::new();
    let goal = f.pair_of_nats();
    let same_goal = f.pair_of_nats();
    let nat = f.nat();
    let one = f.b().decided(goal);
    let other = f.b().decided(same_goal);
    let different = f.b().decided(nat);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, one, other));
    assert!(!convertible(&mut k, one, different));
}

#[test]
fn a_stuck_match_converts_with_itself_and_not_with_another() {
    let mut f = Fixture::new();
    let (nat_con, zero, succ, nat) = (f.p.nat, f.p.zero, f.p.succ, f.nat());
    let scrutinee = f.b().var(0);
    let zero_body = f.b().nat_lit(0);
    let pred = f.b().var(0);
    let term = f
        .b()
        .match_on(scrutinee, nat_con, nat, &[(zero, zero_body), (succ, pred)]);
    // The same text written twice, as a copy of the term would be.
    let scrutinee = f.b().var(0);
    let zero_body = f.b().nat_lit(0);
    let pred = f.b().var(0);
    let copy = f
        .b()
        .match_on(scrutinee, nat_con, nat, &[(zero, zero_body), (succ, pred)]);
    let scrutinee = f.b().var(0);
    let zero_body = f.b().nat_lit(1);
    let pred = f.b().var(0);
    let other = f
        .b()
        .match_on(scrutinee, nat_con, nat, &[(zero, zero_body), (succ, pred)]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let env = Env::new().push(Value::var(Lvl(0)));
    let values: Vec<Value> = [term, term, copy, other]
        .iter()
        .map(|&term| eval(&mut k, &env, term))
        .collect::<Result<_, _>>()
        .unwrap_or_default();
    let [one, again, copy, other] = values.as_slice() else {
        panic!("the terms evaluate");
    };
    assert!(!one.same(again));
    assert_eq!(conv(&mut k, Lvl(1), one, again), Ok(true));
    assert_eq!(conv(&mut k, Lvl(1), one, copy), Ok(true));
    assert_eq!(conv(&mut k, Lvl(1), one, other), Ok(false));
}

#[test]
fn two_copies_of_one_local_function_are_equal_and_another_is_not() {
    let mut f = Fixture::new();
    let add = f.p.add;
    // double(n) = add(n, n), written three times: twice alike, once not.
    let make = |f: &mut Fixture, twice: bool| {
        let n = f.b().var(1);
        let again = if twice {
            f.b().var(1)
        } else {
            f.b().nat_lit(1)
        };
        let body = f.p.call(add, &[n, again]);
        local_function(f, body, Unfold::Transparent)
    };
    let one = make(&mut f, true);
    let copy = make(&mut f, true);
    let other = make(&mut f, false);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    // Unapplied, a local function can only be compared by what it holds.
    assert!(convertible(&mut k, one, copy));
    assert!(!convertible(&mut k, one, other));
}

#[test]
fn a_difference_of_marks_on_a_binder_is_not_equal() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let many = f.b().binder(Mark::Many, "x", nat);
    let owned = f.b().binder(Mark::One, "x", nat);
    let renamed = f.b().binder(Mark::Many, "y", nat);
    let with_many = f.b().pi(&[many], nat);
    let with_owned = f.b().pi(&[owned], nat);
    let with_renamed = f.b().pi(&[renamed], nat);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(!convertible(&mut k, with_many, with_owned));
    // Names do not count.
    assert!(convertible(&mut k, with_many, with_renamed));
}

#[test]
fn a_function_type_is_one_whether_its_binder_is_implicit_or_written() {
    let mut f = Fixture::new();
    let nat = f.nat();
    // Whether a binder is implicit is how a call writes it (`lang.md` 2.3),
    // not part of its type.
    let written = f.b().binder(Mark::Many, "x", nat);
    let hidden = f.b().implicit(Mark::Many, "x", nat);
    let with_written = f.b().pi(&[written], nat);
    let with_hidden = f.b().pi(&[hidden], nat);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, with_written, with_hidden));
    assert!(convertible(&mut k, with_hidden, with_written));
}

/// `(left: Natural, right: <field>)`, a tuple type of two fields.
fn pair_ty(f: &mut Fixture, field: lus_term::term::Binder) -> TermId {
    let nat = f.nat();
    let left = f.b().binder(Mark::Many, "left", nat);
    f.b().tuple_ty(&[left, field])
}

#[test]
fn two_tuple_types_are_one_whatever_role_a_field_has() {
    let mut f = Fixture::new();
    let nat = f.nat();
    // The same field, written in one type and implicit in the other, as it
    // is at an instance where its type turned out a fact (`lang.md` 2.13).
    let written = f.b().binder(Mark::Many, "right", nat);
    let implicit = f.b().implicit(Mark::Many, "right", nat);
    let renamed = f.b().implicit(Mark::Many, "other", nat);
    let with_written = pair_ty(&mut f, written);
    let with_implicit = pair_ty(&mut f, implicit);
    let with_renamed = pair_ty(&mut f, renamed);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, with_written, with_implicit));
    assert!(convertible(&mut k, with_implicit, with_written));
    assert!(convertible(&mut k, with_written, with_renamed));
}

#[test]
fn two_tuple_types_that_differ_by_a_mark_are_two_types() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let many = f.b().binder(Mark::Many, "right", nat);
    let erased = f.b().binder(Mark::Erased, "right", nat);
    // The role is the same on both, and the mark alone tells them apart.
    let hidden = f.b().implicit(Mark::Many, "right", nat);
    let hidden_erased = f.b().implicit(Mark::Erased, "right", nat);
    let with_many = pair_ty(&mut f, many);
    let with_erased = pair_ty(&mut f, erased);
    let with_hidden = pair_ty(&mut f, hidden);
    let with_hidden_erased = pair_ty(&mut f, hidden_erased);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(!convertible(&mut k, with_many, with_erased));
    assert!(!convertible(&mut k, with_hidden, with_hidden_erased));
    assert!(!convertible(&mut k, with_many, with_hidden_erased));
}

#[test]
fn two_tuple_types_that_differ_by_a_type_are_two_types() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let pair = f.pair_of_nats();
    let number = f.b().binder(Mark::Many, "right", nat);
    let record = f.b().binder(Mark::Many, "right", pair);
    let hidden_record = f.b().implicit(Mark::Many, "right", pair);
    let with_number = pair_ty(&mut f, number);
    let with_record = pair_ty(&mut f, record);
    let with_hidden_record = pair_ty(&mut f, hidden_record);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(!convertible(&mut k, with_number, with_record));
    assert!(!convertible(&mut k, with_number, with_hidden_record));
}

#[test]
fn two_calls_of_one_function_compare_their_arguments_first() {
    let mut f = Fixture::new();
    let add = f.p.add;
    let x = f.b().var(0);
    let one = f.b().nat_lit(1);
    let left = f.p.call(add, &[x, one]);
    let x = f.b().var(0);
    let one = f.b().nat_lit(1);
    let right = f.p.call(add, &[x, one]);
    let x = f.b().var(0);
    let two = f.b().nat_lit(2);
    let other = f.p.call(add, &[x, two]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let env = Env::new().push(Value::var(Lvl(0)));
    let (Ok(left), Ok(right), Ok(other)) = (
        eval(&mut k, &env, left),
        eval(&mut k, &env, right),
        eval(&mut k, &env, other),
    ) else {
        panic!("the terms evaluate");
    };
    assert_eq!(conv(&mut k, Lvl(1), &left, &right), Ok(true));
    assert_eq!(conv(&mut k, Lvl(1), &left, &other), Ok(false));
}

// ---- typing ----------------------------------------------------------------------

#[test]
fn a_variable_has_its_type_and_one_out_of_scope_is_malformed() {
    let mut f = Fixture::new();
    let var = f.b().var(0);
    let outside = f.b().var(1);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let ty = Value::new(ValueKind::Integer(IntegerType::U64, 7));
    let cx = Context::new().push(Local {
        ty,
        definition: None,
    });
    let found = type_of(&mut k, &cx, var);
    assert!(matches!(
        found.as_ref().map(Value::kind),
        Ok(ValueKind::Integer(IntegerType::U64, 7))
    ));
    assert_eq!(why(type_of(&mut k, &cx, outside)), Some(Why::Malformed));
}

#[test]
fn a_global_has_its_declared_type_and_one_with_no_body_is_refused() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let two = f.b().nat_lit(2);
    let defined = f.b().define("two", nat, two);
    let later = f
        .b()
        .declare_global("later", nat, None, Unfold::Transparent, GlobalKind::Def);
    let assumed = f.b().declare("assumed", nat);
    let (defined, later, assumed) = (
        f.b().global(defined),
        f.b().global(later),
        f.b().global(assumed),
    );
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, defined, nat));
    assert!(has_type(&mut k, assumed, nat));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), later)),
        Some(Why::NoBody)
    );
}

#[test]
fn a_type_former_is_a_function_to_its_sort() {
    let mut f = Fixture::new();
    let (pair, nat) = (f.p.pair, f.nat());
    let applied = f.pair_of_nats();
    let head = f.b().type_con(pair);
    let short = f.b().app(head, &[nat]);
    let nat_con = f.p.nat;
    let bare = f.b().type_con(nat_con);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let ty = type_of(&mut k, &Context::new(), applied).and_then(|ty| whnf(&mut k, &ty));
    assert!(matches!(
        ty.as_ref().map(Value::kind),
        Ok(ValueKind::Sort(..))
    ));
    let ty = type_of(&mut k, &Context::new(), bare);
    assert!(matches!(
        ty.as_ref().map(Value::kind),
        Ok(ValueKind::Sort(..))
    ));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), short)),
        Some(Why::Arity)
    );
}

#[test]
fn a_constructor_gives_its_type_at_the_parameters() {
    let mut f = Fixture::new();
    let (pair_of, nat) = (f.p.pair_of, f.nat());
    let value = f.pair_value(1, 2);
    let expected = f.pair_of_nats();
    let head = f.b().ctor(pair_of);
    let one = f.b().nat_lit(1);
    let bad = f.pair_value(3, 4);
    let wrong = f.b().app(head, &[nat, nat, one, bad]);
    let zero_ctor = f.p.zero;
    let zero = f.b().ctor(zero_ctor);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, value, expected));
    assert!(has_type(&mut k, zero, nat));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), wrong)),
        Some(Why::Mismatch)
    );
}

#[test]
fn a_sort_is_a_value_of_a_sort_above_it() {
    let mut f = Fixture::new();
    let sort = f.b().sort();
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let ty = type_of(&mut k, &Context::new(), sort);
    assert!(matches!(
        ty.as_ref().map(Value::kind),
        Ok(ValueKind::Sort(..))
    ));
    let steps: Vec<u32> = k
        .levels
        .constraints()
        .iter()
        .map(|constraint| constraint.steps)
        .collect();
    assert_eq!(steps, vec![1]);
}

#[test]
fn a_function_type_is_a_type_over_types() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let x = f.b().binder(Mark::Many, "x", nat);
    let good = f.b().pi(&[x], nat);
    let three = f.b().nat_lit(3);
    let x = f.b().binder(Mark::Many, "x", three);
    let bad = f.b().pi(&[x], nat);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let ty = type_of(&mut k, &Context::new(), good).and_then(|ty| whnf(&mut k, &ty));
    assert!(matches!(
        ty.as_ref().map(Value::kind),
        Ok(ValueKind::Sort(..))
    ));
    // The level of the `Pi` is above the level of each part.
    assert!(k.levels.constraints().iter().all(|c| c.steps == 0));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), bad)),
        Some(Why::Mismatch)
    );
}

#[test]
fn a_function_has_the_type_of_its_body_under_its_binders() {
    let mut f = Fixture::new();
    let (pair, nat) = (f.p.pair, f.nat());
    let x = f.b().binder(Mark::Many, "x", nat);
    let var = f.b().var(0);
    let body = f.p.successor(var);
    let lam = f.b().lam(&[x], body);
    let x = f.b().binder(Mark::Many, "x", nat);
    let ty = f.b().pi(&[x], nat);
    // A dependent result: function (T: Type) -> function (x: T) -> T, with
    // the inner one a function whose type mentions the outer binder.
    let sort = f.b().sort();
    let t = f.b().erased("T", sort);
    let t_var = f.b().var(0);
    let x = f.b().binder(Mark::Many, "x", t_var);
    let inner_body = f.b().var(0);
    let inner = f.b().lam(&[x], inner_body);
    let identity = f.b().lam(&[t], inner);
    let pair_head = f.b().type_con(pair);
    let sort = f.b().sort();
    let t = f.b().erased("T", sort);
    let t_var = f.b().var(0);
    let x = f.b().binder(Mark::Many, "x", t_var);
    let t_again = f.b().var(1);
    let inner_ty = f.b().pi(&[x], t_again);
    let identity_ty = f.b().pi(&[t], inner_ty);
    // A lambda with a `Type` binder is the value of a definition at the top
    // level, which is what chooses it (`lang.md` 2.15).
    let defined = f.b().define("identity", identity_ty, identity);
    // Called: identity(Pair(Natural, Natural)) has the type Pair(Natural, Natural) -> Pair(Natural, Natural).
    let pair_ty = f.b().app(pair_head, &[nat, nat]);
    let called = f.b().app(identity, &[pair_ty]);
    let value = f.pair_value(1, 2);
    let used = f.b().app(called, &[value]);
    let three = f.b().nat_lit(3);
    let x = f.b().binder(Mark::Many, "x", three);
    let bad = f.b().lam(&[x], var);
    let expected = f.pair_of_nats();
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    k.global = defined;
    assert!(has_type(&mut k, lam, ty));
    assert!(has_type(&mut k, identity, identity_ty));
    assert!(has_type(&mut k, used, expected));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), bad)),
        Some(Why::Mismatch)
    );
}

#[test]
fn a_call_checks_its_count_and_each_argument() {
    let mut f = Fixture::new();
    let (add, nat) = (f.p.add, f.nat());
    let (two, three) = (f.b().nat_lit(2), f.b().nat_lit(3));
    let good = f.p.call(add, &[two, three]);
    let two = f.b().nat_lit(2);
    let short = f.p.call(add, &[two]);
    let two = f.b().nat_lit(2);
    let pair = f.pair_value(1, 2);
    let wrong = f.p.call(add, &[two, pair]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, good, nat));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), short)),
        Some(Why::Arity)
    );
    let refused = type_of(&mut k, &Context::new(), wrong).err();
    assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Mismatch));
}

#[test]
fn a_wrong_argument_is_refused_where_it_stands() {
    let mut f = Fixture::new();
    let (add, pair_of, nat) = (f.p.add, f.p.pair_of, f.nat());
    let two = f.b().nat_lit(2);
    let head = f.b().ctor(pair_of);
    let (one, other) = (f.b().nat_lit(1), f.b().nat_lit(2));
    let args = f.b().store.add_terms(&[nat, nat, one, other]);
    let pair = f.b().add_at(Term::App(head, args), Origin(9));
    let wrong = f.p.call(add, &[two, pair]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let refused = type_of(&mut k, &Context::new(), wrong).err();
    assert_eq!(refused.map(|refusal| refusal.why), Some(Why::Mismatch));
    assert_eq!(refused.map(|refusal| refusal.origin), Some(Origin(9)));
}

#[test]
fn a_let_checks_its_value_and_defines_its_binder() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let sort = f.b().sort();
    // { T: Type = Natural; (3: T) }: the body sees that `T` is `Natural`.
    let three = f.b().nat_lit(3);
    let t_var = f.b().var(0);
    let x = f.b().binder(Mark::Many, "x", t_var);
    let identity_body = f.b().var(0);
    let identity = f.b().lam(&[x], identity_body);
    let body = f.b().app(identity, &[three]);
    let good = f.b().let_in("T", sort, nat, body);
    let pair = f.pair_value(1, 2);
    let var = f.b().var(0);
    let bad = f.b().let_in("x", nat, pair, var);
    // The table gives the mark of each binding: `T` is erased, `x` runs.
    let info = CheckInfo {
        let_marks: vec![Mark::Erased, Mark::Many],
        ..CheckInfo::default()
    };
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, good, nat));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), bad)),
        Some(Why::Mismatch)
    );
}

#[test]
fn a_let_is_typed_by_the_class_of_its_type_and_no_table() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let two = f.b().nat_lit(2);
    let var = f.b().var(0);
    let first = f.b().let_in("x", nat, two, var);
    let three = f.b().nat_lit(3);
    let var = f.b().var(0);
    let second = f.b().let_in("y", nat, three, var);
    // A binding has the class of its type (`lang.md` 1.2), so no table of
    // marks is read, and one that lists nothing changes nothing.
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, first, nat));
    assert!(has_type(&mut k, second, nat));
}

#[test]
fn a_tuple_type_is_a_type_over_types() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let a = f.b().binder(Mark::Many, "a", nat);
    let b = f.b().binder(Mark::Many, "b", nat);
    let good = f.b().tuple_ty(&[a, b]);
    let three = f.b().nat_lit(3);
    let a = f.b().binder(Mark::Many, "a", three);
    let bad = f.b().tuple_ty(&[a]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let ty = type_of(&mut k, &Context::new(), good).and_then(|ty| whnf(&mut k, &ty));
    assert!(matches!(
        ty.as_ref().map(Value::kind),
        Ok(ValueKind::Sort(..))
    ));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), bad)),
        Some(Why::Mismatch)
    );
}

/// `tuple self (T: Type, free value: self.T)`: the second field's type is the
/// first field, which the core writes as its variable.
fn dependent_tuple_type(f: &mut Fixture) -> TermId {
    let sort = f.b().sort();
    let t = f.b().erased("T", sort);
    let t_var = f.b().var(0);
    let value = f.b().binder(Mark::Many, "value", t_var);
    f.b().tuple_ty(&[t, value])
}

#[test]
fn a_tuple_checks_each_field_against_the_fields_before_it() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let ty = dependent_tuple_type(&mut f);
    let three = f.b().nat_lit(3);
    let good = f.b().tuple(ty, &[nat, three]);
    let pair = f.pair_value(1, 2);
    let wrong = f.b().tuple(ty, &[nat, pair]);
    let three = f.b().nat_lit(3);
    let short = f.b().tuple(ty, &[three]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, good, ty));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), wrong)),
        Some(Why::Mismatch)
    );
    assert_eq!(
        why(type_of(&mut k, &Context::new(), short)),
        Some(Why::Malformed)
    );
}

#[test]
fn a_projection_has_the_field_type_at_the_earlier_fields() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let ty = dependent_tuple_type(&mut f);
    let three = f.b().nat_lit(3);
    let tuple = f.b().tuple(ty, &[nat, three]);
    let value = f.b().proj(tuple, 1, "value");
    let past = f.b().proj(tuple, 2, "nothing");
    let record = f.pair_value(1, 2);
    let second = f.b().proj(record, 1, "second");
    let number = f.b().nat_lit(1);
    let of_number = f.b().proj(number, 0, "none");
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, value, nat));
    assert!(has_type(&mut k, second, nat));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), past)),
        Some(Why::Malformed)
    );
    assert_eq!(
        why(type_of(&mut k, &Context::new(), of_number)),
        Some(Why::Malformed)
    );
}

#[test]
fn a_match_has_its_motive_at_the_scrutinee() {
    let mut f = Fixture::new();
    let (nat_con, zero, succ, nat) = (f.p.nat, f.p.zero, f.p.succ, f.nat());
    let three = f.b().nat_lit(3);
    let zero_body = f.b().nat_lit(0);
    let pred = f.b().var(0);
    let good = f
        .b()
        .match_on(three, nat_con, nat, &[(zero, zero_body), (succ, pred)]);
    let three = f.b().nat_lit(3);
    let not_a_type = f.b().nat_lit(1);
    let zero_body = f.b().nat_lit(0);
    let pred = f.b().var(0);
    let bad = f.b().match_on(
        three,
        nat_con,
        not_a_type,
        &[(zero, zero_body), (succ, pred)],
    );
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, good, nat));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), bad)),
        Some(Why::Mismatch)
    );
}

/// A local function `double(free n: Natural) -> Natural` whose body is `body`, under
/// [n, double].
fn local_function(f: &mut Fixture, body: TermId, unfold: Unfold) -> TermId {
    let nat = f.nat();
    let n = f.b().binder(Mark::Many, "n", nat);
    f.b().fix("double", &[n], nat, body, unfold)
}

#[test]
fn a_local_function_has_its_function_type() {
    let mut f = Fixture::new();
    let (add, nat) = (f.p.add, f.nat());
    let n = f.b().var(1);
    let again = f.b().var(1);
    let body = f.p.call(add, &[n, again]);
    let good = local_function(&mut f, body, Unfold::Transparent);
    let n = f.b().binder(Mark::Many, "n", nat);
    let ty = f.b().pi(&[n], nat);
    let pair = f.pair_value(1, 2);
    let bad = local_function(&mut f, pair, Unfold::Transparent);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, good, ty));
    assert_eq!(
        why(type_of(&mut k, &Context::new(), bad)),
        Some(Why::Mismatch)
    );
}

#[test]
fn a_loop_with_no_binder_has_its_result_type() {
    let mut f = Fixture::new();
    let nat = f.nat();
    // loop spin() unbounded { spin(); }: the body calls the name with nothing.
    let itself = f.b().var(0);
    let body = f.b().app(itself, &[]);
    let spin = f
        .b()
        .fix_of_kind("spin", FixKind::Loop, &[], nat, body, Unfold::Opaque);
    let ends = CheckInfo {
        may_not_end: vec![true],
        ..CheckInfo::default()
    };
    let never = CheckInfo::default();
    {
        let mut k = kernel(&f.p.b, &ends);
        k.global = GlobalId::new(0);
        assert!(has_type(&mut k, spin, nat));
    }
    // An opaque loop in a definition the table says ends is refused.
    let mut k = kernel(&f.p.b, &never);
    let refused = type_of(&mut k, &Context::new(), spin).err();
    assert_eq!(
        refused.map(|refusal| refusal.why),
        Some(Why::Ending(GlobalId::new(0)))
    );
}

#[test]
fn literals_have_their_builtin_types() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let number = f.b().nat_lit(5);
    let machine = f.b().u64_lit(5);
    let word = f.machine;
    let machine_ty = f.b().global(word);
    let text = f.b().str_lit("hello");
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, number, nat));
    assert!(has_type(&mut k, machine, machine_ty));
    // `Text` is not known here, so a string has no type.
    assert_eq!(
        why(type_of(&mut k, &Context::new(), text)),
        Some(Why::Malformed)
    );
}

#[test]
fn a_decided_hole_has_its_goal_and_the_goal_is_closed() {
    let mut f = Fixture::new();
    let goal = f.pair_of_nats();
    let unproved = f.b().decided(goal);
    let open_goal = f.b().var(0);
    let bad = f.b().decided(open_goal);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    // A hole with no evidence is not proved (`lang.md` section 3), whatever
    // its goal.
    assert_eq!(
        why(type_of(&mut k, &Context::new(), unproved)),
        Some(Why::Unproved)
    );
    // A goal is closed even under locals.
    let cx = Context::new().push(Local {
        ty: Value::new(ValueKind::Integer(IntegerType::U64, 0)),
        definition: None,
    });
    assert_eq!(why(type_of(&mut k, &cx, bad)), Some(Why::Malformed));
}

// ---- the signature ---------------------------------------------------------------

#[test]
fn a_global_whose_body_does_not_have_its_type_is_refused() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let pair = f.pair_value(1, 2);
    let global = f.b().define("wrong", nat, pair);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(why(check_global(&mut k, global)), Some(Why::Mismatch));
    assert_eq!(k.global, global);
}

#[test]
fn the_globals_and_types_of_the_prelude_pass() {
    let f = Fixture::new();
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(check_global(&mut k, f.p.add), Ok(()));
    assert_eq!(check_global(&mut k, f.sub), Ok(()));
    for id in [f.p.nat, f.p.pair] {
        assert_eq!(check_type_con(&mut k, id), Ok(()));
    }
    for id in [f.p.zero, f.p.succ, f.p.pair_of] {
        assert_eq!(check_ctor(&mut k, id), Ok(()));
    }
    // The cache lives for one global only.
    assert!(k.cache.is_empty());
}

#[test]
fn a_type_former_is_above_the_level_of_its_fields() {
    let f = Fixture::new();
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(check_type_con(&mut k, f.p.pair), Ok(()));
    let top = k.levels.of_core(
        f.p.b
            .signature
            .type_con(f.p.pair)
            .map(|decl| decl.own_level)
            .unwrap_or_else(|| lus_term::ids::LevelId::new(0)),
    );
    // Two fields, each at most the level of `Pair`.
    let below: Vec<_> = k
        .levels
        .constraints()
        .iter()
        .filter(|c| c.upper == top && c.steps == 0)
        .collect();
    assert_eq!(below.len(), 2);
}

#[test]
fn a_constructor_whose_result_index_has_the_wrong_type_is_refused() {
    let mut b = Builder::new();
    let nat = b.declare_type("Natural", &[], &[]);
    let nat_ty = b.type_con(nat);
    let zero = b.declare_ctor(nat, "zero", &[], &[]);
    let n = b.binder(Mark::Erased, "n", nat_ty);
    let vec = b.declare_type("ArrayList", &[], &[n]);
    let zero_term = b.ctor(zero);
    let nil = b.declare_ctor(vec, "nil", &[], &[zero_term]);
    let sort = b.sort();
    let odd = b.declare_ctor(vec, "odd", &[], &[sort]);
    let short = b.declare_ctor(vec, "short", &[], &[]);
    let info = CheckInfo::default();
    let mut k = Kernel::new(&b.store, &b.signature, &info);
    assert_eq!(check_ctor(&mut k, nil), Ok(()));
    // With two constructors whose results are no index, the table of which
    // constructors may meet cannot be made, and the type former has none
    // (`lang.md` 3.3).
    assert_eq!(why(check_type_con(&mut k, vec)), Some(Why::Malformed));
    assert_eq!(why(check_ctor(&mut k, odd)), Some(Why::Mismatch));
    assert_eq!(why(check_ctor(&mut k, short)), Some(Why::Malformed));
}

#[test]
fn a_type_at_one_level_fits_where_a_higher_one_is_asked() {
    let mut b = Builder::new();
    let sort = b.sort();
    let small = b.sort();
    let global = b.define("small", sort, small);
    let info = CheckInfo::default();
    let mut k = Kernel::new(&b.store, &b.signature, &info);
    assert_eq!(check_global(&mut k, global), Ok(()));
    // `Type_small < above <= Type_declared`: one strict step, then `<=`.
    let steps: Vec<u32> = k.levels.constraints().iter().map(|c| c.steps).collect();
    assert!(steps.contains(&1));
    assert!(steps.contains(&0));
}

#[test]
fn type_in_type_leaves_a_cycle_through_a_strict_step() {
    let mut b = Builder::new();
    // `bad: Type = Type` with one level for both: `l < above <= l`.
    let level = b.level();
    let sort = b.add(Term::Sort(level, SortClass::Any));
    let same = b.add(Term::Sort(level, SortClass::Any));
    let global = b.define("bad", sort, same);
    let info = CheckInfo::default();
    let mut k = Kernel::new(&b.store, &b.signature, &info);
    // Typing does not check the graph; it only states the constraints.
    assert_eq!(check_global(&mut k, global), Ok(()));
    let node = k.levels.of_core(level);
    let found = k.levels.constraints();
    // The type of the body is a level above `l`, and it has to fit in `l`.
    let cycle = found
        .iter()
        .filter(|c| c.steps > 0 && c.lower == node)
        .any(|up| {
            found
                .iter()
                .any(|c| c.steps == 0 && c.lower == up.upper && c.upper == node)
        });
    assert!(cycle);
}

#[test]
fn a_catch_all_on_a_tuple_match_and_a_tuple_branch_evaluate() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let a = f.b().binder(Mark::Many, "a", nat);
    let b = f.b().binder(Mark::Many, "b", nat);
    let ty = f.b().tuple_ty(&[a, b]);
    let one = f.b().nat_lit(1);
    let two = f.b().nat_lit(2);
    let tuple = f.b().tuple(ty, &[one, two]);
    let first = f.b().var(1);
    let term = f.b().match_full(
        tuple,
        None,
        "t",
        nat,
        &[Arm {
            ctor: None,
            names: &["a", "b"],
            body: first,
        }],
        None,
    );
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert_eq!(normal(&mut k, term).ok().as_ref().and_then(number), Some(1));
}

// ---- a constructor's parameters --------------------------------------------------

#[test]
fn a_constructor_takes_the_parameters_of_its_type_as_implicit() {
    let mut f = Fixture::new();
    let pair_of = f.p.pair_of;
    let head = f.b().ctor(pair_of);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let ty = type_of(&mut k, &Context::new(), head).and_then(|ty| whnf(&mut k, &ty));
    let Ok(ty) = ty else {
        panic!("the constructor has a type");
    };
    let ValueKind::Pi(telescope, _, _) = ty.kind() else {
        panic!("the type of `pair` is a function type");
    };
    let found: Vec<(Mark, bool)> = eval::binders(&k, telescope, Origin::CHECKER)
        .unwrap_or_default()
        .iter()
        .map(|binder| (binder.mark_shim(), binder.implicit))
        .collect();
    // `A` and `B` are never written (`lang.md` 2.3); the fields are.
    assert_eq!(
        found,
        vec![
            (Mark::Erased, true),
            (Mark::Erased, true),
            (Mark::Many, false),
            (Mark::Many, false),
        ]
    );
}

// ---- closed numbers --------------------------------------------------------------

/// `name: Natural = value`, a constant.
fn constant(f: &mut Fixture, name: &str, value: TermId) -> GlobalId {
    let nat = f.nat();
    f.b().define(name, nat, value)
}

#[test]
fn a_sum_of_a_literal_and_succ_of_a_constant_is_one_step() {
    let mut f = Fixture::new();
    let add = f.p.add;
    let five = f.b().nat_lit(5);
    let five = constant(&mut f, "five", five);
    let big = f.b().nat_lit(3_000_000);
    let named = f.b().global(five);
    let next = f.p.successor(named);
    let sum = f.p.call(add, &[big, next]);
    let expected = f.b().nat_lit(3_000_006);
    let wrong = f.b().nat_lit(3_000_005);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let started = std::time::Instant::now();
    assert!(convertible(&mut k, sum, expected));
    assert!(convertible(&mut k, expected, sum));
    assert!(!convertible(&mut k, sum, wrong));
    assert!(started.elapsed() < std::time::Duration::from_secs(1));
    assert_eq!(
        normal(&mut k, sum).ok().as_ref().and_then(number),
        Some(3_000_006)
    );
}

#[test]
fn half_of_succ_of_a_constant_past_a_machine_word_is_computed() {
    let mut f = Fixture::new();
    let half = f.half;
    let pow2_64 = f.b().big_nat_lit(BigUint::from(1u32) << 64u32);
    let pow2_64 = constant(&mut f, "pow2_64", pow2_64);
    let named = f.b().global(pow2_64);
    let next = f.p.successor(named);
    let halved = f.p.call(half, &[next]);
    let expected = f.b().big_nat_lit(BigUint::from(1u32) << 63u32);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, halved, expected));
}

#[test]
fn nested_builtins_and_a_function_of_no_parameter_are_closed() {
    let mut f = Fixture::new();
    let (add, sub, nat) = (f.p.add, f.sub, f.nat());
    // five() = 5, a function of no parameter called with `()` (`lang.md` 2.3).
    let five = f.b().nat_lit(5);
    let body = f.b().lam(&[], five);
    let ty = f.b().pi(&[], nat);
    let five = f.b().define("five", ty, body);
    let head = f.b().global(five);
    let called = f.b().app(head, &[]);
    let huge = f.b().big_nat_lit(BigUint::from(1u32) << 64u32);
    let sum = f.p.call(add, &[huge, called]);
    let one = f.b().nat_lit(1);
    let below = f.p.call(sub, &[sum, one]);
    let expected = f.b().big_nat_lit((BigUint::from(1u32) << 64u32) + 4u32);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, below, expected));
}

#[test]
fn add_of_a_variable_and_a_literal_unfolds_through_its_body() {
    let mut f = Fixture::new();
    let add = f.p.add;
    let x = f.b().var(0);
    let one = f.b().nat_lit(1);
    let call = f.p.call(add, &[x, one]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let env = Env::new().push(Value::var(Lvl(0)));
    let value = eval(&mut k, &env, call).and_then(|value| whnf(&mut k, &value));
    let Ok(value) = value else {
        panic!("the call unfolds");
    };
    // `x` is not closed, so no rule computes: `natural_sum` unfolds and its `match`
    // waits on `x`.
    assert!(matches!(
        value.kind(),
        ValueKind::Var(Lvl(0), spine) if matches!(spine.last(), Some(Elim::Match(..)))
    ));
}

// ---- calls compared before they unfold -------------------------------------------

/// `s(x) = successor(x)` and `k2(x, y) = y`.
fn s_and_k2(f: &mut Fixture) -> (GlobalId, GlobalId) {
    let nat = f.nat();
    let x = f.b().binder(Mark::Many, "x", nat);
    let ty = f.b().pi(&[x], nat);
    let x = f.b().binder(Mark::Many, "x", nat);
    let var = f.b().var(0);
    let body = f.p.successor(var);
    let body = f.b().lam(&[x], body);
    let s = f.b().define("s", ty, body);
    let x = f.b().binder(Mark::Many, "x", nat);
    let y = f.b().binder(Mark::Many, "y", nat);
    let ty = f.b().pi(&[x, y], nat);
    let x = f.b().binder(Mark::Many, "x", nat);
    let y = f.b().binder(Mark::Many, "y", nat);
    let var = f.b().var(0);
    let body = f.b().lam(&[x, y], var);
    let k2 = f.b().define("k2", ty, body);
    (s, k2)
}

/// `s` applied `times` times to the literal `start`.
fn s_times(f: &mut Fixture, s: GlobalId, times: u32, start: u64) -> TermId {
    let mut term = f.b().nat_lit(start);
    for _ in 0..times {
        term = f.p.call(s, &[term]);
    }
    term
}

#[test]
fn two_calls_that_differ_only_where_the_function_ignores_are_equal_at_once() {
    let mut f = Fixture::new();
    let (s, k2) = s_and_k2(&mut f);
    let zero_side = s_times(&mut f, s, 20, 0);
    let five = f.b().nat_lit(5);
    let left = f.p.call(k2, &[zero_side, five]);
    let one_side = s_times(&mut f, s, 20, 1);
    let five = f.b().nat_lit(5);
    let right = f.p.call(k2, &[one_side, five]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let started = std::time::Instant::now();
    assert!(convertible(&mut k, left, right));
    assert!(started.elapsed() < std::time::Duration::from_secs(1));
}

#[test]
fn two_chains_of_calls_that_differ_at_the_bottom_are_different_at_once() {
    let mut f = Fixture::new();
    let (s, _) = s_and_k2(&mut f);
    let left = s_times(&mut f, s, 22, 0);
    let right = s_times(&mut f, s, 22, 1);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let started = std::time::Instant::now();
    let (Ok(one), Ok(other)) = (
        eval(&mut k, &Env::new(), left),
        eval(&mut k, &Env::new(), right),
    ) else {
        panic!("the terms evaluate");
    };
    assert_eq!(conv(&mut k, Lvl(0), &one, &other), Ok(false));
    assert!(started.elapsed() < std::time::Duration::from_secs(1));
}

/// `k3(a, b, c)`, declared with no body, `h(x) = k3(x, x, x)` and `id(x) =
/// x`: a call of `h` holds its argument three times.
fn h_and_id(f: &mut Fixture) -> (GlobalId, GlobalId) {
    let nat = f.nat();
    let a = f.b().binder(Mark::Many, "a", nat);
    let b = f.b().binder(Mark::Many, "b", nat);
    let c = f.b().binder(Mark::Many, "c", nat);
    let ty = f.b().pi(&[a, b, c], nat);
    let k3 = f.b().declare("k3", ty);
    let x = f.b().binder(Mark::Many, "x", nat);
    let ty = f.b().pi(&[x], nat);
    let x = f.b().binder(Mark::Many, "x", nat);
    let var = f.b().var(0);
    let body = f.p.call(k3, &[var, var, var]);
    let body = f.b().lam(&[x], body);
    let h = f.b().define("h", ty, body);
    let x = f.b().binder(Mark::Many, "x", nat);
    let ty = f.b().pi(&[x], nat);
    let x = f.b().binder(Mark::Many, "x", nat);
    let var = f.b().var(0);
    let body = f.b().lam(&[x], var);
    let id = f.b().define("id", ty, body);
    (h, id)
}

/// `h` applied `times` times to `inner`.
fn h_times(f: &mut Fixture, h: GlobalId, times: u32, inner: TermId) -> TermId {
    let mut term = inner;
    for _ in 0..times {
        term = f.p.call(h, &[term]);
    }
    term
}

#[test]
fn nested_calls_whose_operands_differ_by_unfolding_are_equal_at_any_nesting() {
    // Conversion unfolds definitions (`lang.md` 1.3). Two calls of `h` are
    // compared by their arguments before either unfolds, so the three
    // copies of each argument in the body are never compared.
    for times in [12, 16, 40] {
        let mut f = Fixture::new();
        let (h, id) = h_and_id(&mut f);
        let seven = f.b().nat_lit(7);
        let wrapped = f.p.call(id, &[seven]);
        let left = h_times(&mut f, h, times, wrapped);
        let seven = f.b().nat_lit(7);
        let right = h_times(&mut f, h, times, seven);
        let eight = f.b().nat_lit(8);
        let other = h_times(&mut f, h, times, eight);
        let info = CheckInfo::default();
        let mut k = kernel(&f.p.b, &info);
        assert!(convertible(&mut k, left, right), "{times}");
        let (Ok(one), Ok(two)) = (
            eval(&mut k, &Env::new(), left),
            eval(&mut k, &Env::new(), other),
        ) else {
            panic!("the terms evaluate");
        };
        assert_eq!(conv(&mut k, Lvl(0), &one, &two), Ok(false), "{times}");
    }
}

#[test]
fn the_head_of_greater_height_unfolds_first() {
    // `g(x) = h(h(x))` is higher than `h`, so `g(7)` against `h(h(id(7)))`
    // unfolds `g` and meets two calls of `h` that its arguments decide.
    let mut f = Fixture::new();
    let (h, id) = h_and_id(&mut f);
    let nat = f.nat();
    let x = f.b().binder(Mark::Many, "x", nat);
    let ty = f.b().pi(&[x], nat);
    let x = f.b().binder(Mark::Many, "x", nat);
    let var = f.b().var(0);
    let body = h_times(&mut f, h, 2, var);
    let body = f.b().lam(&[x], body);
    let g = f.b().define("g", ty, body);
    let seven = f.b().nat_lit(7);
    let mut left = seven;
    let mut right = f.b().nat_lit(7);
    right = f.p.call(id, &[right]);
    for _ in 0..20 {
        left = f.p.call(g, &[left]);
        right = h_times(&mut f, h, 2, right);
    }
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, left, right));
}

// ---- the limit of steps --------------------------------------------------------

#[test]
fn more_than_a_million_beta_steps_are_refused() {
    let mut f = Fixture::new();
    let nat = f.nat();
    // twice = function (g: function (x: Natural) -> Natural) { function (x: Natural) { g(g(x)) } }
    let x = f.b().binder(Mark::Many, "x", nat);
    let fun_ty = f.b().pi(&[x], nat);
    let g = f.b().binder(Mark::Many, "g", fun_ty);
    let x = f.b().binder(Mark::Many, "x", nat);
    let x_var = f.b().var(0);
    let g_var = f.b().var(1);
    let inner = f.b().app(g_var, &[x_var]);
    let g_var = f.b().var(1);
    let outer = f.b().app(g_var, &[inner]);
    let body = f.b().lam(&[x], outer);
    let twice = f.b().lam(&[g], body);
    // next = function (x: Natural) { succ(x) }
    let x = f.b().binder(Mark::Many, "x", nat);
    let x_var = f.b().var(0);
    let next = f.p.successor(x_var);
    let next = f.b().lam(&[x], next);
    let mut small = next;
    for _ in 0..3 {
        small = f.b().app(twice, &[small]);
    }
    let mut big = next;
    for _ in 0..21 {
        big = f.b().app(twice, &[big]);
    }
    let zero = f.b().nat_lit(0);
    let small = f.b().app(small, &[zero]);
    let zero = f.b().nat_lit(0);
    let big = f.b().app(big, &[zero]);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    // Three times over is `successor` eight times.
    assert_eq!(
        normal(&mut k, small).ok().as_ref().and_then(number),
        Some(8)
    );
    // Twenty-one times over is `2^21` calls of `next`, and as many of the
    // functions `twice` makes: past a million steps.
    assert_eq!(why(normal(&mut k, big)), Some(Why::Limit));
}

/// `spin(x) = spin(x)` as a local function, applied to `start`.
fn spin_from(f: &mut Fixture, start: u64) -> TermId {
    let nat = f.nat();
    let x = f.b().binder(Mark::Many, "x", nat);
    let itself = f.b().var(0);
    let arg = f.b().var(1);
    let body = f.b().app(itself, &[arg]);
    let fix = f.b().fix("spin", &[x], nat, body, Unfold::Transparent);
    let start = f.b().nat_lit(start);
    f.b().app(fix, &[start])
}

#[test]
fn a_comparison_that_unfolds_forever_is_refused() {
    let mut f = Fixture::new();
    let one = spin_from(&mut f, 1);
    let two = spin_from(&mut f, 2);
    let also_one = spin_from(&mut f, 1);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    let values: Vec<Value> = [one, two, also_one]
        .iter()
        .map(|&term| eval(&mut k, &Env::new(), term))
        .collect::<Result<_, _>>()
        .unwrap_or_default();
    let [one, two, also_one] = values.as_slice() else {
        panic!("the terms evaluate");
    };
    // Two copies of one call are equal by their arguments, with no unfolding.
    assert_eq!(conv(&mut k, Lvl(0), one, also_one), Ok(true));
    // Different arguments send both sides to unfold, and they never stop.
    assert_eq!(why(conv(&mut k, Lvl(0), one, two)), Some(Why::Limit));
}

#[test]
fn nat_of_a_call_whose_value_is_a_machine_literal_is_that_literal() {
    let mut f = Fixture::new();
    let nat = f.nat();
    let machine = f.machine;
    let nat_of = f.b().nat_of_integers(nat);
    f.b()
        .signature
        .builtins_mut()
        .set(Known::FixedIntegersNatural, Found::Global(nat_of));
    // same(x) = x, a function with a parameter: not a constant.
    let machine_ty = f.b().global(machine);
    let x = f.b().binder(Mark::Many, "x", machine_ty);
    let machine_ty = f.b().global(machine);
    let ty = f.b().pi(&[x], machine_ty);
    let machine_ty = f.b().global(machine);
    let x = f.b().binder(Mark::Many, "x", machine_ty);
    let var = f.b().var(0);
    let body = f.b().lam(&[x], var);
    let same = f.b().define("same", ty, body);
    let five = f.b().u64_lit(5);
    let called = f.p.call(same, &[five]);
    let term = f.b().nat_of(nat_of, called);
    let expected = f.b().nat_lit(5);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, term, expected));
}

// ---- classes -----------------------------------------------------------------------

#[test]
fn two_function_types_convert_only_with_one_class() {
    let mut f = Fixture::new();
    let word = f.word();
    let x = f.b().binder(Mark::Many, "x", word);
    let computed = f.b().pi(&[x], word);
    let again = f.b().pi(&[x], word);
    let zero = f.b().pi_of(&[x], word, PiClass::Zero);
    let tracked = f.b().pi_of(&[x], word, PiClass::Tracked);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, computed, again));
    assert!(!convertible(&mut k, computed, zero));
    assert!(!convertible(&mut k, zero, tracked));
}

#[test]
fn two_tuple_types_convert_only_with_one_written_class() {
    let mut f = Fixture::new();
    let word = f.word();
    let a = f.b().binder(Mark::Many, "a", word);
    let computed = f.b().tuple_ty(&[a]);
    let again = f.b().tuple_ty(&[a]);
    let written = f.b().tuple_ty_of(&[a], Some(Class::One));
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, computed, again));
    assert!(!convertible(&mut k, computed, written));
}

#[test]
fn two_sorts_convert_whatever_their_classes() {
    // A class on `Type` selects types and is never a matter of conversion
    // (`lang.md` 1.4).
    let mut f = Fixture::new();
    let any = f.b().sort();
    let copyable = f.b().sort_of(SortClass::Many);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(convertible(&mut k, any, copyable));
}

#[test]
fn two_binders_that_differ_in_what_is_written_are_different() {
    let mut f = Fixture::new();
    let word = f.word();
    let plain = f.b().written(Written::None, "x", word);
    let once = f.b().written(Written::Once, "x", word);
    let ghost = f.b().written(Written::Ghost, "x", word);
    let with_plain = f.b().pi(&[plain], word);
    let with_once = f.b().pi(&[once], word);
    let with_ghost = f.b().pi(&[ghost], word);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(!convertible(&mut k, with_plain, with_once));
    assert!(!convertible(&mut k, with_plain, with_ghost));
}

#[test]
fn a_lambda_has_the_class_of_the_function_type_it_is_checked_against() {
    // `function (x) { x }` against `ghost function (x: u64) -> u64`: the class
    // of a function written in place is said where it is expected.
    let mut f = Fixture::new();
    let word = f.word();
    let x = f.b().binder(Mark::Many, "x", word);
    let body = f.b().var(0);
    let lambda = f.b().lam(&[x], body);
    let zero = f.b().pi_of(&[x], word, PiClass::Zero);
    let computed = f.b().pi(&[x], word);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, lambda, zero));
    assert!(has_type(&mut k, lambda, computed));
}

#[test]
fn a_type_given_for_a_marked_sort_has_its_class() {
    // `u64` is a member of `free Type` and of `linear Type`, `Natural` of `ghost Type` and
    // not of `free Type`, though conversion says `Type` for each (`lang.md`
    // 1.4).
    let mut f = Fixture::new();
    let word = f.word();
    let nat = f.nat();
    let many = f.b().sort_of(SortClass::Many);
    let one = f.b().sort_of(SortClass::One);
    let zero = f.b().sort_of(SortClass::Zero);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, word, many));
    assert!(has_type(&mut k, word, one));
    assert!(!has_type(&mut k, word, zero));
    assert!(has_type(&mut k, nat, zero));
    assert!(!has_type(&mut k, nat, many));
    let expected = eval(&mut k, &Env::new(), many);
    let refused = expected.and_then(|expected| check(&mut k, &Context::new(), nat, &expected));
    assert_eq!(why(refused), Some(Why::Class));
}

#[test]
fn a_type_of_class_zero_given_for_one_type_is_refused() {
    // `linear Type` holds the types of class `linear` or `free`, and `Natural` is of class
    // `ghost` (`lang.md` 1.3, rule 2).
    let mut f = Fixture::new();
    let nat = f.nat();
    let word = f.word();
    let one = f.b().sort_of(SortClass::One);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, word, one));
    let expected = eval(&mut k, &Env::new(), one);
    let refused = expected.and_then(|expected| check(&mut k, &Context::new(), nat, &expected));
    assert_eq!(why(refused), Some(Why::Class));
}

#[test]
fn a_lambda_whose_expected_result_is_a_marked_sort_gives_a_type_of_that_class() {
    // `function (a) { <body> }` against `function (a: u64) -> ghost Type`: the
    // body is a type given for `ghost Type`, so `Natural` fits and `u64` does not
    // (`lang.md` 1.3, rule 2), though conversion says `Type` for each.
    let mut f = Fixture::new();
    let word = f.word();
    let a = f.b().binder(Mark::Many, "a", word);
    let zero = f.b().sort_of(SortClass::Zero);
    let relation = f.b().pi(&[a], zero);
    let nat = f.nat();
    let ghost = f.b().lam(&[a], nat);
    let word_body = f.word();
    let runtime = f.b().lam(&[a], word_body);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, ghost, relation));
    let expected = eval(&mut k, &Env::new(), relation);
    let refused = expected.and_then(|expected| check(&mut k, &Context::new(), runtime, &expected));
    assert_eq!(why(refused), Some(Why::Class));
}

#[test]
fn a_local_function_whose_expected_result_is_a_marked_sort_gives_a_type_of_that_class() {
    // The same with a local function written `-> Type`, whose own result
    // says no class: the result the expected type asks for decides.
    let mut f = Fixture::new();
    let word = f.word();
    let a = f.b().binder(Mark::Many, "a", word);
    let zero = f.b().sort_of(SortClass::Zero);
    let relation = f.b().pi(&[a], zero);
    let any = f.b().sort();
    let word_body = f.word();
    let local = f.b().fix("rel", &[a], any, word_body, Unfold::Transparent);
    let nat_body = f.nat();
    let any = f.b().sort();
    let ghost = f.b().fix("rel", &[a], any, nat_body, Unfold::Transparent);
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(has_type(&mut k, ghost, relation));
    let expected = eval(&mut k, &Env::new(), relation);
    let refused = expected.and_then(|expected| check(&mut k, &Context::new(), local, &expected));
    assert_eq!(why(refused), Some(Why::Class));
}

#[test]
fn a_tuple_type_is_written_zero_or_nothing() {
    // A mark in front of a tuple type may state `ghost` only (`lang.md` 2.13).
    let mut f = Fixture::new();
    let word = f.word();
    let a = f.b().binder(Mark::Many, "a", word);
    let b = f.b().binder(Mark::Many, "b", word);
    let ghost = f.b().tuple_ty_of(&[a, b], Some(Class::Zero));
    let once = f.b().tuple_ty_of(&[a, b], Some(Class::One));
    let many = f.b().tuple_ty_of(&[a, b], Some(Class::Many));
    let info = CheckInfo::default();
    let mut k = kernel(&f.p.b, &info);
    assert!(type_of(&mut k, &Context::new(), ghost).is_ok());
    assert_eq!(
        why(type_of(&mut k, &Context::new(), once)),
        Some(Why::Class)
    );
    assert_eq!(
        why(type_of(&mut k, &Context::new(), many)),
        Some(Why::Class)
    );
}
