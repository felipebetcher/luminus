//! What the kernel computes for `const` (`lang.md` 2.11, 2.15): the
//! equations of the machine externs in evaluation, conversion and typing; the
//! strict evaluator of closed terms, its loops, what stops it and its limit;
//! and the rule that a key is given a closed term at a call.

use lus_core::check::CheckInfo;
use lus_core::ids::{Class, CtorId, GlobalId, Lvl, Mark, Origin, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, FixKind, LetData, SortClass, Term, Unfold, Written};
use lus_core::testing::{Arm, Builder, Prelude};
use lus_kernel::conv::conv;
use lus_kernel::eval::{self, Machine, OPAQUE_PROOF, eval, whnf};
use lus_kernel::strict::{self, MAX_STRICT_STEPS, Outcome, Stuck};
use lus_kernel::typing::{Context, Local, check, type_of};
use lus_kernel::value::{Elim, Env, Value, ValueKind};
use lus_kernel::{Kernel, Refusal, Why};

/// The place of the term a refusal has to name.
const HERE: Origin = Origin(9);

// ---- the fixture -----------------------------------------------------------------

/// `Nat` in binary with `add`, `sub` and `half`, and the pieces of
/// `machine.lus` the equations read: `u64`, `nat`, `Eq`, `Dec`, `Result`, and
/// the seven externs that compute. `succ_u64` and `add_u64_checked` are
/// declared but not known by name, so their equations are reached through
/// `eval::equation`.
struct Fx {
    b: Builder,
    nat: TermId,
    nat_type: TypeConId,
    u64: GlobalId,
    nat_of: GlobalId,
    lt: GlobalId,
    eq: TypeConId,
    refl: CtorId,
    dec: TypeConId,
    yes: CtorId,
    no: CtorId,
    ok: CtorId,
    error: CtorId,
    add_u64: GlobalId,
    sub_u64: GlobalId,
    half_u64: GlobalId,
    succ_u64: GlobalId,
    lt_u64: GlobalId,
    eq_u64: GlobalId,
    checked: GlobalId,
    /// `add_u64` with an equation that lies: `Eq(nat(sum), nat(a))`.
    bad_add: GlobalId,
    /// `extern puts: function (x: u64) -> u64;`, which has no equation.
    puts: GlobalId,
    /// `extern lemma: function (x: u64) -> Lt(nat(x), nat(x));`, a proof.
    lemma: GlobalId,
    /// `extern scan: function (input: u64, n: const u64) -> u64;`.
    scan: GlobalId,
}

impl Fx {
    fn new() -> Fx {
        let p = Prelude::new(true);
        let (nat, nat_type) = (p.nat_ty, p.nat);
        let mut b = p.b;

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

        // extern Lt: function (m: Nat, n: Nat) -> Type; extern Not: ...
        let m = b.binder(Mark::Many, "m", nat);
        let n = b.binder(Mark::Many, "n", nat);
        let sort = b.sort();
        let ty = b.pi(&[m, n], sort);
        let lt = b.declare("Lt", ty);
        let sort = b.sort();
        let p_binder = b.binder(Mark::Many, "P", sort);
        let sort = b.sort();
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
            b,
            nat,
            nat_type,
            u64,
            nat_of,
            lt,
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
            bad_add: GlobalId::new(0),
            puts: GlobalId::new(0),
            lemma: GlobalId::new(0),
            scan: GlobalId::new(0),
        };
        let builtins = fx.b.signature.builtins_mut();
        builtins.sub = Some(sub);
        builtins.half = Some(half);
        fx.declare_externs(result);
        let builtins = fx.b.signature.builtins_mut();
        builtins.u64_type = Some(u64);
        builtins.nat_of_u64 = Some(nat_of);
        builtins.eq = Some(eq);
        builtins.add_u64 = Some(fx.add_u64);
        builtins.sub_u64 = Some(fx.sub_u64);
        builtins.half_u64 = Some(fx.half_u64);
        builtins.lt_u64 = Some(fx.lt_u64);
        builtins.eq_u64 = Some(fx.eq_u64);
        fx
    }

    fn word(&mut self) -> TermId {
        let u64 = self.u64;
        self.b.global(u64)
    }

    /// `nat(term)`.
    fn nat_of(&mut self, term: TermId) -> TermId {
        let head = self.b.global(self.nat_of);
        self.b.app(head, &[term])
    }

    /// `Eq(Nat, left, right)`.
    fn eq_nat(&mut self, left: TermId, right: TermId) -> TermId {
        let head = self.b.type_con(self.eq);
        let nat = self.nat;
        self.b.app(head, &[nat, left, right])
    }

    /// `global(nat(a), nat(b))` of two variables, for `add`, `sub` and `Lt`.
    fn on_two(&mut self, global: GlobalId, a: u32, b: u32) -> TermId {
        let a = self.b.var(a);
        let a = self.nat_of(a);
        let b = self.b.var(b);
        let b = self.nat_of(b);
        let head = self.b.global(global);
        self.b.app(head, &[a, b])
    }

    /// `(value: u64, 0 eq: Eq(Nat, nat(value), sides))`, where `sides` is
    /// made under the binders of the extern and then `value`.
    fn pair_type(&mut self, name: &str, sides: impl FnOnce(&mut Fx) -> TermId) -> TermId {
        let word = self.word();
        let value = self.b.binder(Mark::Many, name, word);
        let this = self.b.var(0);
        let left = self.nat_of(this);
        let right = sides(self);
        let equality = self.eq_nat(left, right);
        let eq = self.b.erased("eq", equality);
        self.b.tuple_ty(&[value, eq])
    }

    fn declare_externs(&mut self, result: TypeConId) {
        let add = self.b.signature.builtins().add;
        let sub = self.b.signature.builtins().sub;
        let half = self.b.signature.builtins().half;
        let (Some(add), Some(sub), Some(half)) = (add, sub, half) else {
            return;
        };
        let lt = self.lt;

        // add_u64(a, b, 0 no_overflow: Lt(nat(a), nat(b))) -> (sum, eq)
        let binders = self.integers_and_proof(lt);
        let ty = self.pair_type("sum", |fx| fx.on_two(add, 3, 2));
        let ty = self.b.pi(&binders, ty);
        self.add_u64 = self.b.declare("add_u64", ty);

        // add_u64 whose equation says `Eq(nat(sum), nat(a))`, which is false.
        let binders = self.integers_and_proof(lt);
        let ty = self.pair_type("sum", |fx| {
            let a = fx.b.var(3);
            fx.nat_of(a)
        });
        let ty = self.b.pi(&binders, ty);
        self.bad_add = self.b.declare("bad_add", ty);

        // sub_u64(a, b, 0 no_underflow) -> (diff, eq: Eq(nat(diff), sub(nat(a), nat(b))))
        let binders = self.integers_and_proof(lt);
        let ty = self.pair_type("diff", |fx| fx.on_two(sub, 3, 2));
        let ty = self.b.pi(&binders, ty);
        self.sub_u64 = self.b.declare("sub_u64", ty);

        // half_u64(x) -> (h, eq: Eq(nat(h), half(nat(x))))
        let word = self.word();
        let x = self.b.binder(Mark::Many, "x", word);
        let ty = self.pair_type("h", |fx| {
            let x = fx.b.var(1);
            let x = fx.nat_of(x);
            let head = fx.b.global(half);
            fx.b.app(head, &[x])
        });
        let ty = self.b.pi(&[x], ty);
        self.half_u64 = self.b.declare("half_u64", ty);

        // succ_u64(x, 0 no_overflow: Lt(nat(x), nat(x))) -> (y, eq: Eq(nat(y), succ(nat(x))))
        let word = self.word();
        let x = self.b.binder(Mark::Many, "x", word);
        let fact = self.on_two(lt, 0, 0);
        let no_overflow = self.b.erased("no_overflow", fact);
        let succ = self.b.signature.builtins().succ;
        let ty = self.pair_type("y", |fx| {
            let x = fx.b.var(2);
            let x = fx.nat_of(x);
            match succ {
                Some(succ) => {
                    let head = fx.b.ctor(succ);
                    fx.b.app(head, &[x])
                }
                None => x,
            }
        });
        let ty = self.b.pi(&[x, no_overflow], ty);
        self.succ_u64 = self.b.declare("succ_u64", ty);

        // lt_u64(a, b) -> Dec(Lt(nat(a), nat(b)))
        let binders = self.integers();
        let fact = self.on_two(lt, 1, 0);
        let head = self.b.type_con(self.dec);
        let ty = self.b.app(head, &[fact]);
        let ty = self.b.pi(&binders, ty);
        self.lt_u64 = self.b.declare("lt_u64", ty);

        // eq_u64(a, b) -> Dec(Eq(u64, a, b))
        let binders = self.integers();
        let word = self.word();
        let a = self.b.var(1);
        let b = self.b.var(0);
        let head = self.b.type_con(self.eq);
        let fact = self.b.app(head, &[word, a, b]);
        let head = self.b.type_con(self.dec);
        let ty = self.b.app(head, &[fact]);
        let ty = self.b.pi(&binders, ty);
        self.eq_u64 = self.b.declare("eq_u64", ty);

        // add_u64_checked(a, b) -> Result((sum, eq), Not(Lt(nat(a), nat(b))))
        let binders = self.integers();
        let pair = self.pair_type("sum", |fx| fx.on_two(add, 2, 1));
        let fact = self.on_two(lt, 1, 0);
        let head = self.b.type_con(result);
        let ty = self.b.app(head, &[pair, fact]);
        let ty = self.b.pi(&binders, ty);
        self.checked = self.b.declare("add_u64_checked", ty);

        // puts(x: u64) -> u64; lemma(x: u64) -> Lt(nat(x), nat(x));
        let word = self.word();
        let x = self.b.binder(Mark::Many, "x", word);
        let word = self.word();
        let ty = self.b.pi(&[x], word);
        self.puts = self.b.declare("puts", ty);
        let word = self.word();
        let x = self.b.binder(Mark::Many, "x", word);
        let fact = self.on_two(lt, 0, 0);
        let ty = self.b.pi(&[x], fact);
        self.lemma = self.b.declare("lemma", ty);

        // scan(input: u64, n: const u64) -> u64
        let word = self.word();
        let input = self.b.binder(Mark::Many, "input", word);
        let word = self.word();
        let n = self.key("n", word);
        let word = self.word();
        let ty = self.b.pi(&[input, n], word);
        self.scan = self.b.declare("scan", ty);
    }

    /// `(a: u64, b: u64)`.
    fn integers(&mut self) -> Vec<Binder> {
        let word = self.word();
        let a = self.b.binder(Mark::Many, "a", word);
        let word = self.word();
        let b = self.b.binder(Mark::Many, "b", word);
        vec![a, b]
    }

    /// `(a: u64, b: u64, 0 fact: Lt(nat(a), nat(b)))`.
    fn integers_and_proof(&mut self, lt: GlobalId) -> Vec<Binder> {
        let mut binders = self.integers();
        let fact = self.on_two(lt, 1, 0);
        binders.push(self.b.erased("fact", fact));
        binders
    }

    /// A binder `name: const ty`.
    fn key(&mut self, name: &str, ty: TermId) -> Binder {
        let mut binder = self.b.binder(Mark::Many, name, ty);
        binder.key = true;
        binder
    }

    /// A proof the equations never read: a decided hole of a closed goal.
    fn proof(&mut self) -> TermId {
        let zero = self.b.nat_lit(0);
        let head = self.b.global(self.lt);
        let goal = self.b.app(head, &[zero, zero]);
        self.b.decided(goal)
    }

    fn lit(&mut self, value: u64) -> TermId {
        self.b.u64_lit(value)
    }

    /// `extern(a, b, proof)` on two literals.
    fn call3(&mut self, global: GlobalId, a: u64, b: u64) -> TermId {
        let a = self.lit(a);
        let b = self.lit(b);
        let proof = self.proof();
        let head = self.b.global(global);
        self.b.app(head, &[a, b, proof])
    }

    /// `extern(a, b)` on two literals.
    fn call2(&mut self, global: GlobalId, a: u64, b: u64) -> TermId {
        let a = self.lit(a);
        let b = self.lit(b);
        let head = self.b.global(global);
        self.b.app(head, &[a, b])
    }

    /// The first field of a term.
    fn first(&mut self, term: TermId) -> TermId {
        self.b.proj(term, 0, "value")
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

fn word_of(value: &Value) -> Option<u64> {
    match value.kind() {
        ValueKind::U64(n) => Some(*n),
        _ => None,
    }
}

fn ctor_of(value: &Value) -> Option<CtorId> {
    match value.kind() {
        ValueKind::Ctor(id, _) => Some(*id),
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

/// The value of a closed type term.
fn type_value(kernel: &mut Kernel, ty: TermId) -> Value {
    eval(kernel, &Env::new(), ty).unwrap_or_else(|_| Value::new(ValueKind::U64(0)))
}

// ---- the equations in evaluation -------------------------------------------------

#[test]
fn add_u64_on_literals_is_the_sum_and_refl() {
    let mut fx = Fx::new();
    let call = fx.call3(fx.add_u64, 4000, 96);
    let sum = fx.first(call);
    let equation = fx.b.proj(call, 1, "eq");
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let value = normal(&mut kernel, sum);
    assert_eq!(value.as_ref().ok().and_then(word_of), Some(4096));
    let proof = normal(&mut kernel, equation);
    assert_eq!(proof.as_ref().ok().and_then(ctor_of), Some(fx.refl));
}

#[test]
fn the_other_equations_compute_on_literals() {
    let mut fx = Fx::new();
    let diff = fx.call3(fx.sub_u64, 10, 3);
    let diff = fx.first(diff);
    let x = fx.lit(9);
    let head = fx.b.global(fx.half_u64);
    let half = fx.b.app(head, &[x]);
    let half = fx.first(half);
    let less = fx.call2(fx.lt_u64, 3, 4);
    let more = fx.call2(fx.lt_u64, 4, 3);
    let same = fx.call2(fx.eq_u64, 5, 5);
    let other = fx.call2(fx.eq_u64, 5, 6);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let word = |kernel: &mut Kernel, term| normal(kernel, term).ok().as_ref().and_then(word_of);
    let ctor = |kernel: &mut Kernel, term| normal(kernel, term).ok().as_ref().and_then(ctor_of);
    assert_eq!(word(&mut kernel, diff), Some(7));
    assert_eq!(word(&mut kernel, half), Some(4));
    assert_eq!(ctor(&mut kernel, less), Some(fx.yes));
    assert_eq!(ctor(&mut kernel, more), Some(fx.no));
    assert_eq!(ctor(&mut kernel, same), Some(fx.yes));
    assert_eq!(ctor(&mut kernel, other), Some(fx.no));
}

#[test]
fn a_decision_carries_an_opaque_proof_of_the_call() {
    let mut fx = Fx::new();
    let less = fx.call2(fx.lt_u64, 3, 4);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let value = normal(&mut kernel, less).ok();
    let Some(ValueKind::Ctor(_, args)) = value.as_ref().map(Value::kind) else {
        panic!("lt_u64(3, 4) is no constructor: {value:?}");
    };
    // The parameter of `Dec`, then the proof: the call with its proof
    // projection waiting, which no rule reduces.
    let proof = args.get(1).cloned();
    let Some(proof) = proof else {
        panic!("the decision has no proof: {args:?}");
    };
    let still = whnf(&mut kernel, &proof).ok();
    let Some(ValueKind::Global(head, spine)) = still.as_ref().map(Value::kind) else {
        panic!("the proof reduced: {still:?}");
    };
    assert_eq!(*head, fx.lt_u64);
    assert!(matches!(spine.last(), Some(Elim::Proj(OPAQUE_PROOF))));
}

#[test]
fn a_precondition_the_literals_break_leaves_the_call_stuck() {
    let mut fx = Fx::new();
    let over = fx.call3(fx.add_u64, u64::MAX, 1);
    let under = fx.call3(fx.sub_u64, 3, 10);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    for term in [over, under] {
        let value = normal(&mut kernel, term).ok();
        assert!(
            matches!(value.as_ref().map(Value::kind), Some(ValueKind::Global(..))),
            "{value:?}"
        );
    }
}

#[test]
fn an_extern_with_no_equation_and_an_argument_that_is_no_literal_never_reduce() {
    let mut fx = Fx::new();
    let three = fx.lit(3);
    let head = fx.b.global(fx.puts);
    let puts = fx.b.app(head, &[three]);
    let x = fx.b.var(0);
    let head = fx.b.global(fx.lt_u64);
    let four = fx.lit(4);
    let open = fx.b.app(head, &[x, four]);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let value = normal(&mut kernel, puts).ok();
    assert!(matches!(
        value.as_ref().map(Value::kind),
        Some(ValueKind::Global(id, _)) if *id == fx.puts
    ));
    let env = Env::new().push(Value::var(Lvl(0)));
    let value = eval(&mut kernel, &env, open)
        .and_then(|v| whnf(&mut kernel, &v))
        .ok();
    assert!(matches!(
        value.as_ref().map(Value::kind),
        Some(ValueKind::Global(id, _)) if *id == fx.lt_u64
    ));
}

#[test]
fn succ_u64_and_add_u64_checked_have_their_equations() {
    let fx = Fx::new();
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let word = |n| Value::new(ValueKind::U64(n));
    let proof = Value::new(ValueKind::U64(0));
    let next = eval::equation(
        &mut kernel,
        Machine::Succ,
        fx.succ_u64,
        &[word(41), proof.clone()],
    );
    let next = next.ok().flatten();
    let Some(ValueKind::Tuple(fields)) = next.as_ref().map(Value::kind) else {
        panic!("succ_u64(41) is no pair: {next:?}");
    };
    assert_eq!(fields.first().and_then(word_of), Some(42));
    assert_eq!(fields.get(1).and_then(ctor_of), Some(fx.refl));
    let past = eval::equation(
        &mut kernel,
        Machine::Succ,
        fx.succ_u64,
        &[word(u64::MAX), proof],
    );
    assert!(matches!(past, Ok(None)));

    let fits = eval::equation(
        &mut kernel,
        Machine::AddChecked,
        fx.checked,
        &[word(1), word(2)],
    );
    let fits = fits.ok().flatten();
    let Some(ValueKind::Ctor(ctor, args)) = fits.as_ref().map(Value::kind) else {
        panic!("add_u64_checked(1, 2) is no constructor: {fits:?}");
    };
    assert_eq!(*ctor, fx.ok);
    let pair = args.last().map(Value::kind);
    let Some(ValueKind::Tuple(fields)) = pair else {
        panic!("its .Ok holds no pair: {pair:?}");
    };
    assert_eq!(fields.first().and_then(word_of), Some(3));
    let full = [word(u64::MAX), word(1)];
    let past = eval::equation(&mut kernel, Machine::AddChecked, fx.checked, &full);
    let past = past.ok().flatten();
    assert_eq!(past.as_ref().and_then(ctor_of), Some(fx.error));
}

#[test]
fn an_equation_whose_sides_differ_builds_no_refl() {
    let fx = Fx::new();
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let word = |n| Value::new(ValueKind::U64(n));
    let args = [word(1), word(2), word(0)];
    let lie = eval::equation(&mut kernel, Machine::Add, fx.bad_add, &args);
    assert!(matches!(lie, Ok(None)));
    // The same literals through the honest signature do reduce.
    let truth = eval::equation(&mut kernel, Machine::Add, fx.add_u64, &args);
    assert!(matches!(truth, Ok(Some(_))));
}

// ---- the equations in conversion and typing ---------------------------------------

#[test]
fn equality_changes_with_the_equations() {
    let mut fx = Fx::new();
    let call = fx.call3(fx.add_u64, 1, 2);
    let sum = fx.first(call);
    let read = fx.nat_of(sum);
    let three = fx.b.nat_lit(3);
    let one_two = fx.call3(fx.add_u64, 1, 2);
    let two_one = fx.call3(fx.add_u64, 2, 1);
    let two_two = fx.call3(fx.add_u64, 2, 2);
    let less = fx.call2(fx.lt_u64, 3, 4);
    let less_again = fx.call2(fx.lt_u64, 3, 4);
    let more = fx.call2(fx.lt_u64, 4, 3);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    // `nat(add_u64(a = 1, b = 2).sum)` and `3` are equal by computation.
    assert!(convertible(&mut kernel, read, three));
    // Two calls with the same sum are the same pair.
    assert!(convertible(&mut kernel, one_two, two_one));
    assert!(!convertible(&mut kernel, one_two, two_two));
    assert!(convertible(&mut kernel, less, less_again));
    assert!(!convertible(&mut kernel, less, more));
}

#[test]
fn refl_checks_against_an_equation_of_a_call() {
    let mut fx = Fx::new();
    let call = fx.call3(fx.add_u64, 1, 2);
    let sum = fx.first(call);
    let read = fx.nat_of(sum);
    let three = fx.b.nat_lit(3);
    let expected = fx.eq_nat(read, three);
    let four = fx.b.nat_lit(4);
    let wrong = fx.eq_nat(read, four);
    let head = fx.b.ctor(fx.refl);
    let nat = fx.nat;
    let three = fx.b.nat_lit(3);
    let refl = fx.b.app(head, &[nat, three]);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = type_value(&mut kernel, expected);
    assert_eq!(check(&mut kernel, &Context::new(), refl, &ty), Ok(()));
    let ty = type_value(&mut kernel, wrong);
    assert_eq!(
        why(check(&mut kernel, &Context::new(), refl, &ty)),
        Some(Why::Mismatch)
    );
}

// ---- the strict evaluator ------------------------------------------------------------

/// `loop (i: u64, acc: u64) { match lt_u64(i, turns) { yes => self(i + 1,
/// acc + i), no => acc } }` from `(0, 0)`: the sum of the numbers below
/// `turns`.
fn summing_loop(fx: &mut Fx, turns: u64) -> TermId {
    // In the body: [i, acc, self]; in a branch, one field more.
    let i = fx.b.var(2);
    let bound = fx.lit(turns);
    let head = fx.b.global(fx.lt_u64);
    let test = fx.b.app(head, &[i, bound]);
    let motive = fx.word();
    let (itself, acc, i) = (fx.b.var(1), fx.b.var(2), fx.b.var(3));
    let one = fx.lit(1);
    let proof = fx.proof();
    let head = fx.b.global(fx.add_u64);
    let next = fx.b.app(head, &[i, one, proof]);
    let next = fx.first(next);
    let i = fx.b.var(3);
    let proof = fx.proof();
    let head = fx.b.global(fx.add_u64);
    let total = fx.b.app(head, &[acc, i, proof]);
    let total = fx.first(total);
    let again = fx.b.app(itself, &[next, total]);
    let done = fx.b.var(2);
    let body =
        fx.b.match_on(test, fx.dec, motive, &[(fx.yes, again), (fx.no, done)]);
    let word = fx.word();
    let i = fx.b.binder(Mark::Many, "i", word);
    let word = fx.word();
    let acc = fx.b.binder(Mark::Many, "acc", word);
    let result = fx.word();
    let turn = fx.b.fix_of_kind(
        "sum",
        FixKind::Loop,
        &[i, acc],
        result,
        body,
        Unfold::Transparent,
    );
    let zero = fx.lit(0);
    let start = fx.lit(0);
    fx.b.app(turn, &[zero, start])
}

#[test]
fn a_loop_of_ten_thousand_turns_runs_to_its_value() {
    let mut fx = Fx::new();
    let term = summing_loop(&mut fx, 10_000);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = Value::new(ValueKind::Global(fx.u64, Vec::new()));
    let outcome = strict::normalize(&mut kernel, &Context::new(), term, &ty);
    let Ok(Outcome::Value(value)) = outcome else {
        panic!("the loop did not run: {outcome:?}");
    };
    assert_eq!(word_of(&value), Some(49_995_000));
}

#[test]
fn a_recursion_ten_thousand_deep_costs_no_stack_of_the_kernel() {
    // count = function (n: Nat) -> Nat { match n { zero => zero, succ(m) => succ(count(m)) } }
    let mut fx = Fx::new();
    let (zero, succ) = match (
        fx.b.signature.builtins().zero,
        fx.b.signature.builtins().succ,
    ) {
        (Some(zero), Some(succ)) => (zero, succ),
        _ => panic!("the prelude has no Nat"),
    };
    let n = fx.b.var(1);
    let motive = fx.nat;
    let none = fx.b.ctor(zero);
    let (itself, m) = (fx.b.var(1), fx.b.var(0));
    let inner = fx.b.app(itself, &[m]);
    let head = fx.b.ctor(succ);
    let more = fx.b.app(head, &[inner]);
    let body =
        fx.b.match_on(n, fx.nat_type, motive, &[(zero, none), (succ, more)]);
    let nat = fx.nat;
    let n = fx.b.binder(Mark::Many, "n", nat);
    let count = fx.b.fix("count", &[n], nat, body, Unfold::Transparent);
    let big = fx.b.nat_lit(10_000);
    let term = fx.b.app(count, &[big]);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = Value::new(ValueKind::TypeCon(fx.nat_type, Vec::new()));
    let outcome = strict::normalize(&mut kernel, &Context::new(), term, &ty);
    let Ok(Outcome::Value(value)) = outcome else {
        panic!("the recursion did not run: {outcome:?}");
    };
    let ValueKind::Nat(number) = value.kind() else {
        panic!("the result is no number: {value:?}");
    };
    assert_eq!(u64::try_from(number).ok(), Some(10_000));
}

#[test]
fn the_limit_refuses_a_run_it_cuts_short() {
    assert_eq!(MAX_STRICT_STEPS, 10_000_000);
    let mut fx = Fx::new();
    let loop_term = summing_loop(&mut fx, 10_000);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = Value::new(ValueKind::Global(fx.u64, Vec::new()));
    let cut = strict::normalize_within(&mut kernel, &Context::new(), loop_term, &ty, 1_000);
    assert_eq!(why(cut), Some(Why::Limit));
    // The same run with room enough ends.
    let whole = strict::normalize_within(&mut kernel, &Context::new(), loop_term, &ty, 1_000_000);
    assert!(matches!(whole, Ok(Outcome::Value(_))));
}

#[test]
fn a_run_on_a_runtime_variable_is_stuck_at_it() {
    let mut fx = Fx::new();
    let x = fx.b.var(0);
    let three = fx.lit(3);
    let head = fx.b.global(fx.lt_u64);
    let test = fx.b.app(head, &[x, three]);
    let motive = fx.word();
    let one = fx.lit(1);
    let two = fx.lit(2);
    let term =
        fx.b.match_on(test, fx.dec, motive, &[(fx.yes, one), (fx.no, two)]);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = Value::new(ValueKind::Global(fx.u64, Vec::new()));
    let cx = Context::new().push(Local {
        ty: ty.clone(),
        definition: None,
    });
    let outcome = strict::normalize(&mut kernel, &cx, term, &ty);
    assert!(
        matches!(outcome, Ok(Outcome::Stuck(Stuck::Variable(Lvl(0))))),
        "{outcome:?}"
    );
    // With a value for the variable, it runs.
    let known = Context::new().push(Local {
        ty: ty.clone(),
        definition: Some(Value::new(ValueKind::U64(2))),
    });
    let outcome = strict::normalize(&mut kernel, &known, term, &ty);
    assert!(
        matches!(&outcome, Ok(Outcome::Value(v)) if word_of(v) == Some(1)),
        "{outcome:?}"
    );
}

#[test]
fn a_run_is_stuck_at_an_extern_with_no_equation_and_at_what_may_not_end() {
    let mut fx = Fx::new();
    let three = fx.lit(3);
    let head = fx.b.global(fx.puts);
    let puts = fx.b.app(head, &[three]);
    // spin = function (x: u64) -> u64 { x }, opaque, which the table says may
    // not end.
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let body = fx.b.var(0);
    let lam = fx.b.lam(&[x], body);
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let word = fx.word();
    let ty = fx.b.pi(&[x], word);
    let spin =
        fx.b.declare_global("spin", ty, Some(lam), Unfold::Opaque, GlobalKind::Def);
    let head = fx.b.global(spin);
    let three = fx.lit(3);
    let spun = fx.b.app(head, &[three]);
    // An `unbounded` loop of no state.
    let itself = fx.b.var(0);
    let body = fx.b.app(itself, &[]);
    let word = fx.word();
    let forever =
        fx.b.fix_of_kind("forever", FixKind::Loop, &[], word, body, Unfold::Opaque);
    let Some(Term::Fix(forever_id)) = fx.b.store.term(forever) else {
        panic!("no loop");
    };
    let count = fx.b.signature.global_count() as usize;
    let mut info = CheckInfo {
        may_not_end: vec![false; count],
        ..CheckInfo::default()
    };
    if let Some(entry) = info.may_not_end.get_mut(spin.index() as usize) {
        *entry = true;
    }
    let mut kernel = kernel(&fx.b, &info);
    let ty = Value::new(ValueKind::Global(fx.u64, Vec::new()));
    let cx = Context::new();
    let outcome = strict::normalize(&mut kernel, &cx, puts, &ty);
    assert!(
        matches!(outcome, Ok(Outcome::Stuck(Stuck::Extern(id))) if id == fx.puts),
        "{outcome:?}"
    );
    let outcome = strict::normalize(&mut kernel, &cx, spun, &ty);
    assert!(
        matches!(outcome, Ok(Outcome::Stuck(Stuck::MayNotEnd(id))) if id == spin),
        "{outcome:?}"
    );
    let outcome = strict::normalize(&mut kernel, &cx, forever, &ty);
    assert!(
        matches!(outcome, Ok(Outcome::Stuck(Stuck::Unbounded(id))) if id == forever_id),
        "{outcome:?}"
    );
}

#[test]
fn a_stuck_proof_in_an_erased_field_is_a_value_all_the_same() {
    let mut fx = Fx::new();
    // (x: u64, 0 p: Lt(nat(x), nat(x))) = (3, lemma(3))
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let fact = fx.on_two(fx.lt, 0, 0);
    let p = fx.b.erased("p", fact);
    let ty = fx.b.tuple_ty(&[x, p]);
    let three = fx.lit(3);
    let head = fx.b.global(fx.lemma);
    let also = fx.lit(3);
    let proof = fx.b.app(head, &[also]);
    let pair = fx.b.tuple(ty, &[three, proof]);
    // A decision whose proof is opaque.
    let less = fx.call2(fx.lt_u64, 3, 4);
    let a = fx.lit(3);
    let a = fx.nat_of(a);
    let b = fx.lit(4);
    let b = fx.nat_of(b);
    let head = fx.b.global(fx.lt);
    let fact = fx.b.app(head, &[a, b]);
    let head = fx.b.type_con(fx.dec);
    let decision = fx.b.app(head, &[fact]);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let pair_ty = type_value(&mut kernel, ty);
    let outcome = strict::normalize(&mut kernel, &Context::new(), pair, &pair_ty);
    assert!(matches!(outcome, Ok(Outcome::Value(_))), "{outcome:?}");
    let decision = type_value(&mut kernel, decision);
    let outcome = strict::normalize(&mut kernel, &Context::new(), less, &decision);
    assert!(
        matches!(&outcome, Ok(Outcome::Value(v)) if ctor_of(v) == Some(fx.yes)),
        "{outcome:?}"
    );
}

#[test]
fn a_value_that_runs_must_be_a_value_form() {
    let mut fx = Fx::new();
    // (x: u64, y: u64) = (3, puts(3)): the second field runs and is stuck.
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let word = fx.word();
    let y = fx.b.binder(Mark::Many, "y", word);
    let ty = fx.b.tuple_ty(&[x, y]);
    let three = fx.lit(3);
    let head = fx.b.global(fx.puts);
    let also = fx.lit(3);
    let call = fx.b.app(head, &[also]);
    let pair = fx.b.tuple(ty, &[three, call]);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let pair_ty = type_value(&mut kernel, ty);
    let outcome = strict::normalize(&mut kernel, &Context::new(), pair, &pair_ty);
    assert!(
        matches!(outcome, Ok(Outcome::Stuck(Stuck::Extern(id))) if id == fx.puts),
        "{outcome:?}"
    );
}

#[test]
fn what_a_const_computes_agrees_with_its_value_form() {
    let mut fx = Fx::new();
    let call = fx.call3(fx.add_u64, 4000, 96);
    let sum = fx.first(call);
    let right = fx.lit(4096);
    let wrong = fx.lit(4095);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = Value::new(ValueKind::Global(fx.u64, Vec::new()));
    let cx = Context::new();
    assert_eq!(strict::agrees(&mut kernel, &cx, sum, right, &ty), Ok(true));
    assert_eq!(strict::agrees(&mut kernel, &cx, sum, wrong, &ty), Ok(false));
}

#[test]
fn a_meta_is_refused() {
    let mut fx = Fx::new();
    let meta = fx.b.meta(0);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = Value::new(ValueKind::Global(fx.u64, Vec::new()));
    let outcome = strict::normalize(&mut kernel, &Context::new(), meta, &ty);
    assert_eq!(why(outcome), Some(Why::Meta));
}

// ---- keys ---------------------------------------------------------------------------

/// `function (x: u64, k: const u64, 0 g: u64) -> u64 { body }`, where `body`
/// is made under those three binders.
fn with_params(fx: &mut Fx, body: impl FnOnce(&mut Fx) -> TermId) -> TermId {
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let word = fx.word();
    let k = fx.key("k", word);
    let word = fx.word();
    let g = fx.b.erased("g", word);
    let body = body(fx);
    fx.b.lam(&[x, k, g], body)
}

/// `scan(input, n)`, with `n` at the place `HERE`.
fn scan(fx: &mut Fx, input: TermId, n: TermId) -> TermId {
    let head = fx.b.global(fx.scan);
    fx.b.app(head, &[input, n])
}

/// The term `n` stands at `HERE`.
fn here(fx: &mut Fx, n: TermId) -> TermId {
    match fx.b.store.term(n) {
        Some(term) => fx.b.add_at(term, HERE),
        None => n,
    }
}

fn typed(fx: &Fx, term: TermId) -> Result<(), Refusal> {
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    type_of(&mut kernel, &Context::new(), term).map(|_| ())
}

#[test]
fn a_key_takes_a_literal_a_key_and_a_ghost() {
    let mut fx = Fx::new();
    for pick in [None, Some(1), Some(0)] {
        let term = with_params(&mut fx, |fx| {
            let x = fx.b.var(2);
            let n = match pick {
                None => fx.lit(8),
                Some(ix) => fx.b.var(ix),
            };
            scan(fx, x, n)
        });
        assert_eq!(typed(&fx, term), Ok(()), "{pick:?}");
    }
}

#[test]
fn a_key_given_a_runtime_variable_is_refused() {
    let mut fx = Fx::new();
    let term = with_params(&mut fx, |fx| {
        let x = fx.b.var(2);
        let n = fx.b.var(2);
        let n = here(fx, n);
        scan(fx, x, n)
    });
    let refusal = typed(&fx, term).err();
    assert_eq!(refusal.map(|r| r.why), Some(Why::Key));
    assert_eq!(refusal.map(|r| r.origin), Some(HERE));
}

#[test]
fn a_binding_is_closed_when_its_value_is() {
    let mut fx = Fx::new();
    for runtime in [false, true] {
        let term = with_params(&mut fx, |fx| {
            let value = if runtime { fx.b.var(2) } else { fx.lit(5) };
            let word = fx.word();
            // Under the binding: [x, k, g, y].
            let x = fx.b.var(3);
            let y = fx.b.var(0);
            let y = here(fx, y);
            let body = scan(fx, x, y);
            fx.b.let_in("y", word, value, body)
        });
        let found = typed(&fx, term).err().map(|r| r.why);
        let wanted = if runtime { Some(Why::Key) } else { None };
        assert_eq!(found, wanted, "runtime: {runtime}");
    }
}

#[test]
fn a_pattern_binds_closed_names_from_a_closed_value_only() {
    let mut fx = Fx::new();
    for runtime in [false, true] {
        let term = with_params(&mut fx, |fx| {
            let word = fx.word();
            let a = fx.b.binder(Mark::Many, "a", word);
            let word = fx.word();
            let c = fx.b.binder(Mark::Many, "c", word);
            let ty = fx.b.tuple_ty(&[a, c]);
            let first = if runtime { fx.b.var(2) } else { fx.lit(3) };
            let second = if runtime { fx.b.var(2) } else { fx.lit(4) };
            let pair = fx.b.tuple(ty, &[first, second]);
            // In the branch: [x, k, g, a, c, same].
            let x = fx.b.var(5);
            let c = fx.b.var(1);
            let c = here(fx, c);
            let body = scan(fx, x, c);
            let motive = fx.word();
            let arms = [Arm {
                ctor: None,
                names: &["a", "c"],
                body,
            }];
            let matched = fx.b.match_full(pair, None, "pair", motive, &arms, None);
            // The branch has the hypothesis `Eq(pair, (a, c))` after its
            // fields (`lang.md` 2.6), under [x, k, g, a, c].
            let first = if runtime { fx.b.var(4) } else { fx.lit(3) };
            let second = if runtime { fx.b.var(4) } else { fx.lit(4) };
            let pair = fx.b.tuple(ty, &[first, second]);
            let a = fx.b.var(1);
            let c = fx.b.var(0);
            let fields = fx.b.tuple(ty, &[a, c]);
            let Some(eq) = fx.b.signature.builtins().eq else {
                panic!("the prelude has Eq");
            };
            let eq = fx.b.type_con(eq);
            let same = fx.b.app(eq, &[ty, pair, fields]);
            let same = fx.b.erased("same", same);
            fx.b.with_hypotheses(matched, 0, &[same])
        });
        let found = typed(&fx, term).err().map(|r| r.why);
        let wanted = if runtime { Some(Why::Key) } else { None };
        assert_eq!(found, wanted, "runtime: {runtime}");
    }
}

#[test]
fn a_key_in_an_erased_position_is_not_looked_at() {
    // let 0 y: u64 = scan(x, x); scan(x, 8)
    let mut fx = Fx::new();
    let term = with_params(&mut fx, |fx| {
        let x = fx.b.var(2);
        let n = fx.b.var(2);
        let value = scan(fx, x, n);
        let x = fx.b.var(3);
        let eight = fx.lit(8);
        let body = scan(fx, x, eight);
        let ty = fx.word();
        let name = fx.b.name("y");
        let id = fx.b.store.add_let(LetData {
            name,
            ty,
            written: Written::Ghost,
            twin_of: None,
            value,
            body,
        });
        fx.b.add(Term::Let(id))
    });
    assert_eq!(typed(&fx, term), Ok(()));
}
