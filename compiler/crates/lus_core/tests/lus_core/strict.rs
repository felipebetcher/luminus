//! The strict evaluator of `constant` (`lang.md` 2.15), on terms built by hand
//! with `lus_core::testing`: a loop turns in place, and what is erased in it
//! is not run and not carried; a recursion that is not in tail position is
//! linear in its steps; one step is one reduction; a function is a value form
//! only when it captures no runtime variable; a binding whose value may not
//! end is not erased (`lang.md` 2.8); and the limits cut an evaluation short.

use lus_core::eval::{Cx, eval};
use lus_core::print::PrintOptions;
use lus_core::strict::{self, Limit, NESTING_LIMIT, STEP_LIMIT, Scope, Stop, Stuck};
use lus_core::testing::{Builder, Prelude};
use lus_core::value::{Env, Value};
use lus_term::error::CoreError;
use lus_term::ids::{Class, CtorId, DecidedId, GlobalId, Ix, Lvl, Mark, TermId, TypeConId};
use lus_term::integer::{IntegerType, Operation};
use lus_term::library::{Found, Known};
use lus_term::term::{Binder, FixKind, SortClass, Term, Unfold};
use lus_testkit::with_big_stack;

// ---- the fixture -----------------------------------------------------------

/// `Natural` in binary with `natural_sum` and `truncated_difference`, and the pieces of `fixed_integers.lus`
/// the equations read: `u64`, `natural`, `NaturalLess`, `Equal`, `Decision`, `Result`, the keys
/// `Sign` and `Width`, the operations `fixed_integer_sum`, `fixed_integer_difference`, `less` and
/// `equal` and the checked form `checked_sum` (`lang.md` 2.11 and 2.12), and the
/// decided holes of the proofs their equations give on literals. The
/// operands are of `u64`: the rules read the literals and never the type of
/// an operand. `puts` has no equation, and `Fuel` is a type of class `ghost`, the
/// type of an erased fuel.
struct Fx {
    b: Builder,
    nat: TermId,
    u64: GlobalId,
    nat_of: GlobalId,
    lt: GlobalId,
    not: GlobalId,
    eq: TypeConId,
    refl: CtorId,
    dec: TypeConId,
    yes: CtorId,
    no: CtorId,
    sign: TypeConId,
    unsigned: CtorId,
    width: TypeConId,
    w64: CtorId,
    add_exact: GlobalId,
    sub_exact: GlobalId,
    lt_op: GlobalId,
    eq_op: GlobalId,
    add_checked: GlobalId,
    puts: GlobalId,
    fuel: TypeConId,
    more: CtorId,
}

impl Fx {
    fn new() -> Fx {
        let p = Prelude::new(true);
        let nat = p.nat_ty;
        let mut b = p.b;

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
        b.declare_ctor(result, "ok", &[value], &[]);
        let e_var = b.var(0);
        let reason = b.binder(Mark::Many, "reason", e_var);
        b.declare_ctor(result, "error", &[reason], &[]);

        // Fuel = ghost type { More(below: Fuel) }: erased, of one constructor, and
        // taken apart each turn, as the accessibility proof of a loop is.
        let fuel = b.declare_type_of("Fuel", &[], &[], Some(Class::Zero));
        let fuel_ty = b.type_con(fuel);
        let below = b.erased("below", fuel_ty);
        let more = b.declare_ctor(fuel, "More", &[below], &[]);

        let mut fx = Fx {
            b,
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
            sign,
            unsigned,
            width,
            w64,
            add_exact: GlobalId::new(0),
            sub_exact: GlobalId::new(0),
            lt_op: GlobalId::new(0),
            eq_op: GlobalId::new(0),
            add_checked: GlobalId::new(0),
            puts: GlobalId::new(0),
            fuel,
            more,
        };
        let builtins = fx.b.signature.builtins_mut();
        builtins.set(Known::PreludeTruncatedDifference, Found::Global(sub));
        fx.declare_externs(result);
        let builtins = fx.b.signature.builtins_mut();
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
            let (a, b) = (fx.b.var(1), fx.b.var(0));
            let head = fx.b.type_con(fx.eq);
            let fact = fx.b.app(head, &[word, a, b]);
            fx.not_of(fact)
        });
        let add_misses = self.hole(|fx| fx.on_two(lt, 0, 1));
        let equations = &mut self.b.signature.builtins_mut().equations_mut();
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
        let ty = self.b.pi(&binders, goal);
        let hole = self.b.decided(ty);
        match self.b.store.term(hole) {
            Some(Term::Decided(id)) => id,
            _ => panic!("a decided hole is no hole"),
        }
    }

    fn not_of(&mut self, term: TermId) -> TermId {
        let head = self.b.global(self.not);
        self.b.app(head, &[term])
    }

    fn word(&mut self) -> TermId {
        let u64 = self.u64;
        self.b.global(u64)
    }

    fn nat_of(&mut self, term: TermId) -> TermId {
        let nat_of = self.nat_of;
        self.b.nat_of(nat_of, term)
    }

    fn eq_nat(&mut self, left: TermId, right: TermId) -> TermId {
        let head = self.b.type_con(self.eq);
        let nat = self.nat;
        self.b.app(head, &[nat, left, right])
    }

    /// `global(natural(a), natural(b))` of two variables.
    fn on_two(&mut self, global: GlobalId, a: u32, b: u32) -> TermId {
        let a = self.b.var(a);
        let a = self.nat_of(a);
        let b = self.b.var(b);
        let b = self.nat_of(b);
        let head = self.b.global(global);
        self.b.app(head, &[a, b])
    }

    /// `(value: u64, ghost equal: Equal(Natural, natural(value), sides))`.
    fn pair_type(&mut self, name: &str, sides: impl FnOnce(&mut Fx) -> TermId) -> TermId {
        let word = self.word();
        let value = self.b.binder(Mark::Many, name, word);
        let this = self.b.var(0);
        let left = self.nat_of(this);
        let right = sides(self);
        let equality = self.eq_nat(left, right);
        let eq = self.b.erased("equal", equality);
        self.b.tuple_ty(&[value, eq])
    }

    fn declare_externs(&mut self, result: TypeConId) {
        let builtins = *self.b.signature.builtins();
        let (Some(add), Some(sub)) = (
            builtins.global(Known::PreludeNaturalSum),
            builtins.global(Known::PreludeTruncatedDifference),
        ) else {
            return;
        };
        let lt = self.lt;

        let binders = self.integers_and_proof(lt);
        let ty = self.pair_type("sum", |fx| fx.on_two(add, 3, 2));
        let ty = self.b.pi(&binders, ty);
        self.add_exact = self.b.declare("fixed_integer_sum", ty);

        let binders = self.integers_and_proof(lt);
        let ty = self.pair_type("diff", |fx| fx.on_two(sub, 3, 2));
        let ty = self.b.pi(&binders, ty);
        self.sub_exact = self.b.declare("fixed_integer_difference", ty);

        let binders = self.integers();
        let fact = self.on_two(lt, 1, 0);
        let head = self.b.type_con(self.dec);
        let ty = self.b.app(head, &[fact]);
        let ty = self.b.pi(&binders, ty);
        self.lt_op = self.b.declare("less", ty);

        let binders = self.integers();
        let word = self.word();
        let a = self.b.var(1);
        let b = self.b.var(0);
        let head = self.b.type_con(self.eq);
        let fact = self.b.app(head, &[word, a, b]);
        let head = self.b.type_con(self.dec);
        let ty = self.b.app(head, &[fact]);
        let ty = self.b.pi(&binders, ty);
        self.eq_op = self.b.declare("equal", ty);

        let binders = self.integers();
        let pair = self.pair_type("sum", |fx| fx.on_two(add, 2, 1));
        let fact = self.on_two(lt, 1, 0);
        let head = self.b.type_con(result);
        let ty = self.b.app(head, &[pair, fact]);
        let ty = self.b.pi(&binders, ty);
        self.add_checked = self.b.declare("add_checked", ty);

        let word = self.word();
        let x = self.b.binder(Mark::Many, "x", word);
        let word = self.word();
        let ty = self.b.pi(&[x], word);
        self.puts = self.b.declare("puts", ty);
    }

    /// `(ghost sign: Sign, ghost width: Width, a: u64, b: u64)`: the keys are
    /// erased, and read all the same (`lang.md` 2.11).
    fn integers(&mut self) -> Vec<Binder> {
        let sign_ty = self.b.type_con(self.sign);
        let sign = self.b.erased("sign", sign_ty);
        let width_ty = self.b.type_con(self.width);
        let width = self.b.erased("width", width_ty);
        let word = self.word();
        let a = self.b.binder(Mark::Many, "a", word);
        let word = self.word();
        let b = self.b.binder(Mark::Many, "b", word);
        vec![sign, width, a, b]
    }

    /// `(ghost sign: Sign, ghost width: Width, a: u64, b: u64, ghost fact: NaturalLess(natural(a),
    /// natural(b)))`.
    fn integers_and_proof(&mut self, lt: GlobalId) -> Vec<Binder> {
        let mut binders = self.integers();
        let fact = self.on_two(lt, 1, 0);
        binders.push(self.b.erased("fact", fact));
        binders
    }

    /// `global(.Unsigned, .Bits64, a, b)`, and the proofs after them.
    fn operation(&mut self, global: GlobalId, a: TermId, b: TermId, proofs: &[TermId]) -> TermId {
        let sign = self.b.ctor(self.unsigned);
        let width = self.b.ctor(self.w64);
        let mut args = vec![sign, width, a, b];
        args.extend_from_slice(proofs);
        self.call(global, &args)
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

    /// `global(arguments)`.
    fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        let head = self.b.global(global);
        self.b.app(head, args)
    }

    /// `left - right`: `fixed_integer_difference(.Unsigned, .Bits64, left, right, proof).difference`.
    fn minus(&mut self, left: TermId, right: TermId) -> TermId {
        let proof = self.proof();
        let call = self.operation(self.sub_exact, left, right, &[proof]);
        self.b.proj(call, 0, "diff")
    }

    /// `left + right`: `fixed_integer_sum(.Unsigned, .Bits64, left, right, proof).sum`.
    fn plus(&mut self, left: TermId, right: TermId) -> TermId {
        let proof = self.proof();
        let call = self.operation(self.add_exact, left, right, &[proof]);
        self.b.proj(call, 0, "sum")
    }

    /// `match 0 < n { .Yes(_) { more } .No(_) { done } }`, where `more` and
    /// `done` stand under the one field of their branch.
    fn while_positive(&mut self, n: TermId, more: TermId, done: TermId) -> TermId {
        let zero = self.lit(0);
        let test = self.operation(self.lt_op, zero, n, &[]);
        let motive = self.word();
        self.b
            .match_on(test, self.dec, motive, &[(self.yes, more), (self.no, done)])
    }

    /// The type of a `Fuel`, and the variable of the scope that holds one.
    fn fuel_type(&mut self) -> TermId {
        self.b.type_con(self.fuel)
    }

    /// `loop count(n: u64, total: u64, ghost fuel: Fuel) -> u64`, which adds
    /// `n + (n - 1) + ... + 1` to `total` and gives each turn the fuel
    /// `fuel.below(n)`, applied to `(n = turns, total = 0, fuel = f)` where `f`
    /// is the variable of the scope at index `fuel_at`.
    fn counting_loop(&mut self, turns: u64, fuel_at: u32) -> TermId {
        self.counting_loop_giving(turns, fuel_at, false)
    }

    /// The same loop, which gives `(value = total, ghost left = fuel)` when it is
    /// done when `keep` says so.
    fn counting_loop_giving(&mut self, turns: u64, fuel_at: u32, keep: bool) -> TermId {
        let word = self.word();
        let n = self.b.binder(Mark::Many, "n", word);
        let word = self.word();
        let total = self.b.binder(Mark::Many, "total", word);
        let fuel_ty = self.fuel_type();
        let fuel = self.b.erased("fuel", fuel_ty);
        // In the body: count 0, fuel 1, total 2, n 3; in a branch every one
        // is one further, under the field of `.Yes` or `.No`.
        let n_now = self.b.var(3);
        let (itself, fuel_in, total_in, n_in) =
            (self.b.var(1), self.b.var(2), self.b.var(3), self.b.var(4));
        let one = self.lit(1);
        let next_n = self.minus(n_in, one);
        let next_total = self.plus(total_in, n_in);
        let below = self.b.proj(fuel_in, 0, "below");
        let next_fuel = self.b.app(below, &[n_in]);
        let again = self.b.app(itself, &[next_n, next_total, next_fuel]);
        let (done, result) = if keep {
            let result = self.kept_fuel();
            let (total, fuel) = (self.b.var(3), self.b.var(2));
            (self.b.tuple(result, &[total, fuel]), self.kept_fuel())
        } else {
            (self.b.var(3), self.word())
        };
        let body = self.while_positive(n_now, again, done);
        let fix = self.b.fix_of_kind(
            "count",
            FixKind::Loop,
            &[n, total, fuel],
            result,
            body,
            Unfold::Transparent,
        );
        let start = self.lit(turns);
        let zero = self.lit(0);
        let f = self.b.var(fuel_at);
        self.b.app(fix, &[start, zero, f])
    }

    /// `(value: u64, ghost left: Fuel)`.
    fn kept_fuel(&mut self) -> TermId {
        let word = self.word();
        let value = self.b.binder(Mark::Many, "value", word);
        let fuel_ty = self.fuel_type();
        let left = self.b.erased("left", fuel_ty);
        self.b.tuple_ty(&[value, left])
    }

    /// `loop count(n: u64, ghost fuel: Fuel) -> u64`, which takes its fuel apart
    /// each turn, `match fuel { .More(below) { ... self(n - 1, below) } }`,
    /// applied to `(n = turns, fuel = f)` where `f` is the variable of the
    /// scope at index `fuel_at`.
    fn taking_fuel_apart(&mut self, turns: u64, fuel_at: u32) -> TermId {
        let word = self.word();
        let n = self.b.binder(Mark::Many, "n", word);
        let fuel_ty = self.fuel_type();
        let fuel = self.b.erased("fuel", fuel_ty);
        // Under `.More(below)`: below 0, count 1, fuel 2, n 3; in a branch of
        // the test every one is one further.
        let n_now = self.b.var(3);
        let (below, itself, n_in) = (self.b.var(1), self.b.var(2), self.b.var(4));
        let one = self.lit(1);
        let next_n = self.minus(n_in, one);
        let again = self.b.app(itself, &[next_n, below]);
        let done = self.b.var(4);
        let turn = self.while_positive(n_now, again, done);
        let scrutinee = self.b.var(1);
        let motive = self.word();
        let body = self
            .b
            .match_on(scrutinee, self.fuel, motive, &[(self.more, turn)]);
        let result = self.word();
        let fix = self.b.fix_of_kind(
            "count",
            FixKind::Loop,
            &[n, fuel],
            result,
            body,
            Unfold::Transparent,
        );
        let start = self.lit(turns);
        let f = self.b.var(fuel_at);
        self.b.app(fix, &[start, f])
    }

    /// `function down(n: u64) -> u64 { if 0 < n { n + down(n - 1) } else { 0 } }`
    /// applied to `depth`: every call but the last waits on the next.
    fn sum_down(&mut self, depth: u64) -> TermId {
        let word = self.word();
        let n = self.b.binder(Mark::Many, "n", word);
        // In the body: down 0, n 1; in a branch: down 1, n 2.
        let n_now = self.b.var(1);
        let (itself, n_in) = (self.b.var(1), self.b.var(2));
        let one = self.lit(1);
        let smaller = self.minus(n_in, one);
        let inner = self.b.app(itself, &[smaller]);
        let more = self.plus(n_in, inner);
        let done = self.lit(0);
        let body = self.while_positive(n_now, more, done);
        let result = self.word();
        let fix = self.b.fix("down", &[n], result, body, Unfold::Transparent);
        let start = self.lit(depth);
        self.b.app(fix, &[start])
    }
}

// ---- running ---------------------------------------------------------------

/// The scope of a strict evaluation: its variables, their types, which
/// globals may not end, and the limit.
struct At<'r> {
    env: Env<'r>,
    types: Vec<Value<'r>>,
    spin: Vec<GlobalId>,
    limit: u64,
}

impl<'r> At<'r> {
    /// A closed scope, no global that may not end, the limit of `lang.md`
    /// 2.15.
    fn closed() -> At<'r> {
        At {
            env: Env::empty(),
            types: Vec::new(),
            spin: Vec::new(),
            limit: STEP_LIMIT,
        }
    }

    /// A scope of variables, each with its type as a closed term.
    fn of(cx: &Cx<'r>, types: &[TermId]) -> At<'r> {
        let mut at = At::closed();
        for (level, &ty) in types.iter().enumerate() {
            let level = Lvl(u32::try_from(level).unwrap_or(u32::MAX));
            at.env = at.env.push(cx.region(), Value::var(level));
            at.types.push(ok(eval(cx, &Env::empty(), ty)));
        }
        at
    }

    fn run(&self, cx: &Cx<'r>, term: TermId) -> Result<(Value<'r>, u64), Stop> {
        let spin = |id| self.spin.contains(&id);
        let scope = Scope {
            env: &self.env,
            types: &self.types,
            may_not_end: &spin,
            limit: self.limit,
        };
        strict::evaluate(cx, &scope, term)
    }

    fn written(&self, cx: &mut Cx<'r>, term: TermId) -> Result<strict::Normal, Stop> {
        let spin = |id| self.spin.contains(&id);
        let env = self.env;
        let types = self.types.clone();
        let scope = Scope {
            env: &env,
            types: &types,
            may_not_end: &spin,
            limit: self.limit,
        };
        strict::normalize(cx, &scope, term)
    }
}

fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The fixed integer a run gave, and its steps.
fn number(result: Result<(Value, u64), Stop>) -> (u64, u64) {
    match result {
        Ok((value, steps)) => match value.as_integer() {
            Some((IntegerType::U64, number)) => (number, steps),
            _ => panic!("no fixed integer: {value:?}"),
        },
        Err(stop) => panic!("the run stopped: {stop:?}"),
    }
}

/// Why a run stopped.
fn stop(result: Result<(Value, u64), Stop>) -> Stop {
    match result {
        Ok((value, _)) => panic!("the run gave a value: {value:?}"),
        Err(stop) => stop,
    }
}

// ---- a loop turns in place -------------------------------------------------

/// Runs the counting loop of `turns` turns with an erased fuel from the
/// scope, and gives its value and the steps it took.
fn count_with_fuel(turns: u64) -> (u64, u64) {
    let mut fx = Fx::new();
    let term = fx.counting_loop(turns, 0);
    let fuel_ty = fx.fuel_type();
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let at = At::of(&cx, &[fuel_ty]);
    number(at.run(&cx, term))
}

#[test]
fn a_loop_of_a_hundred_thousand_turns_with_an_erased_fuel_takes_seven_steps_a_turn() {
    let (total, steps) = count_with_fuel(100_000);
    assert_eq!(total, 100_000 * 100_001 / 2);
    // Each turn is seven reductions: the call, `<`, the `match`, `-` and its
    // field, `+` and its field. The last turn is the call, `<` and the
    // `match`. The fuel is never run, so the count is linear in the turns.
    assert_eq!(steps, 7 * 100_000 + 3);
}

#[test]
fn the_steps_of_a_loop_grow_as_its_turns() {
    let (_, few) = count_with_fuel(1_000);
    let (_, more) = count_with_fuel(2_000);
    let (_, most) = count_with_fuel(4_000);
    assert_eq!(more - few, 7 * 1_000);
    assert_eq!(most - more, 7 * 2_000);
}

#[test]
fn an_erased_fuel_is_made_only_when_the_value_written_back_holds_it() {
    // No turn runs the fuel; the value the loop gives holds it as an erased
    // field, and writing that value back makes the whole chain of `below`.
    let mut fx = Fx::new();
    let term = fx.counting_loop_giving(3, 0, true);
    let fuel_ty = fx.fuel_type();
    let region = lus_core::region::Region::new();
    let mut cx = fx.b.take_cx(&region);
    let at = At::of(&cx, &[fuel_ty]);
    let normal = match at.written(&mut cx, term) {
        Ok(normal) => normal,
        Err(stop) => panic!("the run stopped: {stop:?}"),
    };
    assert_eq!(normal.steps, 7 * 3 + 3);
    assert_eq!(
        fx.b.print_in(&cx, normal.term),
        "(6, #0.below(3).below(2).below(1))"
    );
}

#[test]
fn a_match_on_an_erased_fuel_takes_its_one_branch_without_running_it() {
    // The fuel is a variable of the scope, which no run can take apart; the
    // `match` on it is erased, so its one branch is taken each turn and its
    // field is the fuel's own, never made.
    let mut fx = Fx::new();
    let term = fx.taking_fuel_apart(10_000, 0);
    let fuel_ty = fx.fuel_type();
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let at = At::of(&cx, &[fuel_ty]);
    let (left, steps) = number(at.run(&cx, term));
    assert_eq!(left, 0);
    // A turn: the call, the `match` on the fuel, `<`, its `match`, `-` and
    // its field; the last is the call, the two `match`es and `<`.
    assert_eq!(steps, 6 * 10_000 + 4);
}

// ---- a recursion that is not in tail position ------------------------------

#[test]
fn a_recursion_that_is_not_in_tail_position_is_linear_in_its_steps() {
    let mut counts = Vec::new();
    for depth in [100, 200, 400] {
        let mut fx = Fx::new();
        let term = fx.sum_down(depth);
        let region = lus_core::region::Region::new();
        let cx = fx.b.take_cx(&region);
        let (total, steps) = number(At::closed().run(&cx, term));
        assert_eq!(total, depth * (depth + 1) / 2);
        counts.push(steps);
    }
    // The same seven reductions a level as the loop has a turn.
    assert_eq!(counts, vec![703, 1_403, 2_803]);
}

#[test]
fn a_recursion_deeper_than_the_nesting_limit_is_cut_short() {
    assert_eq!(NESTING_LIMIT, 2_000);
    // The evaluator nests on the machine stack, which the compiler makes
    // big; a test thread's is small.
    let stopped = with_big_stack(|| {
        let mut fx = Fx::new();
        let term = fx.sum_down(u64::from(NESTING_LIMIT));
        let region = lus_core::region::Region::new();
        let cx = fx.b.take_cx(&region);
        stop(At::closed().run(&cx, term))
    });
    assert_eq!(stopped, Stop::CutShort(Limit::Calls));
}

#[test]
fn a_recursion_just_under_the_nesting_limit_runs() {
    // Each level waits on two evaluations, the field of `+` and its second
    // argument, so the limit is reached at half as many levels.
    let depth = u64::from(NESTING_LIMIT) / 2 - 10;
    let (total, _) = with_big_stack(|| {
        let mut fx = Fx::new();
        let term = fx.sum_down(depth);
        let region = lus_core::region::Region::new();
        let cx = fx.b.take_cx(&region);
        number(At::closed().run(&cx, term))
    });
    assert_eq!(total, depth * (depth + 1) / 2);
}

// ---- one step is one reduction ---------------------------------------------

// One step is one reduction: a function called on its arguments, a global
// unfolded, a `match` that takes a branch, a projection, a rule on literals.
// The kernel's strict evaluator counts the same reductions, so every count
// below is also the one it gives on the same term, and a `constant` cut short in
// one is cut short in the other (`lang.md` 2.15).

/// The steps a closed term takes.
fn steps_of(fx: Fx, term: TermId) -> u64 {
    let mut fx = fx;
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    match At::closed().run(&cx, term) {
        Ok((_, steps)) => steps,
        Err(stop) => panic!("the run stopped: {stop:?}"),
    }
}

#[test]
fn a_literal_and_a_constructor_take_no_step() {
    let mut fx = Fx::new();
    let term = fx.lit(7);
    assert_eq!(steps_of(fx, term), 0);
    let mut fx = Fx::new();
    let seven = fx.lit(7);
    let pair_ty = fx.pair_type("value", |fx| fx.b.var(0));
    let refl = fx.b.ctor(fx.refl);
    let pair = fx.b.tuple(pair_ty, &[seven, refl]);
    assert_eq!(steps_of(fx, pair), 0);
}

#[test]
fn a_function_called_on_its_arguments_is_one_step() {
    // (function (x: u64) -> u64 { x })(7)
    let mut fx = Fx::new();
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let body = fx.b.var(0);
    let identity = fx.b.lam(&[x], body);
    let seven = fx.lit(7);
    let call = fx.b.app(identity, &[seven]);
    assert_eq!(steps_of(fx, call), 1);
}

#[test]
fn a_rule_on_literals_is_one_step_and_its_field_another() {
    let mut fx = Fx::new();
    let (a, b) = (fx.lit(4000), fx.lit(96));
    let sum = fx.plus(a, b);
    assert_eq!(steps_of(fx, sum), 2);
    let mut fx = Fx::new();
    let (a, b) = (fx.lit(3), fx.lit(4));
    let less = fx.operation(fx.lt_op, a, b, &[]);
    assert_eq!(steps_of(fx, less), 1);
}

#[test]
fn a_match_that_takes_a_branch_is_one_step() {
    // match 3 < 4 { .Yes(_) { 1 } .No(_) { 2 } }: the rule and the match.
    let mut fx = Fx::new();
    let three = fx.lit(3);
    let (one, two) = (fx.lit(1), fx.lit(2));
    let four = fx.lit(4);
    let test = fx.operation(fx.lt_op, three, four, &[]);
    let motive = fx.word();
    let term =
        fx.b.match_on(test, fx.dec, motive, &[(fx.yes, one), (fx.no, two)]);
    assert_eq!(steps_of(fx, term), 2);
}

#[test]
fn a_global_unfolded_is_one_step_each_time_it_is_named() {
    // k: u64 = 5; k + k: two unfoldings, the rule and its field.
    let mut fx = Fx::new();
    let word = fx.word();
    let five = fx.lit(5);
    let k = fx.b.define("k", word, five);
    let (left, right) = (fx.b.global(k), fx.b.global(k));
    let sum = fx.plus(left, right);
    assert_eq!(steps_of(fx, sum), 4);
}

#[test]
fn a_top_level_function_called_is_its_unfolding_and_its_call() {
    // twice = function (x: u64) -> u64 { x + x }; twice(3)
    let mut fx = Fx::new();
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let word = fx.word();
    let ty = fx.b.pi(&[x], word);
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let (left, right) = (fx.b.var(0), fx.b.var(0));
    let body = fx.plus(left, right);
    let lam = fx.b.lam(&[x], body);
    let twice = fx.b.define("twice", ty, lam);
    let three = fx.lit(3);
    let call = fx.call(twice, &[three]);
    assert_eq!(steps_of(fx, call), 4);
}

#[test]
fn a_binding_takes_no_step_and_an_erased_one_is_not_run() {
    // x: u64 = 2 + 3; 0 y: u64 = puts(x); x: the erased binding would be
    // stuck at `puts`, and it is never run.
    let mut fx = Fx::new();
    let (two, three) = (fx.lit(2), fx.lit(3));
    let value = fx.plus(two, three);
    let word = fx.word();
    let x_now = fx.b.var(0);
    let stuck = fx.call(fx.puts, &[x_now]);
    let body = fx.b.var(1);
    let word_again = fx.word();
    let inner = erased_let(&mut fx.b, "y", word_again, stuck, body);
    let term = fx.b.let_in("x", word, value, inner);
    let mut fx = fx;
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let (total, steps) = number(At::closed().run(&cx, term));
    assert_eq!(total, 5);
    assert_eq!(steps, 2);
}

/// `ghost name: ty = value; body`.
fn erased_let(b: &mut Builder, name: &str, ty: TermId, value: TermId, body: TermId) -> TermId {
    let term = b.let_in(name, ty, value, body);
    let Some(Term::Let(id)) = b.store.term(term) else {
        return term;
    };
    let Some(mut data) = b.store.let_data(id) else {
        return term;
    };
    data.written = lus_term::term::Written::Ghost;
    let made = b.store.add_let(data);
    b.add(Term::Let(made))
}

#[test]
fn an_erased_argument_is_not_run() {
    // (function (x: u64, 0 y: u64) -> u64 { x })(1, puts(2))
    let mut fx = Fx::new();
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let word = fx.word();
    let y = fx.b.erased("y", word);
    let body = fx.b.var(1);
    let first = fx.b.lam(&[x, y], body);
    let (one, two) = (fx.lit(1), fx.lit(2));
    let stuck = fx.call(fx.puts, &[two]);
    let call = fx.b.app(first, &[one, stuck]);
    assert_eq!(steps_of(fx, call), 1);
}

// ---- a function captures no runtime variable -------------------------------

#[test]
fn a_function_that_captures_a_runtime_variable_is_stuck_at_it() {
    // In the scope of `x: u64`: function (y: u64) -> u64 { x }.
    let mut fx = Fx::new();
    let word = fx.word();
    let y = fx.b.binder(Mark::Many, "y", word);
    let body = fx.b.var(1);
    let lam = fx.b.lam(&[y], body);
    let word = fx.word();
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let at = At::of(&cx, &[word]);
    assert_eq!(stop(at.run(&cx, lam)), Stop::Stuck(Stuck::Var(Lvl(0))));
}

#[test]
fn a_function_made_by_a_call_on_a_runtime_variable_is_stuck_at_it() {
    // make = function (n: u64) -> function (y: u64) -> u64 { n };
    // in the scope of `x: u64`: make(x).
    let mut fx = Fx::new();
    let word = fx.word();
    let y = fx.b.binder(Mark::Many, "y", word);
    let word = fx.word();
    let adder = fx.b.pi(&[y], word);
    let word = fx.word();
    let n = fx.b.binder(Mark::Many, "n", word);
    let ty = fx.b.pi(&[n], adder);
    let word = fx.word();
    let y = fx.b.binder(Mark::Many, "y", word);
    let captured = fx.b.var(1);
    let inner = fx.b.lam(&[y], captured);
    let word = fx.word();
    let n = fx.b.binder(Mark::Many, "n", word);
    let outer = fx.b.lam(&[n], inner);
    let make = fx.b.define("make", ty, outer);
    let x = fx.b.var(0);
    let call = fx.call(make, &[x]);
    let word = fx.word();
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let at = At::of(&cx, &[word]);
    assert_eq!(stop(at.run(&cx, call)), Stop::Stuck(Stuck::Var(Lvl(0))));
}

#[test]
fn a_function_that_captures_a_computed_value_is_a_value_form() {
    // make(n = 2 + 3): the function holds 5, which is no runtime variable.
    let mut fx = Fx::new();
    let word = fx.word();
    let y = fx.b.binder(Mark::Many, "y", word);
    let word = fx.word();
    let n = fx.b.binder(Mark::Many, "n", word);
    let captured = fx.b.var(1);
    let inner = fx.b.lam(&[y], captured);
    let outer = fx.b.lam(&[n], inner);
    let (two, three) = (fx.lit(2), fx.lit(3));
    let five = fx.plus(two, three);
    let call = fx.b.app(outer, &[five]);
    let word = fx.word();
    let mut fx = fx;
    let region = lus_core::region::Region::new();
    let mut cx = fx.b.take_cx(&region);
    let at = At::of(&cx, &[word]);
    let normal = match at.written(&mut cx, call) {
        Ok(normal) => normal,
        Err(stop) => panic!("the run stopped: {stop:?}"),
    };
    assert_eq!(fx.b.print_in(&cx, normal.term), "function (y: u64) { 5; }");
}

#[test]
fn a_function_that_captures_an_erased_variable_is_a_value_form() {
    // In the scope of `ghost f: Fuel`: function (y: u64) -> Fuel { f }.
    let mut fx = Fx::new();
    let word = fx.word();
    let y = fx.b.binder(Mark::Many, "y", word);
    let body = fx.b.var(1);
    let lam = fx.b.lam(&[y], body);
    let fuel_ty = fx.fuel_type();
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let at = At::of(&cx, &[fuel_ty]);
    assert!(at.run(&cx, lam).is_ok());
}

#[test]
fn a_local_function_that_captures_a_runtime_variable_is_stuck_at_it() {
    // In the scope of `x: u64`: function f(y: u64) -> u64 { x }.
    let mut fx = Fx::new();
    let word = fx.word();
    let y = fx.b.binder(Mark::Many, "y", word);
    // In the body: f 0, y 1, x 2.
    let body = fx.b.var(2);
    let result = fx.word();
    let fix = fx.b.fix("f", &[y], result, body, Unfold::Transparent);
    let word = fx.word();
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let at = At::of(&cx, &[word]);
    assert_eq!(stop(at.run(&cx, fix)), Stop::Stuck(Stuck::Var(Lvl(0))));
}

#[test]
fn a_function_that_captures_a_function_that_captures_is_stuck_too() {
    // In the scope of `x: u64`:
    // g = function (y: u64) -> u64 { x }; function (z: u64) -> u64 { g(z) }.
    let mut fx = Fx::new();
    let word = fx.word();
    let y = fx.b.binder(Mark::Many, "y", word);
    let body = fx.b.var(1);
    let g = fx.b.lam(&[y], body);
    let word = fx.word();
    let z = fx.b.binder(Mark::Many, "z", word);
    let (g_in, z_in) = (fx.b.var(1), fx.b.var(0));
    let call = fx.b.app(g_in, &[z_in]);
    let outer = fx.b.lam(&[z], call);
    let word = fx.word();
    let y2 = fx.b.binder(Mark::Many, "y", word);
    let word = fx.word();
    let g_ty = fx.b.pi(&[y2], word);
    let term = fx.b.let_in("g", g_ty, g, outer);
    let word = fx.word();
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let at = At::of(&cx, &[word]);
    assert_eq!(stop(at.run(&cx, term)), Stop::Stuck(Stuck::Var(Lvl(0))));
}

// ---- a binding that may not end --------------------------------------------

/// `spin = function (x: u64) -> u64 { x }`, which the scope says may not
/// end, and the fixture it stands in.
fn with_spin() -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let word = fx.word();
    let ty = fx.b.pi(&[x], word);
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let body = fx.b.var(0);
    let lam = fx.b.lam(&[x], body);
    let spin = fx.b.define("spin", ty, lam);
    (fx, spin)
}

#[test]
fn an_erased_binding_whose_value_may_not_end_is_run_and_stuck_there() {
    // 0 y: u64 = spin(1); 2: the binding runs where it is written whatever
    // its class (`lang.md` 2.8).
    let (mut fx, spin) = with_spin();
    let one = fx.lit(1);
    let value = fx.call(spin, &[one]);
    let word = fx.word();
    let two = fx.lit(2);
    let term = erased_let(&mut fx.b, "y", word, value, two);
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let mut at = At::closed();
    at.spin.push(spin);
    assert_eq!(stop(at.run(&cx, term)), Stop::Stuck(Stuck::MayNotEnd(spin)));
}

#[test]
fn an_erased_binding_that_only_names_what_may_not_end_is_stuck_there() {
    // 0 f: function (x: u64) -> u64 = spin; 2: a mention is enough.
    let (mut fx, spin) = with_spin();
    let value = fx.b.global(spin);
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let word = fx.word();
    let ty = fx.b.pi(&[x], word);
    let two = fx.lit(2);
    let term = erased_let(&mut fx.b, "f", ty, value, two);
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let mut at = At::closed();
    at.spin.push(spin);
    assert_eq!(stop(at.run(&cx, term)), Stop::Stuck(Stuck::MayNotEnd(spin)));
}

#[test]
fn a_binding_whose_value_may_not_end_is_stuck_there() {
    let (mut fx, spin) = with_spin();
    let one = fx.lit(1);
    let value = fx.call(spin, &[one]);
    let word = fx.word();
    let two = fx.lit(2);
    let term = fx.b.let_in("y", word, value, two);
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let mut at = At::closed();
    at.spin.push(spin);
    assert_eq!(stop(at.run(&cx, term)), Stop::Stuck(Stuck::MayNotEnd(spin)));
}

#[test]
fn an_erased_argument_that_may_not_end_is_not_run() {
    // (function (x: u64, 0 y: u64) -> u64 { x })(1, spin(2)): an argument is
    // no binding, and an erased one never runs.
    let (mut fx, spin) = with_spin();
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let word = fx.word();
    let y = fx.b.erased("y", word);
    let body = fx.b.var(1);
    let first = fx.b.lam(&[x, y], body);
    let (one, two) = (fx.lit(1), fx.lit(2));
    let never = fx.call(spin, &[two]);
    let call = fx.b.app(first, &[one, never]);
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let mut at = At::closed();
    at.spin.push(spin);
    assert_eq!(number(at.run(&cx, call)).0, 1);
}

// ---- what stops it ---------------------------------------------------------

#[test]
fn an_extern_with_no_equation_stops_it() {
    let mut fx = Fx::new();
    let two = fx.lit(2);
    let call = fx.call(fx.puts, &[two]);
    let puts = fx.puts;
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    assert_eq!(
        stop(At::closed().run(&cx, call)),
        Stop::Stuck(Stuck::Extern(puts))
    );
}

#[test]
fn a_rule_on_a_runtime_variable_stops_at_the_variable() {
    // In the scope of `x: u64`: x + 1.
    let mut fx = Fx::new();
    let (x, one) = (fx.b.var(0), fx.lit(1));
    let sum = fx.plus(x, one);
    let word = fx.word();
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let at = At::of(&cx, &[word]);
    assert_eq!(stop(at.run(&cx, sum)), Stop::Stuck(Stuck::Var(Lvl(0))));
}

#[test]
fn a_run_past_its_limit_is_cut_short() {
    let mut fx = Fx::new();
    let term = fx.counting_loop(1_000, 0);
    let fuel_ty = fx.fuel_type();
    let region = lus_core::region::Region::new();
    let cx = fx.b.take_cx(&region);
    let mut at = At::of(&cx, &[fuel_ty]);
    at.limit = 7 * 1_000 + 2;
    assert_eq!(stop(at.run(&cx, term)), Stop::CutShort(Limit::Steps));
    at.limit = 7 * 1_000 + 3;
    assert_eq!(number(at.run(&cx, term)).0, 1_000 * 1_001 / 2);
}

// ---- the value written back ------------------------------------------------

#[test]
fn a_rule_that_gives_a_decision_writes_back_its_proof() {
    let mut fx = Fx::new();
    let (three, four) = (fx.lit(3), fx.lit(4));
    let less = fx.operation(fx.lt_op, three, four, &[]);
    let (five, five_again) = (fx.lit(5), fx.lit(5));
    let same = fx.operation(fx.eq_op, five, five_again, &[]);
    let (max, one) = (fx.lit(u64::MAX), fx.lit(1));
    let over = fx.operation(fx.add_checked, max, one, &[]);
    let mut fx = fx;
    let region = lus_core::region::Region::new();
    let mut cx = fx.b.take_cx(&region);
    let mut show = |term| match At::closed().written(&mut cx, term) {
        Ok(normal) => normal.term,
        Err(stop) => panic!("the run stopped: {stop:?}"),
    };
    let (less, same, over) = (show(less), show(same), show(over));
    let options = PrintOptions {
        implicits: true,
        ..PrintOptions::default()
    };
    let print = |term| fx.b.print_in_with(&cx, term, options);
    assert_eq!(
        [print(less), print(same), print(over)],
        [
            "yes(NaturalLess(3, 4), _)",
            "yes(Equal(u64, 5, 5), refl(u64, 5))",
            "error((sum: u64, equal: ghost Equal(Natural, natural(Bits64, sum), 18446744073709551616)), \
             NaturalLess(18446744073709551615, 1), _)",
        ]
    );
}

#[test]
fn a_function_is_written_back_as_its_term_with_what_it_captures_in_place() {
    // Choice = type { Left(value: u64), Right(value: u64) };
    // Holder = type { Holder(choose: function (x: u64) -> Choice) };
    // k = Holder(function (x: u64) { Left(x) });
    // function (a: u64) { c: Choice = k.choose(a); match c { Left(v) { v } Right(v) { v } } }
    let mut fx = Fx::new();
    let choice = fx.b.declare_type("Choice", &[], &[]);
    let word = fx.word();
    let value = fx.b.binder(Mark::Many, "value", word);
    let left = fx.b.declare_ctor(choice, "Left", &[value], &[]);
    let word = fx.word();
    let value = fx.b.binder(Mark::Many, "value", word);
    let right = fx.b.declare_ctor(choice, "Right", &[value], &[]);
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let choice_ty = fx.b.type_con(choice);
    let choose_ty = fx.b.pi(&[x], choice_ty);
    let choose = fx.b.binder(Mark::Many, "choose", choose_ty);
    let holder = fx.b.declare_type("Holder", &[], &[]);
    let make = fx.b.declare_ctor(holder, "Holder", &[choose], &[]);
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let left_head = fx.b.ctor(left);
    let x_in = fx.b.var(0);
    let left_x = fx.b.app(left_head, &[x_in]);
    let pick = fx.b.lam(&[x], left_x);
    let make_head = fx.b.ctor(make);
    let k = fx.b.app(make_head, &[pick]);
    // In the body of the function: a 0, k 1. Under `c`: c 0, a 1, k 2.
    let k_in = fx.b.var(1);
    let field = fx.b.proj(k_in, 0, "choose");
    let a_in = fx.b.var(0);
    let call = fx.b.app(field, &[a_in]);
    let (v_left, v_right, c_in) = (fx.b.var(0), fx.b.var(0), fx.b.var(0));
    let motive = fx.word();
    let taken =
        fx.b.match_on(c_in, choice, motive, &[(left, v_left), (right, v_right)]);
    let choice_ty = fx.b.type_con(choice);
    let body = fx.b.let_in("c", choice_ty, call, taken);
    let word = fx.word();
    let a = fx.b.binder(Mark::Many, "a", word);
    let function = fx.b.lam(&[a], body);
    let holder_ty = fx.b.type_con(holder);
    let term = fx.b.let_in("k", holder_ty, k, function);
    let region = lus_core::region::Region::new();
    let mut cx = fx.b.take_cx(&region);
    let normal = match At::closed().written(&mut cx, term) {
        Ok(normal) => normal,
        Err(stop) => panic!("the run stopped: {stop:?}"),
    };
    let shown = fx.b.print_in(&cx, normal.term);
    let store = cx.store();
    // The binding and the `match` on its name are the function's own; read
    // through, the `match` would be on the call.
    let Some(Term::Lam(_, body)) = store.term(normal.term) else {
        panic!("no function: {shown}");
    };
    let Some(Term::Let(binding)) = store.term(body) else {
        panic!("no binding: {shown}");
    };
    let Some(binding) = store.let_data(binding) else {
        panic!("no binding: {shown}");
    };
    let Some(Term::Match(taken)) = store.term(binding.body) else {
        panic!("no match: {shown}");
    };
    let Some(taken) = store.match_data(taken) else {
        panic!("no match: {shown}");
    };
    assert!(
        matches!(store.term(taken.scrutinee), Some(Term::Var(Ix(0)))),
        "{shown}"
    );
    // The field of the captured record is the function it holds, and no
    // projection of a record written out.
    let Some(Term::App(callee, _)) = store.term(binding.value) else {
        panic!("no call: {shown}");
    };
    assert!(matches!(store.term(callee), Some(Term::Lam(..))), "{shown}");
}
