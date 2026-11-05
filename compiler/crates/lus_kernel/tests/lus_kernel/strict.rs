//! What the kernel computes for `constant` (`lang.md` 2.11, 2.15): the
//! equations of the machine operations in conversion and typing; the strict
//! evaluator of closed terms, its loops, what stops it and its limit; a
//! `constant` checked against the value form it carries; and the rule that a
//! key is given, at a call, a closed term that is a value form or a `constant`.

use lus_core::check::CheckInfo;
use lus_core::ids::{Class, CtorId, DecidedId, GlobalId, Lvl, Mark, Origin, TermId, TypeConId};
use lus_core::integer::{IntegerType, Operation};
use lus_core::library::{Found, Known};
use lus_core::term::{
    Binder, FixKind, LetData, PiClass, SOME_VALUE, SortClass, Term, Unfold, Written,
};
use lus_core::testing::{Arm, Builder, Prelude};
use lus_kernel::conv::conv;
use lus_kernel::eval::{eval, whnf};
use lus_kernel::integers::literal_value;
use lus_kernel::strict::{self, MAX_STRICT_STEPS, Outcome, Stuck};
use lus_kernel::typing::{Context, Local, check, type_of};
use lus_kernel::value::{Elim, Env, Value, ValueKind};
use lus_kernel::{Kernel, Refusal, Why};

/// The place of the term a refusal has to name.
const HERE: Origin = Origin(9);

// ---- the fixture -----------------------------------------------------------------

/// `Natural` of the prelude, and the pieces of `machine.lus` the equations
/// read: `Sign`, `Width`, `MachineInteger`, `Equal`, `Decision`, `Result`, the operations
/// `less`, `equal`, `machine_integer_sum` and `machine_integer_difference`, known by their slots, and the
/// decided holes of the proofs the equations of `less` and `equal` give on
/// literals. The operations take the two keys and the two operands only:
/// the proofs the library adds to `machine_integer_sum` and `machine_integer_difference` are never
/// read by an equation.
struct Fx {
    b: Builder,
    nat: TermId,
    nat_type: TypeConId,
    sign: TypeConId,
    width: TypeConId,
    integer: GlobalId,
    unsigned: CtorId,
    w64: CtorId,
    /// `external MachineIntegerLess: function (ghost sign, ghost width, a, b) -> Type`.
    less: GlobalId,
    eq: TypeConId,
    refl: CtorId,
    dec: TypeConId,
    yes: CtorId,
    no: CtorId,
    ok: CtorId,
    error: CtorId,
    lt: GlobalId,
    /// `equal`, the operation, beside `Equal`, the type.
    equal: GlobalId,
    add: GlobalId,
    sub: GlobalId,
    /// `external puts: function (x: u64) -> u64;`, which has no equation.
    puts: GlobalId,
    /// `external lemma: function (x: u64) -> MachineIntegerLess(x, x);`, a proof.
    lemma: GlobalId,
    /// `external scan: function (input: u64, n: constant u64) -> u64;`.
    scan: GlobalId,
    /// `Not` of the prelude, an extern here.
    not: GlobalId,
    /// The proof in `.Yes` of `less` on literals.
    lt_yes: DecidedId,
    /// The proof in `.No` of `less` on literals.
    lt_no: DecidedId,
    /// The proof in `.No` of `equal` on literals.
    eq_no: DecidedId,
}

impl Fx {
    fn new() -> Fx {
        let p = Prelude::new(true);
        let (nat, nat_type) = (p.nat_ty, p.nat);
        let mut b = p.b;

        // Sign = ghost type { Unsigned, Signed };
        // Width = ghost type { Bits8, Bits16, Bits32, Bits64 };
        let sign = b.declare_type_of("Sign", &[], &[], Some(Class::Zero));
        let signs = ["Unsigned", "Signed"].map(|name| b.declare_ctor(sign, name, &[], &[]));
        let width = b.declare_type_of("Width", &[], &[], Some(Class::Zero));
        let widths = ["Bits8", "Bits16", "Bits32", "Bits64"]
            .map(|name| b.declare_ctor(width, name, &[], &[]));
        // extern Integer: function (sign: Sign, width: Width) -> free Type;
        let sign_ty = b.type_con(sign);
        let sign_key = b.erased("sign", sign_ty);
        let width_ty = b.type_con(width);
        let width_key = b.erased("width", width_ty);
        let many = b.sort_of(SortClass::Many);
        let ty = b.pi(&[sign_key, width_key], many);
        let integer = b.declare("MachineInteger", ty);

        // extern Not: function (P: Type) -> Type;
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

        let builtins = b.signature.builtins_mut();
        builtins.set(Known::MachineInteger, Found::Global(integer));
        builtins.set(Known::MachineSign, Found::Type(sign));
        builtins.set(Known::MachineSignCtorUnsigned, Found::Ctor(signs[0]));
        builtins.set(Known::MachineSignCtorSigned, Found::Ctor(signs[1]));
        builtins.set(Known::MachineWidth, Found::Type(width));
        builtins.set_all(Known::WIDTHS, widths.map(Found::Ctor));
        builtins.set(Known::PreludeEq, Found::Type(eq));

        let unset = GlobalId::new(0);
        let mut fx = Fx {
            b,
            nat,
            nat_type,
            sign,
            width,
            integer,
            unsigned: signs[0],
            w64: widths[3],
            less: unset,
            eq,
            refl,
            dec,
            yes,
            no,
            ok,
            error,
            lt: unset,
            equal: unset,
            add: unset,
            sub: unset,
            puts: unset,
            lemma: unset,
            scan: unset,
            not,
            lt_yes: DecidedId::new(0),
            lt_no: DecidedId::new(0),
            eq_no: DecidedId::new(0),
        };
        fx.declare_operations();
        fx.declare_externs();
        fx
    }

    /// `MachineInteger(sign, width)`.
    fn integer_of(&mut self, sign: TermId, width: TermId) -> TermId {
        let head = self.b.global(self.integer);
        self.b.app(head, &[sign, width])
    }

    /// The binders of an operation: `0 sign: Sign, 0 width: Width,
    /// a: MachineInteger(sign, width), b: MachineInteger(sign, width)`.
    fn operands(&mut self) -> [Binder; 4] {
        let sign_ty = self.b.type_con(self.sign);
        let sign = self.b.erased("sign", sign_ty);
        let width_ty = self.b.type_con(self.width);
        let width = self.b.erased("width", width_ty);
        let (sign_var, width_var) = (self.b.var(1), self.b.var(0));
        let a_ty = self.integer_of(sign_var, width_var);
        let a = self.b.binder(Mark::Many, "a", a_ty);
        let (sign_var, width_var) = (self.b.var(2), self.b.var(1));
        let b_ty = self.integer_of(sign_var, width_var);
        let b = self.b.binder(Mark::Many, "b", b_ty);
        [sign, width, a, b]
    }

    /// `MachineIntegerLess(sign, width, a, b)` under the binders of an operation.
    fn less_under_operands(&mut self) -> TermId {
        let vars = [3, 2, 1, 0].map(|ix| self.b.var(ix));
        let head = self.b.global(self.less);
        self.b.app(head, &vars)
    }

    /// `Equal(MachineInteger(sign, width), a, b)` under the binders of an operation.
    fn equal_under_operands(&mut self) -> TermId {
        let (sign, width) = (self.b.var(3), self.b.var(2));
        let of = self.integer_of(sign, width);
        let (a, b) = (self.b.var(1), self.b.var(0));
        self.eq_of(of, a, b)
    }

    /// `MachineIntegerLess`, the four operations and the decided holes of the proofs of
    /// `less` and `equal`, each of the goal `function (sign, width, a, b) -> G`,
    /// as the elaborator makes them. The kernel types an application of one
    /// by the equation, never by `G`.
    fn declare_operations(&mut self) {
        // extern Less: function (ghost sign, ghost width, a, b) -> Type;
        let operands = self.operands();
        let sort = self.b.sort();
        let ty = self.b.pi(&operands, sort);
        self.less = self.b.declare("MachineIntegerLess", ty);

        // extern lt: function (ghost sign, ghost width, a, b) -> Dec(Less(sign, width, a, b));
        let operands = self.operands();
        let order = self.less_under_operands();
        let decided = self.dec_of(order);
        let ty = self.b.pi(&operands, decided);
        self.lt = self.b.declare("less", ty);

        // extern eq: function (ghost sign, ghost width, a, b) -> Dec(Eq(MachineInteger(sign, width), a, b));
        let operands = self.operands();
        let equal = self.equal_under_operands();
        let decided = self.dec_of(equal);
        let ty = self.b.pi(&operands, decided);
        self.equal = self.b.declare("equal", ty);

        // extern machine_integer_sum, machine_integer_difference: function (ghost sign, ghost width, a, b)
        //     -> (value: MachineInteger(sign, width), 0 same: Eq(MachineInteger(sign, width), value, value));
        // The equation always holds: the kernel builds `.Reflexivity` of it.
        let pair = |fx: &mut Fx, name: &str| {
            let operands = fx.operands();
            let (sign, width) = (fx.b.var(3), fx.b.var(2));
            let of = fx.integer_of(sign, width);
            let value = fx.b.binder(Mark::Many, "value", of);
            let (sign, width) = (fx.b.var(4), fx.b.var(3));
            let of = fx.integer_of(sign, width);
            let this = fx.b.var(0);
            let same = fx.eq_of(of, this, this);
            let same = fx.b.erased("same", same);
            let result = fx.b.tuple_ty(&[value, same]);
            let ty = fx.b.pi(&operands, result);
            fx.b.declare(name, ty)
        };
        self.add = pair(self, "machine_integer_sum");
        self.sub = pair(self, "machine_integer_difference");

        let lt_yes = self.hole(|fx| fx.less_under_operands());
        let lt_no = self.hole(|fx| {
            let order = fx.less_under_operands();
            fx.not_of(order)
        });
        let eq_no = self.hole(|fx| {
            let equal = fx.equal_under_operands();
            fx.not_of(equal)
        });
        self.lt_yes = lt_yes;
        self.lt_no = lt_no;
        self.eq_no = eq_no;

        let builtins = self.b.signature.builtins_mut();
        builtins.set(Operation::Lt.known(), Found::Global(self.lt));
        builtins.set(Operation::Eq.known(), Found::Global(self.equal));
        builtins.set(Operation::Add.known(), Found::Global(self.add));
        builtins.set(Operation::Sub.known(), Found::Global(self.sub));
        builtins.equations.lt_yes = Some(lt_yes);
        builtins.equations.lt_no = Some(lt_no);
        builtins.equations.eq_no = Some(eq_no);
    }

    fn declare_externs(&mut self) {
        // puts(x: u64) -> u64; lemma(x: u64) -> Less(x, x);
        let word = self.word();
        let x = self.b.binder(Mark::Many, "x", word);
        let word = self.word();
        let ty = self.b.pi(&[x], word);
        self.puts = self.b.declare("puts", ty);
        let word = self.word();
        let x = self.b.binder(Mark::Many, "x", word);
        let this = self.b.var(0);
        let fact = self.less_of(this, this);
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

    /// A decided hole of the goal `function (sign, width, a, b) -> goal`.
    fn hole(&mut self, goal: impl FnOnce(&mut Fx) -> TermId) -> DecidedId {
        let binders = self.operands();
        let goal = goal(self);
        let ty = self.b.pi(&binders, goal);
        let hole = self.b.decided(ty);
        match self.b.store.term(hole) {
            Some(Term::Decided(id)) => id,
            _ => panic!("a decided hole is no hole"),
        }
    }

    /// `Not(term)`.
    fn not_of(&mut self, term: TermId) -> TermId {
        let head = self.b.global(self.not);
        self.b.app(head, &[term])
    }

    /// `Decision(term)`.
    fn dec_of(&mut self, term: TermId) -> TermId {
        let head = self.b.type_con(self.dec);
        self.b.app(head, &[term])
    }

    /// `Equal(ty, left, right)`.
    fn eq_of(&mut self, ty: TermId, left: TermId, right: TermId) -> TermId {
        let head = self.b.type_con(self.eq);
        self.b.app(head, &[ty, left, right])
    }

    /// The keys of `u64`: `.Unsigned` and `.Bits64`.
    fn keys(&mut self) -> [TermId; 2] {
        [self.b.ctor(self.unsigned), self.b.ctor(self.w64)]
    }

    /// `u64`, which is `MachineInteger(.Unsigned, .Bits64)`.
    fn word(&mut self) -> TermId {
        let [sign, width] = self.keys();
        self.integer_of(sign, width)
    }

    /// The value of `u64`.
    fn word_value(&self) -> Value {
        let key = |ctor| Value::new(ValueKind::Ctor(ctor, Vec::new().into()));
        let keys = vec![key(self.unsigned), key(self.w64)];
        Value::new(ValueKind::Global(
            self.integer,
            vec![Elim::App(keys.into())].into(),
        ))
    }

    /// `MachineIntegerLess(.Unsigned, .Bits64, a, b)`.
    fn less_of(&mut self, a: TermId, b: TermId) -> TermId {
        let [sign, width] = self.keys();
        let head = self.b.global(self.less);
        self.b.app(head, &[sign, width, a, b])
    }

    /// The decided hole `hole` applied to `arguments`.
    fn applied(&mut self, hole: DecidedId, args: &[TermId]) -> TermId {
        let head = self.b.add(Term::Decided(hole));
        self.b.app(head, args)
    }

    /// The decided hole `hole` applied to the keys of `u64` and `a`, `b`.
    fn held(&mut self, hole: DecidedId, a: TermId, b: TermId) -> TermId {
        let [sign, width] = self.keys();
        self.applied(hole, &[sign, width, a, b])
    }

    /// A key, `name: constant ty`.
    fn key(&mut self, name: &str, ty: TermId) -> Binder {
        let mut binder = self.b.binder(Mark::Many, name, ty);
        binder.key = true;
        binder
    }

    /// The literal of `u64` of that number.
    fn lit(&mut self, value: u64) -> TermId {
        self.b.add(Term::Integer(IntegerType::U64, value))
    }

    /// The operation `global` at `u64` on `a` and `b`.
    fn op(&mut self, global: GlobalId, a: TermId, b: TermId) -> TermId {
        let [sign, width] = self.keys();
        let head = self.b.global(global);
        self.b.app(head, &[sign, width, a, b])
    }

    /// The operation `global` at `u64` on two literals.
    fn call2(&mut self, global: GlobalId, a: u64, b: u64) -> TermId {
        let a = self.lit(a);
        let b = self.lit(b);
        self.op(global, a, b)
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

/// The number a value of `u64` is, when it is a literal.
fn word_of(value: &Value) -> Option<u64> {
    match value.kind() {
        ValueKind::Integer(IntegerType::U64, n) => Some(*n),
        _ => None,
    }
}

/// The literal of `u64` of that number, as a value.
fn word(number: u64) -> Value {
    literal_value(IntegerType::U64, number)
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
    eval(kernel, &Env::new(), ty).unwrap_or_else(|refusal| panic!("{refusal:?}"))
}

// ---- the equations in evaluation and conversion ------------------------------------

#[test]
fn an_operand_that_is_no_literal_and_an_extern_with_no_equation_never_reduce() {
    let mut fx = Fx::new();
    let three = fx.lit(3);
    let head = fx.b.global(fx.puts);
    let puts = fx.b.app(head, &[three]);
    let x = fx.b.var(0);
    let four = fx.lit(4);
    let open = fx.op(fx.lt, x, four);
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
        Some(ValueKind::Global(id, _)) if *id == fx.lt
    ));
}

#[test]
fn equality_changes_with_the_equations() {
    let mut fx = Fx::new();
    let call = fx.call2(fx.add, 1, 2);
    let sum = fx.first(call);
    let three = fx.lit(3);
    let one_two = fx.call2(fx.add, 1, 2);
    let two_one = fx.call2(fx.add, 2, 1);
    let two_two = fx.call2(fx.add, 2, 2);
    let less = fx.call2(fx.lt, 3, 4);
    let less_again = fx.call2(fx.lt, 3, 4);
    let more = fx.call2(fx.lt, 4, 3);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    // `machine_integer_sum(a = 1, b = 2).value` and `3` are equal by computation.
    assert!(convertible(&mut kernel, sum, three));
    // Two calls with the same sum are the same pair.
    assert!(convertible(&mut kernel, one_two, two_one));
    assert!(!convertible(&mut kernel, one_two, two_two));
    assert!(convertible(&mut kernel, less, less_again));
    assert!(!convertible(&mut kernel, less, more));
}

#[test]
fn refl_checks_against_an_equation_of_a_call() {
    let mut fx = Fx::new();
    let call = fx.call2(fx.add, 1, 2);
    let sum = fx.first(call);
    let word = fx.word();
    let three = fx.lit(3);
    let expected = fx.eq_of(word, sum, three);
    let four = fx.lit(4);
    let wrong = fx.eq_of(word, sum, four);
    let head = fx.b.ctor(fx.refl);
    let refl = fx.b.app(head, &[word, three]);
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

/// `spin = function (x: u64) -> u64 { x }`, transparent, as the elaborator
/// makes every global: the table says whether it may end.
fn spin(fx: &mut Fx) -> GlobalId {
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let body = fx.b.var(0);
    let lam = fx.b.lam(&[x], body);
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let word = fx.word();
    let ty = fx.b.pi(&[x], word);
    fx.b.define("spin", ty, lam)
}

/// The answers of the checker with `globals` the ones that may not end.
fn may_not_end(fx: &Fx, globals: &[GlobalId]) -> CheckInfo {
    let count = fx.b.signature.global_count() as usize;
    let mut info = CheckInfo {
        may_not_end: vec![false; count],
        ..CheckInfo::default()
    };
    for global in globals {
        if let Some(entry) = info.may_not_end.get_mut(global.index() as usize) {
            *entry = true;
        }
    }
    info
}

/// `Rounds = free type { done, more(rest: Self) }`, a runtime list of nothing.
struct Rounds {
    ty: TypeConId,
    done: CtorId,
    more: CtorId,
}

fn rounds(fx: &mut Fx) -> Rounds {
    let ty = fx.b.declare_type_of("Rounds", &[], &[], Some(Class::Many));
    let done = fx.b.declare_ctor(ty, "done", &[], &[]);
    let this = fx.b.type_con(ty);
    let rest = fx.b.binder(Mark::Many, "rest", this);
    let more = fx.b.declare_ctor(ty, "more", &[rest], &[]);
    Rounds { ty, done, more }
}

/// How many `more` a value of `Rounds` holds, read in a loop.
fn length(value: &Value, list: &Rounds) -> Option<u64> {
    let mut at = value.clone();
    let mut count = 0;
    loop {
        let next = match at.kind() {
            ValueKind::Ctor(ctor, args) if *ctor == list.more => args.first().cloned()?,
            ValueKind::Ctor(ctor, _) if *ctor == list.done => return Some(count),
            _ => return None,
        };
        count += 1;
        at = next;
    }
}

/// `count(n)` for `count = function (n: u64) -> Rounds { match equal(n, 0)
/// { yes => done, no => more(count(n - 1)) } }`: each level waits on the
/// next.
fn counting(fx: &mut Fx, list: &Rounds, n: u64) -> TermId {
    let this = fx.b.type_con(list.ty);
    // In the body: [n, self]; in a branch, one field more.
    let scrutinee = fx.b.var(1);
    let zero = fx.lit(0);
    let test = fx.op(fx.equal, scrutinee, zero);
    let none = fx.b.ctor(list.done);
    let (itself, m) = (fx.b.var(1), fx.b.var(2));
    let one = fx.lit(1);
    let before = fx.op(fx.sub, m, one);
    let before = fx.first(before);
    let inner = fx.b.app(itself, &[before]);
    let head = fx.b.ctor(list.more);
    let more = fx.b.app(head, &[inner]);
    let body =
        fx.b.match_on(test, fx.dec, this, &[(fx.yes, none), (fx.no, more)]);
    let word = fx.word();
    let binder = fx.b.binder(Mark::Many, "n", word);
    let count =
        fx.b.fix("count", &[binder], this, body, Unfold::Transparent);
    let big = fx.lit(n);
    fx.b.app(count, &[big])
}

/// `loop (i: u64, accessible: u64) { match less(i, turns) { yes => self(i + 1,
/// acc + i), no => acc } }` from `(0, 0)`: the sum of the numbers below
/// `turns`.
fn summing_loop(fx: &mut Fx, turns: u64) -> TermId {
    // In the body: [i, acc, self]; in a branch, one field more.
    let i = fx.b.var(2);
    let bound = fx.lit(turns);
    let test = fx.op(fx.lt, i, bound);
    let motive = fx.word();
    let (itself, acc, i) = (fx.b.var(1), fx.b.var(2), fx.b.var(3));
    let one = fx.lit(1);
    let next = fx.op(fx.add, i, one);
    let next = fx.first(next);
    let i = fx.b.var(3);
    let total = fx.op(fx.add, acc, i);
    let total = fx.first(total);
    let again = fx.b.app(itself, &[next, total]);
    let done = fx.b.var(2);
    let body =
        fx.b.match_on(test, fx.dec, motive, &[(fx.yes, again), (fx.no, done)]);
    let word = fx.word();
    let i = fx.b.binder(Mark::Many, "i", word);
    let word = fx.word();
    let acc = fx.b.binder(Mark::Many, "accessible", word);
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
    let ty = fx.word_value();
    let outcome = strict::normalize(&mut kernel, &Context::new(), term, &ty);
    let Ok(Outcome::Value(value)) = outcome else {
        panic!("the loop did not run: {outcome:?}");
    };
    assert_eq!(word_of(&value), Some(49_995_000));
}

#[test]
fn a_recursion_runs_to_the_nesting_limit_and_is_refused_past_it() {
    assert_eq!(strict::MAX_NESTING, 2_000);
    let mut fx = Fx::new();
    let list = rounds(&mut fx);
    let shallow = counting(&mut fx, &list, 1_000);
    let deep = counting(&mut fx, &list, 3_000);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = Value::new(ValueKind::TypeCon(list.ty, Vec::new().into()));
    let outcome = strict::normalize(&mut kernel, &Context::new(), shallow, &ty);
    let Ok(Outcome::Value(value)) = outcome else {
        panic!("the recursion did not run: {outcome:?}");
    };
    assert_eq!(length(&value, &list), Some(1_000));
    // Each level waits on the next, and three thousand wait at once.
    let outcome = strict::normalize(&mut kernel, &Context::new(), deep, &ty);
    assert_eq!(why(outcome), Some(Why::Limit));
}

#[test]
fn the_limit_refuses_a_run_it_cuts_short() {
    assert_eq!(MAX_STRICT_STEPS, 10_000_000);
    let mut fx = Fx::new();
    let loop_term = summing_loop(&mut fx, 10_000);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = fx.word_value();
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
    let test = fx.op(fx.lt, x, three);
    let motive = fx.word();
    let one = fx.lit(1);
    let two = fx.lit(2);
    let term =
        fx.b.match_on(test, fx.dec, motive, &[(fx.yes, one), (fx.no, two)]);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = fx.word_value();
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
        definition: Some(word(2)),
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
    let spin = spin(&mut fx);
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
    let info = may_not_end(&fx, &[spin]);
    let mut kernel = kernel(&fx.b, &info);
    let ty = fx.word_value();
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
    // (x: u64, 0 p: Less(x, x)) = (3, lemma(3))
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let this = fx.b.var(0);
    let fact = fx.less_of(this, this);
    let p = fx.b.erased("p", fact);
    let ty = fx.b.tuple_ty(&[x, p]);
    let three = fx.lit(3);
    let head = fx.b.global(fx.lemma);
    let also = fx.lit(3);
    let proof = fx.b.app(head, &[also]);
    let pair = fx.b.tuple(ty, &[three, proof]);
    // A decision whose proof is opaque.
    let less = fx.call2(fx.lt, 3, 4);
    let (a, b) = (fx.lit(3), fx.lit(4));
    let fact = fx.less_of(a, b);
    let decision = fx.dec_of(fact);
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
    let call = fx.call2(fx.add, 4000, 96);
    let sum = fx.first(call);
    let right = fx.lit(4096);
    let wrong = fx.lit(4095);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = fx.word_value();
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
    let ty = fx.word_value();
    let outcome = strict::normalize(&mut kernel, &Context::new(), meta, &ty);
    assert_eq!(why(outcome), Some(Why::Meta));
}

// ---- keys ---------------------------------------------------------------------------

/// `function (x: u64, k: constant u64, ghost g: u64) -> u64 { body }`, where `body`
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

/// Types `term` as the value of a definition at the top level, which is
/// what may have keys (`lang.md` 2.15).
fn typed(fx: &mut Fx, term: TermId) -> Result<(), Refusal> {
    let sort = fx.b.sort();
    let global = fx.b.define("typed", sort, term);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    kernel.global = global;
    type_of(&mut kernel, &Context::new(), term).map(|_| ())
}

/// `machine_integer_sum(a = n, b = n).value`, which is `2 * n` on a literal.
fn twice(fx: &mut Fx, n: TermId) -> TermId {
    let call = fx.op(fx.add, n, n);
    fx.first(call)
}

/// `constant machine_integer_sum(a = 5, b = 5).value`, carrying the value form `form`.
fn const_ten(fx: &mut Fx, form: u64) -> TermId {
    let five = fx.lit(5);
    let written = twice(fx, five);
    let form = fx.lit(form);
    fx.b.const_of(written, form)
}

#[test]
fn a_key_takes_a_literal_a_key_and_a_const() {
    let mut fx = Fx::new();
    for pick in [None, Some(1), Some(9)] {
        let term = with_params(&mut fx, |fx| {
            let x = fx.b.var(2);
            let n = match pick {
                None => fx.lit(8),
                Some(9) => const_ten(fx, 10),
                Some(ix) => fx.b.var(ix),
            };
            scan(fx, x, n)
        });
        assert_eq!(typed(&mut fx, term), Ok(()), "{pick:?}");
    }
}

#[test]
fn a_key_given_a_ghost_or_a_closed_computation_is_refused() {
    // A ghost is closed, but the checker has no value for it; a closed
    // computation is computed only under `constant` (`lang.md` 2.15).
    let mut fx = Fx::new();
    for ghost in [true, false] {
        let term = with_params(&mut fx, |fx| {
            let x = fx.b.var(2);
            let n = if ghost {
                fx.b.var(0)
            } else {
                let five = fx.lit(5);
                twice(fx, five)
            };
            let n = here(fx, n);
            scan(fx, x, n)
        });
        let refusal = typed(&mut fx, term).err();
        assert_eq!(refusal.map(|r| r.why), Some(Why::Const), "ghost: {ghost}");
        assert_eq!(refusal.map(|r| r.origin), Some(HERE), "ghost: {ghost}");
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
    let refusal = typed(&mut fx, term).err();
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
        let found = typed(&mut fx, term).err().map(|r| r.why);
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
            // The branch has the hypothesis `Equal(pair, (a, c))` after its
            // fields (`lang.md` 2.6), under [x, k, g, a, c].
            let first = if runtime { fx.b.var(4) } else { fx.lit(3) };
            let second = if runtime { fx.b.var(4) } else { fx.lit(4) };
            let pair = fx.b.tuple(ty, &[first, second]);
            let a = fx.b.var(1);
            let c = fx.b.var(0);
            let fields = fx.b.tuple(ty, &[a, c]);
            let Some(eq) = fx.b.signature.builtins().type_con(Known::PreludeEq) else {
                panic!("the prelude has Equal");
            };
            let eq = fx.b.type_con(eq);
            let same = fx.b.app(eq, &[ty, pair, fields]);
            let same = fx.b.erased("same", same);
            fx.b.with_hypotheses(matched, 0, &[same])
        });
        let found = typed(&mut fx, term).err().map(|r| r.why);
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
            value,
            body,
        });
        fx.b.add(Term::Let(id))
    });
    assert_eq!(typed(&mut fx, term), Ok(()));
}

// ---- the proofs of the equations -----------------------------------------------------

#[test]
fn the_proof_of_an_equation_is_typed_on_literals_that_satisfy_it_only() {
    let mut fx = Fx::new();
    let (three, four, five, six) = (fx.lit(3), fx.lit(4), fx.lit(5), fx.lit(6));
    let held = fx.held(fx.lt_yes, three, four);
    let lie = fx.held(fx.lt_yes, four, three);
    let refuted = fx.held(fx.lt_no, four, three);
    let refuted_lie = fx.held(fx.lt_no, three, four);
    let differ = fx.held(fx.eq_no, five, six);
    let differ_lie = fx.held(fx.eq_no, five, five);
    let [sign, width] = fx.keys();
    let short = fx.applied(fx.lt_yes, &[sign, width, three]);
    let bare = fx.b.add(Term::Decided(fx.lt_yes));
    let x = fx.b.var(0);
    let open = fx.held(fx.lt_yes, x, four);
    let expected = fx.less_of(three, four);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let cx = Context::new();
    // The type is the one the equation gives at the literals.
    let found = type_of(&mut kernel, &cx, held);
    let wanted = type_value(&mut kernel, expected);
    let same = found.and_then(|found| conv(&mut kernel, Lvl(0), &found, &wanted));
    assert_eq!(same, Ok(true));
    for term in [refuted, differ] {
        assert!(type_of(&mut kernel, &cx, term).is_ok(), "{term:?}");
    }
    // Literals that break the equation, the hole bare, and an argument that
    // is no literal are refused.
    for term in [lie, refuted_lie, differ_lie, bare] {
        assert_eq!(
            why(type_of(&mut kernel, &cx, term)),
            Some(Why::Evidence),
            "{term:?}"
        );
    }
    assert_eq!(why(type_of(&mut kernel, &cx, short)), Some(Why::Arity));
    let unknown = Context::new().push(Local {
        ty: fx.word_value(),
        definition: None,
    });
    assert_eq!(
        why(type_of(&mut kernel, &unknown, open)),
        Some(Why::Evidence)
    );
    // A variable whose value is a literal is that literal.
    let known = Context::new().push(Local {
        ty: fx.word_value(),
        definition: Some(word(3)),
    });
    assert!(type_of(&mut kernel, &known, open).is_ok());
}

#[test]
fn a_decision_on_literals_converts_with_the_hole_its_equation_names() {
    let mut fx = Fx::new();
    let less = fx.call2(fx.lt, 3, 4);
    let (three, four) = (fx.lit(3), fx.lit(4));
    let fact = fx.less_of(three, four);
    let held = fx.held(fx.lt_yes, three, four);
    let other = fx.held(fx.lt_yes, four, four);
    let yes = fx.b.ctor(fx.yes);
    let written = fx.b.app(yes, &[fact, held]);
    let wrong = fx.b.app(yes, &[fact, other]);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    assert!(convertible(&mut kernel, less, written));
    assert!(!convertible(&mut kernel, less, wrong));
}

// ---- what stops a run -----------------------------------------------------------------

#[test]
fn a_definition_that_may_not_end_is_stuck_whichever_path_forces_it() {
    let mut fx = Fx::new();
    let spin = spin(&mut fx);
    // spin_pair = function (x: u64) -> (a: u64, c: u64) { (x, x) }
    let word = fx.word();
    let a = fx.b.binder(Mark::Many, "a", word);
    let word = fx.word();
    let c = fx.b.binder(Mark::Many, "c", word);
    let pair_ty = fx.b.tuple_ty(&[a, c]);
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let x_var = fx.b.var(0);
    let pair = fx.b.tuple(pair_ty, &[x_var, x_var]);
    let lam = fx.b.lam(&[x], pair);
    let ty = fx.b.pi(&[x], pair_ty);
    let spin_pair = fx.b.define("spin_pair", ty, lam);
    // k: u64 = 3, a constant the table says may not end.
    let word = fx.word();
    let three = fx.lit(3);
    let k = fx.b.define("k", word, three);

    let head = fx.b.global(spin);
    let call = fx.b.app(head, &[three]);
    let head = fx.b.global(spin_pair);
    let paired = fx.b.app(head, &[three]);
    let projected = fx.b.proj(paired, 0, "a");
    let four = fx.lit(4);
    let test = fx.op(fx.lt, call, four);
    let motive = fx.word();
    let (one, two) = (fx.lit(1), fx.lit(2));
    let matched =
        fx.b.match_on(test, fx.dec, motive, &[(fx.yes, one), (fx.no, two)]);
    let field = fx.b.tuple(pair_ty, &[three, call]);
    let constant = fx.b.global(k);
    let lazy = fx.b.var(0);

    let info = may_not_end(&fx, &[spin, spin_pair, k]);
    let mut kernel = kernel(&fx.b, &info);
    let word = fx.word_value();
    let pair_value = type_value(&mut kernel, pair_ty);
    let cx = Context::new();
    let cases = [
        (call, &word, spin),
        (projected, &word, spin_pair),
        (matched, &word, spin),
        (field, &pair_value, spin),
        (constant, &word, k),
    ];
    for (term, ty, head) in cases {
        let outcome = strict::normalize(&mut kernel, &cx, term, ty);
        assert!(
            matches!(outcome, Ok(Outcome::Stuck(Stuck::MayNotEnd(id))) if id == head),
            "{term:?}: {outcome:?}"
        );
    }
    // A variable whose value the lazy rules made, `spin(3)` unfolded by none.
    let unfolded = eval(&mut kernel, &Env::new(), call);
    let Ok(unfolded) = unfolded else {
        panic!("spin(3) does not evaluate: {unfolded:?}");
    };
    let defined = Context::new().push(Local {
        ty: word.clone(),
        definition: Some(unfolded),
    });
    let outcome = strict::normalize(&mut kernel, &defined, lazy, &word);
    assert!(
        matches!(outcome, Ok(Outcome::Stuck(Stuck::MayNotEnd(id))) if id == spin),
        "{outcome:?}"
    );
    assert_eq!(
        strict::agrees(&mut kernel, &cx, call, three, &word),
        Ok(false)
    );
}

#[test]
fn erased_arguments_fields_and_bindings_are_not_run() {
    let mut fx = Fx::new();
    let (zero, succ) = match (
        fx.b.signature.builtins().ctor(Known::PreludeNatCtorZero),
        fx.b.signature.builtins().ctor(Known::PreludeNatCtorSucc),
    ) {
        (Some(zero), Some(succ)) => (zero, succ),
        _ => panic!("the prelude has no Natural"),
    };
    let nat = fx.nat;
    // lemma = function (n: Natural) -> Natural { match n { zero => zero, succ(m) => m } }
    let scrutinee = fx.b.var(0);
    let none = fx.b.ctor(zero);
    let piece = fx.b.var(0);
    let body =
        fx.b.match_on(scrutinee, fx.nat_type, nat, &[(zero, none), (succ, piece)]);
    let n = fx.b.binder(Mark::Many, "n", nat);
    let lam = fx.b.lam(&[n], body);
    let ty = fx.b.pi(&[n], nat);
    let lemma = fx.b.define("lemma", ty, lam);
    // extern g: Natural, a ghost no rule computes.
    let ghost = fx.b.declare("g", nat);
    // use = function (x: u64, 0 w: Natural) -> u64 { x }, given lemma(g).
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let w = fx.b.erased("w", nat);
    let body = fx.b.var(1);
    let use_it = fx.b.lam(&[x, w], body);
    let head = fx.b.global(lemma);
    let g = fx.b.global(ghost);
    let proof = fx.b.app(head, &[g]);
    let three = fx.lit(3);
    let given = fx.b.app(use_it, &[three, proof]);
    // drain = function (n: Natural) -> Natural { match n { zero => zero, succ(m) => drain(m) } },
    // twenty million turns.
    let scrutinee = fx.b.var(1);
    let none = fx.b.ctor(zero);
    let (itself, m) = (fx.b.var(1), fx.b.var(0));
    let again = fx.b.app(itself, &[m]);
    let body =
        fx.b.match_on(scrutinee, fx.nat_type, nat, &[(zero, none), (succ, again)]);
    let n = fx.b.binder(Mark::Many, "n", nat);
    let drain = fx.b.fix("drain", &[n], nat, body, Unfold::Transparent);
    let big = fx.b.nat_lit(20_000_000);
    let long = fx.b.app(drain, &[big]);
    // (x: u64, 0 p: Natural) = (3, drain(20000000))
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let p = fx.b.erased("p", nat);
    let pair_ty = fx.b.tuple_ty(&[x, p]);
    let pair = fx.b.tuple(pair_ty, &[three, long]);
    // let 0 y: Natural = drain(20000000); 3
    let name = fx.b.name("y");
    let id = fx.b.store.add_let(LetData {
        name,
        ty: nat,
        written: Written::Ghost,
        value: long,
        body: three,
    });
    let bound = fx.b.add(Term::Let(id));
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let word = fx.word_value();
    let pair_value = type_value(&mut kernel, pair_ty);
    let cx = Context::new();
    for term in [given, bound] {
        let outcome = strict::normalize(&mut kernel, &cx, term, &word);
        assert!(
            matches!(&outcome, Ok(Outcome::Value(v)) if word_of(v) == Some(3)),
            "{term:?}: {outcome:?}"
        );
    }
    let outcome = strict::normalize(&mut kernel, &cx, pair, &pair_value);
    assert!(matches!(outcome, Ok(Outcome::Value(_))), "{outcome:?}");
}

#[test]
fn a_match_on_a_proof_of_an_equality_takes_its_only_branch() {
    // extern same: function (x: u64) -> Eq(u64, x, x);
    // (function (ghost p: Eq(u64, 3, 3)) -> u64 { match p { refl => 5 } })(same(3))
    let mut fx = Fx::new();
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let word = fx.word();
    let v = fx.b.var(0);
    let head = fx.b.type_con(fx.eq);
    let fact = fx.b.app(head, &[word, v, v]);
    let ty = fx.b.pi(&[x], fact);
    let same = fx.b.declare("same", ty);
    let head = fx.b.global(same);
    let three = fx.lit(3);
    let proof = fx.b.app(head, &[three]);
    let word = fx.word();
    let head = fx.b.type_con(fx.eq);
    let fact = fx.b.app(head, &[word, three, three]);
    let p = fx.b.erased("p", fact);
    let scrutinee = fx.b.var(0);
    let five = fx.lit(5);
    let motive = fx.word();
    let body = fx.b.match_on(scrutinee, fx.eq, motive, &[(fx.refl, five)]);
    let lam = fx.b.lam(&[p], body);
    let term = fx.b.app(lam, &[proof]);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let word = fx.word_value();
    let outcome = strict::normalize(&mut kernel, &Context::new(), term, &word);
    assert!(
        matches!(&outcome, Ok(Outcome::Value(v)) if word_of(v) == Some(5)),
        "{outcome:?}"
    );
}

// ---- steps, nesting and deep values -------------------------------------------------

#[test]
fn one_step_is_one_reduction() {
    // Each turn of the summing loop calls the loop, runs `less`, takes a
    // branch, and runs `machine_integer_sum` twice with a projection each: seven steps.
    // The last turn stops after the first three.
    let turns = 10;
    let steps = 7 * turns + 3;
    let mut fx = Fx::new();
    let term = summing_loop(&mut fx, turns);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = fx.word_value();
    let cx = Context::new();
    let whole = strict::normalize_within(&mut kernel, &cx, term, &ty, steps);
    assert!(
        matches!(&whole, Ok(Outcome::Value(v)) if word_of(v) == Some(45)),
        "{whole:?}"
    );
    let cut = strict::normalize_within(&mut kernel, &cx, term, &ty, steps - 1);
    assert_eq!(why(cut), Some(Why::Limit));
}

/// `loop (i: u64, accessible: Rounds) { match equal(i, 0) { yes => accessible, no =>
/// self(i - 1, more(acc)) } }` from `(n, done)`: a value `n` constructors
/// deep, built in one turn after another.
fn building(fx: &mut Fx, list: &Rounds, n: u64) -> TermId {
    let this = fx.b.type_con(list.ty);
    // In the body: [i, acc, self]; in a branch, one field more.
    let i = fx.b.var(2);
    let zero = fx.lit(0);
    let test = fx.op(fx.equal, i, zero);
    let acc = fx.b.var(2);
    let (itself, i) = (fx.b.var(1), fx.b.var(3));
    let one = fx.lit(1);
    let before = fx.op(fx.sub, i, one);
    let before = fx.first(before);
    let head = fx.b.ctor(list.more);
    let grown = fx.b.app(head, &[acc]);
    let again = fx.b.app(itself, &[before, grown]);
    let body =
        fx.b.match_on(test, fx.dec, this, &[(fx.yes, acc), (fx.no, again)]);
    let word = fx.word();
    let i = fx.b.binder(Mark::Many, "i", word);
    let acc = fx.b.binder(Mark::Many, "accessible", this);
    let turn = fx.b.fix_of_kind(
        "build",
        FixKind::Loop,
        &[i, acc],
        this,
        body,
        Unfold::Transparent,
    );
    let start = fx.lit(n);
    let empty = fx.b.ctor(list.done);
    fx.b.app(turn, &[start, empty])
}

/// `more(more(...done))`, `n` constructors deep, as a term.
fn written(fx: &mut Fx, list: &Rounds, n: u64) -> TermId {
    let mut term = fx.b.ctor(list.done);
    for _ in 0..n {
        let head = fx.b.ctor(list.more);
        term = fx.b.app(head, &[term]);
    }
    term
}

#[test]
fn agrees_compares_a_deep_value_form_with_no_depth_limit_of_its_own() {
    // The written form is evaluated as any term is, within the depth the core
    // allows a term; the comparison adds no limit of its own.
    let deep = 9_000;
    let answers = lus_testkit::with_big_stack(|| {
        let mut fx = Fx::new();
        let list = rounds(&mut fx);
        let term = building(&mut fx, &list, deep);
        let right = written(&mut fx, &list, deep);
        let short = written(&mut fx, &list, deep - 1);
        let info = CheckInfo::default();
        let mut kernel = kernel(&fx.b, &info);
        let ty = Value::new(ValueKind::TypeCon(list.ty, Vec::new().into()));
        let cx = Context::new();
        (
            strict::agrees(&mut kernel, &cx, term, right, &ty),
            strict::agrees(&mut kernel, &cx, term, short, &ty),
        )
    });
    assert_eq!(answers, (Ok(true), Ok(false)));
}

#[test]
fn a_deep_result_drops_without_a_deep_stack() {
    // A stack this small holds a few thousand frames of a recursive drop,
    // far fewer than the constructors of the result.
    let run = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let mut fx = Fx::new();
            let list = rounds(&mut fx);
            let term = building(&mut fx, &list, 100_000);
            let info = CheckInfo::default();
            let mut kernel = kernel(&fx.b, &info);
            let ty = Value::new(ValueKind::TypeCon(list.ty, Vec::new().into()));
            match strict::normalize(&mut kernel, &Context::new(), term, &ty) {
                Ok(Outcome::Value(value)) => {
                    strict::discard([value]);
                    true
                }
                _ => false,
            }
        });
    let ended = run.ok().map(std::thread::JoinHandle::join);
    assert!(matches!(ended, Some(Ok(true))));
}

// ---- closed names -------------------------------------------------------------------

#[test]
fn a_pattern_on_a_closed_constructor_binds_closed_names() {
    let mut fx = Fx::new();
    let Some(result) = fx.b.signature.ctor(fx.ok).map(|decl| decl.type_con) else {
        panic!("no Result");
    };
    for runtime in [false, true] {
        let term = with_params(&mut fx, |fx| {
            // Under [x, k, g]: match ok(v) { ok(value) => scan(x, value),
            // error(reason) => scan(x, 8) }.
            let result_of = |fx: &mut Fx| {
                let (one, other) = (fx.word(), fx.word());
                let head = fx.b.type_con(result);
                fx.b.app(head, &[one, other])
            };
            let taken = |fx: &mut Fx, ix: u32| {
                let v = if runtime { fx.b.var(ix) } else { fx.lit(3) };
                let (one, other) = (fx.word(), fx.word());
                let head = fx.b.ctor(fx.ok);
                fx.b.app(head, &[one, other, v])
            };
            let scrutinee = taken(fx, 2);
            // In a branch: [x, k, g, field, same].
            let x = fx.b.var(4);
            let value = fx.b.var(1);
            let value = here(fx, value);
            let ok_body = scan(fx, x, value);
            let x = fx.b.var(4);
            let eight = fx.lit(8);
            let error_body = scan(fx, x, eight);
            let motive = fx.word();
            let arms = [
                Arm {
                    ctor: Some(fx.ok),
                    names: &["value"],
                    body: ok_body,
                },
                Arm {
                    ctor: Some(fx.error),
                    names: &["reason"],
                    body: error_body,
                },
            ];
            let matched =
                fx.b.match_full(scrutinee, Some(result), "r", motive, &arms, None);
            // Each branch has the hypothesis `Equal(r, .C(field))` after its
            // field (`lang.md` 2.6), under [x, k, g, field].
            let mut matched = matched;
            for (branch, ctor) in [(0, fx.ok), (1, fx.error)] {
                let ty = result_of(fx);
                let scrutinee = taken(fx, 3);
                let (one, other) = (fx.word(), fx.word());
                let field = fx.b.var(0);
                let head = fx.b.ctor(ctor);
                let fields = fx.b.app(head, &[one, other, field]);
                let eq = fx.b.type_con(fx.eq);
                let same = fx.b.app(eq, &[ty, scrutinee, fields]);
                let same = fx.b.erased("same", same);
                matched = fx.b.with_hypotheses(matched, branch, &[same]);
            }
            matched
        });
        let found = typed(&mut fx, term).err();
        let wanted = runtime.then_some((Why::Key, HERE));
        assert_eq!(
            found.map(|r| (r.why, r.origin)),
            wanted,
            "runtime: {runtime}"
        );
    }
}

#[test]
fn a_refined_context_keeps_what_is_closed() {
    // function (x: u64, k: const u64, 0 g: u64, 0 p: Eq(u64, g, 3)) -> u64 {
    //     match p { refl => scan(x, k) }
    // }
    // The branch defines `g` to `3`, and the context read again under that
    // definition still has `k` a key.
    let mut fx = Fx::new();
    let word = fx.word();
    let x = fx.b.binder(Mark::Many, "x", word);
    let word = fx.word();
    let k = fx.key("k", word);
    let word = fx.word();
    let g = fx.b.erased("g", word);
    let equality = |fx: &mut Fx, g: u32| {
        let word = fx.word();
        let g = fx.b.var(g);
        let three = fx.lit(3);
        let head = fx.b.type_con(fx.eq);
        fx.b.app(head, &[word, g, three])
    };
    let fact = equality(&mut fx, 0);
    let p = fx.b.erased("p", fact);
    // In the branch: [x, k, g, p, same].
    let x_var = fx.b.var(4);
    let k_var = fx.b.var(3);
    let k_var = here(&mut fx, k_var);
    let body = scan(&mut fx, x_var, k_var);
    let scrutinee = fx.b.var(0);
    let motive = fx.word();
    let matched = fx.b.match_on(scrutinee, fx.eq, motive, &[(fx.refl, body)]);
    // Under [x, k, g, p]: Eq(Eq(u64, g, 3), p, refl(u64, g)).
    let ty = equality(&mut fx, 1);
    let p_var = fx.b.var(0);
    let word = fx.word();
    let g_var = fx.b.var(1);
    let refl = fx.b.ctor(fx.refl);
    let refl = fx.b.app(refl, &[word, g_var]);
    let eq = fx.b.type_con(fx.eq);
    let same = fx.b.app(eq, &[ty, p_var, refl]);
    let same = fx.b.erased("same", same);
    let matched = fx.b.with_hypotheses(matched, 0, &[same]);
    let lam = fx.b.lam(&[x, k, g, p], matched);
    assert_eq!(typed(&mut fx, lam), Ok(()));
}

// ---- programs through the checker -------------------------------------------------

/// What the kernel says of a program the checker accepts with no error: the
/// file `main.lus` holding `text`, checked with the library of the
/// repository.
fn through_the_checker(name: &str, text: &str) -> Result<(), Vec<Refusal>> {
    use lus_elab::{DiskFiles, collect, load};
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-strict-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(error) = std::fs::create_dir_all(&dir) {
        panic!("cannot make {}: {error}", dir.display());
    }
    let file = dir.join("main.lus");
    if let Err(error) = std::fs::write(&file, text) {
        panic!("cannot write {}: {error}", file.display());
    }
    let roots = vec![(
        "std".to_string(),
        repo.join("std").to_string_lossy().into_owned(),
    )];
    let inputs = vec![dir.to_string_lossy().into_owned()];
    let answer = lus_testkit::with_big_stack(|| {
        let mut session = load(&DiskFiles, &roots, &inputs);
        collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
        assert!(passes.is_empty(), "{passes:?}");
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name| ctx.text_of(name) == SOME_VALUE;
        // Each definition named `main` is the `main` of its program
        // (`lang.md` 4.2).
        let mains: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| ctx.text_of(defined.name) == "main")
            .map(|defined| defined.global)
            .collect();
        lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &globals,
            &some_value,
            &mains,
        )
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

#[test]
fn a_constant_decision_holds_the_proof_of_its_equation() {
    let text = "\
public three: u64 = 3;
public less = constant { three < 4 };
";
    assert_eq!(through_the_checker("constant-decision", text), Ok(()));
}

#[test]
fn a_ghost_taken_from_a_decision_on_literals_is_its_proof() {
    let text = "\
public probe = function (x: u64) -> u64 {
    three: u64 = 3;
    four: u64 = 4;
    pf: natural(three) < natural(four) = match less(a = three, b = four) {
        .Yes(proof = proof) { proof }
        .No { _ }
    };
    x
};
";
    assert_eq!(through_the_checker("ghost-decision", text), Ok(()));
}

#[test]
fn a_ghost_taken_from_eq_on_equal_literals_is_refl() {
    let text = "\
public probe = function (x: u64) -> u64 {
    three: u64 = 3;
    pf: Equal(three, 3, T = u64) = match equal(a = three, b = 3) {
        .Yes(proof = proof) { proof }
        .No { .Reflexivity }
    };
    x
};
";
    assert_eq!(through_the_checker("equal-refl", text), Ok(()));
}

#[test]
fn a_constant_with_a_long_computation_in_a_ghost_field_is_checked() {
    let text = "\
down = function (n: Natural) -> Natural {
    match n {
        .Zero { .Zero }
        .Successor(m) { self(m) }
    }
};

public both: (x: u64, p: Natural) = constant (x = 3, p = down(20000000));
";
    assert_eq!(through_the_checker("ghost-loop", text), Ok(()));
}

// ---- `constant` ------------------------------------------------------------------------

#[test]
fn a_const_is_typed_by_its_term_and_read_as_its_value_form() {
    let mut fx = Fx::new();
    let constant = const_ten(&mut fx, 10);
    let ten = fx.lit(10);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = type_of(&mut kernel, &Context::new(), constant);
    let word = fx.word_value();
    let Ok(ty) = ty else {
        panic!("the constant is refused: {ty:?}");
    };
    assert_eq!(conv(&mut kernel, Lvl(0), &ty, &word), Ok(true));
    let value = normal(&mut kernel, constant);
    assert_eq!(value.as_ref().ok().and_then(word_of), Some(10));
    assert!(convertible(&mut kernel, constant, ten));
    let outcome = strict::normalize(&mut kernel, &Context::new(), constant, &word);
    assert!(
        matches!(&outcome, Ok(Outcome::Value(value)) if word_of(value) == Some(10)),
        "{outcome:?}"
    );
}

#[test]
fn a_const_whose_value_form_is_wrong_is_refused() {
    let mut fx = Fx::new();
    let constant = const_ten(&mut fx, 9);
    let constant = here(&mut fx, constant);
    let refusal = typed(&mut fx, constant).err();
    assert_eq!(refusal.map(|r| r.why), Some(Why::Const));
    assert_eq!(refusal.map(|r| r.origin), Some(HERE));
}

#[test]
fn a_const_whose_term_is_not_closed_or_is_stuck_is_refused() {
    // Under [x, k, g]: `constant machine_integer_sum(x, x).value`, `constant machine_integer_sum(g,
    // g).value`, and `const puts(3)`, each carrying a literal.
    let mut fx = Fx::new();
    for case in 0..3 {
        let term = with_params(&mut fx, |fx| {
            let written = match case {
                0 => {
                    let x = fx.b.var(2);
                    twice(fx, x)
                }
                1 => {
                    let g = fx.b.var(0);
                    twice(fx, g)
                }
                _ => {
                    let three = fx.lit(3);
                    let head = fx.b.global(fx.puts);
                    fx.b.app(head, &[three])
                }
            };
            let form = fx.lit(3);
            let constant = fx.b.const_of(written, form);
            here(fx, constant)
        });
        let refusal = typed(&mut fx, term).err();
        assert_eq!(refusal.map(|r| r.why), Some(Why::Const), "case {case}");
        assert_eq!(refusal.map(|r| r.origin), Some(HERE), "case {case}");
    }
}

#[test]
fn a_const_that_carries_no_value_form_is_refused() {
    // `constant machine_integer_sum(a = 5, b = 5).value` carrying itself.
    let mut fx = Fx::new();
    let five = fx.lit(5);
    let written = twice(&mut fx, five);
    let constant = fx.b.const_of(written, written);
    let constant = here(&mut fx, constant);
    let refusal = typed(&mut fx, constant).err();
    assert_eq!(refusal.map(|r| r.why), Some(Why::Const));
    assert_eq!(refusal.map(|r| r.origin), Some(HERE));
}

#[test]
fn a_binding_that_may_not_end_is_run_even_when_it_is_erased() {
    // `ghost y: u64 = spin(3); 5` is stuck at `spin` (`lang.md` 2.8), and
    // `ghost y: u64 = puts(3); 5` is `5`: an erased binding that ends is not run.
    let mut fx = Fx::new();
    let spin = spin(&mut fx);
    let mut terms = Vec::new();
    for head in [spin, fx.puts] {
        let three = fx.lit(3);
        let callee = fx.b.global(head);
        let value = fx.b.app(callee, &[three]);
        let body = fx.lit(5);
        let ty = fx.word();
        let name = fx.b.name("y");
        let id = fx.b.store.add_let(LetData {
            name,
            ty,
            written: Written::Ghost,
            value,
            body,
        });
        terms.push(fx.b.add(Term::Let(id)));
    }
    let info = may_not_end(&fx, &[spin]);
    let mut kernel = kernel(&fx.b, &info);
    let word = fx.word_value();
    let cx = Context::new();
    let outcome = strict::normalize(&mut kernel, &cx, terms[0], &word);
    assert!(
        matches!(outcome, Ok(Outcome::Stuck(Stuck::MayNotEnd(id))) if id == spin),
        "{outcome:?}"
    );
    let outcome = strict::normalize(&mut kernel, &cx, terms[1], &word);
    assert!(
        matches!(&outcome, Ok(Outcome::Value(value)) if word_of(value) == Some(5)),
        "{outcome:?}"
    );
}

#[test]
fn max_through_a_key_of_an_order_is_accepted() {
    // `ord.less(a, b)` is of class `ghost`: the field `less` of `Ord(T)` gives a
    // `ghost Type`, and `Decision` asks for one (`lang.md` 4.7).
    let text = "\
public pick = function (x: u64) -> u64 {
    std.ord.machine_integer_maximum(a = x, b = 4, ord = std.ord.of_u64)
};
";
    assert_eq!(
        through_the_checker("ord-machine_integer_maximum", text),
        Ok(())
    );
}

// ---- the checker's heap ---------------------------------------------------------

/// `Heap`, `checker_heap`, `Option`, and `allocate` and `deallocate` of `memory.lus`
/// with every token a `Heap`: what a run reads of them is their names and
/// the shape of what they give.
struct Heaps {
    heap: TermId,
    option: TypeConId,
    none: CtorId,
    some: CtorId,
    checker_heap: GlobalId,
    alloc: GlobalId,
    free: GlobalId,
}

fn heaps(fx: &mut Fx) -> Heaps {
    // The instance and the fact the allocator asks are words here: the
    // checker's memory reads neither.
    let word = fx.word();
    let b = &mut fx.b;
    let tracked = b.sort_of(SortClass::Tracked);
    let heap_id = b.declare("Heap", tracked);
    let heap = b.global(heap_id);
    // Option = type (T: Type) { none, some(value: T) };
    let sort = b.sort();
    let t = b.erased("T", sort);
    let option = b.declare_type("Option", &[t], &[]);
    let none = b.declare_ctor(option, "none", &[], &[]);
    let t_var = b.var(0);
    let value = b.binder(Mark::Many, "value", t_var);
    let some = b.declare_ctor(option, "some", &[value], &[]);
    // extern checker_heap: function () -> Heap;
    let ty = b.pi(&[], heap);
    let checker_heap = b.declare("checker_heap", ty);
    // extern alloc: function (T: Type, inst: u64, state: Heap, fits: u64)
    //     -> (state: Heap, made: Option((at: Heap, access: Heap, alloc: Heap)));
    let sort = b.sort();
    let t = b.erased("T", sort);
    let inst = b.erased("instance", word);
    let state = b.tracked("state", heap);
    let fits = b.binder(Mark::Many, "fits", word);
    let parts = ["at", "access", "allocation"].map(|name| b.tracked(name, heap));
    let made_ty = b.tuple_ty(&parts);
    let option_head = b.type_con(option);
    let made_ty = b.app(option_head, &[made_ty]);
    let given_state = b.tracked("state", heap);
    let made = b.binder(Mark::Many, "made", made_ty);
    let result = b.tuple_ty(&[given_state, made]);
    let ty = b.pi(&[t, inst, state, fits], result);
    let alloc = b.declare("allocate", ty);
    // extern free: function (T: Type, inst: u64, state: Heap, at: Heap,
    //     access: Heap, alloc: Heap) -> (state: Heap);
    let sort = b.sort();
    let t = b.erased("T", sort);
    let inst = b.erased("instance", word);
    let binders = ["state", "at", "access", "allocation"].map(|name| b.tracked(name, heap));
    let given_state = b.tracked("state", heap);
    let result = b.tuple_ty(&[given_state]);
    let all = [t, inst, binders[0], binders[1], binders[2], binders[3]];
    let ty = b.pi(&all, result);
    let free = b.declare("deallocate", ty);
    b.signature
        .builtins_mut()
        .set(Known::MemoryCheckerHeap, Found::Global(checker_heap));
    b.signature
        .builtins_mut()
        .set(Known::MemoryAllocFunction, Found::Global(alloc));
    b.signature
        .builtins_mut()
        .set(Known::MemoryFree, Found::Global(free));
    Heaps {
        heap,
        option,
        none,
        some,
        checker_heap,
        alloc,
        free,
    }
}

/// `{ h = checker_heap(); r = allocation(u64, 0, h, 0); match r.made { none { 0 }
/// some(value) { free(u64, 0, r.state, value.at, value.access, value.alloc);
/// 7 } } }`, with `deallocate` called `frees` times.
fn allocating(fx: &mut Fx, heaps: &Heaps, frees: usize) -> TermId {
    let word = fx.word();
    let seven = fx.lit(7);
    let zero = fx.lit(0);
    let b = &mut fx.b;
    // Under `h`, `r` and `value`.
    let mut body = seven;
    // The innermost call is built first, under the bindings of the calls
    // before it.
    for done in 0..frees {
        let above = u32::try_from(frees - 1 - done).unwrap_or(u32::MAX);
        let value = b.var(above);
        let r = b.var(above + 1);
        let state = b.proj(r, 0, "state");
        let at = b.proj(value, 0, "at");
        let value = b.var(above);
        let access = b.proj(value, 1, "access");
        let value = b.var(above);
        let alloc_token = b.proj(value, 2, "allocation");
        let head = b.global(heaps.free);
        let call = b.app(head, &[word, zero, state, at, access, alloc_token]);
        let given_state = b.tracked("state", heaps.heap);
        let given = b.tuple_ty(&[given_state]);
        body = b.let_in("freeing_appends_cell_to_free_chain", given, call, body);
    }
    let r = b.var(0);
    let made = b.proj(r, 1, "made");
    let motive = word;
    let found = b.match_on(
        made,
        heaps.option,
        motive,
        &[(heaps.none, zero), (heaps.some, body)],
    );
    let h = b.var(0);
    let head = b.global(heaps.alloc);
    let alloc_call = b.app(head, &[word, zero, h, zero]);
    let alloc_ty = b
        .signature
        .global(heaps.alloc)
        .map(|decl| decl.ty)
        .expect("allocation is declared");
    let Some(Term::Pi(_, result, _)) = b.store.term(alloc_ty) else {
        panic!("allocation has a function type");
    };
    let with_r = b.let_in("r", result, alloc_call, found);
    let head = b.global(heaps.checker_heap);
    let opened = b.app(head, &[]);
    b.let_in("h", heaps.heap, opened, with_r)
}

#[test]
fn an_allocation_in_the_checkers_memory_is_made_and_freed() {
    // `lang.md` 2.15: the allocators run in the checker's memory, and the
    // `Allocation` they give ends the cell that `deallocate` takes back.
    let mut fx = Fx::new();
    let heaps = heaps(&mut fx);
    let once = allocating(&mut fx, &heaps, 1);
    let twice = allocating(&mut fx, &heaps, 2);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = fx.word_value();
    let outcome = strict::normalize(&mut kernel, &Context::new(), once, &ty);
    assert!(
        matches!(&outcome, Ok(Outcome::Value(v)) if word_of(v) == Some(7)),
        "{outcome:?}"
    );
    // A cell freed twice is no cell of this memory the second time: the
    // run is stuck at that call, as a read of no cell is.
    let outcome = strict::normalize(&mut kernel, &Context::new(), twice, &ty);
    assert!(matches!(outcome, Ok(Outcome::Stuck(_))), "{outcome:?}");
}

// ---- the address of an element -----------------------------------------------------

/// `index` and `at_cell` of `memory.lus`, at `u64` for the address: what a
/// run reads of them is their names and the arguments `index` is given.
fn indexing(fx: &mut Fx) -> (GlobalId, GlobalId) {
    let b = &mut fx.b;
    // extern at_cell: function (T: Type, n: Natural, at: u64, i: Natural) -> u64;
    let sort = b.sort();
    let t = b.erased("T", sort);
    let n = b.erased("n", fx.nat);
    let word = {
        let [sign, width] = [b.ctor(fx.unsigned), b.ctor(fx.w64)];
        let head = b.global(fx.integer);
        b.app(head, &[sign, width])
    };
    let at = b.binder(Mark::Many, "at", word);
    let i = b.erased("i", fx.nat);
    let ty = b.pi(&[t, n, at, i], word);
    let at_cell = b.declare("at_cell", ty);
    // extern index: function (T: Type, n: Natural, at: u64, i: u64, 0 inside: Natural)
    //     -> (cell: u64, 0 same: Natural);
    let sort = b.sort();
    let t = b.erased("T", sort);
    let n = b.erased("n", fx.nat);
    let at = b.binder(Mark::Many, "at", word);
    let i = b.binder(Mark::Many, "i", word);
    let inside = b.erased("inside", fx.nat);
    let cell = b.binder(Mark::Many, "cell", word);
    let same = b.erased("same", fx.nat);
    let result = b.tuple_ty(&[cell, same]);
    let ty = b.pi(&[t, n, at, i, inside], result);
    let index = b.declare("index", ty);
    let builtins = b.signature.builtins_mut();
    builtins.set(Known::MemoryAtCell, Found::Global(at_cell));
    builtins.set(Known::MemoryIndex, Found::Global(index));
    (at_cell, index)
}

#[test]
fn index_at_an_address_that_is_no_cell_of_the_run_is_stuck_at_index() {
    // `index` has its equation in the checker's memory: it gives a place
    // inside a cell the run made (`lang.md` 2.15). `64` is no such cell, so
    // the run stops at `index` whatever `i` is, and gives no address, past
    // the end or not. An address the run made is read through in
    // `tests/memory.rs`.
    let mut fx = Fx::new();
    let (_, index) = indexing(&mut fx);
    let call = |fx: &mut Fx, i: u64| {
        let word = fx.word();
        let four = fx.b.nat_lit(4);
        let at = fx.lit(64);
        let i = fx.lit(i);
        let zero = fx.b.nat_lit(0);
        let head = fx.b.global(index);
        let call = fx.b.app(head, &[word, four, at, i, zero]);
        fx.b.proj(call, 0, "cell")
    };
    let inside = call(&mut fx, 3);
    let past = call(&mut fx, 4);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = fx.word_value();
    for term in [inside, past] {
        let outcome = strict::normalize(&mut kernel, &Context::new(), term, &ty);
        assert!(
            matches!(outcome, Ok(Outcome::Stuck(Stuck::Extern(id))) if id == index),
            "{outcome:?}"
        );
    }
}

// ---- what is tracked -------------------------------------------------------------

/// How the spinning function of [`spinning`] is given its kind.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Given {
    /// Bound by `step: <kind> function (t: Heap) -> Heap = spin;`, then
    /// called: `g = step(h)`.
    Bound,
    /// Given to `apply_step = function (h: Heap, step: <kind> function (t:
    /// Heap) -> Heap) -> Heap { step(h) }`, a global: `g = apply_step(h,
    /// spin)`.
    Argument,
}

/// `{ h = checker_heap(); <the call of spin>; 7 }` with `spin = function
/// (t: Heap) -> Heap { spin(t) }` written in place, given as a `tracked
/// function` when `tracked` says so and as a function that runs otherwise.
/// No typing runs before the evaluation.
fn spinning(given: Given, tracked: bool) -> Result<Outcome, Why> {
    let mut fx = Fx::new();
    let heaps = heaps(&mut fx);
    let seven = fx.lit(7);
    let b = &mut fx.b;
    let class = if tracked {
        PiClass::Tracked
    } else {
        PiClass::Computed
    };
    let taken = b.tracked("t", heaps.heap);
    let step_ty = b.pi_of(&[taken], heaps.heap, class);
    // apply_step = function (h: Heap, step: <step_ty>) -> Heap { step(h) }.
    let h = b.tracked("h", heaps.heap);
    let step = b.binder(Mark::Many, "step", step_ty);
    let apply_ty = b.pi(&[h, step], heaps.heap);
    let (head, arg) = (b.var(0), b.var(1));
    let body = b.app(head, &[arg]);
    let lam = b.lam(&[h, step], body);
    let apply_step = b.define("apply_step", apply_ty, lam);
    // spin = function (t: Heap) -> Heap { spin(t) }: under t, then itself,
    // and the whole under `h`.
    let t = b.tracked("t", heaps.heap);
    let itself = b.var(0);
    let arg = b.var(1);
    let body = b.app(itself, &[arg]);
    let spin = b.fix("spin", &[t], heaps.heap, body, Unfold::Transparent);
    let block = match given {
        Given::Bound => {
            // Under [h, step].
            let (head, token) = (b.var(0), b.var(1));
            let called = b.app(head, &[token]);
            let block = b.let_in("g", heaps.heap, called, seven);
            let name = b.name("step");
            let binding = b.store.add_let(LetData {
                name,
                ty: step_ty,
                written: Written::None,
                value: spin,
                body: block,
            });
            b.add(Term::Let(binding))
        }
        Given::Argument => {
            // Under [h].
            let head = b.global(apply_step);
            let token = b.var(0);
            let called = b.app(head, &[token, spin]);
            b.let_in("g", heaps.heap, called, seven)
        }
    };
    let head = b.global(heaps.checker_heap);
    let opened = b.app(head, &[]);
    let term = b.let_in("h", heaps.heap, opened, block);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = fx.word_value();
    strict::normalize_within(&mut kernel, &Context::new(), term, &ty, 10_000)
        .map_err(|refusal| refusal.why)
}

#[test]
fn a_call_of_a_tracked_local_function_gives_tokens_and_runs_nothing() {
    // `lang.md` 2.5, 2.8, 2.15: a tracked function emits no code, so a call
    // of one gives the tokens its type names, and it ends whatever it
    // calls. Its body is not run: `spin` would turn for ever. A function
    // written in place is of the kind of the type it is given as, a binding
    // or a binder of a function declared anywhere, and nothing typed it
    // first.
    for given in [Given::Bound, Given::Argument] {
        let outcome = spinning(given, true);
        assert!(
            matches!(&outcome, Ok(Outcome::Value(v)) if word_of(v) == Some(7)),
            "{given:?}: {outcome:?}"
        );
        // A function that runs is run, and this one turns until the limit.
        assert_eq!(spinning(given, false).err(), Some(Why::Limit), "{given:?}");
    }
}

/// `{ done: ghost u64 = loop { puts(1) }; 7 }`, with `puts` an action when
/// `acts` says so: the loop names it, so the loop is one too (rule 6 of
/// `lang.md` 1.3).
fn erased_loop(acts: bool) -> Result<Outcome, Why> {
    let mut fx = Fx::new();
    let word = fx.word();
    let one = fx.lit(1);
    let seven = fx.lit(7);
    let puts = fx.puts;
    let b = &mut fx.b;
    let head = b.global(puts);
    let body = b.app(head, &[one]);
    let looping = b.fix_of_kind("loop", FixKind::Loop, &[], word, body, Unfold::Transparent);
    let name = b.name("done");
    let binding = b.store.add_let(LetData {
        name,
        ty: word,
        written: Written::Ghost,
        value: looping,
        body: seven,
    });
    let term = b.add(Term::Let(binding));
    if acts && fx.b.signature.set_action(puts).is_err() {
        panic!("the signature holds `puts`");
    }
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let ty = fx.word_value();
    strict::normalize(&mut kernel, &Context::new(), term, &ty).map_err(|refusal| refusal.why)
}

#[test]
fn a_loop_that_is_an_action_runs_where_it_is_bound_even_to_an_erased_name() {
    // `lang.md` 2.15, rule 6 of 1.3: a call that is no term runs in the
    // order of its block, so the loop runs, and stops at `puts`. A loop that
    // is no action and is bound to an erased name is not run.
    let outcome = erased_loop(true);
    assert!(
        matches!(&outcome, Ok(Outcome::Stuck(Stuck::Extern(_)))),
        "{outcome:?}"
    );
    let outcome = erased_loop(false);
    assert!(
        matches!(&outcome, Ok(Outcome::Value(v)) if word_of(v) == Some(7)),
        "{outcome:?}"
    );
}

/// The fewest steps within which `term` runs to a value.
fn steps_of(kernel: &mut Kernel, term: TermId, ty: &Value) -> u64 {
    let runs = |kernel: &mut Kernel, limit: u64| {
        matches!(
            strict::normalize_within(kernel, &Context::new(), term, ty, limit),
            Ok(Outcome::Value(_))
        )
    };
    let (mut low, mut high) = (0u64, 1u64);
    while !runs(kernel, high) {
        low = high;
        high *= 2;
    }
    // `low` is cut short and `high` runs.
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if runs(kernel, middle) {
            high = middle;
        } else {
            low = middle;
        }
    }
    high
}

#[test]
fn a_run_of_integer_operations_takes_the_steps_it_always_took() {
    let mut fx = Fx::new();
    let sum = summing_loop(&mut fx, 10);
    let list = rounds(&mut fx);
    let count = counting(&mut fx, &list, 10);
    let info = CheckInfo::default();
    let mut kernel = kernel(&fx.b, &info);
    let word = fx.word_value();
    let rounds = Value::new(ValueKind::TypeCon(list.ty, Vec::new().into()));
    // The steps are those of the run, which `lang.md` 2.15 bounds: how the
    // kernel computes an operation on two literals is none of them.
    assert_eq!(steps_of(&mut kernel, sum, &word), 73);
    assert_eq!(steps_of(&mut kernel, count, &rounds), 53);
}
