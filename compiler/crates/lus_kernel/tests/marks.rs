//! Uses by class and the erased fragment (`lang.md` 1.1 to 1.3, 2.2, 2.4 to
//! 2.6, 2.8, 2.10, 2.14), on definitions built by hand. Each rule has a term
//! that keeps it and one that breaks it, and a refusal is asserted with the
//! place it names. The runtime data is `u64`, copied, and `Token`, owned.

use lus_core::check::CheckInfo;
use lus_core::ids::{Class, CtorId, GlobalId, Origin, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, LetData, PiClass, SortClass, Term, Unfold, Written};
use lus_core::testing::Builder;
use lus_kernel::marks::check_marks;
use lus_kernel::typing::check_global;
use lus_kernel::{Kernel, Refusal, Why};

/// The place of the term a refusal has to name.
const HERE: Origin = Origin(9);

/// The types the tests speak of, and the answers of the checker that a test
/// changes by hand.
struct Fx {
    b: Builder,
    u64: GlobalId,
    token: GlobalId,
    unit: TypeConId,
    unit_value: CtorId,
    boolean: TypeConId,
    yes: CtorId,
    no: CtorId,
    empty: TypeConId,
    eq: TypeConId,
    refl: CtorId,
    nat: TypeConId,
    zero: CtorId,
    succ: CtorId,
    pair: TypeConId,
    pair_of: CtorId,
    option: TypeConId,
    none: CtorId,
    some: CtorId,
    /// `extern drop: 0 function (t: Token) -> Unit;`, which is nothing at
    /// runtime: nothing it takes or gives has a size.
    drop: GlobalId,
    /// `extern eat: function (t: Token) -> u64;`, a call.
    eat: GlobalId,
    erased: Vec<GlobalId>,
    may_not_end: Vec<GlobalId>,
}

impl Fx {
    fn new() -> Fx {
        let mut b = Builder::new();
        // extern u64: * Type; extern Token: 1 Type;
        let sort = b.sort_of(SortClass::Many);
        let u64 = b.declare_global("u64", sort, None, Unfold::Transparent, GlobalKind::Extern);
        let sort = b.sort_of(SortClass::One);
        let token = b.declare("Token", sort);
        // Unit = * type { unit; }; Bool = * type { yes; no; }; Empty = type { };
        let unit = b.declare_type_of("Unit", &[], &[], Some(Class::Many));
        let unit_value = b.declare_ctor(unit, "unit", &[], &[]);
        let boolean = b.declare_type_of("Bool", &[], &[], Some(Class::Many));
        let yes = b.declare_ctor(boolean, "yes", &[], &[]);
        let no = b.declare_ctor(boolean, "no", &[], &[]);
        let empty = b.declare_type("Empty", &[], &[]);
        // Eq = type Eq(T: Type, left: T, right: T) { refl: Eq(T, left, left); };
        let sort = b.sort();
        let t = b.erased("T", sort);
        let t_in_left = b.var(0);
        let left = b.erased("left", t_in_left);
        let t_in_right = b.var(1);
        let right = b.erased("right", t_in_right);
        let eq = b.declare_type("Eq", &[t, left], &[right]);
        let left_in_refl = b.var(0);
        let refl = b.declare_ctor(eq, "refl", &[], &[left_in_refl]);
        // Nat = type Nat { zero; succ(pred: Nat); };
        let nat = b.declare_type("Nat", &[], &[]);
        let zero = b.declare_ctor(nat, "zero", &[], &[]);
        let nat_ty = b.type_con(nat);
        let pred = b.written(Written::None, "pred", nat_ty);
        let succ = b.declare_ctor(nat, "succ", &[pred], &[]);
        // Pair = type { pair(first: Token, second: Token); };
        let pair = b.declare_type("Pair", &[], &[]);
        let token_ty = b.global(token);
        let first = b.written(Written::None, "first", token_ty);
        let second = b.written(Written::None, "second", token_ty);
        let pair_of = b.declare_ctor(pair, "pair", &[first, second], &[]);
        // Option = type (T: Type) { none; some(value: T); };
        let sort = b.sort();
        let t = b.erased("T", sort);
        let option = b.declare_type("Option", &[t], &[]);
        let none = b.declare_ctor(option, "none", &[], &[]);
        let t_in_value = b.var(0);
        let value = b.written(Written::None, "value", t_in_value);
        let some = b.declare_ctor(option, "some", &[value], &[]);
        // extern drop: 0 function (t: Token) -> Unit;
        let token_ty = b.global(token);
        let t = b.written(Written::None, "t", token_ty);
        let unit_ty = b.type_con(unit);
        let drop_ty = b.pi_of(&[t], unit_ty, PiClass::Zero);
        let drop = b.declare_global(
            "drop",
            drop_ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );
        // extern eat: function (t: Token) -> u64;
        let u64_ty = b.global(u64);
        let eat_ty = b.pi(&[t], u64_ty);
        let eat = b.declare_global("eat", eat_ty, None, Unfold::Transparent, GlobalKind::Extern);
        let builtins = b.signature.builtins_mut();
        builtins.u64_type = Some(u64);
        builtins.unit = Some(unit);
        builtins.nat = Some(nat);
        builtins.zero = Some(zero);
        builtins.succ = Some(succ);
        builtins.eq = Some(eq);
        Fx {
            b,
            u64,
            token,
            unit,
            unit_value,
            boolean,
            yes,
            no,
            empty,
            eq,
            refl,
            nat,
            zero,
            succ,
            pair,
            pair_of,
            option,
            none,
            some,
            drop,
            eat,
            erased: Vec::new(),
            may_not_end: Vec::new(),
        }
    }

    fn u64_ty(&mut self) -> TermId {
        self.b.global(self.u64)
    }

    fn token_ty(&mut self) -> TermId {
        self.b.global(self.token)
    }

    fn unit_ty(&mut self) -> TermId {
        self.b.type_con(self.unit)
    }

    fn pair_ty(&mut self) -> TermId {
        self.b.type_con(self.pair)
    }

    fn lit(&mut self, value: u64) -> TermId {
        self.b.u64_lit(value)
    }

    /// A binder with nothing written: it has the class of its type.
    fn plain(&mut self, name: &str, ty: TermId) -> Binder {
        self.b.written(Written::None, name, ty)
    }

    /// A binder whose type is written `1 T`.
    fn once(&mut self, name: &str, ty: TermId) -> Binder {
        self.b.written(Written::Once, name, ty)
    }

    /// A binder whose type is written `0 T`.
    fn ghost(&mut self, name: &str, ty: TermId) -> Binder {
        self.b.written(Written::Ghost, name, ty)
    }

    /// `pair(first, second)`.
    fn pair_of(&mut self, first: TermId, second: TermId) -> TermId {
        let head = self.b.ctor(self.pair_of);
        self.b.app(head, &[first, second])
    }

    /// `tuple (a: ty, b: ty)`.
    fn two(&mut self, ty: TermId) -> TermId {
        let a = self.plain("a", ty);
        let b = self.plain("b", ty);
        self.b.tuple_ty(&[a, b])
    }

    /// `Eq(T, left, right)`.
    fn eq_of(&mut self, ty: TermId, left: TermId, right: TermId) -> TermId {
        let head = self.b.type_con(self.eq);
        self.b.app(head, &[ty, left, right])
    }

    /// `drop(t)`, which gives `unit` and is nothing at runtime.
    fn drop_of(&mut self, t: TermId) -> TermId {
        let head = self.b.global(self.drop);
        self.b.app(head, &[t])
    }

    fn unit_value(&mut self) -> TermId {
        self.b.ctor(self.unit_value)
    }

    fn var(&mut self, ix: u32) -> TermId {
        self.b.var(ix)
    }

    /// The same node again, at `place`.
    fn at(&mut self, term: TermId, place: Origin) -> TermId {
        let Some(node) = self.b.store.term(term) else {
            panic!("the store does not hold that term");
        };
        self.b.add_at(node, place)
    }

    /// `name = function (binders) -> result { body };`.
    fn function(
        &mut self,
        name: &str,
        binders: &[Binder],
        result: TermId,
        body: TermId,
    ) -> GlobalId {
        let ty = self.b.pi(binders, result);
        let value = self.b.lam(binders, body);
        self.b.define(name, ty, value)
    }

    /// A `match` on a `Bool`.
    fn by_cases(&mut self, scrutinee: TermId, result: TermId, yes: TermId, no: TermId) -> TermId {
        self.b.match_on(
            scrutinee,
            self.boolean,
            result,
            &[(self.yes, yes), (self.no, no)],
        )
    }

    /// `name: ty = value; body`, with `written` at the head of `ty`.
    fn binding(&mut self, written: Written, ty: TermId, value: TermId, body: TermId) -> TermId {
        let name = self.b.name("y");
        let id = self.b.store.add_let(LetData {
            name,
            ty,
            written,
            twin_of: None,
            value,
            body,
        });
        self.b.add(Term::Let(id))
    }

    /// A loop of `state` giving `result`, applied to `firsts`. The body
    /// stands under the state and then the loop's name.
    fn run_loop(
        &mut self,
        state: &[Binder],
        result: TermId,
        body: TermId,
        firsts: &[TermId],
    ) -> TermId {
        let fix = self.b.fix_of_kind(
            "again",
            lus_core::term::FixKind::Loop,
            state,
            result,
            body,
            Unfold::Opaque,
        );
        self.b.app(fix, firsts)
    }

    /// The answers of a checker: the tables as the test set them, and no
    /// entry for a binding or a loop, which the kernel does not read.
    fn info(&self) -> CheckInfo {
        let globals = self.b.signature.global_count() as usize;
        let mut info = CheckInfo {
            erased: vec![false; globals],
            may_not_end: vec![false; globals],
            ..CheckInfo::default()
        };
        for id in &self.erased {
            info.erased[id.index() as usize] = true;
        }
        for id in &self.may_not_end {
            info.may_not_end[id.index() as usize] = true;
        }
        info
    }

    /// What the check of uses says of `id`, once typing has said the term is
    /// well typed, so a refusal is known to come from the uses.
    fn check(&self, id: GlobalId) -> Result<(), Refusal> {
        let info = self.info();
        let mut kernel = Kernel::new(&self.b.store, &self.b.signature, &info);
        if let Err(refusal) = check_global(&mut kernel, id) {
            panic!("the test program is not well typed: {refusal:?}");
        }
        check_marks(&mut kernel, id)
    }
}

fn why(result: Result<(), Refusal>) -> Option<Why> {
    result.err().map(|refusal| refusal.why)
}

/// The refusal a test expects: at `HERE`, in `global`, for `why`.
fn refused(global: GlobalId, why: Why) -> Result<(), Refusal> {
    Err(Refusal {
        origin: HERE,
        global,
        why,
    })
}

// ---- an owned parameter -------------------------------------------------------

#[test]
fn an_owned_parameter_used_once_passes() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let x = fx.plain("x", token);
    let body = fx.var(0);
    let f = fx.function("f", &[x], token, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (x: Token) -> Pair { pair(x, x) }`.
#[test]
fn an_owned_parameter_used_twice_on_one_path_is_refused_at_the_second_use() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let pair = fx.pair_ty();
    let x = fx.plain("x", token);
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.at(second, HERE);
    let body = fx.pair_of(first, second);
    let f = fx.function("f", &[x], pair, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (x: Token, c: Bool) -> Unit { match c { yes => drop(x), no =>
/// unit } }`: the branch that leaves `x` is where it is refused.
#[test]
fn an_owned_parameter_used_on_one_branch_only_is_refused_at_the_other() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let x = fx.plain("x", token);
    let bool_ty = fx.b.type_con(fx.boolean);
    let c = fx.plain("c", bool_ty);
    let x_use = fx.var(1);
    let yes_body = fx.drop_of(x_use);
    let no_body = fx.unit_value();
    let no_body = fx.at(no_body, HERE);
    let scrutinee = fx.var(0);
    let unit = fx.unit_ty();
    let body = fx.by_cases(scrutinee, unit, yes_body, no_body);
    let f = fx.function("f", &[x, c], unit, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (x: Token, e: 0 Empty, c: Bool) -> Unit { match c { yes =>
/// drop(x), no => match e { } } }`: the second branch never returns, so what
/// it leaves is not lost (`lang.md` 2.6).
#[test]
fn an_owned_parameter_left_on_a_path_that_never_returns_is_excused() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let x = fx.plain("x", token);
    let empty_ty = fx.b.type_con(fx.empty);
    let e = fx.ghost("e", empty_ty);
    let bool_ty = fx.b.type_con(fx.boolean);
    let c = fx.plain("c", bool_ty);
    let x_use = fx.var(2);
    let yes_body = fx.drop_of(x_use);
    let absurd = fx.var(1);
    let unit = fx.unit_ty();
    let no_body =
        fx.b.match_full(absurd, Some(fx.empty), "absurd", unit, &[], None);
    let scrutinee = fx.var(0);
    let body = fx.by_cases(scrutinee, unit, yes_body, no_body);
    let f = fx.function("f", &[x, e, c], unit, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// The same with `x` used twice before the empty `match`: only what is left
/// unused is excused, not a second use on the way.
#[test]
fn an_owned_parameter_used_twice_on_a_path_that_never_returns_is_refused() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let pair = fx.pair_ty();
    let unit = fx.unit_ty();
    let x = fx.plain("x", token);
    let empty_ty = fx.b.type_con(fx.empty);
    let e = fx.ghost("e", empty_ty);
    // Under [x, e]: `y: Pair = pair(x, x); match e { }`.
    let first = fx.var(1);
    let second = fx.var(1);
    let second = fx.at(second, HERE);
    let value = fx.pair_of(first, second);
    // Under [x, e, y].
    let absurd = fx.var(1);
    let rest =
        fx.b.match_full(absurd, Some(fx.empty), "absurd", unit, &[], None);
    let body = fx.binding(Written::None, pair, value, rest);
    let f = fx.function("f", &[x, e], unit, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (x: Token, p: 0 Eq(Token, x, x)) -> Token { x }`: `x` in the type
/// of `p` is its erased shadow and counts nothing (`lang.md` 1.3, rule 1).
#[test]
fn an_owned_parameter_in_a_type_counts_nothing() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let x = fx.plain("x", token);
    let left = fx.var(0);
    let right = fx.var(0);
    let proof_ty = fx.eq_of(token, left, right);
    let p = fx.ghost("p", proof_ty);
    let body = fx.var(1);
    let f = fx.function("f", &[x, p], token, body);
    assert_eq!(fx.check(f), Ok(()));
}

// ---- an erased parameter ------------------------------------------------------

/// `function (n: 0 u64, x: u64, v: Eq(u64, n, x)) -> u64 { x }`: `n` is only
/// in types, and `v` is of class `0` with nothing written.
#[test]
fn an_erased_parameter_used_in_types_only_passes() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let n = fx.ghost("n", u64);
    let x = fx.plain("x", u64);
    let left = fx.var(1);
    let right = fx.var(0);
    let proof_ty = fx.eq_of(u64, left, right);
    let v = fx.plain("v", proof_ty);
    let body = fx.var(1);
    let f = fx.function("f", &[n, x, v], u64, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (x: 0 u64) -> u64 { x }`.
#[test]
fn an_erased_parameter_used_at_runtime_is_refused_at_the_use() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.ghost("x", u64);
    let body = fx.var(0);
    let body = fx.at(body, HERE);
    let f = fx.function("f", &[x], u64, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (e: Eq(u64, 0, 0), x: u64) -> Eq(..) { e }` run as the table
/// says: a proof has class `0` with nothing written, so returning it at
/// runtime is a use of an erased binder (`lang.md` 4.3).
#[test]
fn a_value_of_a_type_of_class_zero_used_at_runtime_is_refused() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let zero = fx.lit(0);
    let proof_ty = fx.eq_of(u64, zero, zero);
    let e = fx.plain("e", proof_ty);
    let body = fx.var(0);
    let body = fx.at(body, HERE);
    let f = fx.function("f", &[e], proof_ty, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
    // Erased, as the class of its result says, it passes.
    fx.erased.push(f);
    assert_eq!(fx.check(f), Ok(()));
}

/// `keep = function (n: 0 u64, k: u64) -> u64 { k };` and `function (x: 0
/// u64, k: u64) -> u64 { keep(x, k) }`: `x` goes to an erased binder.
#[test]
fn an_erased_parameter_passed_to_an_erased_binder_passes() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let n = fx.ghost("n", u64);
    let k = fx.plain("k", u64);
    let body = fx.var(0);
    let keep = fx.function("keep", &[n, k], u64, body);
    let x = fx.ghost("x", u64);
    let head = fx.b.global(keep);
    let erased_arg = fx.var(1);
    let runtime_arg = fx.var(0);
    let body = fx.b.app(head, &[erased_arg, runtime_arg]);
    let f = fx.function("f", &[x, k], u64, body);
    assert_eq!(fx.check(keep), Ok(()));
    assert_eq!(fx.check(f), Ok(()));
}

// ---- the class of the instance ----------------------------------------------

/// `function (o: Option(<ty>)) -> tuple (a: <ty>, b: <ty>) { match o { none
/// => ..., some(v) => (v, v) } }`: the field of `some` has the class of the
/// argument of `Option` at this instance (`lang.md` 1.3, rule 2). The `none`
/// branch never returns, through an `Empty` in scope.
fn option_twice(owned: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let inner = if owned { fx.token_ty() } else { fx.u64_ty() };
    let option_head = fx.b.type_con(fx.option);
    let option_ty = fx.b.app(option_head, &[inner]);
    let o = fx.plain("o", option_ty);
    let empty_ty = fx.b.type_con(fx.empty);
    let e = fx.ghost("e", empty_ty);
    let result = fx.two(inner);
    // Under [o, e].
    let absurd = fx.var(0);
    let none_body =
        fx.b.match_full(absurd, Some(fx.empty), "absurd", result, &[], None);
    // Under [o, e, v].
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.at(second, HERE);
    let some_body = fx.b.tuple(result, &[first, second]);
    let scrutinee = fx.var(1);
    let body = fx.b.match_on(
        scrutinee,
        fx.option,
        result,
        &[(fx.none, none_body), (fx.some, some_body)],
    );
    let f = fx.function("f", &[o, e], result, body);
    (fx, f)
}

#[test]
fn a_field_of_a_copyable_instance_is_copied() {
    let (fx, f) = option_twice(false);
    assert_eq!(fx.check(f), Ok(()));
}

#[test]
fn a_field_of_an_owned_instance_is_used_once() {
    let (fx, f) = option_twice(true);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (T: <sort>, x: T) -> tuple (a: T, b: T) { (x, x) }`: a variable
/// of bare `Type` is of a class not known, which counts as `1`; one of `*
/// Type` is copied (`lang.md` 1.3, rule 2).
fn generic_twice(sort: SortClass) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let sort = fx.b.sort_of(sort);
    let t = fx.ghost("T", sort);
    let t_in_x = fx.var(0);
    let x = fx.plain("x", t_in_x);
    // The result stands under [T, x], and its field `b` under [T, x, a].
    let t_in_a = fx.var(1);
    let a = fx.plain("a", t_in_a);
    let t_in_b = fx.var(2);
    let b = fx.plain("b", t_in_b);
    let result = fx.b.tuple_ty(&[a, b]);
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.at(second, HERE);
    let body = fx.b.tuple(result, &[first, second]);
    let f = fx.function("f", &[t, x], result, body);
    (fx, f)
}

#[test]
fn a_value_of_a_class_not_known_used_twice_is_refused() {
    let (fx, f) = generic_twice(SortClass::Any);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
    let (fx, f) = generic_twice(SortClass::One);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

#[test]
fn a_value_of_a_copyable_sort_used_twice_passes() {
    let (fx, f) = generic_twice(SortClass::Many);
    assert_eq!(fx.check(f), Ok(()));
}

// ---- bindings -------------------------------------------------------------------

/// `function (t: Token) -> Pair { y: Token = t; pair(y, y) }` against `u64`
/// in a tuple of two `u64`.
#[test]
fn a_binding_of_an_owned_type_used_twice_is_refused() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let pair = fx.pair_ty();
    let t = fx.plain("t", token);
    let value = fx.var(0);
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.at(second, HERE);
    let rest = fx.pair_of(first, second);
    let body = fx.binding(Written::None, token, value, rest);
    let f = fx.function("f", &[t], pair, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

#[test]
fn a_binding_of_a_copyable_type_used_twice_passes() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let two = fx.two(u64);
    let n = fx.plain("n", u64);
    let value = fx.var(0);
    let first = fx.var(0);
    let second = fx.var(0);
    let rest = fx.b.tuple(two, &[first, second]);
    let body = fx.binding(Written::None, u64, value, rest);
    let f = fx.function("f", &[n], two, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (n: u64) -> u64 { y: 0 u64 = n; y }`.
#[test]
fn an_erased_binding_used_at_runtime_is_refused() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let n = fx.plain("n", u64);
    let value = fx.var(0);
    let rest = fx.var(0);
    let rest = fx.at(rest, HERE);
    let body = fx.binding(Written::Ghost, u64, value, rest);
    let f = fx.function("f", &[n], u64, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (x: 1 u64) -> u64 { y: <written> u64 = x; y }`: the value of a
/// binding written `1 u64` uses `x` once, and of one of class `*` any number
/// of times.
#[test]
fn the_value_of_a_binding_counts_at_its_class() {
    let build = |written: Written| {
        let mut fx = Fx::new();
        let u64 = fx.u64_ty();
        let x = fx.once("x", u64);
        let value = fx.var(0);
        let value = fx.at(value, HERE);
        let rest = fx.var(0);
        let body = fx.binding(written, u64, value, rest);
        let f = fx.function("f", &[x], u64, body);
        (fx, f)
    };
    let (fx, f) = build(Written::Once);
    assert_eq!(fx.check(f), Ok(()));
    let (fx, f) = build(Written::None);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (t: Token) -> Unit { y: Token = t; unit }`: an owned binding
/// that nothing uses is refused at the binding (`lang.md` 1.2).
#[test]
fn an_owned_binding_nothing_uses_is_refused_at_the_binding() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let unit = fx.unit_ty();
    let t = fx.plain("t", token);
    let value = fx.var(0);
    let rest = fx.unit_value();
    let body = fx.binding(Written::None, token, value, rest);
    let body = fx.at(body, HERE);
    let f = fx.function("f", &[t], unit, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (t: Token) -> u64 { y: 0 Token = loop again(a: Token = t)
/// unbounded { again(a) }; 0 }`: a binding whose value may not end runs where
/// it is written, whatever its class (`lang.md` 2.8), so its value takes `t`.
#[test]
fn a_ghost_binding_whose_value_may_not_end_runs() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let u64 = fx.u64_ty();
    let t = fx.plain("t", token);
    let a = fx.plain("a", token);
    // Under [t, a, again].
    let itself = fx.var(0);
    let passed = fx.var(1);
    let loop_body = fx.b.app(itself, &[passed]);
    let first = fx.var(0);
    let value = fx.run_loop(&[a], token, loop_body, &[first]);
    let rest = fx.lit(0);
    let body = fx.binding(Written::Ghost, token, value, rest);
    let f = fx.function("f", &[t], u64, body);
    fx.may_not_end.push(f);
    assert_eq!(fx.check(f), Ok(()));
}

// ---- loop state -----------------------------------------------------------------

/// `g: u64 = loop again(a: <written> u64 = 0, b: u64 = 0) unbounded {
/// again(a, a) };`.
fn state_passed_twice(written: Written) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let a = fx.b.written(written, "a", u64);
    let b = fx.plain("b", u64);
    // Under [a, b, again].
    let itself = fx.var(0);
    let first = fx.var(2);
    let second = fx.var(2);
    let second = fx.at(second, HERE);
    let body = fx.b.app(itself, &[first, second]);
    let zero = fx.lit(0);
    let value = fx.run_loop(&[a, b], u64, body, &[zero, zero]);
    let g = fx.b.define("g", u64, value);
    fx.may_not_end.push(g);
    (fx, g)
}

#[test]
fn a_loop_state_written_once_passed_on_twice_is_refused() {
    let (fx, g) = state_passed_twice(Written::Once);
    assert_eq!(fx.check(g), refused(g, Why::Marks));
}

#[test]
fn a_copyable_loop_state_passed_on_twice_passes() {
    let (fx, g) = state_passed_twice(Written::None);
    assert_eq!(fx.check(g), Ok(()));
}

/// `function (x: 1 u64) -> u64 { loop again(a: <written> u64 = x) unbounded
/// { again(a) } }`: the first value is counted at the class of its state.
fn first_value(written: Written) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.once("x", u64);
    let a = fx.b.written(written, "a", u64);
    // Under [x, a, again].
    let itself = fx.var(0);
    let passed = fx.var(1);
    let body = fx.b.app(itself, &[passed]);
    let first = fx.var(0);
    let first = fx.at(first, HERE);
    let value = fx.run_loop(&[a], u64, body, &[first]);
    let f = fx.function("f", &[x], u64, value);
    fx.may_not_end.push(f);
    (fx, f)
}

#[test]
fn a_first_value_counts_at_the_class_of_its_state() {
    let (fx, f) = first_value(Written::Once);
    assert_eq!(fx.check(f), Ok(()));
    let (fx, f) = first_value(Written::None);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
    // A ghost state takes nothing from `x`, which is then never used.
    let (fx, f) = first_value(Written::Ghost);
    assert_eq!(why(fx.check(f)), Some(Why::Marks));
}

/// `function (x: <ty>) -> u64 { loop again(a: u64 = 0) unbounded {
/// again(<use of x>) } }`: the body of a loop runs any number of times, so
/// what it takes from outside is used any number of times; a loop is no
/// function value and captures a copyable value (`lang.md` 2.14).
fn loop_from_outside(owned: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let ty = if owned { fx.token_ty() } else { fx.u64_ty() };
    let x = fx.plain("x", ty);
    let a = fx.plain("a", u64);
    // Under [x, a, again].
    let itself = fx.var(0);
    let outside = fx.var(2);
    let outside = fx.at(outside, HERE);
    let passed = if owned {
        let eat = fx.b.global(fx.eat);
        fx.b.app(eat, &[outside])
    } else {
        outside
    };
    let body = fx.b.app(itself, &[passed]);
    let zero = fx.lit(0);
    let value = fx.run_loop(&[a], u64, body, &[zero]);
    let f = fx.function("f", &[x], u64, value);
    fx.may_not_end.push(f);
    (fx, f)
}

#[test]
fn a_loop_that_uses_an_owned_value_from_outside_is_refused() {
    let (fx, f) = loop_from_outside(true);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

#[test]
fn a_loop_that_uses_a_copyable_value_from_outside_passes() {
    let (fx, f) = loop_from_outside(false);
    assert_eq!(fx.check(f), Ok(()));
}

#[test]
fn the_tables_of_bindings_and_loops_are_not_read() {
    let (fx, g) = state_passed_twice(Written::None);
    let mut info = fx.info();
    info.let_marks.clear();
    info.loop_marks.clear();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    assert_eq!(check_marks(&mut kernel, g), Ok(()));
}

// ---- records by path (`lang.md` 2.10) ---------------------------------------------

/// `function (p: Pair) -> Pair { pair(p.first, p.<second>) }`.
fn fields(second: u32) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let pair = fx.pair_ty();
    let p = fx.plain("p", pair);
    let base = fx.var(0);
    let first = fx.b.proj(base, 0, "first");
    let base = fx.var(0);
    let other = fx.b.proj(base, second, "field");
    let other = fx.at(other, HERE);
    let body = fx.pair_of(first, other);
    let f = fx.function("f", &[p], pair, body);
    (fx, f)
}

#[test]
fn an_owned_record_whose_fields_are_each_used_once_passes() {
    let (fx, f) = fields(1);
    assert_eq!(fx.check(f), Ok(()));
}

#[test]
fn an_owned_field_used_twice_is_refused_at_the_second_use() {
    let (fx, f) = fields(0);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (p: Pair) -> tuple (first: Token, whole: Pair) { (p.first, p)
/// }`: the whole uses `first` again.
#[test]
fn a_field_moved_out_and_then_the_whole_is_refused() {
    let mut fx = Fx::new();
    let pair = fx.pair_ty();
    let token = fx.token_ty();
    let first = fx.plain("first", token);
    let whole = fx.plain("whole", pair);
    let result = fx.b.tuple_ty(&[first, whole]);
    let p = fx.plain("p", pair);
    let base = fx.var(0);
    let moved = fx.b.proj(base, 0, "first");
    let again = fx.var(0);
    let again = fx.at(again, HERE);
    let body = fx.b.tuple(result, &[moved, again]);
    let f = fx.function("f", &[p], result, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

// ---- patterns (`lang.md` 2.4) -----------------------------------------------------

/// `function (p: Pair) -> Pair { match p { pair(a, b) => pair(a, <second>) }
/// }`, `second` naming `a` or `b` under [p, a, b].
fn taken_apart(second: u32) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let pair = fx.pair_ty();
    let p = fx.plain("p", pair);
    let a = fx.var(1);
    let other = fx.var(second);
    let other = fx.at(other, HERE);
    let branch = fx.pair_of(a, other);
    let scrutinee = fx.var(0);
    let motive = fx.pair_ty();
    let body =
        fx.b.match_on(scrutinee, fx.pair, motive, &[(fx.pair_of, branch)]);
    let f = fx.function("f", &[p], pair, body);
    (fx, f)
}

#[test]
fn the_fields_of_an_owned_value_are_owned() {
    let (fx, f) = taken_apart(0);
    assert_eq!(fx.check(f), Ok(()));
    let (fx, f) = taken_apart(1);
    assert_eq!(why(fx.check(f)), Some(Why::Marks));
}

// ---- functions ------------------------------------------------------------------

/// `apply = function (g: function (u: u64) -> u64, v: u64) -> u64 { g(v) }`.
fn apply(fx: &mut Fx) -> GlobalId {
    let u64 = fx.u64_ty();
    let u = fx.plain("u", u64);
    let g_ty = fx.b.pi(&[u], u64);
    let g = fx.plain("g", g_ty);
    let v = fx.plain("v", u64);
    let head = fx.var(1);
    let arg = fx.var(0);
    let body = fx.b.app(head, &[arg]);
    fx.function("apply", &[g, v], u64, body)
}

/// `function (x: <written> u64) -> u64 { apply(function (u) { x }, 0) }`.
fn lambda_mentions(written: Written) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let apply = apply(&mut fx);
    let u64 = fx.u64_ty();
    let x = fx.b.written(written, "x", u64);
    let u = fx.plain("u", u64);
    let inner = fx.var(1);
    let inner = fx.at(inner, HERE);
    let lambda = fx.b.lam(&[u], inner);
    let head = fx.b.global(apply);
    let zero = fx.lit(0);
    let body = fx.b.app(head, &[lambda, zero]);
    let f = fx.function("f", &[x], u64, body);
    (fx, f)
}

#[test]
fn a_lambda_captures_no_runtime_variable() {
    let (fx, f) = lambda_mentions(Written::None);
    assert_eq!(fx.check(f), refused(f, Why::Capture));
    let (fx, f) = lambda_mentions(Written::Once);
    assert_eq!(fx.check(f), refused(f, Why::Capture));
    // A ghost used at runtime is refused at its binder, as anywhere.
    let (fx, f) = lambda_mentions(Written::Ghost);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (x: u64) -> u64 { function h(u: u64) -> u64 { apply(function
/// (w) { h(w) }, u) }(x) }`: a lambda that calls the local function it
/// stands in calls a code address and captures nothing.
#[test]
fn a_lambda_may_call_the_local_function_around_it() {
    let mut fx = Fx::new();
    let apply = apply(&mut fx);
    let u64 = fx.u64_ty();
    let x = fx.plain("x", u64);
    let u = fx.plain("u", u64);
    let w = fx.plain("w", u64);
    // Under [x, u, h, w].
    let h_use = fx.var(1);
    let w_use = fx.var(0);
    let call = fx.b.app(h_use, &[w_use]);
    let lambda = fx.b.lam(&[w], call);
    // Under [x, u, h].
    let head = fx.b.global(apply);
    let u_use = fx.var(1);
    let fix_body = fx.b.app(head, &[lambda, u_use]);
    let fix = fx.b.fix("h", &[u], u64, fix_body, Unfold::Transparent);
    let x_use = fx.var(0);
    let body = fx.b.app(fix, &[x_use]);
    let f = fx.function("f", &[x], u64, body);
    assert_eq!(fx.check(f), Ok(()));
}

// ---- rule 5 of `lang.md` 1.3 ---------------------------------------------------------

/// `function (e: Eq(u64, 0, 0), n: u64) -> u64 { match e { refl => n } }`:
/// one constructor with no runtime field, so nothing is looked at.
#[test]
fn a_runtime_match_on_an_erased_equality_passes() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let left = fx.lit(0);
    let right = fx.lit(0);
    let proof_ty = fx.eq_of(u64, left, right);
    let e = fx.plain("e", proof_ty);
    let n = fx.plain("n", u64);
    let branch = fx.var(0);
    let scrutinee = fx.var(1);
    let body = fx.b.match_on(scrutinee, fx.eq, u64, &[(fx.refl, branch)]);
    let f = fx.function("f", &[e, n], u64, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (b: <written> Bool) -> u64 { match b { yes => 0, no => 0 } }`.
fn match_on_bool(written: Written) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let bool_ty = fx.b.type_con(fx.boolean);
    let b = fx.b.written(written, "b", bool_ty);
    let yes_body = fx.lit(0);
    let no_body = fx.lit(0);
    let scrutinee = fx.var(0);
    let body = fx.by_cases(scrutinee, u64, yes_body, no_body);
    let body = fx.at(body, HERE);
    let f = fx.function("f", &[b], u64, body);
    (fx, f)
}

#[test]
fn a_runtime_match_on_an_erased_boolean_is_refused() {
    let (fx, f) = match_on_bool(Written::Ghost);
    assert_eq!(fx.check(f), refused(f, Why::ErasedMatch));
}

#[test]
fn a_runtime_match_on_a_runtime_boolean_passes() {
    let (fx, f) = match_on_bool(Written::None);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (n: Nat) -> u64 { match n { zero => 0, succ(p) => 0 } }`: `Nat`
/// is of class `0` (`lang.md` 4.3), so this looks at an erased value.
#[test]
fn a_runtime_match_on_specification_data_is_refused() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let nat = fx.b.type_con(fx.nat);
    let n = fx.plain("n", nat);
    let zero_body = fx.lit(0);
    let succ_body = fx.lit(0);
    let scrutinee = fx.var(0);
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        u64,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let body = fx.at(body, HERE);
    let f = fx.function("f", &[n], u64, body);
    assert_eq!(fx.check(f), refused(f, Why::ErasedMatch));
}

/// `function (e: 0 Empty) -> u64 { match e { } }`: no constructor fits, so
/// there is nothing to look at.
#[test]
fn a_runtime_match_with_no_constructor_that_fits_passes() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let empty_ty = fx.b.type_con(fx.empty);
    let e = fx.ghost("e", empty_ty);
    let scrutinee = fx.var(0);
    let body =
        fx.b.match_full(scrutinee, Some(fx.empty), "absurd", u64, &[], None);
    let f = fx.function("f", &[e], u64, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// The same `match` on `Bool` inside a definition the table erases: in an
/// erased position any `match` is allowed. Its result is not of class `0`,
/// so the table may say so only of a definition whose type leaves the class
/// open; `f` returns a `u64`, so the table is refused for it instead.
#[test]
fn an_erased_definition_is_one_whose_type_allows_it() {
    let (mut fx, f) = match_on_bool(Written::Ghost);
    fx.erased.push(f);
    assert_eq!(why(fx.check(f)), Some(Why::Erased));
}

// ---- erased definitions and declarations (`lang.md` 1.2, 2.2) -----------------------

/// `lemma = 0 function (x: u64) -> u64 { x };`, erased, and `user =
/// function (y: u64) -> u64 { lemma(y) }`, runtime or erased.
fn lemma_call(user_erased: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.plain("x", u64);
    let lemma_ty = fx.b.pi_of(&[x], u64, PiClass::Zero);
    let body = fx.var(0);
    let lemma_value = fx.b.lam(&[x], body);
    let lemma = fx.b.define("lemma", lemma_ty, lemma_value);
    fx.erased.push(lemma);
    let y = fx.plain("y", u64);
    let head = fx.b.global(lemma);
    let head = fx.at(head, HERE);
    let arg = fx.var(0);
    let call = fx.b.app(head, &[arg]);
    let user_class = if user_erased {
        PiClass::Zero
    } else {
        PiClass::Computed
    };
    let user_ty = fx.b.pi_of(&[y], u64, user_class);
    let user_value = fx.b.lam(&[y], call);
    let user = fx.b.define("user", user_ty, user_value);
    if user_erased {
        fx.erased.push(user);
    }
    (fx, user)
}

#[test]
fn an_erased_definition_called_at_runtime_is_refused() {
    let (fx, user) = lemma_call(false);
    assert_eq!(fx.check(user), refused(user, Why::ErasedUse));
}

#[test]
fn an_erased_definition_called_in_an_erased_one_passes() {
    let (fx, user) = lemma_call(true);
    assert_eq!(fx.check(user), Ok(()));
}

/// `extern ghost: 0 function (x: u64) -> u64;` and `user = function (y: u64)
/// -> u64 { ghost(y) }`: a `0 function` whose call has a binder with a size
/// is no call runtime code may make (`lang.md` 2.2).
#[test]
fn a_zero_function_declaration_with_a_sized_binder_called_at_runtime_is_refused() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.plain("x", u64);
    let ghost_ty = fx.b.pi_of(&[x], u64, PiClass::Zero);
    let ghost = fx.b.declare_global(
        "ghost",
        ghost_ty,
        None,
        Unfold::Transparent,
        GlobalKind::Extern,
    );
    let head = fx.b.global(ghost);
    let head = fx.at(head, HERE);
    let arg = fx.var(0);
    let body = fx.b.app(head, &[arg]);
    let user = fx.function("user", &[x], u64, body);
    assert_eq!(fx.check(user), refused(user, Why::ErasedUse));
}

/// `function (t: Token) -> Unit { drop(t) }`: `drop` is a `0 function` over
/// a token and gives `Unit`, none of which has a size, so the call is nothing
/// and still takes `t` (`lang.md` 2.2).
#[test]
fn a_zero_function_declaration_over_what_has_no_size_is_called_at_runtime() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let unit = fx.unit_ty();
    let t = fx.plain("t", token);
    let t_use = fx.var(0);
    let body = fx.drop_of(t_use);
    let user = fx.function("user", &[t], unit, body);
    assert_eq!(fx.check(user), Ok(()));
    // The call counts its argument: dropping `t` twice uses it twice.
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let unit = fx.unit_ty();
    let two_units = fx.two(unit);
    let t = fx.plain("t", token);
    let t_use = fx.var(0);
    let first = fx.drop_of(t_use);
    let t_use = fx.var(0);
    let t_use = fx.at(t_use, HERE);
    let second = fx.drop_of(t_use);
    let body = fx.b.tuple(two_units, &[first, second]);
    let user = fx.function("user", &[t], two_units, body);
    assert_eq!(fx.check(user), refused(user, Why::Marks));
}

/// `f = function (x: u64) -> u64 { x };` with the table saying it is erased:
/// its result is of class `*`, so it runs, and an erased body would not be
/// counted (`lang.md` 1.2).
#[test]
fn a_definition_that_runs_said_to_be_erased_is_refused() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.plain("x", u64);
    let ty = fx.b.pi(&[x], u64);
    let body = fx.var(0);
    let value = fx.b.lam(&[x], body);
    let value = fx.at(value, HERE);
    let f = fx.b.define("f", ty, value);
    fx.erased.push(f);
    assert_eq!(fx.check(f), refused(f, Why::Erased));
}

/// `f = function (n: Nat) -> Nat { n };` erased, as its result says, against
/// the table saying it may not end: a definition that may not end runs
/// (`lang.md` 2.8).
#[test]
fn an_erased_definition_that_may_not_end_is_refused() {
    let mut fx = Fx::new();
    let nat = fx.b.type_con(fx.nat);
    let n = fx.plain("n", nat);
    let ty = fx.b.pi(&[n], nat);
    let body = fx.var(0);
    let value = fx.b.lam(&[n], body);
    let value = fx.at(value, HERE);
    let f = fx.b.define("f", ty, value);
    fx.erased.push(f);
    assert_eq!(fx.check(f), Ok(()));
    fx.may_not_end.push(f);
    assert_eq!(fx.check(f), refused(f, Why::Erased));
}
