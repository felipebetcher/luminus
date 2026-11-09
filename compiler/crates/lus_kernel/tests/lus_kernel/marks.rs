//! Uses by class and the erased fragment (`lang.md` 1.1 to 1.3, 2.2, 2.4 to
//! 2.6, 2.8, 2.10, 2.14), on definitions built by hand. Each rule has a term
//! that keeps it and one that breaks it, and a refusal is asserted with the
//! place it names. The runtime data is `u64`, copied, and `Token`, owned.

use lus_core::testing::Builder;
use lus_kernel::marks::check_marks;
use lus_kernel::typing::check_global;
use lus_kernel::{Kernel, Refusal, Why};
use lus_term::check::CheckInfo;
use lus_term::ids::{Class, CtorId, GlobalId, Origin, TermId, TypeConId};
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, LetData, PiClass, SortClass, Term, Unfold, Written};

use crate::fixture;
use crate::tokens;
use lus_term::check::Kind;
use lus_term::library::{Found, Known};
use tokens::Tk;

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
    /// `external drop: function (t: Token) -> Unit;`, a call that takes the
    /// token.
    drop: GlobalId,
    /// `external eat: function (t: Token) -> u64;`, a call.
    eat: GlobalId,
    erased: Vec<GlobalId>,
    may_not_end: Vec<GlobalId>,
}

impl Fx {
    fn new() -> Fx {
        let mut b = Builder::new();
        // u64 = FixedInteger(.Unsigned, .Bits64), as `fixed_integers.lus` has it;
        // Token = linear type { };
        let u64 = b.integers();
        let token_type = b.declare_type_of("Token", &[], &[], Some(Class::One));
        let sort = b.sort_of(SortClass::One);
        let body = b.type_con(token_type);
        let token = b.declare_global(
            "Token",
            sort,
            Some(body),
            Unfold::Transparent,
            GlobalKind::Def,
        );
        // Unit = free type { unit; }; Bool = free type { yes; no; }; Empty = type { };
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
        let eq = b.declare_type("Equal", &[t, left], &[right]);
        let left_in_refl = b.var(0);
        let refl = b.declare_ctor(eq, "refl", &[], &[left_in_refl]);
        // Natural = type Natural { zero; succ(pred: Natural); };
        let nat = b.declare_type("Natural", &[], &[]);
        let zero = b.declare_ctor(nat, "zero", &[], &[]);
        let nat_ty = b.type_con(nat);
        let pred = b.written(Written::None, "predecessor", nat_ty);
        let succ = b.declare_ctor(nat, "successor", &[pred], &[]);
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
        // extern drop: function (t: Token) -> Unit;
        let token_ty = b.global(token);
        let t = b.written(Written::None, "t", token_ty);
        let unit_ty = b.type_con(unit);
        let drop_ty = b.pi(&[t], unit_ty);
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
        builtins.set(Known::PreludeUnit, Found::Type(unit));
        builtins.set(Known::PreludeNatural, Found::Type(nat));
        builtins.set(Known::PreludeNaturalZero, Found::Ctor(zero));
        builtins.set(Known::PreludeNaturalSuccessor, Found::Ctor(succ));
        builtins.set(Known::PreludeEqual, Found::Type(eq));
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
            // `u64` is the definition of a type, erased by its type
            // (`lang.md` 1.2).
            erased: vec![u64],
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

    /// A binder whose type is written `linear T`.
    fn once(&mut self, name: &str, ty: TermId) -> Binder {
        self.b.written(Written::Once, name, ty)
    }

    /// A binder whose type is written `ghost T`.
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

    /// `Equal(T, left, right)`.
    fn eq_of(&mut self, ty: TermId, left: TermId, right: TermId) -> TermId {
        let head = self.b.type_con(self.eq);
        self.b.app(head, &[ty, left, right])
    }

    /// `drop(t)`, which takes `t` and gives `unit`.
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
        let matched = self.b.match_on(
            scrutinee,
            self.boolean,
            result,
            &[(self.yes, yes), (self.no, no)],
        );
        let bool_ty = self.b.type_con(self.boolean);
        fixture::with_eq(&mut self.b, matched, bool_ty)
    }

    /// `name: ty = value; body`, with `written` at the head of `ty`.
    fn binding(&mut self, written: Written, ty: TermId, value: TermId, body: TermId) -> TermId {
        let name = self.b.name("y");
        let id = self.b.store.add_let(LetData {
            name,
            ty,
            written,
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
            lus_term::term::FixKind::Loop,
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
            erased: vec![lus_term::check::Kind::Runs; globals],
            may_not_end: vec![false; globals],
            ..CheckInfo::default()
        };
        for id in &self.erased {
            info.erased[id.index() as usize] = lus_term::check::Kind::Erased;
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
        // The error the writer is shown is what the refusal says; these
        // tests read where and why the kernel stopped.
        check_marks(&mut kernel, id).map_err(|refusal| Refusal {
            error: None,
            ..refusal
        })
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
        error: None,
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

/// `function (x: Token, e: ghost Empty, c: Bool) -> Unit { match c { yes =>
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

/// `function (x: Token, p: ghost Equal(Token, x, x)) -> Token { x }`: `x` in the type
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

/// `function (n: ghost u64, x: u64, v: Equal(u64, n, x)) -> u64 { x }`: `n` is only
/// in types, and `v` is of class `ghost` with nothing written.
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

/// `function (x: ghost u64) -> u64 { x }`.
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

/// `f = function (n: u64) -> Equal(u64, n, n) { refl }`: a proof has class `ghost`
/// with nothing written (`lang.md` 4.3), so `f` is erased by its type
/// (1.2), and a table that says it runs is refused, since it ends. Erased,
/// it passes, and a runtime caller that binds its result at class `ghost` does
/// not run it.
#[test]
fn a_definition_whose_type_is_erased_said_to_run_is_refused() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let n = fx.plain("n", u64);
    let left = fx.var(0);
    let right = fx.var(0);
    let proof_ty = fx.eq_of(u64, left, right);
    let ty = fx.b.pi(&[n], proof_ty);
    let refl = fx.b.ctor(fx.refl);
    let n_use = fx.var(0);
    let body = fx.b.app(refl, &[u64, n_use]);
    let value = fx.b.lam(&[n], body);
    let value = fx.at(value, HERE);
    let f = fx.b.define("f", ty, value);
    // `g = function (m: u64) -> u64 { y: Equal(u64, m, m) = f(m); m }`.
    let m = fx.plain("m", u64);
    let head = fx.b.global(f);
    let m_use = fx.var(0);
    let call = fx.b.app(head, &[m_use]);
    let left = fx.var(0);
    let right = fx.var(0);
    let bound_ty = fx.eq_of(u64, left, right);
    let rest = fx.var(1);
    let body = fx.binding(Written::None, bound_ty, call, rest);
    let g = fx.function("g", &[m], u64, body);
    assert_eq!(fx.check(f), refused(f, Why::Erased));
    fx.erased.push(f);
    assert_eq!(fx.check(f), Ok(()));
    assert_eq!(fx.check(g), Ok(()));
    // A definition that may not end runs whatever its type (`lang.md` 2.8).
    fx.erased.clear();
    fx.may_not_end.push(f);
    assert_eq!(why(fx.check(f)), None);
}

/// `lemma = ghost function (x: u64) -> u64 { x }` with the table saying it runs:
/// a `ghost function` is erased whatever its result (`lang.md` 1.2).
#[test]
fn a_zero_function_said_to_run_is_refused() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.plain("x", u64);
    let ty = fx.b.pi_of(&[x], u64, PiClass::Zero);
    let body = fx.var(0);
    let value = fx.b.lam(&[x], body);
    let value = fx.at(value, HERE);
    let lemma = fx.b.define("lemma", ty, value);
    assert_eq!(fx.check(lemma), refused(lemma, Why::Erased));
    fx.erased.push(lemma);
    assert_eq!(fx.check(lemma), Ok(()));
}

/// `keep = function (n: ghost u64, k: u64) -> u64 { k };` and `function (x: 0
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
    let body = fixture::with_eq(&mut fx.b, body, option_ty);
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
/// of bare `Type` is of a class not known, which counts as `linear`; one of `*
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

/// `function (t: Token) -> Pair { a: Token = t; b: Token = a; pair(b, b) }`:
/// each binding reads its value once, and the name read twice is `b`, at its
/// second use (`lang.md` 1.1, 1.2).
#[test]
fn a_binding_of_a_binding_used_twice_is_refused_at_the_second_use() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let pair = fx.pair_ty();
    let t = fx.plain("t", token);
    let a_value = fx.var(0);
    let b_value = fx.var(0);
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.at(second, HERE);
    let rest = fx.pair_of(first, second);
    let inner = fx.binding(Written::None, token, b_value, rest);
    let body = fx.binding(Written::None, token, a_value, inner);
    let f = fx.function("f", &[t], pair, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (x: Token, c: Bool) -> Unit { held: Token = x; match c { yes =>
/// drop(held), no => unit } }`: the binding is read once, where it stands, and
/// the branch that leaves `held` is where it is refused (`lang.md` 1.1).
#[test]
fn a_binding_used_on_one_branch_only_is_refused_at_the_other() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let x = fx.plain("x", token);
    let bool_ty = fx.b.type_con(fx.boolean);
    let c = fx.plain("c", bool_ty);
    let value = fx.var(1);
    // Under [x, c, held].
    let held = fx.var(0);
    let yes_body = fx.drop_of(held);
    let no_body = fx.unit_value();
    let no_body = fx.at(no_body, HERE);
    let scrutinee = fx.var(1);
    let unit = fx.unit_ty();
    let cases = fx.by_cases(scrutinee, unit, yes_body, no_body);
    let body = fx.binding(Written::None, token, value, cases);
    let f = fx.function("f", &[x, c], unit, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (T: tracked Type, a: T, b: T) -> Unit { unit }`: a variable of a
/// `tracked Type` counts as `tracked` and is used once (`lang.md` 1.3, rule
/// 2), so `a` and `b` are left.
#[test]
fn a_binder_of_a_tracked_type_variable_left_unused_is_refused() {
    let mut fx = Fx::new();
    let sort = fx.b.sort_of(SortClass::Tracked);
    let t = fx.ghost("T", sort);
    let t_in_a = fx.var(0);
    let a = fx.plain("a", t_in_a);
    let t_in_b = fx.var(1);
    let b = fx.plain("b", t_in_b);
    let unit = fx.unit_ty();
    let body = fx.unit_value();
    let f = fx.function("f", &[t, a, b], unit, body);
    let why = fx.check(f).map_err(|refusal| refusal.why);
    assert_eq!(why, Err(Why::Marks));
}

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

/// `function (n: u64) -> u64 { y: ghost u64 = n; y }`.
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

/// `function (x: linear u64) -> u64 { y: <written> u64 = x; y }`: the value of a
/// binding written `linear u64` uses `x` once, and of one of class `free` any number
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

/// `function (t: Token) -> u64 { y: 0 <ty> = loop again(a: Token = t)
/// unbounded { again(a) }; 0 }`, the loop giving `<ty>`: a binding whose value
/// may not end runs where it is written, whatever its class (`lang.md` 2.8),
/// so its value takes `t`. Written `ghost`, it gives its result to no one: an
/// owned result is dropped, which is refused at the binding (2.7), and a
/// copyable one is not.
fn ghost_binding_that_runs(owned: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let u64 = fx.u64_ty();
    let result = if owned { token } else { u64 };
    let t = fx.plain("t", token);
    let a = fx.plain("a", token);
    // Under [t, a, again].
    let itself = fx.var(0);
    let passed = fx.var(1);
    let loop_body = fx.b.app(itself, &[passed]);
    let first = fx.var(0);
    let value = fx.run_loop(&[a], result, loop_body, &[first]);
    let rest = fx.lit(0);
    let body = fx.binding(Written::Ghost, result, value, rest);
    let body = fx.at(body, HERE);
    let f = fx.function("f", &[t], u64, body);
    fx.may_not_end.push(f);
    (fx, f)
}

#[test]
fn a_ghost_binding_whose_value_may_not_end_and_is_owned_is_refused() {
    let (fx, f) = ghost_binding_that_runs(true);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

#[test]
fn a_ghost_binding_whose_value_may_not_end_runs() {
    let (fx, f) = ghost_binding_that_runs(false);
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

/// `function (x: linear u64) -> u64 { loop again(a: <written> u64 = x) unbounded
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
    let body = fixture::with_eq(&mut fx.b, body, pair);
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

/// `function (e: Equal(u64, 0, 0), n: u64) -> u64 { match e { refl => n } }`:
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
    let body = fixture::with_eq(&mut fx.b, body, proof_ty);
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

/// `function (n: Natural) -> u64 { match n { zero => 0, successor(p) => 0 } }`: `Natural`
/// is of class `ghost` (`lang.md` 4.3), so this looks at an erased value.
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
    let body = fixture::with_eq(&mut fx.b, body, nat);
    let body = fx.at(body, HERE);
    let f = fx.function("f", &[n], u64, body);
    assert_eq!(fx.check(f), refused(f, Why::ErasedMatch));
}

/// `Pick = type Pick(n: Natural) { small(x: u64): Pick(zero); large(x: u64, k:
/// 0 Natural): Pick(succ(k)); }`: its indices leave one constructor at each
/// instance, so it needs no tag (`lang.md` 3.3), and its bytes tell no
/// constructor. `function (n: ghost Natural, p: Pick(index)) -> u64 { match p { .. }
/// }` with `index` the variable `n` or `zero`.
fn match_on_pick(at_zero: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let nat = fx.b.type_con(fx.nat);
    let index = fx.ghost("n", nat);
    let pick = fx.b.declare_type("Pick", &[], &[index]);
    let zero = fx.b.ctor(fx.zero);
    let x = fx.plain("x", u64);
    let small = fx.b.declare_ctor(pick, "small", &[x], &[zero]);
    let x = fx.plain("x", u64);
    let k = fx.ghost("k", nat);
    let k_var = fx.var(0);
    let succ = fx.b.ctor(fx.succ);
    let succ_k = fx.b.app(succ, &[k_var]);
    let large = fx.b.declare_ctor(pick, "large", &[x, k], &[succ_k]);
    let n = fx.ghost("n", nat);
    let index = match at_zero {
        true => fx.b.ctor(fx.zero),
        false => fx.var(0),
    };
    let pick_head = fx.b.type_con(pick);
    let p_ty = fx.b.app(pick_head, &[index]);
    let p = fx.plain("p", p_ty);
    // The branch of `small` stands under [n, p, x], that of `large` under
    // [n, p, x, k].
    let small_body = fx.var(0);
    let large_body = fx.var(1);
    let scrutinee = fx.var(0);
    let branches: Vec<(CtorId, TermId)> = match at_zero {
        true => vec![(small, small_body)],
        false => vec![(small, small_body), (large, large_body)],
    };
    let body = fx.b.match_on(scrutinee, pick, u64, &branches);
    let p_ty_there = fixture::shift(&mut fx.b, p_ty, 1);
    let body = fixture::with_eq(&mut fx.b, body, p_ty_there);
    let body = fx.at(body, HERE);
    let f = fx.function("f", &[n, p], u64, body);
    (fx, f)
}

#[test]
fn a_runtime_match_on_a_type_with_no_tag_where_two_constructors_fit_is_refused() {
    let (fx, f) = match_on_pick(false);
    assert_eq!(fx.check(f), refused(f, Why::ErasedMatch));
}

#[test]
fn a_runtime_match_on_a_type_with_no_tag_where_one_constructor_fits_passes() {
    let (fx, f) = match_on_pick(true);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (e: ghost Empty) -> u64 { match e { } }`: no constructor fits, so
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
/// erased position any `match` is allowed. Its result is not of class `ghost`,
/// so the table may say so only of a definition whose type leaves the class
/// open; `f` returns a `u64`, so the table is refused for it instead.
#[test]
fn an_erased_definition_is_one_whose_type_allows_it() {
    let (mut fx, f) = match_on_bool(Written::Ghost);
    fx.erased.push(f);
    assert_eq!(why(fx.check(f)), Some(Why::Erased));
}

// ---- erased definitions and declarations (`lang.md` 1.2, 2.2) -----------------------

/// `lemma = ghost function (x: u64) -> u64 { x };`, erased, and `user =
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

/// `external ghost: ghost function (x: u64) -> u64;` and `user = function (y: u64)
/// -> u64 { ghost(y) }`: an erased function is mentioned in erased positions
/// only (`lang.md` 1.2), and `ghost` takes a value with a size (`lang.md`
/// 2.2).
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

/// `external lose: ghost function (t: ghost Token) -> Unit;` and `user = function (t: 0
/// Token) -> Unit { lose(t) }`: an erased function is mentioned in erased
/// positions only, though nothing it takes or gives has a size (`lang.md`
/// 1.2).
#[test]
fn a_zero_function_declaration_over_what_has_no_size_called_at_runtime_is_refused() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let unit = fx.unit_ty();
    let t = fx.ghost("t", token);
    let lose_ty = fx.b.pi_of(&[t], unit, PiClass::Zero);
    let lose = fx.b.declare_global(
        "lose",
        lose_ty,
        None,
        Unfold::Transparent,
        GlobalKind::Extern,
    );
    let head = fx.b.global(lose);
    let head = fx.at(head, HERE);
    let arg = fx.var(0);
    let body = fx.b.app(head, &[arg]);
    let user = fx.function("user", &[t], unit, body);
    assert_eq!(fx.check(user), refused(user, Why::ErasedUse));
}

/// `f = function (n: Natural) -> Natural { n };` erased, as its result says, against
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

// ---- the value of a binding (`lang.md` 2.7) -------------------------------------

/// `function (t: Token) -> tuple (a: u64, b: u64) { y: u64 = eat(t); (y, y)
/// }`: the value of a binding runs once and is counted once, and its result
/// is used at the class of the binder.
#[test]
fn a_call_bound_at_a_copyable_type_runs_once() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let u64 = fx.u64_ty();
    let two = fx.two(u64);
    let t = fx.plain("t", token);
    let eat = fx.b.global(fx.eat);
    let t_use = fx.var(0);
    let value = fx.b.app(eat, &[t_use]);
    let first = fx.var(0);
    let second = fx.var(0);
    let rest = fx.b.tuple(two, &[first, second]);
    let body = fx.binding(Written::None, u64, value, rest);
    let f = fx.function("f", &[t], two, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (x: u64) -> u64 { g: function (u: u64) -> u64 = function (u) {
/// x }; apply(g, 0) }`: a lambda bound to a name is still a function value,
/// and mentions no runtime variable from outside it (`lang.md` 4.5).
#[test]
fn a_lambda_bound_to_a_name_captures_no_runtime_variable() {
    let mut fx = Fx::new();
    let apply = apply(&mut fx);
    let u64 = fx.u64_ty();
    let x = fx.plain("x", u64);
    let u = fx.plain("u", u64);
    let g_ty = fx.b.pi(&[u], u64);
    // The lambda stands under [x, u].
    let inner = fx.var(1);
    let inner = fx.at(inner, HERE);
    let lambda = fx.b.lam(&[u], inner);
    // The rest stands under [x, g].
    let head = fx.b.global(apply);
    let g_use = fx.var(0);
    let zero = fx.lit(0);
    let rest = fx.b.app(head, &[g_use, zero]);
    let body = fx.binding(Written::None, g_ty, lambda, rest);
    let f = fx.function("f", &[x], u64, body);
    assert_eq!(fx.check(f), refused(f, Why::Capture));
}

// ---- more of the class of the instance -------------------------------------------

/// `pass = function (T: linear Type, x: T) -> T { x };` and `function (v: <ty>)
/// -> tuple (a: <ty>, b: <ty>) { (pass(<ty>, v), pass(<ty>, v)) }`: each call
/// takes `v` at the class of its instance.
fn pass_twice(owned: bool) -> (Fx, GlobalId, GlobalId) {
    let mut fx = Fx::new();
    let sort = fx.b.sort_of(SortClass::One);
    let t = fx.ghost("T", sort);
    let t_in_x = fx.var(0);
    let x = fx.plain("x", t_in_x);
    let result = fx.var(1);
    let body = fx.var(0);
    let pass = fx.function("pass", &[t, x], result, body);
    let ty = if owned { fx.token_ty() } else { fx.u64_ty() };
    let v = fx.plain("v", ty);
    let two = fx.two(ty);
    let head = fx.b.global(pass);
    let v_use = fx.var(0);
    let first = fx.b.app(head, &[ty, v_use]);
    let head = fx.b.global(pass);
    let v_use = fx.var(0);
    let v_use = fx.at(v_use, HERE);
    let second = fx.b.app(head, &[ty, v_use]);
    let body = fx.b.tuple(two, &[first, second]);
    let f = fx.function("f", &[v], two, body);
    (fx, pass, f)
}

#[test]
fn a_generic_function_takes_its_argument_at_the_class_of_the_instance() {
    let (fx, pass, f) = pass_twice(false);
    assert_eq!(fx.check(pass), Ok(()));
    assert_eq!(fx.check(f), Ok(()));
    let (fx, _, f) = pass_twice(true);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (T: free Type, x: linear T) -> tuple (a: T, b: T) { (x, x) }`: `linear`
/// before a copyable type uses the value once (`lang.md` 1.2).
#[test]
fn a_copyable_generic_value_written_once_used_twice_is_refused() {
    let mut fx = Fx::new();
    let sort = fx.b.sort_of(SortClass::Many);
    let t = fx.ghost("T", sort);
    let t_in_x = fx.var(0);
    let x = fx.once("x", t_in_x);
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
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (v: linear u64, c: Bool) -> tuple (out: u64) { match c { yes =>
/// (out = v), no => (out = v) } }`: the tuple a body ends in is the result,
/// which leaves the function, so its field counts once whatever its class,
/// as `-> u64 { v }` does (`lang.md` 1.2).
#[test]
fn a_field_of_the_result_tuple_counts_once() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let bool_ty = fx.b.type_con(fx.boolean);
    let v = fx.once("v", u64);
    let c = fx.plain("c", bool_ty);
    let out = fx.plain("out", u64);
    let result = fx.b.tuple_ty(&[out]);
    let v_use = fx.var(1);
    let yes = fx.b.tuple(result, &[v_use]);
    let v_use = fx.var(1);
    let no = fx.b.tuple(result, &[v_use]);
    let scrutinee = fx.var(0);
    let body = fx.by_cases(scrutinee, result, yes, no);
    let f = fx.function("f", &[v, c], result, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (v: linear u64) -> tuple (out: u64) { loop again(s: linear u64 = v)
/// unbounded { (out = s) } }`: a loop is a function, and the tuple it exits with is its
/// result (`lang.md` 1.2, 2.14).
#[test]
fn a_field_of_the_tuple_a_loop_exits_with_counts_once() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let v = fx.once("v", u64);
    let s = fx.once("s", u64);
    let out = fx.plain("out", u64);
    let result = fx.b.tuple_ty(&[out]);
    // Under [v, s, again].
    let s_use = fx.var(1);
    let body = fx.b.tuple(result, &[s_use]);
    let first = fx.var(0);
    let value = fx.run_loop(&[s], result, body, &[first]);
    let f = fx.function("f", &[v], result, value);
    fx.may_not_end.push(f);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (v: linear u64) -> tuple (pair: tuple (a: u64)) { (pair = (a = v))
/// }`: a value built inside the result holds its fields at their classes,
/// so `a` copies `v` (`lang.md` 1.2).
#[test]
fn a_tuple_inside_the_result_counts_its_fields_at_their_classes() {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let v = fx.once("v", u64);
    let a = fx.plain("a", u64);
    let inner = fx.b.tuple_ty(&[a]);
    let pair = fx.plain("pair", inner);
    let result = fx.b.tuple_ty(&[pair]);
    let v_use = fx.var(0);
    let v_use = fx.at(v_use, HERE);
    let built = fx.b.tuple(inner, &[v_use]);
    let body = fx.b.tuple(result, &[built]);
    let f = fx.function("f", &[v], result, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (t: Token, b: Bool) -> u64 { loop again(a: Token = t) unbounded
/// { match b { yes => eat(a), no => again(a) } } }`: the state is used once
/// on each path, by a call or by the next turn.
#[test]
fn a_loop_state_used_on_one_branch_and_passed_on_the_other_passes() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let u64 = fx.u64_ty();
    let bool_ty = fx.b.type_con(fx.boolean);
    let t = fx.plain("t", token);
    let c = fx.plain("b", bool_ty);
    let a = fx.plain("a", token);
    // Under [t, b, a, again].
    let eat = fx.b.global(fx.eat);
    let a_use = fx.var(1);
    let yes = fx.b.app(eat, &[a_use]);
    let itself = fx.var(0);
    let a_use = fx.var(1);
    let no = fx.b.app(itself, &[a_use]);
    let scrutinee = fx.var(2);
    let body = fx.by_cases(scrutinee, u64, yes, no);
    let first = fx.var(1);
    let value = fx.run_loop(&[a], u64, body, &[first]);
    let f = fx.function("f", &[t, c], u64, value);
    fx.may_not_end.push(f);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (T: ghost Type, g: function (x: u64) -> T, n: u64) -> T { g(n) }`:
/// a function to a type of class `ghost` is a lemma (`lang.md` 2.5), so `f` is
/// erased by its result, and the table must say so.
#[test]
fn a_function_to_a_ghost_type_is_erased() {
    let mut fx = Fx::new();
    let sort = fx.b.sort_of(SortClass::Zero);
    let t = fx.ghost("T", sort);
    let u64 = fx.u64_ty();
    let x = fx.plain("x", u64);
    let result = fx.var(1);
    let g_ty = fx.b.pi(&[x], result);
    let g = fx.plain("g", g_ty);
    let n = fx.plain("n", u64);
    let head = fx.var(1);
    let n_use = fx.var(0);
    let body = fx.b.app(head, &[n_use]);
    let result = fx.var(2);
    let ty = fx.b.pi(&[t, g, n], result);
    let value = fx.b.lam(&[t, g, n], body);
    let value = fx.at(value, HERE);
    let f = fx.b.define("f", ty, value);
    assert_eq!(fx.check(f), refused(f, Why::Erased));
    fx.erased.push(f);
    assert_eq!(fx.check(f), Ok(()));
}

/// `Holder = type { hold(h: ghost Token, n: u64) }` is copyable: a ghost field
/// adds nothing (`lang.md` 2.4). A tuple type with a field written `linear u64` is
/// owned.
#[test]
fn a_ghost_field_adds_nothing_and_a_field_written_once_makes_the_whole_owned() {
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let u64 = fx.u64_ty();
    let h = fx.ghost("h", token);
    let n = fx.plain("n", u64);
    let holder = fx.b.declare_type("Holder", &[], &[]);
    let _ = fx.b.declare_ctor(holder, "hold", &[h, n], &[]);
    let holder_ty = fx.b.type_con(holder);
    let x = fx.plain("x", holder_ty);
    let two = fx.two(holder_ty);
    let first = fx.var(0);
    let second = fx.var(0);
    let body = fx.b.tuple(two, &[first, second]);
    let f = fx.function("f", &[x], two, body);
    assert_eq!(fx.check(f), Ok(()));
    let a = fx.once("a", u64);
    let b = fx.plain("b", u64);
    let pair = fx.b.tuple_ty(&[a, b]);
    let y = fx.plain("y", pair);
    let two = fx.two(pair);
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.at(second, HERE);
    let body = fx.b.tuple(two, &[first, second]);
    let g = fx.function("g", &[y], two, body);
    assert_eq!(fx.check(g), refused(g, Why::Marks));
}

// ---- classes written in the core -------------------------------------------------

/// What typing says of `id`, with no table read.
fn typed(fx: &Fx, id: GlobalId) -> Result<(), Refusal> {
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    check_global(&mut kernel, id)
}

/// `rel = function (less: function (a: u64, b: u64) -> ghost Type, p: less(0, 0))
/// -> u64 { 0 };` and `function (t: Token) -> u64 { rel(function (a, b) {
/// <body> }, t) }`: the body of the lambda is a type given for `0 Type`
/// (`lang.md` 1.3, rule 2). `Token` is owned, and would make `p` a `Token`
/// that `rel` never uses.
fn relation_given(owned: bool) -> (Fx, GlobalId, GlobalId) {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let a = fx.plain("a", u64);
    let b = fx.plain("b", u64);
    let zero_sort = fx.b.sort_of(SortClass::Zero);
    let less_ty = fx.b.pi(&[a, b], zero_sort);
    let less = fx.plain("less", less_ty);
    let head = fx.var(0);
    let zero = fx.lit(0);
    let p_ty = fx.b.app(head, &[zero, zero]);
    let p = fx.plain("p", p_ty);
    let body = fx.lit(0);
    let rel = fx.function("rel", &[less, p], u64, body);
    // The argument for `p` is of type `less(0, 0)` at the lambda given.
    let (arg_ty, lam_body) = if owned {
        let token = fx.token_ty();
        (token, fx.token_ty())
    } else {
        let zero = fx.lit(0);
        let proof = fx.eq_of(u64, zero, zero);
        // The body stands under [t, a, b].
        let left = fx.var(1);
        let right = fx.var(0);
        (proof, fx.eq_of(u64, left, right))
    };
    let t = fx.plain("t", arg_ty);
    let lam_body = fx.at(lam_body, HERE);
    let lambda = fx.b.lam(&[a, b], lam_body);
    let head = fx.b.global(rel);
    let t_use = fx.var(0);
    let call = fx.b.app(head, &[lambda, t_use]);
    let f = fx.function("f", &[t], u64, call);
    (fx, rel, f)
}

#[test]
fn a_lambda_whose_expected_result_is_zero_type_gives_a_ghost_type() {
    let (fx, rel, f) = relation_given(true);
    assert_eq!(fx.check(rel), Ok(()));
    assert_eq!(typed(&fx, f), refused(f, Why::Class));
    // `Equal(u64, a, b)` is of class `ghost`: it fits, and `p` is a proof.
    let (fx, _, f) = relation_given(false);
    assert_eq!(typed(&fx, f), Ok(()));
}

/// `pass = function (T: linear Type, x: T) -> u64 { .. }` called with a `T: Type`
/// of its caller: a class not known fits `linear Type`, since its instance is `linear`
/// or `free` (`lang.md` 1.3, rule 2).
#[test]
fn a_type_of_a_class_not_known_is_given_for_one_type() {
    let mut fx = Fx::new();
    let one = fx.b.sort_of(SortClass::One);
    let t = fx.ghost("T", one);
    let t_in_x = fx.var(0);
    let x = fx.plain("x", t_in_x);
    let u64 = fx.u64_ty();
    let body = fx.lit(0);
    let pass = fx.function("pass", &[t, x], u64, body);
    let any = fx.b.sort();
    let t = fx.ghost("T", any);
    let t_in_x = fx.var(0);
    let x = fx.plain("x", t_in_x);
    let head = fx.b.global(pass);
    let t_use = fx.var(1);
    let x_use = fx.var(0);
    let call = fx.b.app(head, &[t_use, x_use]);
    let f = fx.function("f", &[t, x], u64, call);
    assert_eq!(typed(&fx, f), Ok(()));
    // Given for `ghost Type`, it is refused: its instance may run.
    let zero = fx.b.sort_of(SortClass::Zero);
    let t = fx.ghost("T", zero);
    let body = fx.lit(0);
    let ghost = fx.function("ghost", &[t], u64, body);
    let any = fx.b.sort();
    let t = fx.ghost("T", any);
    let head = fx.b.global(ghost);
    let t_use = fx.var(0);
    let t_use = fx.at(t_use, HERE);
    let call = fx.b.app(head, &[t_use]);
    let g = fx.function("g", &[t], u64, call);
    assert_eq!(typed(&fx, g), refused(g, Why::Class));
}

/// `function (T: Type, x: linear T) -> T { x }`: `linear` before a type of a class not
/// known is accepted, since its instance may be `free` (`lang.md` 1.2).
#[test]
fn once_before_a_type_of_a_class_not_known_is_accepted() {
    let mut fx = Fx::new();
    let any = fx.b.sort();
    let t = fx.ghost("T", any);
    let t_in_x = fx.var(0);
    let x = fx.once("x", t_in_x);
    let result = fx.var(1);
    let body = fx.var(0);
    let f = fx.function("f", &[t, x], result, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// `Box = type (T: ghost Type) { box(v: T) }` and `function (b: Box(Token)) ->
/// u64 { 0 }`: `Token` is owned, and not a member of `0 Type`.
#[test]
fn an_owned_type_given_for_zero_type_is_refused() {
    let mut fx = Fx::new();
    let sort = fx.b.sort_of(SortClass::Zero);
    let t = fx.ghost("T", sort);
    let boxed = fx.b.declare_type("Box", &[t], &[]);
    let t_in_v = fx.var(0);
    let v = fx.plain("v", t_in_v);
    let _ = fx.b.declare_ctor(boxed, "box", &[v], &[]);
    let head = fx.b.type_con(boxed);
    let token = fx.token_ty();
    let token = fx.at(token, HERE);
    let box_ty = fx.b.app(head, &[token]);
    let b = fx.plain("b", box_ty);
    let u64 = fx.u64_ty();
    let zero = fx.lit(0);
    let f = fx.function("f", &[b], u64, zero);
    assert_eq!(typed(&fx, f), refused(f, Why::Class));
}

/// `function (p: <mark> (a: Token, b: Token)) -> tuple (x: .., y: ..) { (p,
/// p) }`: a tuple type written `free`, `linear` or `tracked` is refused (`lang.md`
/// 2.13), and one written `ghost` is a ghost.
#[test]
fn a_tuple_type_written_other_than_zero_is_refused() {
    for (written, expected) in [
        (Class::Many, Why::Class),
        (Class::One, Why::Class),
        (Class::Tracked, Why::Class),
    ] {
        let mut fx = Fx::new();
        let token = fx.token_ty();
        let a = fx.plain("a", token);
        let b = fx.plain("b", token);
        let pair = fx.b.tuple_ty_of(&[a, b], Some(written));
        let pair = fx.at(pair, HERE);
        let p = fx.plain("p", pair);
        let u64 = fx.u64_ty();
        let zero = fx.lit(0);
        let f = fx.function("f", &[p], u64, zero);
        assert_eq!(why(typed(&fx, f)), Some(expected));
    }
    let mut fx = Fx::new();
    let token = fx.token_ty();
    let a = fx.plain("a", token);
    let b = fx.plain("b", token);
    let pair = fx.b.tuple_ty_of(&[a, b], Some(Class::Zero));
    let p = fx.plain("p", pair);
    let u64 = fx.u64_ty();
    let zero = fx.lit(0);
    let f = fx.function("f", &[p], u64, zero);
    assert_eq!(fx.check(f), Ok(()));
}

// ---- the fourth class (`lang.md` 1.1, 1.2, 2.4) ------------------------------------

/// `f = function (heap: Heap) -> u64 { spend(heap) }`: a token is used
/// exactly once.
#[test]
fn a_token_used_once_passes() {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let token = tk.var(0);
    let body = tk.call(tk.t.spend, &[token]);
    let f = tk.function("f", &[heap], u64, body, Kind::Runs);
    tk.action(f);
    tk.accepted();
}

/// `f = function (heap: Heap) -> (a: u64, b: u64) { (spend(heap),
/// spend(heap)) }`.
#[test]
fn a_token_used_twice_is_refused_at_the_second_use() {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let a = tk.plain("a", u64);
    let b = tk.plain("b", u64);
    let pair = tk.t.b.tuple_ty(&[a, b]);
    let token = tk.var(0);
    let first = tk.call(tk.t.spend, &[token]);
    let token = tk.var(0);
    let token = tk.here(token);
    let second = tk.call(tk.t.spend, &[token]);
    let body = tk.t.b.tuple(pair, &[first, second]);
    let f = tk.function("f", &[heap], pair, body, Kind::Runs);
    tk.action(f);
    tk.refused(f, Why::Marks);
}

/// `keep = tracked function (heap: Heap, spare: Heap) -> Heap { heap }`: a
/// tracked function counts its tokens as one that runs does, so `spare` is
/// left (`lang.md` 1.2).
#[test]
fn a_tracked_function_that_drops_a_token_is_refused() {
    let mut tk = Tk::new();
    let heap_ty = tk.t.heap_ty;
    let heap = tk.plain("heap", heap_ty);
    let spare = tk.plain("spare", heap_ty);
    let body = tk.var(1);
    let f = tk.function("keep", &[heap, spare], heap_ty, body, Kind::Tracked);
    tk.action(f);
    tk.refused_for(f, Why::Marks);
}

/// `f = function (heap: Heap) -> u64 { 0 }`: a token nothing uses is a
/// leak.
#[test]
fn a_token_dropped_is_refused() {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let body = tk.lit(0);
    let f = tk.function("f", &[heap], u64, body, Kind::Runs);
    tk.action(f);
    tk.refused_for(f, Why::Marks);
}

/// `f = function (heap: Heap, c: Bool) -> u64 { match c { Yes => spend(heap),
/// No => 0 } }`: the branch that leaves the token is where it is refused.
#[test]
fn a_token_used_in_one_branch_only_is_refused_at_the_other() {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let bool_ty = tk.bool_ty();
    let c = tk.plain("c", bool_ty);
    let token = tk.var(1);
    let yes = tk.call(tk.t.spend, &[token]);
    let no = tk.lit(0);
    let no = tk.here(no);
    let scrutinee = tk.var(0);
    let body = tk.by_cases(scrutinee, u64, yes, no);
    let f = tk.function("f", &[heap, c], u64, body, Kind::Runs);
    tk.action(f);
    tk.refused(f, Why::Marks);
}

/// `f = function (holds: Holds) -> Heap { holds.access }`: `Holds` is a
/// token and a fact under one constructor, of class `tracked`, and its
/// `tracked` field is taken out by its path. Taking it twice uses it twice.
#[test]
fn a_tracked_field_is_taken_out_of_a_value_held_tracked() {
    let build = |twice: bool| {
        let mut tk = Tk::new();
        let (holds_ty, heap_ty) = (tk.t.holds_ty, tk.t.heap_ty);
        let holds = tk.plain("holds", holds_ty);
        let base = tk.var(0);
        let access = tk.t.b.proj(base, 0, "access");
        let (result, body) = if twice {
            let a = tk.plain("a", heap_ty);
            let b = tk.plain("b", heap_ty);
            let pair = tk.t.b.tuple_ty(&[a, b]);
            let base = tk.var(0);
            let again = tk.t.b.proj(base, 0, "access");
            let again = tk.here(again);
            (pair, tk.t.b.tuple(pair, &[access, again]))
        } else {
            (heap_ty, access)
        };
        let f = tk.function("f", &[holds], result, body, Kind::Runs);
        tk.action(f);
        (tk, f)
    };
    let (tk, _) = build(false);
    tk.accepted();
    let (tk, f) = build(true);
    tk.refused(f, Why::Marks);
}

/// `f = function (entry: <mark> Entry) -> (at: u64, access: Heap) { match
/// entry { Entry(at, access) => (at, access) } }`: in a value in the program
/// the `free` field is copied. Held `tracked`, nothing of the value is in the
/// program, and its `free` field is only mentioned (`lang.md` 2.4).
#[test]
fn a_copyable_field_of_a_value_held_tracked_is_only_mentioned() {
    let build = |written: Written| {
        let mut tk = Tk::new();
        let (entry_ty, heap_ty, u64) = (tk.t.entry_ty, tk.t.heap_ty, tk.t.u64_ty);
        let entry = tk.t.b.written(written, "entry", entry_ty);
        let at = tk.plain("at", u64);
        let access = tk.plain("access", heap_ty);
        let pair = tk.t.b.tuple_ty(&[at, access]);
        // Under [entry, at, access].
        let at_use = tk.var(1);
        let at_use = tk.here(at_use);
        let access_use = tk.var(0);
        let branch = tk.t.b.tuple(pair, &[at_use, access_use]);
        let scrutinee = tk.var(0);
        let branches = [(tk.t.entry_of, branch)];
        let body = tk.match_on(scrutinee, tk.t.entry, entry_ty, pair, &branches);
        let f = tk.function("f", &[entry], pair, body, Kind::Runs);
        // A binder declared `linear` or `tracked` makes the function an action.
        tk.action(f);
        (tk, f)
    };
    let (tk, _) = build(Written::None);
    tk.accepted();
    let (tk, f) = build(Written::Tracked);
    tk.refused(f, Why::Marks);
}

/// `drain = tracked function (xs: <mark> List(Heap), spare: Heap) -> Heap {
/// match xs { Nil => spare, Prepend(head, tail) => join(head, merge(tail,
/// spare)) } }`: `List` is a `0 type`, and a binder that writes `tracked`
/// holds its fields as the table of `lang.md` 2.4 says, so the head is a
/// token and the tail a list of them. With nothing written the binder holds
/// every field at `ghost`.
#[test]
fn a_zero_type_held_tracked_holds_its_tokens() {
    let build = |written: Written| {
        let mut tk = Tk::new();
        let heap_ty = tk.t.heap_ty;
        let heaps = tk.t.list_of(heap_ty);
        let xs = tk.t.b.written(written, "xs", heaps);
        let spare = tk.plain("spare", heap_ty);
        // Under [xs, spare].
        let on_nil = tk.var(0);
        // Under [xs, spare, head, tail].
        let (head, tail, spare_use) = (tk.var(1), tk.var(0), tk.var(2));
        let tail = tk.here(tail);
        let rest = tk.call(tk.merge, &[tail, spare_use]);
        let on_cons = tk.call(tk.t.join, &[head, rest]);
        let scrutinee = tk.var(1);
        let branches = [(tk.t.nil, on_nil), (tk.t.cons, on_cons)];
        let body = tk.match_on(scrutinee, tk.t.list, heaps, heap_ty, &branches);
        let drain = tk.function("drain", &[xs, spare], heap_ty, body, Kind::Tracked);
        tk.action(drain);
        (tk, drain)
    };
    let (tk, _) = build(Written::Tracked);
    tk.accepted();
    let (tk, drain) = build(Written::None);
    tk.refused(drain, Why::Marks);
}

/// `f = function (heap: Heap) -> Heap { merge(Prepend(heap, Nil), fresh()) }`:
/// building a value follows the same table. Each argument of a constructor
/// is counted at the class its field is held at where the value is built, so
/// the token put in a list held `tracked` is used once.
#[test]
fn a_value_built_where_it_is_held_tracked_counts_its_tokens() {
    let build = |twice: bool| {
        let mut tk = Tk::new();
        let heap_ty = tk.t.heap_ty;
        let heap = tk.plain("heap", heap_ty);
        let token = tk.var(0);
        let empty = tk.nil_of(heap_ty);
        let tail = if twice {
            let again = tk.var(0);
            let again = tk.here(again);
            tk.cons_of(heap_ty, again, empty)
        } else {
            empty
        };
        let list = tk.cons_of(heap_ty, token, tail);
        let spare = tk.call(tk.fresh, &[]);
        let body = tk.call(tk.merge, &[list, spare]);
        let f = tk.function("f", &[heap], heap_ty, body, Kind::Runs);
        tk.action(f);
        (tk, f)
    };
    let (tk, _) = build(false);
    tk.accepted();
    let (tk, f) = build(true);
    tk.refused(f, Why::Marks);
}

/// `pick = <kind> function (made: tracked Option(Heap), spare: Heap) -> Heap
/// { match made { None => spare, Some(value) => join(value, spare) } }`: a
/// value held `tracked` has no tag. A tracked function admits any `match`,
/// and a function that runs takes such a value apart only where one
/// constructor is left (rule 5 of `lang.md` 1.3).
#[test]
fn a_tracked_function_admits_a_match_that_one_that_runs_does_not() {
    let build = |kind: Kind| {
        let mut tk = Tk::new();
        let heap_ty = tk.t.heap_ty;
        let option = tk.t.option_of(heap_ty);
        let made = tk.tracked("made", option);
        let spare = tk.plain("spare", heap_ty);
        // Under [made, spare].
        let on_none = tk.var(0);
        // Under [made, spare, value].
        let (value, spare_use) = (tk.var(0), tk.var(1));
        let on_some = tk.call(tk.t.join, &[value, spare_use]);
        let scrutinee = tk.var(1);
        let branches = [(tk.t.none, on_none), (tk.t.some, on_some)];
        let body = tk.match_on(scrutinee, tk.t.option, option, heap_ty, &branches);
        let body = tk.here(body);
        let pick = tk.function("pick", &[made, spare], heap_ty, body, kind);
        tk.action(pick);
        (tk, pick)
    };
    let (tk, _) = build(Kind::Tracked);
    tk.accepted();
    let (tk, pick) = build(Kind::Runs);
    tk.refused(pick, Why::ErasedMatch);
}

/// `open = function (holds: Holds) -> Heap { match holds { Holds(access,
/// fact) => access } }`: one constructor fits, so a function that runs takes
/// the token apart, and that is the one use of it.
#[test]
fn a_function_that_runs_takes_apart_a_token_of_one_constructor() {
    let mut tk = Tk::new();
    let (holds_ty, heap_ty) = (tk.t.holds_ty, tk.t.heap_ty);
    let holds = tk.plain("holds", holds_ty);
    // Under [holds, access, fact].
    let branch = tk.var(1);
    let scrutinee = tk.var(0);
    let branches = [(tk.t.holds_of, branch)];
    let body = tk.match_on(scrutinee, tk.t.holds, holds_ty, heap_ty, &branches);
    let open = tk.function("open", &[holds], heap_ty, body, Kind::Runs);
    tk.action(open);
    tk.accepted();
}

// ---- a function whose result is a type ------------------------------------------

/// `Read = function (state: Token) -> Type { Equal(Token, state, state) };`,
/// with the place of its value at `HERE`.
fn type_former(fx: &mut Fx) -> GlobalId {
    let token = fx.token_ty();
    let state = fx.plain("state", token);
    let sort = fx.b.sort();
    let ty = fx.b.pi(&[state], sort);
    let left = fx.var(0);
    let right = fx.var(0);
    let body = fx.eq_of(token, left, right);
    let value = fx.b.lam(&[state], body);
    let value = fx.at(value, HERE);
    fx.b.define("Read", ty, value)
}

/// A function whose result is a type is erased whatever its binders are
/// (`lang.md` 1.2): `state` is of a type used once, and a table that says
/// `Read` runs is refused. Erased, it holds `state` at `ghost`, so the two
/// occurrences in its body are mentions.
#[test]
fn a_function_to_a_type_with_a_binder_used_once_is_erased() {
    let mut fx = Fx::new();
    let read = type_former(&mut fx);
    assert_eq!(fx.check(read), refused(read, Why::Erased));
    fx.erased.push(read);
    assert_eq!(fx.check(read), Ok(()));
}

/// `user = function (t: Token, p: ghost Read(t)) -> Token { t }`: the call of
/// `Read` stands in a type, where `t` is mentioned and not used (`lang.md`
/// 1.3, rule 1), and `t` is still there to give.
#[test]
fn a_call_of_a_function_to_a_type_stands_in_a_type() {
    let mut fx = Fx::new();
    let read = type_former(&mut fx);
    fx.erased.push(read);
    let token = fx.token_ty();
    let t = fx.plain("t", token);
    let head = fx.b.global(read);
    let t_use = fx.var(0);
    let read_of = fx.b.app(head, &[t_use]);
    let p = fx.ghost("p", read_of);
    let body = fx.var(1);
    let user = fx.function("user", &[t, p], token, body);
    assert_eq!(fx.check(user), Ok(()));
}

/// `user = function (t: Token) -> Token { y: ghost Type = Read(t); t }` passes,
/// and `function (t: Token) -> Token { y: Type = Read(t); t }` too: a type
/// is of class `ghost` and its binding is erased with nothing written.
#[test]
fn a_call_of_a_function_to_a_type_bound_in_a_body_uses_nothing() {
    for written in [Written::Ghost, Written::None] {
        let mut fx = Fx::new();
        let read = type_former(&mut fx);
        fx.erased.push(read);
        let token = fx.token_ty();
        let t = fx.plain("t", token);
        let head = fx.b.global(read);
        let t_use = fx.var(0);
        let call = fx.b.app(head, &[t_use]);
        let sort = fx.b.sort();
        let rest = fx.var(1);
        let body = fx.binding(written, sort, call, rest);
        let user = fx.function("user", &[t], token, body);
        assert_eq!(fx.check(user), Ok(()));
    }
}

/// `fact = function (state: Token) -> Equal(Unit, unit, unit) { y: Unit =
/// drop(state); refl };`: its result is of class `ghost` and is no type, and
/// `state` is of a type used once, so it runs (`lang.md` 1.2) and a table
/// that says it is erased is refused. It counts `state`: the body that
/// leaves it, `{ refl }`, is refused.
#[test]
fn a_function_to_a_fact_with_a_binder_used_once_still_runs() {
    let build = |takes: bool| {
        let mut fx = Fx::new();
        let token = fx.token_ty();
        let unit = fx.unit_ty();
        let state = fx.plain("state", token);
        let left = fx.unit_value();
        let right = fx.unit_value();
        let fact = fx.eq_of(unit, left, right);
        let ty = fx.b.pi(&[state], fact);
        let refl = fx.b.ctor(fx.refl);
        let of = fx.unit_value();
        let proof = fx.b.app(refl, &[unit, of]);
        let body = if takes {
            let state_use = fx.var(0);
            let taken = fx.drop_of(state_use);
            fx.binding(Written::None, unit, taken, proof)
        } else {
            proof
        };
        let value = fx.b.lam(&[state], body);
        let value = fx.at(value, HERE);
        let id = fx.b.define("fact", ty, value);
        (fx, id)
    };
    let (fx, fact) = build(true);
    assert_eq!(fx.check(fact), Ok(()));
    let (mut fx, fact) = build(false);
    assert_eq!(why(fx.check(fact)), Some(Why::Marks));
    fx.erased.push(fact);
    assert_eq!(fx.check(fact), refused(fact, Why::Erased));
}

// ---- a record only inside a branch ----------------------------------------------

/// What each branch of `settle` does with `outcome`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Settles {
    /// Each branch takes every field its tuple has.
    Each,
    /// The branch `.No` takes its one field twice.
    Twice,
    /// The branch `.Yes` takes one of its two fields.
    Leaves,
    /// The branch `.No` takes nothing.
    Skips,
}

/// `Pick = function (ok: Bool) -> tracked Type { match ok { Yes => (a: Heap,
/// b: Heap), No => (c: Heap) } };` and `settle = tracked function (ok: Bool,
/// outcome: tracked Pick(ok)) -> Heap { match ok { Yes => join(outcome.a,
/// outcome.b), No => outcome.c } };`, with the branches as `settles` says.
fn settle(settles: Settles) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, bool_ty) = (tk.t.heap_ty, tk.bool_ty());
    let sort = tk.t.b.sort_of(SortClass::Tracked);
    let a = tk.plain("a", heap_ty);
    let b = tk.plain("b", heap_ty);
    let two = tk.t.b.tuple_ty(&[a, b]);
    let c = tk.plain("c", heap_ty);
    let one = tk.t.b.tuple_ty(&[c]);
    let ok = tk.plain("ok", bool_ty);
    let scrutinee = tk.var(0);
    let body = tk.by_cases(scrutinee, sort, two, one);
    let pick = tk.function("Pick", &[ok], sort, body, Kind::Erased);

    let ok_use = tk.var(0);
    let picked = tk.call(pick, &[ok_use]);
    let outcome = tk.tracked("outcome", picked);
    // A branch is written under [ok, outcome].
    let field = |tk: &mut Tk, number: u32, name: &str| {
        let base = tk.var(0);
        tk.t.b.proj(base, number, name)
    };
    let first = field(&mut tk, 0, "a");
    let on_yes = if settles == Settles::Leaves {
        tk.here(first)
    } else {
        let second = field(&mut tk, 1, "b");
        tk.call(tk.t.join, &[first, second])
    };
    let only = field(&mut tk, 0, "c");
    let on_no = match settles {
        Settles::Each | Settles::Leaves => only,
        Settles::Twice => {
            let again = field(&mut tk, 0, "c");
            let again = tk.here(again);
            tk.call(tk.t.join, &[only, again])
        }
        Settles::Skips => {
            let made = tk.call(tk.fresh, &[]);
            tk.here(made)
        }
    };
    let scrutinee = tk.var(1);
    let body = tk.by_cases(scrutinee, heap_ty, on_yes, on_no);
    let settle = tk.function("settle", &[ok, outcome], heap_ty, body, Kind::Tracked);
    tk.action(settle);
    (tk, settle)
}

/// A branch gives the scrutinee its constructor, so a type that is a `match`
/// on it is a tuple there, and a path goes into the value (`lang.md` 2.6,
/// 2.10). Each branch takes every field its tuple has, and the value is
/// used once as a whole.
#[test]
fn the_paths_of_a_value_that_is_a_record_only_inside_a_branch_are_counted_there() {
    let (tk, _) = settle(Settles::Each);
    tk.accepted();
}

#[test]
fn a_field_taken_twice_inside_the_branch_that_makes_the_record_is_refused() {
    let (tk, settle) = settle(Settles::Twice);
    tk.refused(settle, Why::Marks);
}

/// A field that the branch leaves is refused in the branch.
#[test]
fn a_field_left_inside_the_branch_that_makes_the_record_is_refused() {
    let (tk, settle) = settle(Settles::Leaves);
    tk.refused(settle, Why::Marks);
}

/// Outside the branches the value counts as a whole: a branch that takes
/// no field leaves it, beside one that used it.
#[test]
fn a_branch_that_uses_the_record_beside_one_that_leaves_it_is_refused() {
    let (tk, settle) = settle(Settles::Skips);
    tk.refused(settle, Why::Marks);
}

#[test]
fn a_copyable_field_of_a_value_built_into_a_tracked_binding_is_only_mentioned() {
    // Mixed = type { mixed(n: u64, t: Token) };
    // make = function (k: linear u64, t: Token) -> (k: linear u64, p: tracked Mixed) {
    //     p: tracked Mixed = .mixed(n = k, t);
    //     (k, p)
    // };
    // The value is built where a binder held `tracked` takes it, so its
    // field `n`, declared `free`, is held at `ghost` there (`lang.md` 2.4): `k` is
    // used once, by the result.
    let mut fx = Fx::new();
    let mixed = fx.b.declare_type("Mixed", &[], &[]);
    let n_ty = fx.u64_ty();
    let n = fx.plain("n", n_ty);
    let t_ty = fx.token_ty();
    let t_field = fx.plain("t", t_ty);
    let mixed_of = fx.b.declare_ctor(mixed, "mixed", &[n, t_field], &[]);
    let k_ty = fx.u64_ty();
    let k = fx.once("k", k_ty);
    let t_ty = fx.token_ty();
    let t = fx.plain("t", t_ty);
    // Under k, t.
    let head = fx.b.ctor(mixed_of);
    let (k_here, t_here) = (fx.var(1), fx.var(0));
    let built = fx.b.app(head, &[k_here, t_here]);
    let mixed_ty = fx.b.type_con(mixed);
    // Under k, t, p.
    let given_k_ty = fx.u64_ty();
    let given_k = fx.once("k", given_k_ty);
    let given_p_ty = fx.b.type_con(mixed);
    let given_p = fx.b.written(Written::Tracked, "p", given_p_ty);
    let result = fx.b.tuple_ty(&[given_k, given_p]);
    let (k_back, p_back) = (fx.var(2), fx.var(0));
    let given = fx.b.tuple(result, &[k_back, p_back]);
    let body = fx.binding(Written::Tracked, mixed_ty, built, given);
    let result_ty = {
        let given_k_ty = fx.u64_ty();
        let given_k = fx.once("k", given_k_ty);
        let given_p_ty = fx.b.type_con(mixed);
        let given_p = fx.b.written(Written::Tracked, "p", given_p_ty);
        fx.b.tuple_ty(&[given_k, given_p])
    };
    let id = fx.function("make", &[k, t], result_ty, body);
    assert_eq!(fx.check(id), Ok(()));
}
