//! Marks and the erased fragment (`lang.md` 1.1 to 1.3, 2.2, 2.4, 2.6, 2.10,
//! 2.14), on definitions built by hand. Each rule has a term that keeps it and
//! one that breaks it, and a refusal is asserted with the place it names.

use lus_core::check::CheckInfo;
use lus_core::ids::{CtorId, FixId, GlobalId, LetId, Mark, Origin, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, FixKind, Unfold};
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
    nat: TypeConId,
    zero: CtorId,
    succ: CtorId,
    boolean: TypeConId,
    yes: CtorId,
    no: CtorId,
    empty: TypeConId,
    eq: TypeConId,
    refl: CtorId,
    pair: TypeConId,
    pair_of: CtorId,
    erased: Vec<GlobalId>,
    may_not_end: Vec<GlobalId>,
    let_marks: Vec<(LetId, Mark)>,
    loop_marks: Vec<(FixId, Vec<Mark>)>,
}

impl Fx {
    fn new() -> Fx {
        let mut b = Builder::new();
        // Nat = type Nat { zero; succ(* pred: Nat); };
        let nat = b.declare_type("Nat", &[], &[]);
        let zero = b.declare_ctor(nat, "zero", &[], &[]);
        let nat_ty = b.type_con(nat);
        let pred = b.binder(Mark::Many, "pred", nat_ty);
        let succ = b.declare_ctor(nat, "succ", &[pred], &[]);
        // Bool = type { yes; no; }; Empty = type { };
        let boolean = b.declare_type("Bool", &[], &[]);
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
        // Pair = type { pair(1 first: Nat, 1 second: Nat); };
        let pair = b.declare_type("Pair", &[], &[]);
        let first = b.binder(Mark::One, "first", nat_ty);
        let second = b.binder(Mark::One, "second", nat_ty);
        let pair_of = b.declare_ctor(pair, "pair", &[first, second], &[]);
        let builtins = b.signature.builtins_mut();
        builtins.nat = Some(nat);
        builtins.zero = Some(zero);
        builtins.succ = Some(succ);
        builtins.eq = Some(eq);
        Fx {
            b,
            nat,
            zero,
            succ,
            boolean,
            yes,
            no,
            empty,
            eq,
            refl,
            pair,
            pair_of,
            erased: Vec::new(),
            may_not_end: Vec::new(),
            let_marks: Vec::new(),
            loop_marks: Vec::new(),
        }
    }

    fn nat_ty(&mut self) -> TermId {
        self.b.type_con(self.nat)
    }

    fn pair_ty(&mut self) -> TermId {
        self.b.type_con(self.pair)
    }

    fn zero(&mut self) -> TermId {
        self.b.ctor(self.zero)
    }

    /// `pair(first, second)`.
    fn pair_of(&mut self, first: TermId, second: TermId) -> TermId {
        let head = self.b.ctor(self.pair_of);
        self.b.app(head, &[first, second])
    }

    /// `Eq(Nat, left, right)`.
    fn eq_of(&mut self, left: TermId, right: TermId) -> TermId {
        let head = self.b.type_con(self.eq);
        let nat = self.nat_ty();
        self.b.app(head, &[nat, left, right])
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

    /// `name = function (binders) -> result { body };`, a definition that runs.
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

    /// A `match` on a `Nat` with a `zero` and a `succ` branch.
    fn by_cases(&mut self, scrutinee: TermId, zero: TermId, succ: TermId) -> TermId {
        let motive = self.nat_ty();
        self.b.match_on(
            scrutinee,
            self.nat,
            motive,
            &[(self.zero, zero), (self.succ, succ)],
        )
    }

    /// `y: ty = value; body`, with `y` at `mark` in the answers.
    fn binding(&mut self, mark: Mark, ty: TermId, value: TermId, body: TermId) -> TermId {
        let term = self.b.let_in("y", ty, value, body);
        let count = u32::try_from(self.let_marks.len()).unwrap_or(u32::MAX);
        self.let_marks.push((LetId::new(count), mark));
        term
    }

    /// A loop of `state`, whose marks in the answers are `marks`, applied to
    /// `firsts`. The body stands under the state and then the loop's name.
    fn run_loop(
        &mut self,
        state: &[Binder],
        marks: &[Mark],
        body: TermId,
        firsts: &[TermId],
    ) -> TermId {
        let nat = self.nat_ty();
        let fix = self
            .b
            .fix_of_kind("again", FixKind::Loop, state, nat, body, Unfold::Opaque);
        let count = u32::try_from(self.loop_marks.len()).unwrap_or(u32::MAX);
        self.loop_marks.push((FixId::new(count), marks.to_vec()));
        self.b.app(fix, firsts)
    }

    /// The answers of a checker: the marks the test gave, every other entry
    /// `*`, and the tables as the test set them.
    fn info(&self) -> CheckInfo {
        let globals = self.b.signature.global_count() as usize;
        let mut info = CheckInfo {
            erased: vec![false; globals],
            may_not_end: vec![false; globals],
            ..CheckInfo::default()
        };
        for &(id, mark) in &self.let_marks {
            let at = id.index() as usize;
            if info.let_marks.len() <= at {
                info.let_marks.resize(at + 1, Mark::Many);
            }
            info.let_marks[at] = mark;
        }
        for (id, marks) in &self.loop_marks {
            let at = id.index() as usize;
            if info.loop_marks.len() <= at {
                info.loop_marks.resize(at + 1, Vec::new());
            }
            info.loop_marks[at] = marks.clone();
        }
        for id in &self.erased {
            info.erased[id.index() as usize] = true;
        }
        for id in &self.may_not_end {
            info.may_not_end[id.index() as usize] = true;
        }
        info
    }

    /// What the marks check says of `id`, once typing has said the term is
    /// well typed, so a refusal is known to come from the marks.
    fn check(&self, id: GlobalId) -> Result<(), Refusal> {
        self.check_with(&self.info(), id)
    }

    fn check_with(&self, info: &CheckInfo, id: GlobalId) -> Result<(), Refusal> {
        let mut kernel = Kernel::new(&self.b.store, &self.b.signature, info);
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

// ---- a `1` parameter -------------------------------------------------------------

#[test]
fn an_owned_parameter_used_once_passes() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.b.binder(Mark::One, "x", nat);
    let body = fx.var(0);
    let f = fx.function("f", &[x], nat, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (1 x: Nat) -> Pair { pair(x, x) }`.
#[test]
fn an_owned_parameter_used_twice_on_one_path_is_refused_at_the_second_use() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let pair = fx.pair_ty();
    let x = fx.b.binder(Mark::One, "x", nat);
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.at(second, HERE);
    let body = fx.pair_of(first, second);
    let f = fx.function("f", &[x], pair, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (1 x: Nat, * c: Nat) -> Nat { match c { zero => x, succ(p) =>
/// p } }`: the branch that leaves `x` is where it is refused.
#[test]
fn an_owned_parameter_used_on_one_branch_only_is_refused_at_the_other() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.b.binder(Mark::One, "x", nat);
    let c = fx.b.binder(Mark::Many, "c", nat);
    let zero_body = fx.var(1);
    let succ_body = fx.var(0);
    let succ_body = fx.at(succ_body, HERE);
    let scrutinee = fx.var(0);
    let body = fx.by_cases(scrutinee, zero_body, succ_body);
    let f = fx.function("f", &[x, c], nat, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (1 x: Nat, e: Empty, * c: Nat) -> Nat { match c { zero => x,
/// succ(p) => match e { } } }`: the second branch never returns, so what it
/// leaves is not lost (`lang.md` 2.6).
#[test]
fn an_owned_parameter_left_on_a_path_that_never_returns_is_excused() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.b.binder(Mark::One, "x", nat);
    let empty_ty = fx.b.type_con(fx.empty);
    let e = fx.b.erased("e", empty_ty);
    let c = fx.b.binder(Mark::Many, "c", nat);
    let zero_body = fx.var(2);
    let absurd = fx.var(2);
    let motive = fx.nat_ty();
    let succ_body =
        fx.b.match_full(absurd, Some(fx.empty), "absurd", motive, &[], None);
    let scrutinee = fx.var(0);
    let body = fx.by_cases(scrutinee, zero_body, succ_body);
    let f = fx.function("f", &[x, e, c], nat, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// The same with `x` used twice before the empty `match`: only what is left
/// unused is excused, not a second use on the way.
#[test]
fn an_owned_parameter_used_twice_on_a_path_that_never_returns_is_refused() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let pair = fx.pair_ty();
    let x = fx.b.binder(Mark::One, "x", nat);
    let empty_ty = fx.b.type_con(fx.empty);
    let e = fx.b.erased("e", empty_ty);
    // Under [x, e]: `y = pair(x, x); match e { }`, `y` at `*`.
    let first = fx.var(1);
    let second = fx.var(1);
    let second = fx.at(second, HERE);
    let value = fx.pair_of(first, second);
    // Under [x, e, y].
    let absurd = fx.var(1);
    let motive = fx.nat_ty();
    let rest =
        fx.b.match_full(absurd, Some(fx.empty), "absurd", motive, &[], None);
    let body = fx.binding(Mark::Many, pair, value, rest);
    let f = fx.function("f", &[x, e], nat, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (1 x: Nat, p: Eq(Nat, x, x)) -> Nat { x }`: `x` in the type of
/// `p` is its erased shadow and counts nothing (`lang.md` 1.3, rule 1).
#[test]
fn an_owned_parameter_in_a_type_counts_nothing() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.b.binder(Mark::One, "x", nat);
    let left = fx.var(0);
    let right = fx.var(0);
    let proof_ty = fx.eq_of(left, right);
    let p = fx.b.erased("p", proof_ty);
    let body = fx.var(1);
    let f = fx.function("f", &[x, p], nat, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (n: Nat, 1 v: Eq(Nat, n, n)) -> Eq(Nat, n, n) { v }`: `n` is
/// only in types, so it stays at `0`.
#[test]
fn an_erased_parameter_used_in_types_only_passes() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.b.erased("n", nat);
    let left = fx.var(0);
    let right = fx.var(0);
    let proof_ty = fx.eq_of(left, right);
    let v = fx.b.binder(Mark::One, "v", proof_ty);
    let left = fx.var(1);
    let right = fx.var(1);
    let result = fx.eq_of(left, right);
    let body = fx.var(0);
    let f = fx.function("f", &[n, v], result, body);
    assert_eq!(fx.check(f), Ok(()));
}

// ---- a `0` parameter ---------------------------------------------------------------

/// `function (x: Nat) -> Nat { x }`.
#[test]
fn an_erased_parameter_used_at_runtime_is_refused_at_the_use() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.b.erased("x", nat);
    let body = fx.var(0);
    let body = fx.at(body, HERE);
    let f = fx.function("f", &[x], nat, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `keep = function (n: Nat, * k: Nat) -> Nat { k };` and `function (x: Nat,
/// * k: Nat) -> Nat { keep(x, k) }`: `x` goes to an erased binder.
#[test]
fn an_erased_parameter_passed_to_an_erased_binder_passes() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.b.erased("n", nat);
    let k = fx.b.binder(Mark::Many, "k", nat);
    let body = fx.var(0);
    let keep = fx.function("keep", &[n, k], nat, body);
    let x = fx.b.erased("x", nat);
    let head = fx.b.global(keep);
    let erased_arg = fx.var(1);
    let runtime_arg = fx.var(0);
    let body = fx.b.app(head, &[erased_arg, runtime_arg]);
    let f = fx.function("f", &[x, k], nat, body);
    assert_eq!(fx.check(keep), Ok(()));
    assert_eq!(fx.check(f), Ok(()));
}

// ---- bindings -------------------------------------------------------------------

/// `function (* n: Nat) -> Pair { y = n; pair(y, y) }` with `y` at `mark`.
fn binding_used_twice(mark: Mark) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let pair = fx.pair_ty();
    let n = fx.b.binder(Mark::Many, "n", nat);
    let value = fx.var(0);
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.at(second, HERE);
    let rest = fx.pair_of(first, second);
    let body = fx.binding(mark, nat, value, rest);
    let f = fx.function("f", &[n], pair, body);
    (fx, f)
}

#[test]
fn a_binding_at_one_used_twice_is_refused() {
    let (fx, f) = binding_used_twice(Mark::One);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

#[test]
fn a_binding_at_many_used_twice_passes() {
    let (fx, f) = binding_used_twice(Mark::Many);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (* n: Nat) -> Nat { y = n; y }` with `y` at `0`.
#[test]
fn an_erased_binding_used_at_runtime_is_refused() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.b.binder(Mark::Many, "n", nat);
    let value = fx.var(0);
    let rest = fx.var(0);
    let rest = fx.at(rest, HERE);
    let body = fx.binding(Mark::Erased, nat, value, rest);
    let f = fx.function("f", &[n], nat, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

/// `function (1 x: Nat) -> Nat { y = x; y }`: the value of a binding at `1`
/// uses `x` once, and at `*` any number of times.
#[test]
fn the_value_of_a_binding_counts_at_its_mark() {
    let build = |mark: Mark| {
        let mut fx = Fx::new();
        let nat = fx.nat_ty();
        let x = fx.b.binder(Mark::One, "x", nat);
        let value = fx.var(0);
        let value = fx.at(value, HERE);
        let rest = fx.var(0);
        let body = fx.binding(mark, nat, value, rest);
        let f = fx.function("f", &[x], nat, body);
        (fx, f)
    };
    let (fx, f) = build(Mark::One);
    assert_eq!(fx.check(f), Ok(()));
    let (fx, f) = build(Mark::Many);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

#[test]
fn a_binding_the_checker_gave_no_mark_is_malformed() {
    let (fx, f) = binding_used_twice(Mark::Many);
    let mut info = fx.info();
    info.let_marks.clear();
    // Typing reads a missing mark as `*`; the marks check does not.
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    assert_eq!(why(check_marks(&mut kernel, f)), Some(Why::Malformed));
}

// ---- loop state -----------------------------------------------------------------

/// `g: Nat = loop again(a: Nat = zero, * b: Nat = zero) unbounded { again(a,
/// a) };` with `a` at `mark`.
fn state_passed_twice(mark: Mark) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let a = fx.b.binder(mark, "a", nat);
    let b = fx.b.binder(Mark::Many, "b", nat);
    // Under [a, b, again].
    let itself = fx.var(0);
    let first = fx.var(2);
    let second = fx.var(2);
    let second = fx.at(second, HERE);
    let body = fx.b.app(itself, &[first, second]);
    let zero = fx.zero();
    let value = fx.run_loop(&[a, b], &[mark, Mark::Many], body, &[zero, zero]);
    let g = fx.b.define("g", nat, value);
    fx.may_not_end.push(g);
    (fx, g)
}

#[test]
fn a_loop_state_at_one_passed_on_twice_is_refused() {
    let (fx, g) = state_passed_twice(Mark::One);
    assert_eq!(fx.check(g), refused(g, Why::Marks));
}

#[test]
fn a_loop_state_at_many_passed_on_twice_passes() {
    let (fx, g) = state_passed_twice(Mark::Many);
    assert_eq!(fx.check(g), Ok(()));
}

/// `function (1 x: Nat) -> Nat { loop again(a: Nat = x) unbounded {
/// again(a) } }` with `a` at `mark`: the first value is counted at the mark
/// of its state.
fn first_value(mark: Mark) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.b.binder(Mark::One, "x", nat);
    let a = fx.b.binder(mark, "a", nat);
    // Under [x, a, again].
    let itself = fx.var(0);
    let passed = fx.var(1);
    let body = fx.b.app(itself, &[passed]);
    let first = fx.var(0);
    let first = fx.at(first, HERE);
    let value = fx.run_loop(&[a], &[mark], body, &[first]);
    let f = fx.function("f", &[x], nat, value);
    fx.may_not_end.push(f);
    (fx, f)
}

#[test]
fn a_first_value_counts_at_the_mark_of_its_state() {
    let (fx, f) = first_value(Mark::One);
    assert_eq!(fx.check(f), Ok(()));
    let (fx, f) = first_value(Mark::Many);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
    // An erased state takes nothing from `x`, which is then never used.
    let (fx, f) = first_value(Mark::Erased);
    assert_eq!(why(fx.check(f)), Some(Why::Marks));
}

/// `function (1 x: Nat) -> Nat { loop again(* a: Nat = zero) unbounded {
/// again(x) } }`: the body of a loop runs any number of times, so what it
/// takes from outside is used any number of times.
#[test]
fn a_loop_that_uses_an_owned_value_from_outside_is_refused() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.b.binder(Mark::One, "x", nat);
    let a = fx.b.binder(Mark::Many, "a", nat);
    // Under [x, a, again].
    let itself = fx.var(0);
    let outside = fx.var(2);
    let outside = fx.at(outside, HERE);
    let body = fx.b.app(itself, &[outside]);
    let zero = fx.zero();
    let value = fx.run_loop(&[a], &[Mark::Many], body, &[zero]);
    let f = fx.function("f", &[x], nat, value);
    fx.may_not_end.push(f);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

// ---- records by path (`lang.md` 2.10) ---------------------------------------------

/// `function (1 p: Pair) -> Pair { pair(p.first, p.<second>) }`.
fn fields(second: u32) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let pair = fx.pair_ty();
    let p = fx.b.binder(Mark::One, "p", pair);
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

/// `function (1 p: Pair) -> Pair { pair(p.first, zero); p }` written as
/// `pair(p.first, p)` into a pair of a field and a whole: the whole uses
/// `first` again.
#[test]
fn a_field_moved_out_and_then_the_whole_is_refused() {
    let mut fx = Fx::new();
    let pair = fx.pair_ty();
    let nat = fx.nat_ty();
    let first = fx.b.binder(Mark::One, "first", nat);
    let whole = fx.b.binder(Mark::One, "whole", pair);
    let result = fx.b.tuple_ty(&[first, whole]);
    let p = fx.b.binder(Mark::One, "p", pair);
    let base = fx.var(0);
    let moved = fx.b.proj(base, 0, "first");
    let again = fx.var(0);
    let again = fx.at(again, HERE);
    let body = fx.b.tuple(result, &[moved, again]);
    let f = fx.function("f", &[p], result, body);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

// ---- patterns (`lang.md` 2.4) -----------------------------------------------------

/// `function (<mark> p: Pair) -> Pair { match p { pair(a, b) => pair(a,
/// <second>) } }`, `second` naming `a` or `b` under [p, a, b].
fn taken_apart(mark: Mark, second: u32) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let pair = fx.pair_ty();
    let p = fx.b.binder(mark, "p", pair);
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
    let (fx, f) = taken_apart(Mark::One, 0);
    assert_eq!(fx.check(f), Ok(()));
    let (fx, f) = taken_apart(Mark::One, 1);
    assert_eq!(why(fx.check(f)), Some(Why::Marks));
}

#[test]
fn the_fields_of_a_copyable_value_are_copyable() {
    let (fx, f) = taken_apart(Mark::Many, 1);
    assert_eq!(fx.check(f), Ok(()));
}

// ---- functions ------------------------------------------------------------------

/// `<name> = function (<mark> g: function (* u: Nat) -> Nat) -> Nat {
/// g(zero) };` and `function (1 x: Nat) -> Nat { <name>(function (* u: Nat)
/// -> Nat { x }) }`: a function that captures `x` uses it once each time it
/// is used itself.
fn captured(mark: Mark) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let u = fx.b.binder(Mark::Many, "u", nat);
    let callee_ty = fx.b.pi(&[u], nat);
    let g = fx.b.binder(mark, "g", callee_ty);
    let head = fx.var(0);
    let zero = fx.zero();
    let call = fx.b.app(head, &[zero]);
    let taker = fx.function("taker", &[g], nat, call);
    let x = fx.b.binder(Mark::One, "x", nat);
    // Under [x, u].
    let inner = fx.var(1);
    let inner = fx.at(inner, HERE);
    let lambda = fx.b.lam(&[u], inner);
    let head = fx.b.global(taker);
    let body = fx.b.app(head, &[lambda]);
    let f = fx.function("f", &[x], nat, body);
    (fx, f)
}

#[test]
fn a_function_that_captures_an_owned_value_is_used_as_often_as_its_binder_says() {
    let (fx, f) = captured(Mark::One);
    assert_eq!(fx.check(f), Ok(()));
    let (fx, f) = captured(Mark::Many);
    assert_eq!(fx.check(f), refused(f, Why::Marks));
}

// ---- rule 5 of `lang.md` 1.3 ---------------------------------------------------------

/// `function (e: Eq(Nat, zero, zero), * n: Nat) -> Nat { match e { refl => n
/// } }`: one constructor with no runtime field, so nothing is looked at.
#[test]
fn a_runtime_match_on_an_erased_equality_passes() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let left = fx.zero();
    let right = fx.zero();
    let proof_ty = fx.eq_of(left, right);
    let e = fx.b.erased("e", proof_ty);
    let n = fx.b.binder(Mark::Many, "n", nat);
    let branch = fx.var(0);
    let scrutinee = fx.var(1);
    let motive = fx.nat_ty();
    let body =
        fx.b.match_on(scrutinee, fx.eq, motive, &[(fx.refl, branch)]);
    let f = fx.function("f", &[e, n], nat, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (<mark> b: Bool) -> Nat { match b { yes => zero, no => zero }
/// }`.
fn match_on_bool(mark: Mark) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let bool_ty = fx.b.type_con(fx.boolean);
    let b = fx.b.binder(mark, "b", bool_ty);
    let yes_body = fx.zero();
    let no_body = fx.zero();
    let scrutinee = fx.var(0);
    let motive = fx.nat_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.boolean,
        motive,
        &[(fx.yes, yes_body), (fx.no, no_body)],
    );
    let body = fx.at(body, HERE);
    let f = fx.function("f", &[b], nat, body);
    (fx, f)
}

#[test]
fn a_runtime_match_on_an_erased_boolean_is_refused() {
    let (fx, f) = match_on_bool(Mark::Erased);
    assert_eq!(fx.check(f), refused(f, Why::ErasedMatch));
}

#[test]
fn a_runtime_match_on_a_runtime_boolean_passes() {
    let (fx, f) = match_on_bool(Mark::Many);
    assert_eq!(fx.check(f), Ok(()));
}

/// `function (e: Empty) -> Nat { match e { } }`: no constructor fits, so
/// there is nothing to look at.
#[test]
fn a_runtime_match_with_no_constructor_that_fits_passes() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let empty_ty = fx.b.type_con(fx.empty);
    let e = fx.b.erased("e", empty_ty);
    let scrutinee = fx.var(0);
    let motive = fx.nat_ty();
    let body =
        fx.b.match_full(scrutinee, Some(fx.empty), "absurd", motive, &[], None);
    let f = fx.function("f", &[e], nat, body);
    assert_eq!(fx.check(f), Ok(()));
}

/// The same `match` on `Bool` inside a proof: in an erased position any
/// `match` is allowed.
#[test]
fn an_erased_definition_may_match_on_anything() {
    let (mut fx, f) = match_on_bool(Mark::Erased);
    fx.erased.push(f);
    assert_eq!(fx.check(f), Ok(()));
}

// ---- erased definitions and axioms (`lang.md` 1.2, 2.2) -----------------------------

/// `lemma: Nat = zero;` erased, and `user: Nat = lemma;`, runtime or erased.
fn erased_mention(user_erased: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let zero = fx.zero();
    let lemma = fx.b.define("lemma", nat, zero);
    fx.erased.push(lemma);
    let mention = fx.b.global(lemma);
    let mention = fx.at(mention, HERE);
    let user = fx.b.define("user", nat, mention);
    if user_erased {
        fx.erased.push(user);
    }
    (fx, user)
}

#[test]
fn an_erased_definition_mentioned_at_runtime_is_refused() {
    let (fx, user) = erased_mention(false);
    assert_eq!(fx.check(user), refused(user, Why::ErasedUse));
}

#[test]
fn an_erased_definition_mentioned_in_an_erased_one_passes() {
    let (fx, user) = erased_mention(true);
    assert_eq!(fx.check(user), Ok(()));
}

/// `axiom nat_axiom: Nat;` and `user: Nat = nat_axiom;`. `Nat` has a size,
/// so runtime code may not call the axiom.
fn axiom_mention(user_erased: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let axiom = fx.b.axiom("nat_axiom", nat);
    fx.erased.push(axiom);
    let mention = fx.b.global(axiom);
    let mention = fx.at(mention, HERE);
    let user = fx.b.define("user", nat, mention);
    if user_erased {
        fx.erased.push(user);
    }
    (fx, user)
}

#[test]
fn an_axiom_with_a_size_mentioned_at_runtime_is_refused() {
    let (fx, user) = axiom_mention(false);
    assert_eq!(fx.check(user), refused(user, Why::ErasedUse));
}

#[test]
fn an_axiom_with_a_size_mentioned_in_an_erased_definition_passes() {
    let (fx, user) = axiom_mention(true);
    assert_eq!(fx.check(user), Ok(()));
}

/// `f = function (<mark> x: Nat) -> Nat { x };` with the table saying it is
/// erased.
fn erased_function(mark: Mark) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.b.binder(mark, "x", nat);
    let ty = fx.b.pi(&[x], nat);
    let body = fx.var(0);
    let value = fx.b.lam(&[x], body);
    let value = fx.at(value, HERE);
    let f = fx.b.define("f", ty, value);
    fx.erased.push(f);
    (fx, f)
}

#[test]
fn an_erased_definition_with_an_owned_parameter_is_refused() {
    let (fx, f) = erased_function(Mark::One);
    assert_eq!(fx.check(f), refused(f, Why::Erased));
    let (fx, f) = erased_function(Mark::Many);
    assert_eq!(fx.check(f), refused(f, Why::Erased));
}

#[test]
fn an_erased_definition_with_erased_parameters_passes() {
    let (fx, f) = erased_function(Mark::Erased);
    assert_eq!(fx.check(f), Ok(()));
}

#[test]
fn an_erased_definition_that_may_not_end_is_refused() {
    let (fx, f) = erased_function(Mark::Erased);
    let mut info = fx.info();
    info.may_not_end[f.index() as usize] = true;
    assert_eq!(fx.check_with(&info, f), refused(f, Why::Erased));
}

/// An erased axiom that was written to run: a parameter marked `1`.
#[test]
fn an_erased_axiom_with_an_owned_parameter_is_refused() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.b.binder(Mark::One, "x", nat);
    let ty = fx.b.pi(&[x], nat);
    let ty = fx.at(ty, HERE);
    let axiom =
        fx.b.declare_global("consume", ty, None, Unfold::Transparent, GlobalKind::Axiom);
    fx.erased.push(axiom);
    assert_eq!(fx.check(axiom), refused(axiom, Why::Erased));
}
