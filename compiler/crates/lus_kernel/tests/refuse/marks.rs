//! Marks (`lang.md` 1.1 to 1.3, 2.2, 2.6): the uses of every binder fit its
//! mark, what is erased is used in erased positions only, and a runtime
//! `match` looks only at what exists at runtime.

use lus_core::ids::{GlobalId, Mark, TermId};
use lus_core::signature::GlobalKind;
use lus_core::term::Unfold;
use lus_kernel::Why;

use crate::fixture::{Case, Fx};

/// `tuple (1 a: Nat, 1 b: Nat)`: each field counts the value put in it once.
fn two_owned(fx: &mut Fx) -> TermId {
    let nat = fx.nat_ty();
    let a = fx.one("a", nat);
    let b = fx.one("b", nat);
    fx.b.tuple_ty(&[a, b])
}

/// Sets the entry of a global in a table by global.
fn set(table: &mut [bool], global: GlobalId, value: bool) {
    if let Some(entry) = table.get_mut(global.index() as usize) {
        *entry = value;
    }
}

// ---- a `1` binder is used once on one path -----------------------------------

/// `function (1 x: Nat) -> tuple (1 a: Nat, 1 b: Nat) { (x, x); }` against the
/// binder `* x`.
fn used_twice(broken: bool) -> Case {
    let mut fx = Fx::new();
    let pair = two_owned(&mut fx);
    let nat = fx.nat_ty();
    let mark = if broken { Mark::One } else { Mark::Many };
    let x = fx.marked(mark, "x", nat);
    let ty = fx.b.pi(&[x], pair);
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.here(second);
    let body = fx.b.tuple(pair, &[first, second]);
    let value = fx.b.lam(&[x], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn an_owned_binder_used_twice_is_refused() {
    used_twice(true).refused(Why::Marks);
}

#[test]
fn a_copyable_binder_used_twice_passes() {
    used_twice(false).accepted();
}

// ---- a `1` binder is used on every path --------------------------------------

/// `function (1 x: Nat, * c: Nat) -> Nat { match c { zero => x, succ(p) =>
/// p } }` against `succ(p) => x`. The refusal stands at the branch that does
/// not use `x`.
fn one_branch(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.one("x", nat);
    let c = fx.many("c", nat);
    let ty = fx.b.pi(&[x, c], nat);
    // Under [x, c].
    let zero_body = fx.var(1);
    // Under [x, c, p].
    let succ_body = if broken { fx.var(0) } else { fx.var(2) };
    let succ_body = fx.here(succ_body);
    let scrutinee = fx.var(0);
    let motive = fx.nat_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let value = fx.b.lam(&[x, c], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn an_owned_binder_used_on_one_branch_only_is_refused() {
    one_branch(true).refused(Why::Marks);
}

#[test]
fn an_owned_binder_used_on_both_branches_passes() {
    one_branch(false).accepted();
}

// ---- a `0` binder is not used at runtime -------------------------------------

/// `function (x: Nat) -> Nat { x; }` against `function (* x: Nat) -> Nat`. The
/// definition runs, so its body is counted at runtime. A `0` binder used at
/// runtime is a use that does not fit its mark (`lang.md` 1.1, LUS4001 at
/// `0`), so it is `Why::Marks`; `Why::ErasedUse` is for an erased definition
/// or an axiom.
fn erased_binder(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let mark = if broken { Mark::Erased } else { Mark::Many };
    let x = fx.marked(mark, "x", nat);
    let ty = fx.b.pi(&[x], nat);
    let body = fx.var(0);
    let body = fx.here(body);
    let value = fx.b.lam(&[x], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn an_erased_binder_used_at_runtime_is_refused() {
    erased_binder(true).refused(Why::Marks);
}

#[test]
fn a_copyable_binder_used_at_runtime_passes() {
    erased_binder(false).accepted();
}

// ---- a binding at `1` is used once --------------------------------------------

/// `function (* n: Nat) -> tuple (1 a: Nat, 1 b: Nat) { y = n; (y, y); }` with
/// `y` at `1` in `let_marks`, against `y` at `*`.
fn binding_twice(broken: bool) -> Case {
    let mut fx = Fx::new();
    let pair = two_owned(&mut fx);
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let ty = fx.b.pi(&[n], pair);
    // Under [n].
    let value = fx.var(0);
    // Under [n, y].
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.here(second);
    let rest = fx.b.tuple(pair, &[first, second]);
    let body = fx.b.let_in("y", nat, value, rest);
    let lam = fx.b.lam(&[n], body);
    let f = fx.define("f", ty, lam, false);
    let mut info = fx.info();
    // The fixture makes no binding, so this one is the first.
    if let Some(mark) = info.let_marks.first_mut() {
        *mark = if broken { Mark::One } else { Mark::Many };
    }
    fx.case(info, f)
}

#[test]
fn a_binding_marked_owned_and_used_twice_is_refused() {
    binding_twice(true).refused(Why::Marks);
}

#[test]
fn a_binding_marked_copyable_and_used_twice_passes() {
    binding_twice(false).accepted();
}

// ---- a loop state at `1` is passed on once ------------------------------------

/// `g: Nat = loop l(a: Nat = zero, b: Nat = zero) unbounded { l(a, a); };`
/// with `a` at `1` in `loop_marks`, against `a` at `*`. `b` is at `*`.
fn state_twice(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let mark = if broken { Mark::One } else { Mark::Many };
    let a = fx.marked(mark, "a", nat);
    let b = fx.many("b", nat);
    // Under [a, b, l].
    let itself = fx.var(0);
    let first = fx.var(2);
    let second = fx.var(2);
    let second = fx.here(second);
    let body = fx.b.app(itself, &[first, second]);
    let fix = fx.loop_fix("l", &[a, b], nat, body, Unfold::Opaque);
    let zero = fx.ctor(fx.zero);
    let value = fx.b.app(fix, &[zero, zero]);
    let g = fx.define("g", nat, value, false);
    // The fixture's default gives each state the mark its binder carries.
    let mut info = fx.info();
    set(&mut info.may_not_end, g, true);
    fx.case(info, g)
}

#[test]
fn an_owned_loop_state_passed_twice_is_refused() {
    state_twice(true).refused(Why::Marks);
}

#[test]
fn a_copyable_loop_state_passed_twice_passes() {
    state_twice(false).accepted();
}

// ---- a runtime match looks at a value that exists (rule 5 of 1.3) ------------

/// `Choice = type { left(* a: Nat); right(* b: Nat); };` and `function (c:
/// Choice) -> Nat { match c { left(a) => zero, right(b) => zero } }`, against
/// `* c`. Two constructors with fields are told apart by a tag, and an erased
/// value has none.
fn erased_match(broken: bool) -> Case {
    let mut fx = Fx::new();
    let choice = fx.b.declare_type("Choice", &[], &[]);
    let nat = fx.nat_ty();
    let a = fx.many("a", nat);
    let left = fx.b.declare_ctor(choice, "left", &[a], &[]);
    let b = fx.many("b", nat);
    let right = fx.b.declare_ctor(choice, "right", &[b], &[]);
    let choice_ty = fx.b.type_con(choice);
    let mark = if broken { Mark::Erased } else { Mark::Many };
    let c = fx.marked(mark, "c", choice_ty);
    let ty = fx.b.pi(&[c], nat);
    let left_body = fx.ctor(fx.zero);
    let right_body = fx.ctor(fx.zero);
    let scrutinee = fx.var(0);
    let motive = fx.nat_ty();
    let body = fx.b.match_on(
        scrutinee,
        choice,
        motive,
        &[(left, left_body), (right, right_body)],
    );
    let body = fx.here(body);
    let value = fx.b.lam(&[c], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_runtime_match_on_an_erased_value_with_two_constructors_is_refused() {
    erased_match(true).refused(Why::ErasedMatch);
}

#[test]
fn a_runtime_match_on_a_runtime_value_passes() {
    erased_match(false).accepted();
}

// ---- an erased definition is mentioned in erased positions only --------------

/// `lemma: Nat = zero;` erased, and `user: Nat = lemma;` at runtime, against
/// `lemma` at runtime.
fn erased_global(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let zero = fx.ctor(fx.zero);
    let lemma = fx.define("lemma", nat, zero, broken);
    let mention = fx.b.global(lemma);
    let mention = fx.here(mention);
    let user = fx.define("user", nat, mention, false);
    let info = fx.info();
    fx.case(info, user)
}

#[test]
fn an_erased_definition_mentioned_at_runtime_is_refused() {
    erased_global(true).refused(Why::ErasedUse);
}

#[test]
fn a_runtime_definition_mentioned_at_runtime_passes() {
    erased_global(false).accepted();
}

// ---- an erased definition has no runtime parameter ---------------------------

/// `f = function (1 x: Nat) -> Nat { x; };` with the table saying `f` is
/// erased, against the table saying it runs. A mark on a parameter says the
/// function was written to run (`lang.md` 1.2).
fn erased_with_parameter(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.one("x", nat);
    let ty = fx.b.pi(&[x], nat);
    let body = fx.var(0);
    let value = fx.b.lam(&[x], body);
    let value = fx.here(value);
    let f = fx.define("f", ty, value, broken);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn an_erased_definition_with_an_owned_parameter_is_refused() {
    erased_with_parameter(true).refused(Why::Erased);
}

#[test]
fn a_runtime_definition_with_an_owned_parameter_passes() {
    erased_with_parameter(false).accepted();
}

// ---- an axiom with a size is not called at runtime (lang.md 2.2) -------------

/// `axiom nat_axiom: Nat;` and `user: Nat = nat_axiom;` at runtime, against
/// `user` erased. `Nat` has a size, so the axiom is nothing runtime code may
/// call.
fn sized_axiom(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let axiom = fx.declare("nat_axiom", nat, None, GlobalKind::Axiom, true);
    let mention = fx.b.global(axiom);
    let mention = fx.here(mention);
    let user = fx.define("user", nat, mention, !broken);
    let info = fx.info();
    fx.case(info, user)
}

#[test]
fn an_axiom_with_a_size_used_at_runtime_is_refused() {
    sized_axiom(true).refused(Why::ErasedUse);
}

#[test]
fn an_axiom_with_a_size_used_in_an_erased_definition_passes() {
    sized_axiom(false).accepted();
}

// ---- a path that ends in a match with no branch excuses what it leaves -------

/// `function (1 x: Nat, e: Empty, * c: Nat) -> Nat { match c { zero => x,
/// succ(p) => match e { } } }`, which leaves `x` unused on a path that never
/// returns (`lang.md` 2.6), against `succ(p) => zero`, which returns and
/// leaves `x` behind.
fn excused(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.one("x", nat);
    let empty_ty = fx.b.type_con(fx.empty);
    let e = fx.erased("e", empty_ty);
    let c = fx.many("c", nat);
    let ty = fx.b.pi(&[x, e, c], nat);
    // Under [x, e, c].
    let zero_body = fx.var(2);
    // Under [x, e, c, p].
    let succ_body = if broken {
        fx.ctor(fx.zero)
    } else {
        let absurd = fx.var(2);
        let motive = fx.nat_ty();
        fx.b.match_full(absurd, Some(fx.empty), "absurd", motive, &[], None)
    };
    let succ_body = fx.here(succ_body);
    let scrutinee = fx.var(0);
    let motive = fx.nat_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let value = fx.b.lam(&[x, e, c], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn an_owned_binder_left_behind_on_a_path_that_returns_is_refused() {
    excused(true).refused(Why::Marks);
}

#[test]
fn an_owned_binder_left_on_a_path_that_never_returns_passes() {
    excused(false).accepted();
}

// ---- taking a value apart consumes it ---------------------------------------

/// `function (1 u: Unit) -> Nat { match u { unit => zero } }` against
/// `function (1 u: Unit) -> Nat { zero }`. `unit` has no field, so the match
/// looks at nothing at runtime, and it still consumes `u` (`lang.md` 2.6).
fn taken_apart(broken: bool) -> Case {
    let mut fx = Fx::new();
    let Some(unit_type) = fx.b.signature.ctor(fx.unit).map(|decl| decl.type_con) else {
        panic!("no type of `unit`");
    };
    let unit_ty = fx.b.type_con(unit_type);
    let u = fx.one("u", unit_ty);
    let nat = fx.nat_ty();
    let ty = fx.b.pi(&[u], nat);
    let zero = fx.ctor(fx.zero);
    let body = if broken {
        zero
    } else {
        let scrutinee = fx.var(0);
        let motive = fx.nat_ty();
        fx.b.match_on(scrutinee, unit_type, motive, &[(fx.unit, zero)])
    };
    let value = fx.b.lam(&[u], body);
    // A binder never used is refused at the function that binds it.
    let value = fx.here(value);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn an_owned_value_of_a_type_with_no_field_left_alone_is_refused() {
    taken_apart(true).refused(Why::Marks);
}

#[test]
fn an_owned_value_of_a_type_with_no_field_taken_apart_passes() {
    taken_apart(false).accepted();
}
