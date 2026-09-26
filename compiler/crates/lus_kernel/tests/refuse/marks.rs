//! Uses by class (`lang.md` 1.1 to 1.3, 2.2, 2.4 to 2.6): the uses of every
//! binder fit the class of its type, what is erased is used in erased
//! positions only, a runtime `match` looks only at what exists at runtime, a
//! function captures nothing that runs, and what is written about a class
//! fits the type it stands on. The runtime data of every test is `u64`.

use lus_core::ids::{Class, GlobalId, Mark, TermId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, PiClass, SortClass, Unfold, Written};
use lus_kernel::Why;

use crate::fixture::{Case, Fx};

/// `tuple (a: 1 u64, b: 1 u64)`: each field counts the value put in it once.
fn two_owned(fx: &mut Fx) -> TermId {
    let u64 = fx.u64_ty();
    let a = fx.one("a", u64);
    let b = fx.one("b", u64);
    fx.b.tuple_ty(&[a, b])
}

/// Sets the entry of a global in a table by global.
fn set(table: &mut [bool], global: GlobalId, value: bool) {
    if let Some(entry) = table.get_mut(global.index() as usize) {
        *entry = value;
    }
}

/// `name = function (binders) -> result { body };`, runtime or erased as the
/// table says.
fn function(
    fx: &mut Fx,
    name: &str,
    binders: &[Binder],
    result: TermId,
    body: TermId,
    erased: bool,
) -> GlobalId {
    let ty = fx.b.pi(binders, result);
    let value = fx.b.lam(binders, body);
    fx.define(name, ty, value, erased)
}

/// `apply = function (g: function (u: u64) -> u64, v: u64) -> u64 { g(v) }`.
fn apply(fx: &mut Fx) -> GlobalId {
    let u64 = fx.u64_ty();
    let u = fx.many("u", u64);
    let g_ty = fx.b.pi(&[u], u64);
    let g = fx.many("g", g_ty);
    let v = fx.many("v", u64);
    let head = fx.var(1);
    let arg = fx.var(0);
    let body = fx.b.app(head, &[arg]);
    function(fx, "apply", &[g, v], u64, body, false)
}

// ---- a `1` binder is used once on one path -----------------------------------

/// `function (x: 1 u64) -> tuple (a: 1 u64, b: 1 u64) { (x, x); }` against
/// `x: u64`, which is copied.
fn used_twice(broken: bool) -> Case {
    let mut fx = Fx::new();
    let pair = two_owned(&mut fx);
    let u64 = fx.u64_ty();
    let x = if broken {
        fx.one("x", u64)
    } else {
        fx.many("x", u64)
    };
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.here(second);
    let body = fx.b.tuple(pair, &[first, second]);
    let f = function(&mut fx, "f", &[x], pair, body, false);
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

/// `function (x: 1 u64, c: Bool) -> u64 { match c { yes => x, no => 0 } }`
/// against `no => x`. The refusal stands at the branch that does not use `x`.
fn one_branch(broken: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.one("x", u64);
    let bool_ty = fx.b.type_con(fx.boolean);
    let c = fx.many("c", bool_ty);
    // Under [x, c].
    let yes_body = fx.var(1);
    let no_body = if broken { fx.u64_lit(0) } else { fx.var(1) };
    let no_body = fx.here(no_body);
    let scrutinee = fx.var(0);
    let motive = fx.u64_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.boolean,
        motive,
        &[(fx.yes, yes_body), (fx.no, no_body)],
    );
    let body = fx.with_eq(body, bool_ty);
    let f = function(&mut fx, "f", &[x, c], u64, body, false);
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

/// `function (x: 0 u64) -> u64 { x; }` against `x: u64`. The definition runs,
/// so its body is counted at runtime. A `0` binder used at runtime is a use
/// that does not fit its class (`lang.md` 1.1), so it is `Why::Marks`;
/// `Why::ErasedUse` is for an erased definition or a `0 function`.
fn erased_binder(broken: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let mark = if broken { Mark::Erased } else { Mark::Many };
    let x = fx.marked(mark, "x", u64);
    let body = fx.var(0);
    let body = fx.here(body);
    let f = function(&mut fx, "f", &[x], u64, body, false);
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

// ---- a binding of class `1` is used once -------------------------------------

/// `function (n: u64) -> tuple (a: 1 u64, b: 1 u64) { y: 1 u64 = n; (y, y);
/// }` against `y: u64`.
fn binding_twice(broken: bool) -> Case {
    let mut fx = Fx::new();
    let pair = two_owned(&mut fx);
    let u64 = fx.u64_ty();
    let n = fx.many("n", u64);
    // Under [n].
    let value = fx.var(0);
    // Under [n, y].
    let first = fx.var(0);
    let second = fx.var(0);
    let second = fx.here(second);
    let rest = fx.b.tuple(pair, &[first, second]);
    let written = if broken { Written::Once } else { Written::None };
    let body = fx.binding("y", written, u64, value, rest);
    let f = function(&mut fx, "f", &[n], pair, body, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_binding_written_once_and_used_twice_is_refused() {
    binding_twice(true).refused(Why::Marks);
}

#[test]
fn a_copyable_binding_used_twice_passes() {
    binding_twice(false).accepted();
}

/// `function (t: Token) -> u64 { y: Token = t; 0 }` against `function (t:
/// Token) -> Token { y: Token = t; y }`: an owned binding that nothing uses
/// is refused at the binding (`lang.md` 1.2).
fn binding_unused(broken: bool) -> Case {
    let mut fx = Fx::new();
    let token = fx.b.global(fx.token);
    let t = fx.many("t", token);
    let u64 = fx.u64_ty();
    let value = fx.var(0);
    let rest = if broken { fx.u64_lit(0) } else { fx.var(0) };
    let result = if broken { u64 } else { token };
    let token_ty = fx.b.global(fx.token);
    let body = fx.binding("y", Written::None, token_ty, value, rest);
    let body = fx.here(body);
    let f = function(&mut fx, "f", &[t], result, body, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn an_owned_binding_nothing_uses_is_refused() {
    binding_unused(true).refused(Why::Marks);
}

#[test]
fn an_owned_binding_used_once_passes() {
    binding_unused(false).accepted();
}

// ---- a loop state of class `1` is passed on once ------------------------------

/// `g: u64 = loop l(a: 1 u64 = 0, b: u64 = 0) unbounded { l(a, a); };`
/// against `a: u64`.
fn state_twice(broken: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let mark = if broken { Mark::One } else { Mark::Many };
    let a = fx.marked(mark, "a", u64);
    let b = fx.many("b", u64);
    // Under [a, b, l].
    let itself = fx.var(0);
    let first = fx.var(2);
    let second = fx.var(2);
    let second = fx.here(second);
    let body = fx.b.app(itself, &[first, second]);
    let fix = fx.loop_fix("l", &[a, b], u64, body, Unfold::Opaque);
    let zero = fx.u64_lit(0);
    let value = fx.b.app(fix, &[zero, zero]);
    let g = fx.define("g", u64, value, false);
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

/// `Choice = type { left(a: u64); right(b: u64); };` and `function (c: 0
/// Choice) -> u64 { match c { left(a) => 0, right(b) => 0 } }`, against `c:
/// Choice`. Two constructors with fields are told apart by a tag, and an
/// erased value has none.
fn erased_match(broken: bool) -> Case {
    let mut fx = Fx::new();
    let choice = fx.b.declare_type("Choice", &[], &[]);
    let u64 = fx.u64_ty();
    let a = fx.many("a", u64);
    let left = fx.b.declare_ctor(choice, "left", &[a], &[]);
    let b = fx.many("b", u64);
    let right = fx.b.declare_ctor(choice, "right", &[b], &[]);
    let choice_ty = fx.b.type_con(choice);
    let mark = if broken { Mark::Erased } else { Mark::Many };
    let c = fx.marked(mark, "c", choice_ty);
    let left_body = fx.u64_lit(0);
    let right_body = fx.u64_lit(0);
    let scrutinee = fx.var(0);
    let motive = fx.u64_ty();
    let body = fx.b.match_on(
        scrutinee,
        choice,
        motive,
        &[(left, left_body), (right, right_body)],
    );
    let body = fx.with_eq(body, choice_ty);
    let body = fx.here(body);
    let f = function(&mut fx, "f", &[c], u64, body, false);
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

/// `function (n: Nat) -> u64 { match n { zero => 0, succ(p) => 0 } }`: a
/// `Nat` is of class `0` with nothing written (`lang.md` 4.3), so a runtime
/// match on it is one on an erased value; against `n: u64` read by `Bool`.
#[test]
fn a_runtime_match_on_a_value_of_a_type_of_class_zero_is_refused() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let zero_body = fx.u64_lit(0);
    let succ_body = fx.u64_lit(0);
    let scrutinee = fx.var(0);
    let motive = fx.u64_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let body = fx.with_eq(body, nat);
    let body = fx.here(body);
    let u64 = fx.u64_ty();
    let f = function(&mut fx, "f", &[n], u64, body, false);
    let info = fx.info();
    fx.case(info, f).refused(Why::ErasedMatch);
}

// ---- an erased definition is mentioned in erased positions only --------------

/// `lemma = 0 function (x: u64) -> u64 { x };` and `user = function (y: u64)
/// -> u64 { lemma(y) }`, against `lemma` written `function`. A `0 function`
/// is erased whatever the table says (`lang.md` 2.5).
fn erased_global(broken: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.many("x", u64);
    let class = if broken {
        PiClass::Zero
    } else {
        PiClass::Computed
    };
    let lemma_ty = fx.b.pi_of(&[x], u64, class);
    let body = fx.var(0);
    let lemma_value = fx.b.lam(&[x], body);
    let lemma = fx.define_as("lemma", lemma_ty, lemma_value, false);
    let y = fx.many("y", u64);
    let head = fx.b.global(lemma);
    let head = fx.here(head);
    let arg = fx.var(0);
    let call = fx.b.app(head, &[arg]);
    let user = function(&mut fx, "user", &[y], u64, call, false);
    let info = fx.info();
    fx.case(info, user)
}

#[test]
fn a_zero_function_called_at_runtime_is_refused() {
    erased_global(true).refused(Why::ErasedUse);
}

#[test]
fn a_runtime_function_called_at_runtime_passes() {
    erased_global(false).accepted();
}

/// `pick = function (T: Type, x: T) -> T { x };`, whose result is of a class
/// not known, erased by the table, and `user = function (y: u64) -> u64 {
/// pick(u64, y) }`, against `pick` running. The table decides such a
/// definition (`lang.md` 1.2).
fn table_decides(broken: bool) -> Case {
    let mut fx = Fx::new();
    let sort = fx.sort();
    let t = fx.erased("T", sort);
    let t_in_x = fx.var(0);
    let x = fx.many("x", t_in_x);
    let result = fx.var(1);
    let body = fx.var(0);
    let pick_ty = fx.b.pi(&[t, x], result);
    let pick_value = fx.b.lam(&[t, x], body);
    let pick = fx.define_as("pick", pick_ty, pick_value, broken);
    let u64 = fx.u64_ty();
    let y = fx.many("y", u64);
    let head = fx.b.global(pick);
    let head = fx.here(head);
    let u64_arg = fx.u64_ty();
    let arg = fx.var(0);
    let call = fx.b.app(head, &[u64_arg, arg]);
    let user = function(&mut fx, "user", &[y], u64, call, false);
    let info = fx.info();
    fx.case(info, user)
}

#[test]
fn a_definition_the_table_calls_erased_called_at_runtime_is_refused() {
    table_decides(true).refused(Why::ErasedUse);
}

#[test]
fn a_definition_of_a_result_not_known_that_runs_passes() {
    table_decides(false).accepted();
}

// ---- the table follows the class of the type ---------------------------------

/// `f = function (x: u64) -> u64 { x; };` with the table saying `f` is
/// erased, against the table saying it runs. Its result is of class `*`, so
/// it runs (`lang.md` 1.2).
fn erased_runtime(broken: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.many("x", u64);
    let ty = fx.b.pi(&[x], u64);
    let body = fx.var(0);
    let value = fx.b.lam(&[x], body);
    let value = fx.here(value);
    let f = fx.define("f", ty, value, broken);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_definition_that_runs_said_to_be_erased_is_refused() {
    erased_runtime(true).refused(Why::Erased);
}

#[test]
fn a_definition_that_runs_said_to_run_passes() {
    erased_runtime(false).accepted();
}

// ---- a `0 function` declaration runs only when nothing it takes has a size ----

/// `extern open: 0 function (h: Token, n: u64) -> Token;` and `user =
/// function (h: Token, n: u64) -> Token { open(h, n) }`, against `open`
/// taking no `n`: a call of a `0 function` is nothing, so none of its
/// runtime binders and not its result may have a size (`lang.md` 2.2).
fn declared_call(broken: bool) -> Case {
    let mut fx = Fx::new();
    let token = fx.b.global(fx.token);
    let u64 = fx.u64_ty();
    let h = fx.many("h", token);
    let n = fx.many("n", u64);
    let params: Vec<Binder> = if broken { vec![h, n] } else { vec![h] };
    let open_ty = fx.b.pi_of(&params, token, PiClass::Zero);
    let open = fx.declare("open", open_ty, None, GlobalKind::Extern, false);
    let head = fx.b.global(open);
    let head = fx.here(head);
    let args: Vec<TermId> = if broken {
        let h = fx.var(1);
        let n = fx.var(0);
        vec![h, n]
    } else {
        let h = fx.var(0);
        vec![h]
    };
    let call = fx.b.app(head, &args);
    let user_params: Vec<Binder> = if broken { vec![h, n] } else { vec![h] };
    let user = function(&mut fx, "user", &user_params, token, call, false);
    let info = fx.info();
    fx.case(info, user)
}

#[test]
fn a_zero_function_whose_call_has_a_sized_binder_is_refused_at_runtime() {
    declared_call(true).refused(Why::ErasedUse);
}

#[test]
fn a_zero_function_over_tokens_alone_is_called_at_runtime() {
    declared_call(false).accepted();
}

/// `extern ghost: 0 function (u: u64) -> u64;` and `alias: 0 function (u:
/// u64) -> u64 = ghost;` with the table saying `alias` runs, against the
/// table saying it is erased. A `0 function` has no address, so it is no
/// value at runtime (`lang.md` 2.2), and a definition of that type is erased
/// whatever the table says (1.2): the table is refused first.
fn declared_value(broken: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let u = fx.many("u", u64);
    let ghost_ty = fx.b.pi_of(&[u], u64, PiClass::Zero);
    let ghost = fx.declare("ghost", ghost_ty, None, GlobalKind::Extern, false);
    let value = fx.b.global(ghost);
    let value = fx.here(value);
    let alias = fx.define_as("alias", ghost_ty, value, !broken);
    let info = fx.info();
    fx.case(info, alias)
}

#[test]
fn a_zero_function_as_a_value_at_runtime_is_refused() {
    declared_value(true).refused(Why::Erased);
}

#[test]
fn a_zero_function_as_a_value_in_an_erased_definition_passes() {
    declared_value(false).accepted();
}

// ---- a path that ends in a match with no branch excuses what it leaves -------

/// `function (x: 1 u64, e: 0 Empty, c: Bool) -> u64 { match c { yes => x,
/// no => match e { } } }`, which leaves `x` unused on a path that never
/// returns (`lang.md` 2.6), against `no => 0`, which returns and leaves `x`
/// behind.
fn excused(broken: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.one("x", u64);
    let empty_ty = fx.b.type_con(fx.empty);
    let e = fx.erased("e", empty_ty);
    let bool_ty = fx.b.type_con(fx.boolean);
    let c = fx.many("c", bool_ty);
    // Under [x, e, c].
    let yes_body = fx.var(2);
    let no_body = if broken {
        fx.u64_lit(0)
    } else {
        let absurd = fx.var(1);
        let motive = fx.u64_ty();
        fx.b.match_full(absurd, Some(fx.empty), "absurd", motive, &[], None)
    };
    let no_body = fx.here(no_body);
    let scrutinee = fx.var(0);
    let motive = fx.u64_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.boolean,
        motive,
        &[(fx.yes, yes_body), (fx.no, no_body)],
    );
    let body = fx.with_eq(body, bool_ty);
    let f = function(&mut fx, "f", &[x, e, c], u64, body, false);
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

/// `Seal = 1 type { seal; };` and `function (s: Seal) -> u64 { match s {
/// seal => 0 } }` against `function (s: Seal) -> u64 { 0 }`. `seal` has no
/// field, so the match looks at nothing at runtime, and it still consumes
/// `s` (`lang.md` 2.6).
fn taken_apart(broken: bool) -> Case {
    let mut fx = Fx::new();
    let seal_type = fx.b.declare_type_of("Seal", &[], &[], Some(Class::One));
    let seal = fx.b.declare_ctor(seal_type, "seal", &[], &[]);
    let seal_ty = fx.b.type_con(seal_type);
    let s = fx.many("s", seal_ty);
    let u64 = fx.u64_ty();
    let zero = fx.u64_lit(0);
    let body = if broken {
        zero
    } else {
        let scrutinee = fx.var(0);
        let motive = fx.u64_ty();
        let body = fx.b.match_on(scrutinee, seal_type, motive, &[(seal, zero)]);
        fx.with_eq(body, seal_ty)
    };
    let ty = fx.b.pi(&[s], u64);
    let value = fx.b.lam(&[s], body);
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

// ---- a function captures nothing that runs (`lang.md` 2.5) ---------------------

/// `function (x: u64) -> u64 { apply(function (u) { x }, x) }` against
/// `function (u) { u }`: a lambda is a code address, so a runtime variable
/// from outside it is refused.
fn lambda_capture(broken: bool) -> Case {
    let mut fx = Fx::new();
    let apply = apply(&mut fx);
    let u64 = fx.u64_ty();
    let x = fx.many("x", u64);
    let u = fx.many("u", u64);
    // Under [x, u].
    let inner = if broken { fx.var(1) } else { fx.var(0) };
    let inner = fx.here(inner);
    let lambda = fx.b.lam(&[u], inner);
    let head = fx.b.global(apply);
    let outer = fx.var(0);
    let body = fx.b.app(head, &[lambda, outer]);
    let f = function(&mut fx, "f", &[x], u64, body, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_lambda_that_mentions_a_runtime_variable_from_outside_is_refused() {
    lambda_capture(true).refused(Why::Capture);
}

#[test]
fn a_lambda_that_uses_its_own_parameter_passes() {
    lambda_capture(false).accepted();
}

/// `function (x: u64) -> u64 { function h(u: u64) -> u64 { x }(x) }`
/// against `{ u }`: a local function captures nothing either.
fn local_function_capture(broken: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.many("x", u64);
    let u = fx.many("u", u64);
    // Under [x, u, h].
    let inner = if broken { fx.var(2) } else { fx.var(1) };
    let inner = fx.here(inner);
    let fix = fx.b.fix("h", &[u], u64, inner, Unfold::Transparent);
    let outer = fx.var(0);
    let body = fx.b.app(fix, &[outer]);
    let f = function(&mut fx, "f", &[x], u64, body, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_local_function_that_mentions_a_runtime_variable_from_outside_is_refused() {
    local_function_capture(true).refused(Why::Capture);
}

#[test]
fn a_local_function_that_uses_its_own_parameter_passes() {
    local_function_capture(false).accepted();
}

// ---- what is written about a class fits the type -----------------------------

/// `function (x: 1 Token) -> Token { x }` against `function (x: 1 u64) ->
/// u64 { x }`: `1` before a type of class `1` says what the type says
/// (`lang.md` 1.2).
fn once_on(broken: bool) -> Case {
    let mut fx = Fx::new();
    let ty = if broken {
        fx.b.global(fx.token)
    } else {
        fx.u64_ty()
    };
    let ty = fx.here(ty);
    let x = fx.one("x", ty);
    let result = if broken {
        fx.b.global(fx.token)
    } else {
        fx.u64_ty()
    };
    let body = fx.var(0);
    let f = function(&mut fx, "f", &[x], result, body, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn once_written_before_an_owned_type_is_refused() {
    once_on(true).refused(Why::Class);
}

#[test]
fn once_written_before_a_copyable_type_passes() {
    once_on(false).accepted();
}

/// `Box = type (T: * Type) { box(v: T) };` and `function (b: Box(Token)) ->
/// u64 { 0 }` against `Box(u64)`: a type given for `* Type` is of class `*`
/// (`lang.md` 1.3, rule 2).
fn sort_fits(broken: bool) -> Case {
    let mut fx = Fx::new();
    let sort = fx.b.sort_of(SortClass::Many);
    let t = fx.erased("T", sort);
    let boxed = fx.b.declare_type("Box", &[t], &[]);
    let t_in_v = fx.var(0);
    let v = fx.many("v", t_in_v);
    let _ = fx.b.declare_ctor(boxed, "box", &[v], &[]);
    let arg = if broken {
        fx.b.global(fx.token)
    } else {
        fx.u64_ty()
    };
    let arg = fx.here(arg);
    let box_ty = fx.type_app(boxed, &[arg]);
    let b = fx.many("b", box_ty);
    let u64 = fx.u64_ty();
    let zero = fx.u64_lit(0);
    let f = function(&mut fx, "f", &[b], u64, zero, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn an_owned_type_given_for_a_copyable_sort_is_refused() {
    sort_fits(true).refused(Why::Class);
}

#[test]
fn a_copyable_type_given_for_a_copyable_sort_passes() {
    sort_fits(false).accepted();
}

/// `Holder = * type { hold(t: Token) };` against `hold(n: u64)`, and a
/// function of a `Holder`: `* type` over an owned field is refused at the
/// field (`lang.md` 2.4).
fn copyable_type(broken: bool) -> Case {
    let mut fx = Fx::new();
    let holder = fx.b.declare_type_of("Holder", &[], &[], Some(Class::Many));
    let field_ty = if broken {
        fx.b.global(fx.token)
    } else {
        fx.u64_ty()
    };
    let field_ty = fx.here(field_ty);
    let field = fx.many("t", field_ty);
    let _ = fx.b.declare_ctor(holder, "hold", &[field], &[]);
    let holder_ty = fx.b.type_con(holder);
    let h = fx.many("h", holder_ty);
    let u64 = fx.u64_ty();
    let zero = fx.u64_lit(0);
    let f = function(&mut fx, "f", &[h], u64, zero, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_copyable_type_over_an_owned_field_is_refused() {
    copyable_type(true).refused(Why::Class);
}

#[test]
fn a_copyable_type_over_copyable_fields_passes() {
    copyable_type(false).accepted();
}

/// `function (g: <class> function (u: u64) -> u64) -> u64 { 0 }` with the
/// class that says the function type runs because it writes, against the
/// class its result gives: a function type runs so only with a `mut`
/// parameter (`lang.md` 2.5), and none of these binders is one.
fn runs_without_mut(broken: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let u = fx.many("u", u64);
    let class = if broken {
        PiClass::Runs
    } else {
        PiClass::Computed
    };
    let g_ty = fx.b.pi_of(&[u], u64, class);
    let g_ty = fx.here(g_ty);
    let g = fx.many("g", g_ty);
    let zero = fx.u64_lit(0);
    let f = function(&mut fx, "f", &[g], u64, zero, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_function_type_said_to_run_with_no_mut_parameter_is_refused() {
    runs_without_mut(true).refused(Why::Class);
}

#[test]
fn a_function_type_of_the_class_its_result_gives_passes() {
    runs_without_mut(false).accepted();
}
