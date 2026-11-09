//! Uses by class (`lang.md` 1.1 to 1.3, 2.2, 2.4 to 2.6): the uses of every
//! binder fit the class of its type, what is erased is used in erased
//! positions only, a runtime `match` looks only at what exists at runtime, a
//! function captures nothing that runs, and what is written about a class
//! fits the type it stands on. The runtime data of every test is `u64`. The
//! tests of tokens, at the end, stand on the fixture of the four classes.

use lus_kernel::Why;
use lus_term::check::Kind;
use lus_term::ids::{Class, GlobalId, Mark, TermId};
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, FixKind, PiClass, SortClass, Term, Unfold, Written};

use crate::fixture::{Case, Fx};
use crate::tokens::Tk;

/// `tuple (a: linear u64, b: linear u64)`: each field counts the value put in it once.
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

// ---- a `linear` binder is used once on one path -----------------------------------

/// `function (x: linear u64) -> tuple (a: linear u64, b: linear u64) { (x, x); }` against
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
    fx.action(f);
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

// ---- a `linear` binder is used on every path --------------------------------------

/// `function (x: linear u64, c: Bool) -> u64 { match c { yes => x, no => 0 } }`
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
    fx.action(f);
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

// ---- a `ghost` binder is not used at runtime -------------------------------------

/// `function (x: ghost u64) -> u64 { x; }` against `x: u64`. The definition runs,
/// so its body is counted at runtime. A `ghost` binder used at runtime is a use
/// that does not fit its class (`lang.md` 1.1), so it is `Why::Marks`;
/// `Why::ErasedUse` is for an erased definition or a `ghost function`.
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

// ---- a binding of class `linear` is used once -------------------------------------

/// `function (n: u64) -> tuple (a: linear u64, b: linear u64) { y: linear u64 = n; (y, y);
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
    fx.action(f);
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
    fx.action(f);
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

// ---- a loop state of class `linear` is passed on once ------------------------------

/// `g: u64 = loop l(a: linear u64 = 0, b: u64 = 0) unbounded { l(a, a); };`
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
    // A loop that takes a value used once is an action, and so is what runs
    // it (rule 6 of `lang.md` 1.3, 2.14).
    if broken {
        fx.action(g);
    }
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

/// `function (n: Natural) -> u64 { match n { zero => 0, successor(p) => 0 } }`: a
/// `Natural` is of class `ghost` with nothing written (`lang.md` 4.3), so a runtime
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

/// `lemma = ghost function (x: u64) -> u64 { x };` and `user = function (y: u64)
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
/// erased, against the table saying it runs. Its result is of class `free`, so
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

// ---- a `ghost function` declaration is not called at runtime -----------------------

/// `external open: ghost function (h: ghost Token, n: u64) -> Token;` and `user =
/// function (h: ghost Token, n: u64) -> Token { open(h, n) }`, and the same with
/// `open` taking no `n`: an erased function is mentioned in erased
/// positions only, whatever it takes (`lang.md` 1.2).
fn declared_call(sized: bool) -> Case {
    let mut fx = Fx::new();
    let token = fx.b.global(fx.token);
    let u64 = fx.u64_ty();
    let h = fx.erased("h", token);
    let n = fx.many("n", u64);
    let params: Vec<Binder> = if sized { vec![h, n] } else { vec![h] };
    let open_ty = fx.b.pi_of(&params, token, PiClass::Zero);
    let open = fx.declare("open", open_ty, None, GlobalKind::Extern, false);
    let head = fx.b.global(open);
    let head = fx.here(head);
    let args: Vec<TermId> = if sized {
        let h = fx.var(1);
        let n = fx.var(0);
        vec![h, n]
    } else {
        let h = fx.var(0);
        vec![h]
    };
    let call = fx.b.app(head, &args);
    let user = function(&mut fx, "user", &params, token, call, false);
    fx.action(user);
    let info = fx.info();
    fx.case(info, user)
}

#[test]
fn a_zero_function_whose_call_has_a_sized_binder_is_refused_at_runtime() {
    declared_call(true).refused(Why::ErasedUse);
}

#[test]
fn a_zero_function_over_tokens_alone_is_refused_at_runtime() {
    declared_call(false).refused(Why::ErasedUse);
}

/// `external ghost: ghost function (u: u64) -> u64;` and `alias: ghost function (u:
/// u64) -> u64 = ghost;` with the table saying `alias` runs, against the
/// table saying it is erased. A `ghost function` has no address, so it is no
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

/// `function (x: linear u64, e: ghost Empty, c: Bool) -> u64 { match c { yes => x,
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
    fx.action(f);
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

/// `Seal = linear type { seal; };` and `function (s: Seal) -> u64 { match s {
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
    fx.action(f);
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

/// `function (x: 1 <type>) -> <type> { x }`. `linear` is written on a type of
/// class `free`, and a mark on a type of a class not known is read at each
/// instance, where the type may be of class `linear` too: `x: linear Token` is what
/// `x: linear T` gives at `T = Token`. A type that is not in the program cannot
/// have the mark (`lang.md` 1.2).
fn once_on(ty: fn(&mut Fx) -> TermId) -> Case {
    let mut fx = Fx::new();
    let written = ty(&mut fx);
    let written = fx.here(written);
    let x = fx.one("x", written);
    let result = ty(&mut fx);
    let body = fx.var(0);
    let f = function(&mut fx, "f", &[x], result, body, false);
    fx.action(f);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn once_written_before_a_type_that_is_not_in_the_program_is_refused() {
    once_on(|fx| fx.nat_ty()).refused(Why::Class);
}

#[test]
fn once_written_before_an_owned_type_passes() {
    once_on(|fx| fx.b.global(fx.token)).accepted();
}

#[test]
fn once_written_before_a_copyable_type_passes() {
    once_on(|fx| fx.u64_ty()).accepted();
}

/// `Box = type (T: free Type) { box(v: T) };` and `function (b: Box(Token)) ->
/// u64 { 0 }` against `Box(u64)`: a type given for `* Type` is of class `free`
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

/// `Holder = free type { hold(t: Token) };` against `hold(n: u64)`, and a
/// function of a `Holder`: `free type` over an owned field is refused at the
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

// ---- a token is held `tracked` (`lang.md` 1.1, 1.2) ---------------------------------

/// `f = function (heap: <0> Heap) -> u64 { spend(heap) }`: a binder that only
/// mentions a token cannot spend it.
fn mentioned_token(broken: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = if broken {
        tk.ghost("heap", heap_ty)
    } else {
        tk.plain("heap", heap_ty)
    };
    let token = tk.var(0);
    let token = tk.here(token);
    let body = tk.call(tk.t.spend, &[token]);
    let f = tk.function("f", &[heap], u64, body, Kind::Runs);
    tk.action(f);
    (tk, f)
}

#[test]
fn a_token_marked_zero_and_used_is_refused() {
    let (tk, f) = mentioned_token(true);
    tk.refused(f, Why::Marks);
}

#[test]
fn a_token_with_nothing_written_and_used_passes() {
    mentioned_token(false).0.accepted();
}

/// `f = function (xs: <tracked> List(Heap)) -> Heap { merge(xs, fresh()) }`:
/// with the mark taken away the binder is held as its type says, and `List`
/// is a `ghost type`, so the tokens of the list are only mentioned.
fn list_of_tokens(broken: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let heap_ty = tk.t.heap_ty;
    let heaps = tk.t.list_of(heap_ty);
    let xs = if broken {
        tk.plain("xs", heaps)
    } else {
        tk.tracked("xs", heaps)
    };
    let list = tk.var(0);
    let list = tk.here(list);
    let spare = tk.call(tk.fresh, &[]);
    let body = tk.call(tk.merge, &[list, spare]);
    let f = tk.function("f", &[xs], heap_ty, body, Kind::Runs);
    tk.action(f);
    (tk, f)
}

#[test]
fn a_tracked_binder_with_its_mark_taken_away_is_refused() {
    let (tk, f) = list_of_tokens(true);
    tk.refused(f, Why::Marks);
}

#[test]
fn a_tracked_binder_of_a_list_of_tokens_passes() {
    list_of_tokens(false).0.accepted();
}

/// `pass = function (T: <sort> Type, x: T) -> T { x };` and `f = function
/// (heap: Heap) -> Heap { pass(Heap, heap) }`: no mark makes a token `free`, so
/// the only way to hold one at `free` is to give its type for `free Type`, and
/// that is refused at the call.
fn token_for_a_sort(sort: SortClass) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let heap_ty = tk.t.heap_ty;
    let sort = tk.t.b.sort_of(sort);
    let ty = tk.ghost("T", sort);
    let ty_in_x = tk.var(0);
    let x = tk.plain("x", ty_in_x);
    let result = tk.var(1);
    let body = tk.var(0);
    let pass = tk.function("pass", &[ty, x], result, body, Kind::Runs);
    let heap = tk.plain("heap", heap_ty);
    let given = tk.here(heap_ty);
    let token = tk.var(0);
    let body = tk.call(pass, &[given, token]);
    let f = tk.function("f", &[heap], heap_ty, body, Kind::Runs);
    tk.action(f);
    (tk, f)
}

#[test]
fn a_token_made_copyable_is_refused() {
    let (tk, f) = token_for_a_sort(SortClass::Many);
    tk.refused(f, Why::Class);
}

#[test]
fn a_token_given_for_any_type_passes() {
    token_for_a_sort(SortClass::Any).0.accepted();
}

/// The sorts and the types of each class (rule 2 of `lang.md` 1.3): `free Type`
/// holds the types of class `free`, `linear Type` those in the program, `tracked
/// Type` those that are not, `0 Type` those of class `ghost`, and `Type` every
/// type. `Option(Heap)` is of class `linear`: it is used once and needs a tag.
#[test]
fn a_marked_sort_holds_the_types_of_its_classes() {
    #[derive(Clone, Copy, Debug)]
    enum Given {
        Word,
        Thread,
        Heap,
        Fact,
        Holds,
        Entry,
        OptionOfHeap,
    }
    let all = [
        Given::Word,
        Given::Thread,
        Given::Heap,
        Given::Fact,
        Given::Holds,
        Given::Entry,
        Given::OptionOfHeap,
    ];
    // Each sort with the classes it holds, as `free`, `linear`, `tracked`, `ghost`.
    let sorts = [
        (SortClass::Many, [true, false, false, false]),
        (SortClass::One, [true, true, false, false]),
        (SortClass::Tracked, [false, false, true, true]),
        (SortClass::Zero, [false, false, false, true]),
        (SortClass::Any, [true, true, true, true]),
    ];
    for (sort, holds) in sorts {
        for given in all {
            let mut tk = Tk::new();
            // extern seal: function (P: <sort> Type) -> Fact;
            let sort_term = tk.t.b.sort_of(sort);
            let p = tk.ghost("P", sort_term);
            let fact = tk.t.fact_ty;
            let seal_ty = tk.t.b.pi(&[p], fact);
            let seal = tk.t.b.declare("seal", seal_ty);
            let (ty, class) = match given {
                Given::Word => (tk.t.u64_ty, 0),
                Given::Thread => (tk.t.thread_ty, 1),
                Given::Heap => (tk.t.heap_ty, 2),
                Given::Fact => (tk.t.fact_ty, 3),
                Given::Holds => (tk.t.holds_ty, 2),
                Given::Entry => (tk.t.entry_ty, 1),
                Given::OptionOfHeap => {
                    let heap = tk.t.heap_ty;
                    (tk.t.option_of(heap), 1)
                }
            };
            let ty = tk.here(ty);
            let body = tk.call(seal, &[ty]);
            let sealed = tk.define("sealed", fact, body, Kind::Erased);
            if holds[class] {
                tk.accepted();
            } else {
                assert_eq!(
                    tk.run().err().map(|refusals| {
                        refusals
                            .iter()
                            .map(|refusal| (refusal.global, refusal.origin, refusal.why))
                            .collect::<Vec<_>>()
                    }),
                    Some(vec![(sealed, crate::tokens::HERE, Why::Class)]),
                    "{given:?} for {sort:?}"
                );
            }
        }
    }
}

/// `pick = function (b: Bool) -> <sort> Type { match b { Yes => <yes>, No =>
/// <no> } };`: where a sort with a class is expected, each branch of a
/// `match` is checked against that sort (rule 2 of `lang.md` 1.3). The `No`
/// branch stands at `HERE`.
fn former_by_cases(sort: SortClass, yes: TermId, no: TermId) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let bool_ty = tk.bool_ty();
    let b = tk.plain("b", bool_ty);
    let sort = tk.t.b.sort_of(sort);
    let scrutinee = tk.var(0);
    let motive = tk.t.b.sort();
    let no = tk.here(no);
    let body = tk.by_cases(scrutinee, motive, yes, no);
    let pick = tk.function("pick", &[b], sort, body, Kind::Erased);
    (tk, pick)
}

#[test]
fn a_former_by_cases_gives_a_type_of_its_sort_in_each_branch() {
    let t = Tk::new().t;
    // A token and a fact differ in class, and both are out of the program.
    former_by_cases(SortClass::Tracked, t.heap_ty, t.fact_ty)
        .0
        .accepted();
    former_by_cases(SortClass::Many, t.u64_ty, t.u64_ty)
        .0
        .accepted();
    former_by_cases(SortClass::One, t.u64_ty, t.thread_ty)
        .0
        .accepted();
    former_by_cases(SortClass::Any, t.u64_ty, t.heap_ty)
        .0
        .accepted();
}

#[test]
fn a_branch_of_a_former_that_is_not_of_its_sort_is_refused() {
    let t = Tk::new().t;
    for (sort, yes, no) in [
        (SortClass::Tracked, t.heap_ty, t.u64_ty),
        (SortClass::Tracked, t.fact_ty, t.entry_ty),
        (SortClass::Many, t.u64_ty, t.thread_ty),
        (SortClass::One, t.u64_ty, t.heap_ty),
        (SortClass::Zero, t.fact_ty, t.heap_ty),
    ] {
        let (tk, pick) = former_by_cases(sort, yes, no);
        tk.refused(pick, Why::Class);
    }
}

/// `pick = function (b: Bool) -> <sort> Type { match b { Yes => u64, No => u64
/// } };` and `drop = function (b: Bool, x: pick(b)) -> u64 { 0 };`: the call
/// `pick(b)` does not reduce, and has the class of the sort `pick` declares
/// (rule 2 of `lang.md` 1.3). `x` is used by nothing.
fn unused_of_a_call_that_waits(sort: SortClass) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let bool_ty = tk.bool_ty();
    let b = tk.plain("b", bool_ty);
    let sort = tk.t.b.sort_of(sort);
    let scrutinee = tk.var(0);
    let motive = tk.t.b.sort();
    let body = tk.by_cases(scrutinee, motive, u64, u64);
    let pick = tk.function("pick", &[b], sort, body, Kind::Erased);
    let chosen = tk.var(0);
    let held = tk.call(pick, &[chosen]);
    let x = tk.plain("x", held);
    let body = tk.lit(0);
    let drop = tk.function("drop", &[b, x], u64, body, Kind::Runs);
    (tk, drop)
}

#[test]
fn a_value_of_a_call_that_waits_is_held_at_the_class_of_the_sort_declared() {
    // `-> free Type`: a copyable value, which nothing has to use.
    unused_of_a_call_that_waits(SortClass::Many).0.accepted();
    // `-> Type`: not known, so it counts as `linear`, and is left unused.
    let (tk, drop) = unused_of_a_call_that_waits(SortClass::Any);
    tk.refused_for(drop, Why::Marks);
    let (tk, drop) = unused_of_a_call_that_waits(SortClass::One);
    tk.refused_for(drop, Why::Marks);
}

/// `drop = function (b: Bool, x: match b { Yes => u64, No => <no> }) -> u64 {
/// 0 };`: the `match` does not reduce, and has the class its branches share;
/// where they differ it counts as `linear` (rule 2 of `lang.md` 1.3).
fn unused_of_a_match_that_waits(no: TermId) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let bool_ty = tk.bool_ty();
    let b = tk.plain("b", bool_ty);
    let scrutinee = tk.var(0);
    let motive = tk.t.b.sort();
    let held = tk.by_cases(scrutinee, motive, u64, no);
    let x = tk.plain("x", held);
    let body = tk.lit(0);
    let drop = tk.function("drop", &[b, x], u64, body, Kind::Runs);
    (tk, drop)
}

#[test]
fn a_value_of_a_match_that_waits_is_held_at_the_class_its_branches_share() {
    let t = Tk::new().t;
    unused_of_a_match_that_waits(t.u64_ty).0.accepted();
    // `u64` and `Thread` differ.
    let (tk, drop) = unused_of_a_match_that_waits(t.thread_ty);
    tk.refused_for(drop, Why::Marks);
    // `u64` and `Fact` differ too: neither has to be used, and the `match`
    // still counts as `linear`.
    let (tk, drop) = unused_of_a_match_that_waits(t.fact_ty);
    tk.refused_for(drop, Why::Marks);
}

/// `Family = type { Family(State: <sort> Type) };` and `drop = function (A: 0
/// Family, s: A.State) -> u64 { 0 };`: the projection does not reduce, and
/// has the class the sort of the field says (rule 2 of `lang.md` 1.3, 4.7).
fn unused_of_a_projection(sort: SortClass) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let sort = tk.t.b.sort_of(sort);
    let state = tk.plain("State", sort);
    let family = tk.t.b.declare_type("Family", &[], &[]);
    let _ = tk.t.b.declare_ctor(family, "Family", &[state], &[]);
    let family_ty = tk.t.b.type_con(family);
    let a = tk.ghost("A", family_ty);
    let instance = tk.var(0);
    let held = tk.t.b.proj(instance, 0, "State");
    let s = tk.plain("s", held);
    let body = tk.lit(0);
    let drop = tk.function("drop", &[a, s], u64, body, Kind::Runs);
    (tk, drop)
}

#[test]
fn a_value_of_a_projection_to_a_marked_sort_is_held_at_the_class_of_the_sort() {
    unused_of_a_projection(SortClass::Many).0.accepted();
    unused_of_a_projection(SortClass::Zero).0.accepted();
    // `State: tracked Type` counts as `tracked`: a token left unused. A
    // binder that counts as `tracked` is read as one used once where a
    // binder makes an action, so `drop` is one (`lang.md` 1.3, rule 6).
    let (mut tk, drop) = unused_of_a_projection(SortClass::Tracked);
    tk.action(drop);
    tk.refused_for(drop, Why::Marks);
    let (tk, drop) = unused_of_a_projection(SortClass::Any);
    tk.refused_for(drop, Why::Marks);
}

/// `pick = function (a: Bool, b: Bool) -> tracked Type { match a { Yes =>
/// Heap, No => match b { Yes => Fact, No => <inner> } } };`: a branch that
/// is a `match` is checked the same way, branch by branch.
fn former_by_nested_cases(inner: TermId) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, fact_ty) = (tk.t.heap_ty, tk.t.fact_ty);
    let bool_ty = tk.bool_ty();
    let a = tk.plain("a", bool_ty);
    let b = tk.plain("b", bool_ty);
    let sort = tk.t.b.sort_of(SortClass::Tracked);
    // The inner `match` stands under the hypothesis of the `No` branch.
    let scrutinee = tk.var(1);
    let motive = tk.t.b.sort();
    let inner = tk.here(inner);
    let on_no = tk.by_cases(scrutinee, motive, fact_ty, inner);
    let scrutinee = tk.var(1);
    let motive = tk.t.b.sort();
    let body = tk.by_cases(scrutinee, motive, heap_ty, on_no);
    let pick = tk.function("pick", &[a, b], sort, body, Kind::Erased);
    (tk, pick)
}

#[test]
fn a_branch_that_is_a_match_is_checked_branch_by_branch() {
    let t = Tk::new().t;
    former_by_nested_cases(t.heap_ty).0.accepted();
    let (tk, pick) = former_by_nested_cases(t.u64_ty);
    tk.refused(pick, Why::Class);
}

/// `pick = function (b: Bool) -> tracked Type { c: Bool = b; match c { Yes =>
/// Heap, No => <no> } };`: a block gives what its last expression gives, so
/// the `match` after the binding is the one the sort asks, and each branch
/// of it is checked against the sort (rule 2 of `lang.md` 1.3, 2.7). A
/// `match` on a call has this shape: the call is bound in front of it.
fn former_by_cases_after_a_binding(no: TermId) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let heap_ty = tk.t.heap_ty;
    let bool_ty = tk.bool_ty();
    let b = tk.plain("b", bool_ty);
    let sort = tk.t.b.sort_of(SortClass::Tracked);
    // Under `b` and `c`.
    let scrutinee = tk.var(0);
    let motive = tk.t.b.sort();
    let no = tk.here(no);
    let matched = tk.by_cases(scrutinee, motive, heap_ty, no);
    let value = tk.var(0);
    let bool_ty = tk.bool_ty();
    let body = tk.binding(Written::None, "c", bool_ty, value, matched);
    let pick = tk.function("pick", &[b], sort, body, Kind::Erased);
    (tk, pick)
}

#[test]
fn a_match_after_a_binding_is_checked_branch_by_branch() {
    let t = Tk::new().t;
    // A token and a fact differ in class, and both are out of the program.
    former_by_cases_after_a_binding(t.fact_ty).0.accepted();
    let (tk, pick) = former_by_cases_after_a_binding(t.u64_ty);
    tk.refused(pick, Why::Class);
}

/// `external seal: function (P: tracked Type) -> Fact;` and `sealed = function
/// (b: Bool) -> Fact { seal(match b { Yes => Heap, No => <no> }) };`: a
/// `match` given for a binder of a marked sort is checked branch by branch.
fn cases_for_a_sort(no: TermId) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, fact_ty) = (tk.t.heap_ty, tk.t.fact_ty);
    let sort = tk.t.b.sort_of(SortClass::Tracked);
    let p = tk.ghost("P", sort);
    let seal_ty = tk.t.b.pi(&[p], fact_ty);
    let seal = tk.t.b.declare("seal", seal_ty);
    let bool_ty = tk.bool_ty();
    let b = tk.plain("b", bool_ty);
    let scrutinee = tk.var(0);
    let motive = tk.t.b.sort();
    let no = tk.here(no);
    let given = tk.by_cases(scrutinee, motive, heap_ty, no);
    let body = tk.call(seal, &[given]);
    let sealed = tk.function("sealed", &[b], fact_ty, body, Kind::Erased);
    (tk, sealed)
}

#[test]
fn a_match_given_for_a_marked_sort_gives_a_type_of_it_in_each_branch() {
    let t = Tk::new().t;
    cases_for_a_sort(t.fact_ty).0.accepted();
    let (tk, sealed) = cases_for_a_sort(t.u64_ty);
    tk.refused(sealed, Why::Class);
}

/// `skip = tracked function (T: ghost Type, x: tracked <type>) -> u64 { 0 }`,
/// which never uses `x`. A mark is read at each instance, so `tracked`
/// stands on any type, and the class of the type says how the binder holds
/// the value (`lang.md` 1.2). On a type of class `linear` or `tracked`, on a `0
/// type` whose fields may be used once and on a type of a class not known,
/// the binder owns the value, and not using it is refused. On a type of
/// class `free` the binder only mentions the value, and on any other type of
/// class `ghost` it holds a fact: nothing is counted.
#[test]
fn tracked_is_read_at_the_class_of_the_type_it_stands_on() {
    #[derive(Clone, Copy, Debug)]
    enum On {
        Word,
        Thread,
        Heap,
        Fact,
        Entry,
        ListOfHeap,
        ListOfWord,
        NotKnown,
    }
    let cases = [
        (On::Word, false),
        (On::Thread, true),
        (On::Heap, true),
        (On::Fact, false),
        (On::Entry, true),
        (On::ListOfHeap, true),
        (On::ListOfWord, false),
        (On::NotKnown, true),
    ];
    for (on, owned) in cases {
        let mut tk = Tk::new();
        let sort = tk.t.b.sort();
        let variable = tk.ghost("T", sort);
        let ty = match on {
            On::Word => tk.t.u64_ty,
            On::Thread => tk.t.thread_ty,
            On::Heap => tk.t.heap_ty,
            On::Fact => tk.t.fact_ty,
            On::Entry => tk.t.entry_ty,
            On::ListOfHeap => {
                let heap = tk.t.heap_ty;
                tk.t.list_of(heap)
            }
            On::ListOfWord => {
                let word = tk.t.u64_ty;
                tk.t.list_of(word)
            }
            On::NotKnown => tk.var(0),
        };
        let x = tk.tracked("x", ty);
        let word = tk.t.u64_ty;
        let body = tk.lit(0);
        let skip = tk.function("skip", &[variable, x], word, body, Kind::Tracked);
        if owned {
            tk.action(skip);
            tk.refused_for(skip, Why::Marks);
        } else {
            tk.accepted();
        }
    }
}

// ---- the three kinds of function (`lang.md` 1.2, 2.5) --------------------------------

/// `keep = <written> function (heap: Heap) -> Heap { heap };` with the table
/// of kinds saying `said`.
fn kind_said(written: Kind, said: Kind) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let heap_ty = tk.t.heap_ty;
    let heap = tk.plain("heap", heap_ty);
    let body = tk.var(0);
    let keep = tk.function("keep", &[heap], heap_ty, body, written);
    tk.kind(keep, said);
    tk.action(keep);
    (tk, keep)
}

#[test]
fn a_tracked_function_said_to_be_tracked_passes() {
    kind_said(Kind::Tracked, Kind::Tracked).0.accepted();
}

#[test]
fn a_tracked_function_said_to_run_is_refused() {
    let (tk, keep) = kind_said(Kind::Tracked, Kind::Runs);
    tk.refused_for(keep, Why::Erased);
}

#[test]
fn a_function_that_runs_said_to_be_tracked_is_refused() {
    let (tk, keep) = kind_said(Kind::Runs, Kind::Tracked);
    tk.refused_for(keep, Why::Erased);
}

#[test]
fn a_tracked_function_said_to_be_erased_is_refused() {
    let (tk, keep) = kind_said(Kind::Tracked, Kind::Erased);
    tk.refused_for(keep, Why::Erased);
}

/// `spin = tracked function (heap: Heap) -> Heap { <body> }`, where the body
/// is `heap` or `loop again() unbounded { again() }`: a tracked function
/// ends (`lang.md` 2.8).
fn tracked_loop(broken: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let heap_ty = tk.t.heap_ty;
    let heap = tk.plain("heap", heap_ty);
    let body = if broken {
        // Under [heap, again].
        let itself = tk.var(0);
        let again = tk.t.b.app(itself, &[]);
        let spin =
            tk.t.b
                .fix_of_kind("again", FixKind::Loop, &[], heap_ty, again, Unfold::Opaque);
        tk.here(spin)
    } else {
        tk.var(0)
    };
    let spin = tk.function("spin", &[heap], heap_ty, body, Kind::Tracked);
    tk.action(spin);
    if broken {
        tk.may_not_end(spin);
    }
    (tk, spin)
}

#[test]
fn a_tracked_function_that_may_not_end_is_refused() {
    let (tk, spin) = tracked_loop(true);
    tk.refused(spin, Why::MayNotEnd(spin));
}

#[test]
fn a_tracked_function_that_ends_passes() {
    tracked_loop(false).0.accepted();
}

/// A tracked function whose body ends, with the table of what may not end
/// saying it may not: the table is refused, as it is for an erased
/// definition.
#[test]
fn a_tracked_function_the_table_says_may_not_end_is_refused() {
    let (mut tk, spin) = tracked_loop(false);
    tk.may_not_end(spin);
    tk.refused_for(spin, Why::Ending(spin));
}

/// `move = tracked function (heap: Heap, at: u64) -> Heap { renew(heap,
/// plus(at, at)) }`: a tracked function holds a binder declared `free` at `ghost`,
/// so what it computes from one stands in an erased position and runs
/// nothing.
#[test]
fn a_tracked_function_only_mentions_what_is_copyable() {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let at = tk.plain("at", u64);
    let (token, left, right) = (tk.var(1), tk.var(0), tk.var(0));
    let sum = tk.call(tk.t.plus, &[left, right]);
    let body = tk.call(tk.t.renew, &[token, sum]);
    let moved = tk.function("move", &[heap, at], heap_ty, body, Kind::Tracked);
    tk.action(moved);
    tk.accepted();
}

// ---- a value of class `linear` in an erased function ---------------------------------------

/// `lemma = ghost function (t: <0> Thread) -> u64 { 0 };`: an erased function
/// holds every binder at `ghost`, whether it writes the mark or not (`lang.md`
/// 1.2).
fn zero_function_over_a_resource(marked: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (thread_ty, u64) = (tk.t.thread_ty, tk.t.u64_ty);
    let thread_ty = tk.here(thread_ty);
    let thread = if marked {
        tk.ghost("t", thread_ty)
    } else {
        tk.plain("t", thread_ty)
    };
    let body = tk.lit(0);
    let lemma = tk.function_of("lemma", &[thread], u64, body, PiClass::Zero, Kind::Erased);
    (tk, lemma)
}

#[test]
fn a_resource_in_a_zero_function_is_held_at_zero_with_or_without_the_mark() {
    zero_function_over_a_resource(false).0.accepted();
    zero_function_over_a_resource(true).0.accepted();
}

/// `external lose: ghost function (heap: Heap) -> u64;`: a token in a `ghost
/// function` is held at `ghost`, and the missing mark is a spelling the
/// kernel does not check (`lang.md` 1.2).
#[test]
fn a_token_in_a_zero_function_with_no_mark_is_accepted() {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap_ty = tk.here(heap_ty);
    let heap = tk.plain("heap", heap_ty);
    let lose_ty = tk.t.b.pi_of(&[heap], u64, PiClass::Zero);
    tk.t.b.declare("lose", lose_ty);
    tk.accepted();
}

/// `witness = function (t: Thread, fact: Fact) -> Fact { fact };`: its
/// result is a fact, but the binder declared `linear` makes it run (`lang.md`
/// 1.2).
#[test]
fn a_resource_makes_a_function_with_a_fact_for_a_result_run() {
    let build = |said: Kind| {
        let mut tk = Tk::new();
        let (thread_ty, fact_ty) = (tk.t.thread_ty, tk.t.fact_ty);
        let thread = tk.plain("t", thread_ty);
        let fact = tk.plain("fact", fact_ty);
        let body = tk.var(0);
        let witness = tk.function("witness", &[thread, fact], fact_ty, body, said);
        // What takes a value of class `linear` is an action.
        tk.action(witness);
        (tk, witness)
    };
    let (tk, witness) = build(Kind::Erased);
    tk.refused_for(witness, Why::Erased);
}

/// `external pour: ghost function (t: ghost Thread) -> Thread;` and `f = function (t:
/// Thread) -> Thread { pour(t) }`: an erased function is mentioned in erased
/// positions only (`lang.md` 1.2).
#[test]
fn a_zero_function_is_not_called_where_code_runs() {
    let mut tk = Tk::new();
    let thread_ty = tk.t.thread_ty;
    let taken = tk.ghost("t", thread_ty);
    let pour_ty = tk.t.b.pi_of(&[taken], thread_ty, PiClass::Zero);
    let pour = tk.t.b.declare("pour", pour_ty);
    let thread = tk.plain("t", thread_ty);
    let head = tk.t.b.global(pour);
    let head = tk.here(head);
    let arg = tk.var(0);
    let body = tk.t.b.app(head, &[arg]);
    let f = tk.function("f", &[thread], thread_ty, body, Kind::Runs);
    tk.action(f);
    tk.refused(f, Why::ErasedUse);
}

/// The same `pour`, and `f = tracked function (t: Thread) -> Thread { pour(t)
/// }`: a tracked position is no erased one, so the erased function stands
/// nowhere there either (`lang.md` 1.2).
#[test]
fn a_zero_function_is_not_called_in_a_tracked_function() {
    let mut tk = Tk::new();
    let thread_ty = tk.t.thread_ty;
    let taken = tk.ghost("t", thread_ty);
    let pour_ty = tk.t.b.pi_of(&[taken], thread_ty, PiClass::Zero);
    let pour = tk.t.b.declare("pour", pour_ty);
    let thread = tk.plain("t", thread_ty);
    let head = tk.t.b.global(pour);
    let head = tk.here(head);
    let arg = tk.var(0);
    let body = tk.t.b.app(head, &[arg]);
    let f = tk.function("f", &[thread], thread_ty, body, Kind::Tracked);
    tk.action(f);
    tk.refused(f, Why::ErasedUse);
}

/// `lemma = ghost function (n: u64) -> Fact { fact }`, over a declared `fact:
/// Fact`: the result erases the function already, so `ghost function` says
/// nothing. That is a spelling, which the kernel does not check.
#[test]
fn zero_function_on_a_function_its_result_erases_is_accepted() {
    let build = |class: PiClass| {
        let mut tk = Tk::new();
        let (fact_ty, u64) = (tk.t.fact_ty, tk.t.u64_ty);
        let fact = tk.t.b.declare("fact", fact_ty);
        let n = tk.plain("n", u64);
        let body = tk.t.b.global(fact);
        let ty = tk.t.b.pi_of(&[n], fact_ty, class);
        let ty = tk.here(ty);
        let value = tk.t.b.lam(&[n], body);
        let lemma = tk.define("lemma", ty, value, Kind::Erased);
        (tk, lemma)
    };
    build(PiClass::Computed).0.accepted();
    build(PiClass::Zero).0.accepted();
}

// ---- a tracked function written where one is expected (`lang.md` 2.5) ----------------

/// What the body of the tracked function given to `make` does.
#[derive(Clone, Copy)]
enum Given {
    /// `join(kept, give)`: each token once.
    Joins,
    /// `join(kept, kept)`: one token twice, and the other dropped.
    Doubles,
    /// `join(join(kept, give), heap)`: a token of the function around it.
    Captures,
}

/// `external make: tracked function (kept: Heap, f: tracked function (kept:
/// Heap, give: Heap) -> Heap) -> Heap;` and `g = function (heap: Heap) -> Heap
/// { make(heap, function (kept, give) { <body> }) }`: a function type that
/// is tracked is of class `ghost`, so the function stands in an erased position,
/// and its body still counts its tokens. What it mentions from outside is
/// erased there.
fn tracked_lambda(given: Given) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let heap_ty = tk.t.heap_ty;
    let kept = tk.plain("kept", heap_ty);
    let give = tk.plain("give", heap_ty);
    let f_ty = tk.t.b.tracked_pi(&[kept, give], heap_ty);
    let f = tk.plain("f", f_ty);
    let make_ty = tk.t.b.tracked_pi(&[kept, f], heap_ty);
    let make = tk.t.b.declare("make", make_ty);
    tk.action(make);
    let heap = tk.plain("heap", heap_ty);
    // The body of the lambda stands under [heap, kept, give].
    let (kept_use, give_use) = (tk.var(1), tk.var(0));
    let body = match given {
        Given::Joins => tk.call(tk.t.join, &[kept_use, give_use]),
        Given::Doubles => {
            let again = tk.var(1);
            tk.call(tk.t.join, &[kept_use, again])
        }
        Given::Captures => {
            let both = tk.call(tk.t.join, &[kept_use, give_use]);
            let outer = tk.var(2);
            let outer = tk.here(outer);
            tk.call(tk.t.join, &[both, outer])
        }
    };
    let lambda = tk.t.b.lam(&[kept, give], body);
    let first = tk.var(0);
    let body = tk.call(make, &[first, lambda]);
    let g = tk.function("g", &[heap], heap_ty, body, Kind::Runs);
    tk.action(g);
    (tk, g)
}

#[test]
fn a_tracked_function_given_as_an_argument_counts_its_tokens() {
    tracked_lambda(Given::Joins).0.accepted();
    let (tk, g) = tracked_lambda(Given::Doubles);
    tk.refused_for(g, Why::Marks);
}

#[test]
fn a_tracked_function_given_as_an_argument_takes_no_token_from_outside() {
    // What a lambda captures is held at `ghost`, so a `Heap` there is no fact
    // of its thread (`lang.md` 2.5): whether or not the token is objective
    // (3.8), the lambda that mentions `heap` is refused for the token it
    // takes from outside.
    for objective in [false, true] {
        let (mut tk, g) = tracked_lambda(Given::Captures);
        let Some(Term::Global(heap, ..)) = tk.t.b.store.term(tk.t.heap_ty) else {
            panic!("the fixture declares `Heap`");
        };
        tk.t.b.signature.set_objective(heap, objective);
        tk.refused(g, Why::Capture);
    }
}
