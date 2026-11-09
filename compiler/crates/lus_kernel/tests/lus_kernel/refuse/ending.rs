//! Recursion and ending (`lang.md` 2.8, 2.14): a recursive call passes a
//! piece of a parameter, a self name is never a value, a loop calls its name
//! in tail position only, and the table of what may not end is closed under
//! the rule of 2.8.

use lus_kernel::Why;
use lus_term::ids::{Class, CtorId, GlobalId, Mark, TypeConId};
use lus_term::signature::GlobalKind;
use lus_term::term::{FixKind, Unfold, Written};

use crate::fixture::{Case, Fx, shift};

/// `function f(free n: Natural) -> Natural { match n { zero => zero, successor(p) => tail } }`
/// with the `successor` branch a test writes, under [n, f, p].
fn recursive(fx: &mut Fx, succ_body: impl FnOnce(&mut Fx) -> lus_term::ids::TermId) -> GlobalId {
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let ty = fx.b.pi(&[n], nat);
    let zero_body = fx.ctor(fx.zero);
    let succ_body = succ_body(fx);
    // The body of the `Fix` stands under [n, f].
    let scrutinee = fx.var(1);
    let motive = fx.nat_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let body = fx.with_eq(body, nat);
    let value =
        fx.b.fix_of_kind("f", FixKind::Function, &[n], nat, body, Unfold::Transparent);
    fx.define("f", ty, value, false)
}

// ---- a recursive call passes a piece -----------------------------------------

/// `successor(p) => f(n)` against `successor(p) => f(p)`.
fn on_itself(broken: bool) -> Case {
    let mut fx = Fx::new();
    let f = recursive(&mut fx, |fx| {
        let itself = fx.var(1);
        let arg = if broken { fx.var(2) } else { fx.var(0) };
        let call = fx.b.app(itself, &[arg]);
        fx.here(call)
    });
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_call_on_the_parameter_itself_is_refused() {
    on_itself(true).refused(Why::Recursion);
}

#[test]
fn a_call_on_a_piece_of_the_parameter_passes() {
    on_itself(false).accepted();
}

// ---- a self name is not a value ----------------------------------------------

/// `const_zero = function (free g: function (free x: Natural) -> Natural) -> Natural { zero; };`
/// and `id = function (free x: Natural) -> Natural { x; };`, then `successor(p) =>
/// const_zero(f)` against `succ(p) => const_zero(id)`.
fn as_value(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.many("x", nat);
    let fun_ty = fx.b.pi(&[x], nat);
    let g = fx.many("g", fun_ty);
    let const_ty = fx.b.pi(&[g], nat);
    let zero = fx.ctor(fx.zero);
    let const_value = fx.b.lam(&[g], zero);
    let const_zero = fx.define("const_zero", const_ty, const_value, false);
    let x_use = fx.var(0);
    let id_value = fx.b.lam(&[x], x_use);
    let id = fx.define("id", fun_ty, id_value, false);
    let f = recursive(&mut fx, |fx| {
        let arg = if broken { fx.var(1) } else { fx.b.global(id) };
        let arg = fx.here(arg);
        fx.call(const_zero, &[arg])
    });
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_self_name_passed_as_a_value_is_refused() {
    as_value(true).refused(Why::Recursion);
}

#[test]
fn another_function_passed_as_a_value_passes() {
    as_value(false).accepted();
}

// ---- a loop calls its name in tail position only -----------------------------

/// `g: Natural = loop l(free i: Natural = zero) -> Natural unbounded { body };`, and the
/// global that holds it. The body stands under [i, l]. The loop is at `HERE`
/// when `mark_loop` asks for it.
fn unbounded(
    fx: &mut Fx,
    mark_loop: bool,
    body: impl FnOnce(&mut Fx) -> lus_term::ids::TermId,
) -> GlobalId {
    let nat = fx.nat_ty();
    let i = fx.many("i", nat);
    let body = body(fx);
    let fix = fx.loop_fix("l", &[i], nat, body, Unfold::Opaque);
    let fix = if mark_loop { fx.here(fix) } else { fix };
    let zero = fx.ctor(fx.zero);
    let value = fx.b.app(fix, &[zero]);
    fx.define("g", nat, value, false)
}

/// `successor(l(i))` against `l(successor(i))`.
fn tail(broken: bool) -> Case {
    let mut fx = Fx::new();
    let g = unbounded(&mut fx, false, |fx| {
        let itself = fx.var(0);
        let i = fx.var(1);
        if broken {
            let call = fx.b.app(itself, &[i]);
            let call = fx.here(call);
            fx.succ_of(call)
        } else {
            let next = fx.succ_of(i);
            let call = fx.b.app(itself, &[next]);
            fx.here(call)
        }
    });
    let mut info = fx.info();
    set(&mut info.may_not_end, g, true);
    fx.case(info, g)
}

#[test]
fn a_loop_call_under_an_argument_is_refused() {
    tail(true).refused(Why::Recursion);
}

#[test]
fn a_loop_call_in_tail_position_passes() {
    tail(false).accepted();
}

// ---- no key grows back into itself -------------------------------------------

/// What a self call gives the key `k`.
#[derive(Clone, Copy)]
enum Given {
    /// `k` itself.
    Kept,
    /// `.Zero`, which mentions no key.
    Closed,
    /// `.Successor(k)`, which grows from `k`.
    Grown,
}

/// `f = function (free n: Natural, k: constant Natural) -> Natural { match n {
/// zero => zero, succ(p) => f(p, key) } }`, with `key` what `given` says.
/// The self call is of the local function when `local` says so, and of the
/// global by its name otherwise.
fn keyed(local: bool, given: Given) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let mut k = fx.many("k", nat);
    k.key = true;
    let ty = fx.b.pi(&[n, k], nat);
    let this = GlobalId::new(fx.b.signature.global_count());
    // The names in scope before the branch: [n, k, f] in the local function,
    // [n, k] in the global's own function.
    let before = if local { 3 } else { 2 };
    let zero_body = fx.ctor(fx.zero);
    // In the branch, `p` is index 0.
    let itself = if local { fx.var(1) } else { fx.b.global(this) };
    let p = fx.var(0);
    let key = match given {
        Given::Kept => fx.var(before - 1),
        Given::Closed => fx.ctor(fx.zero),
        Given::Grown => {
            let k = fx.var(before - 1);
            fx.succ_of(k)
        }
    };
    let key = fx.here(key);
    let succ_body = fx.b.app(itself, &[p, key]);
    let scrutinee = fx.var(before - 1);
    let motive = fx.nat_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let body = fx.with_eq(body, nat);
    let value = if local {
        fx.b.fix_of_kind(
            "f",
            FixKind::Function,
            &[n, k],
            nat,
            body,
            Unfold::Transparent,
        )
    } else {
        fx.b.lam(&[n, k], body)
    };
    let f = fx.define("f", ty, value, false);
    assert_eq!(f, this);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_self_call_that_grows_a_key_is_refused() {
    keyed(true, Given::Grown).refused(Why::Recursion);
}

#[test]
fn a_self_call_that_passes_its_key_passes() {
    keyed(true, Given::Kept).accepted();
}

#[test]
fn a_self_call_that_gives_a_closed_key_passes() {
    keyed(true, Given::Closed).accepted();
}

#[test]
fn a_call_in_the_cycle_that_grows_a_key_is_refused() {
    keyed(false, Given::Grown).refused(Why::Recursion);
}

#[test]
fn a_call_in_the_cycle_that_passes_its_key_passes() {
    keyed(false, Given::Kept).accepted();
}

#[test]
fn a_call_in_the_cycle_that_gives_a_closed_key_passes() {
    keyed(false, Given::Closed).accepted();
}

/// `f = function (free n: Natural, T: Type) -> Natural { match n { zero =>
/// zero, succ(p) => f(p, ty) } }`, with `ty` the binder `T` itself, or
/// `function (x: T) -> T`, which grows from it, when `grown` says so.
fn typed(grown: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let sort = fx.sort();
    let t = fx.many("T", sort);
    let ty = fx.b.pi(&[n, t], nat);
    let this = GlobalId::new(fx.b.signature.global_count());
    let zero_body = fx.ctor(fx.zero);
    // In the branch the scope is [n, T, p].
    let itself = fx.b.global(this);
    let p = fx.var(0);
    let given = if grown {
        let of = fx.var(1);
        let x = fx.many("x", of);
        let back = fx.var(2);
        fx.b.pi(&[x], back)
    } else {
        fx.var(1)
    };
    let given = fx.here(given);
    let succ_body = fx.b.app(itself, &[p, given]);
    let scrutinee = fx.var(1);
    let motive = fx.nat_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let body = fx.with_eq(body, nat);
    let value = fx.b.lam(&[n, t], body);
    let f = fx.define("f", ty, value, false);
    assert_eq!(f, this);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_call_in_the_cycle_that_grows_a_type_is_refused() {
    typed(true).refused(Why::Recursion);
}

#[test]
fn a_call_in_the_cycle_that_passes_its_type_passes() {
    typed(false).accepted();
}

// ---- a loop with a fuel recurses on its fuel ---------------------------------

/// `View = type View(n: Natural) { at_zero: View(zero); at_succ(free k: Natural):
/// View(succ(k)); };` and `view = function (free n: Natural) -> View(n)`. Taking a
/// `View(i)` apart teaches the branch that `i` is `successor(k)` (`lang.md` 2.6).
fn view(fx: &mut Fx) -> (TypeConId, CtorId, CtorId, GlobalId) {
    let nat = fx.nat_ty();
    let index = fx.erased("n", nat);
    let view = fx.b.declare_type("View", &[], &[index]);
    let zero = fx.ctor(fx.zero);
    let at_zero = fx.b.declare_ctor(view, "at_zero", &[], &[zero]);
    let k = fx.many("k", nat);
    let k_in_result = fx.var(0);
    let succ_k = fx.succ_of(k_in_result);
    let at_succ = fx.b.declare_ctor(view, "at_succ", &[k], &[succ_k]);

    // function (free n: Natural) -> View(n) {
    //     match n as s return View(s) { zero => at_zero, succ(k) => at_succ(k) };
    // }
    let n = fx.many("n", nat);
    let n_in_result = fx.var(0);
    let result = fx.type_app(view, &[n_in_result]);
    let ty = fx.b.pi(&[n], result);
    let s = fx.var(0);
    let motive = fx.type_app(view, &[s]);
    let zero_body = fx.ctor(at_zero);
    let k_use = fx.var(0);
    let succ_body = fx.ctor_app(at_succ, &[k_use]);
    let scrutinee = fx.var(0);
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let body = fx.with_eq(body, nat);
    let value = fx.b.lam(&[n], body);
    let global = fx.define("view", ty, value, false);
    (view, at_zero, at_succ, global)
}

/// `external less_than_successor: function (k: Natural) -> NaturalLess(k, successor(k));`.
/// `NaturalLess(k, successor(k))` computes to `NaturalLessOrEqual(k, k)`, which waits on
/// `k` (`lang.md` 1.3), so its proof is a lemma, given here with no body.
fn less_than_successor(fx: &mut Fx) -> GlobalId {
    let nat = fx.nat_ty();
    let k = fx.erased("k", nat);
    let k_in_result = fx.var(0);
    let succ_k = fx.succ_of(k_in_result);
    let result = fx.lt_of(k_in_result, succ_k);
    let ty = fx.b.pi(&[k], result);
    fx.declare("less_than_successor", ty, None, GlobalKind::Extern, true)
}

/// `g = function (free n: Natural, f0: Accessible(Natural, NaturalLess, n)) -> Natural { loop l(free i: Natural =
/// n, fuel: Acc(Natural, NaturalLess, i) = f0) -> Natural { acc(below) = fuel; v = view(i);
/// match v { at_zero => zero, at_succ(k) => l(i, fuel) } } }`, a loop with
/// its fuel written as a state (`lang.md` 2.14), against the call
/// `l(k, below(k, less_than_successor(k)))`. The fuel itself is no piece of the
/// fuel; `below(..)` is.
fn on_fuel(broken: bool) -> Case {
    let mut fx = Fx::new();
    let (view_ty, at_zero, at_succ, view) = view(&mut fx);
    let lemma = less_than_successor(&mut fx);
    let nat = fx.nat_ty();
    let less = fx.b.global(fx.lt);

    // The binders of `g`: [n, f0].
    let n = fx.many("n", nat);
    let n_in_f0 = fx.var(0);
    let f0_ty = fx.type_app(fx.acc_type, &[nat, less, n_in_f0]);
    let f0 = fx.erased("f0", f0_ty);
    let ty = fx.b.pi(&[n, f0], nat);

    // The state of the loop: [i, fuel].
    let i = fx.many("i", nat);
    let i_in_fuel = fx.var(0);
    let fuel_ty = fx.type_app(fx.acc_type, &[nat, less, i_in_fuel]);
    let fuel = fx.erased("fuel", fuel_ty);

    // The call, under [i, fuel, l, below, v, k].
    let itself = fx.var(3);
    let call = if broken {
        let i_use = fx.var(5);
        let fuel_use = fx.var(4);
        fx.b.app(itself, &[i_use, fuel_use])
    } else {
        let k = fx.var(0);
        let proof = fx.call(lemma, &[k]);
        let below = fx.var(2);
        let next_fuel = fx.b.app(below, &[k, proof]);
        fx.b.app(itself, &[k, next_fuel])
    };
    let call = fx.here(call);

    // match v { at_zero => zero, at_succ(k) => call }, under [i, fuel, l,
    // below, v].
    let zero_body = fx.ctor(fx.zero);
    let v_use = fx.var(0);
    let motive = fx.nat_ty();
    let on_view = fx.b.match_on(
        v_use,
        view_ty,
        motive,
        &[(at_zero, zero_body), (at_succ, call)],
    );
    // v: View(i) = view(i), under [i, fuel, l, below].
    let i_in_v = fx.var(3);
    let v_ty = fx.type_app(view_ty, &[i_in_v]);
    // The type of `v` where it is matched, under [i, fuel, l, below, v].
    let v_ty_there = shift(&mut fx.b, v_ty, 1);
    let on_view = fx.with_eq(on_view, v_ty_there);
    let i_arg = fx.var(3);
    let v_value = fx.call(view, &[i_arg]);
    let with_v = fx.b.let_in("v", v_ty, v_value, on_view);
    // acc(below) = fuel, under [i, fuel, l].
    let fuel_use = fx.var(1);
    let motive = fx.nat_ty();
    let body =
        fx.b.match_on(fuel_use, fx.acc_type, motive, &[(fx.acc, with_v)]);
    // The type of `fuel` where it is matched, under [i, fuel, l].
    let fuel_ty_there = shift(&mut fx.b, fuel_ty, 2);
    let body = fx.with_eq(body, fuel_ty_there);

    let fix = fx.loop_fix("l", &[i, fuel], nat, body, Unfold::Transparent);
    // The first values, under [n, f0].
    let n_use = fx.var(1);
    let f0_use = fx.var(0);
    let looped = fx.b.app(fix, &[n_use, f0_use]);
    let value = fx.b.lam(&[n, f0], looped);
    let g = fx.define("g", ty, value, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
fn a_loop_that_passes_its_fuel_itself_is_refused() {
    on_fuel(true).refused(Why::Recursion);
}

#[test]
fn a_loop_that_passes_a_piece_of_its_fuel_passes() {
    on_fuel(false).accepted();
}

// ---- a loop in tail position of a loop may jump to it ------------------------

/// Where the call of the outer loop stands in the inner body, and what it
/// passes.
#[derive(Clone, Copy)]
enum Jump {
    /// `rows(k)`, in tail position of the inner body, on a piece.
    Kept,
    /// `successor(rows(k))`: under an argument.
    UnderSucc,
    /// `rows(n)`: the outer state itself.
    OnItself,
}

/// `g: Natural = loop rows(free n: Natural = zero) -> Natural { match n { zero => zero,
/// succ(k) => loop cols(free j: Natural = k) -> Natural { match j { zero => jump,
/// succ(i) => cols(i) } } } };`, the jump as `how` says, at `HERE`
/// (`lang.md` 2.14).
fn nested(how: Jump) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();

    // The jump, under [n, rows, k, j, cols].
    let rows = fx.var(3);
    let arg = match how {
        Jump::OnItself => fx.var(4),
        Jump::Kept | Jump::UnderSucc => fx.var(2),
    };
    let jump = fx.b.app(rows, &[arg]);
    let jump = fx.here(jump);
    let stop = match how {
        Jump::UnderSucc => fx.succ_of(jump),
        Jump::Kept | Jump::OnItself => jump,
    };
    // cols(i), under [n, rows, k, j, cols, i].
    let cols = fx.var(1);
    let i = fx.var(0);
    let step = fx.b.app(cols, &[i]);
    let scrutinee = fx.var(1);
    let motive = fx.nat_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, stop), (fx.succ, step)],
    );
    let body = fx.with_eq(body, nat);
    let j = fx.many("j", nat);
    let cols = fx.loop_fix("cols", &[j], nat, body, Unfold::Transparent);
    // The inner loop, under [n, rows, k].
    let k = fx.var(0);
    let inner = fx.b.app(cols, &[k]);

    // The outer body, under [n, rows].
    let zero = fx.ctor(fx.zero);
    let scrutinee = fx.var(1);
    let motive = fx.nat_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero), (fx.succ, inner)],
    );
    let body = fx.with_eq(body, nat);
    let n = fx.many("n", nat);
    let rows = fx.loop_fix("rows", &[n], nat, body, Unfold::Transparent);
    let start = fx.ctor(fx.zero);
    let value = fx.b.app(rows, &[start]);
    let g = fx.define("g", nat, value, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
fn a_jump_to_the_outer_loop_in_tail_position_of_the_inner_body_passes() {
    nested(Jump::Kept).accepted();
}

#[test]
fn a_call_of_the_outer_loop_under_an_argument_of_the_inner_body_is_refused() {
    nested(Jump::UnderSucc).refused(Why::Recursion);
}

#[test]
fn a_jump_that_does_not_go_down_on_the_outer_measure_is_refused() {
    nested(Jump::OnItself).refused(Why::Recursion);
}

// ---- the inner `Fix` of a fuel on a function ---------------------------------

/// `external every_natural_is_accessible: function (free n: Natural) -> Accessible(Natural, NaturalLess, n);`, then `f =
/// function f(free n: Natural) -> Natural { function g(free m: Natural, fuel: Acc(Natural, NaturalLess, m))
/// -> Natural { acc(below) = fuel; v = view(m); match v { at_zero => zero,
/// at_succ(k) => call } }(n, wf_nat(n)) };`, the shape a fuel the checker
/// infers on a function has (`lang.md` 2.14). The call is `g(k, below(k,
/// less_than_successor(k)))`, against `f(k)`: the outer `Fix` takes no fuel, and
/// `k` is no piece of `n`.
fn function_fuel(broken: bool) -> Case {
    let mut fx = Fx::new();
    let (view_ty, at_zero, at_succ, view) = view(&mut fx);
    let lemma = less_than_successor(&mut fx);
    let nat = fx.nat_ty();
    let less = fx.b.global(fx.lt);

    let n = fx.many("n", nat);
    let n_in_acc = fx.var(0);
    let acc_n = fx.type_app(fx.acc_type, &[nat, less, n_in_acc]);
    let wf_ty = fx.b.pi(&[n], acc_n);
    let wf_nat = fx.declare("wf_nat", wf_ty, None, GlobalKind::Extern, true);
    let ty = fx.b.pi(&[n], nat);

    // The parameters of `g`: [m, fuel].
    let m = fx.many("m", nat);
    let m_in_fuel = fx.var(0);
    let fuel_ty = fx.type_app(fx.acc_type, &[nat, less, m_in_fuel]);
    let fuel = fx.erased("fuel", fuel_ty);

    // The call, under [n, f, m, fuel, g, below, v, k].
    let call = if broken {
        let outer = fx.var(6);
        let k = fx.var(0);
        fx.b.app(outer, &[k])
    } else {
        let itself = fx.var(3);
        let k = fx.var(0);
        let proof = fx.call(lemma, &[k]);
        let below = fx.var(2);
        let next_fuel = fx.b.app(below, &[k, proof]);
        fx.b.app(itself, &[k, next_fuel])
    };
    let call = fx.here(call);

    // match v { at_zero => zero, at_succ(k) => call }, under [n, f, m, fuel,
    // g, below, v].
    let zero_body = fx.ctor(fx.zero);
    let v_use = fx.var(0);
    let motive = fx.nat_ty();
    let on_view = fx.b.match_on(
        v_use,
        view_ty,
        motive,
        &[(at_zero, zero_body), (at_succ, call)],
    );
    // v: View(m) = view(m), under [n, f, m, fuel, g, below].
    let m_in_v = fx.var(3);
    let v_ty = fx.type_app(view_ty, &[m_in_v]);
    let v_ty_there = shift(&mut fx.b, v_ty, 1);
    let on_view = fx.with_eq(on_view, v_ty_there);
    let m_arg = fx.var(3);
    let v_value = fx.call(view, &[m_arg]);
    let with_v = fx.b.let_in("v", v_ty, v_value, on_view);
    // acc(below) = fuel, under [n, f, m, fuel, g].
    let fuel_use = fx.var(1);
    let motive = fx.nat_ty();
    let body =
        fx.b.match_on(fuel_use, fx.acc_type, motive, &[(fx.acc, with_v)]);
    // The type of `fuel` where it is matched: it was written under [m].
    let fuel_ty_there = shift(&mut fx.b, fuel_ty, 2);
    let body = fx.with_eq(body, fuel_ty_there);
    let inner = fx.b.fix_of_kind(
        "g",
        FixKind::Function,
        &[m, fuel],
        nat,
        body,
        Unfold::Transparent,
    );

    // g(n, wf_nat(n)), under [n, f].
    let n_use = fx.var(1);
    let n_again = fx.var(1);
    let entry = fx.call(wf_nat, &[n_again]);
    let entered = fx.b.app(inner, &[n_use, entry]);
    let value = fx.b.fix_of_kind(
        "f",
        FixKind::Function,
        &[n],
        nat,
        entered,
        Unfold::Transparent,
    );
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_function_fuel_whose_self_call_goes_to_the_outer_fix_is_refused() {
    function_fuel(true).refused(Why::Recursion);
}

#[test]
fn a_function_fuel_whose_self_call_goes_to_the_inner_fix_passes() {
    function_fuel(false).accepted();
}

// ---- the table of what may not end -------------------------------------------

/// `g` holds an `unbounded` loop, and the table says `g` ends, against the
/// table that says it may not. The loop is what the table has to see.
fn loop_not_in_table(broken: bool) -> Case {
    let mut fx = Fx::new();
    let g = unbounded(&mut fx, true, |fx| {
        let itself = fx.var(0);
        let i = fx.var(1);
        fx.b.app(itself, &[i])
    });
    let mut info = fx.info();
    set(&mut info.may_not_end, g, !broken);
    fx.case(info, g)
}

#[test]
fn a_definition_with_an_unbounded_loop_said_to_end_is_refused() {
    let case = loop_not_in_table(true);
    let g = case.global;
    case.refused(Why::MayNotEnd(g));
}

#[test]
fn a_definition_with_an_unbounded_loop_said_not_to_end_passes() {
    loop_not_in_table(false).accepted();
}

/// `z: Natural = zero;` with the table saying `z` may not end, against the table
/// saying it ends. `z` has no loop and mentions nothing.
fn needless_entry(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let zero = fx.ctor(fx.zero);
    let zero = fx.here(zero);
    let z = fx.define("z", nat, zero, false);
    let mut info = fx.info();
    set(&mut info.may_not_end, z, broken);
    fx.case(info, z)
}

#[test]
fn a_definition_that_ends_said_not_to_is_refused() {
    let case = needless_entry(true);
    let z = case.global;
    case.refused(Why::Ending(z));
}

#[test]
fn a_definition_that_ends_said_to_end_passes() {
    needless_entry(false).accepted();
}

/// `g` holds an `unbounded` loop, the table says it may not end, and the
/// table says it is erased, against the table that says it runs. What may
/// not end is never erased (`lang.md` 2.8). The body of an erased definition
/// is an erased position, and an `unbounded` loop there is the error, so the
/// refusal stands at the loop.
fn erased_entry(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let i = fx.many("i", nat);
    let itself = fx.var(0);
    let i_use = fx.var(1);
    let body = fx.b.app(itself, &[i_use]);
    let fix = fx.loop_fix("l", &[i], nat, body, Unfold::Opaque);
    let fix = fx.here(fix);
    let zero = fx.ctor(fx.zero);
    let value = fx.b.app(fix, &[zero]);
    let g = fx.define("g", nat, value, broken);
    let mut info = fx.info();
    set(&mut info.may_not_end, g, true);
    fx.case(info, g)
}

#[test]
fn an_erased_definition_that_may_not_end_is_refused() {
    let case = erased_entry(true);
    let g = case.global;
    case.refused(Why::MayNotEnd(g));
}

#[test]
fn a_runtime_definition_that_may_not_end_passes() {
    erased_entry(false).accepted();
}

/// Sets the entry of a global in a table by global.
fn set(table: &mut [bool], global: GlobalId, value: bool) {
    if let Some(entry) = table.get_mut(global.index() as usize) {
        *entry = value;
    }
}

// ---- what may not end stays out of erased positions --------------------------

/// `g: u64 = { x: 0 <ty> = loop l(i: u64 = 0) -> <ty> unbounded { l(i) }; 0 }`
/// with `<ty>` the owned `Token`, against the copyable `u64`. A binding whose
/// value may not end runs where it is written, whatever its class (`lang.md`
/// 2.8). Written `ghost`, it gives the result to no binder: an owned result is
/// dropped, which is a usage error at the binding (2.7), and a copyable one
/// is not.
fn ghost_binding_of_a_loop(owned: bool) -> Case {
    let mut fx = Fx::new();
    let word = fx.u64_ty();
    let i = fx.many("i", word);
    let itself = fx.var(0);
    let i_use = fx.var(1);
    let body = fx.b.app(itself, &[i_use]);
    let result = if owned {
        fx.b.global(fx.token)
    } else {
        fx.u64_ty()
    };
    let fix = fx.loop_fix("l", &[i], result, body, Unfold::Opaque);
    let zero = fx.u64_lit(0);
    let value = fx.b.app(fix, &[zero]);
    let rest = fx.u64_lit(0);
    let bound = fx.binding("x", Written::Ghost, result, value, rest);
    let bound = fx.here(bound);
    let word = fx.u64_ty();
    let g = fx.define("g", word, bound, false);
    // A loop that gives a value used once is an action, and so is what runs
    // it (rule 6 of `lang.md` 1.3, 2.14).
    if owned {
        fx.action(g);
    }
    let mut info = fx.info();
    set(&mut info.may_not_end, g, true);
    fx.case(info, g)
}

#[test]
fn a_ghost_binding_of_an_unbounded_loop_that_gives_an_owned_value_is_refused() {
    ghost_binding_of_a_loop(true).refused(Why::Marks);
}

#[test]
fn a_ghost_binding_of_an_unbounded_loop_that_gives_a_copyable_value_passes() {
    ghost_binding_of_a_loop(false).accepted();
}

/// `spin: u64` a definition that may not end, `f = function (x: ghost u64) -> u64
/// { 0; }` and `k: u64 = f(spin);`, against `f` taking `x: u64`. A
/// mention of what may not end is an error in an erased position (`lang.md`
/// 2.8), and the argument of a `ghost` binder is one.
fn erased_mention(broken: bool) -> (Case, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.u64_ty();
    let i = fx.many("i", nat);
    let itself = fx.var(0);
    let i_use = fx.var(1);
    let body = fx.b.app(itself, &[i_use]);
    let fix = fx.loop_fix("l", &[i], nat, body, Unfold::Opaque);
    let zero = fx.u64_lit(0);
    let value = fx.b.app(fix, &[zero]);
    let nat = fx.u64_ty();
    let spin = fx.define("spin", nat, value, false);

    let mark = if broken { Mark::Erased } else { Mark::Many };
    let nat = fx.u64_ty();
    let x = fx.marked(mark, "x", nat);
    let nat = fx.u64_ty();
    let f_ty = fx.b.pi(&[x], nat);
    let zero = fx.u64_lit(0);
    let f_value = fx.b.lam(&[x], zero);
    let f = fx.define("f", f_ty, f_value, false);

    let spin_use = fx.b.global(spin);
    let spin_use = fx.here(spin_use);
    let call = fx.call(f, &[spin_use]);
    let nat = fx.u64_ty();
    let k = fx.define("k", nat, call, false);
    let mut info = fx.info();
    set(&mut info.may_not_end, spin, true);
    set(&mut info.may_not_end, k, true);
    (fx.case(info, k), spin)
}

#[test]
fn a_mention_of_what_may_not_end_in_an_erased_argument_is_refused() {
    let (case, spin) = erased_mention(true);
    case.refused(Why::MayNotEnd(spin));
}

#[test]
fn a_mention_of_what_may_not_end_in_a_runtime_argument_passes() {
    erased_mention(false).0.accepted();
}

/// `spin: u64` a definition that may not end, `Inner = free type { inner(go:
/// u64) }`, `Outer = free type { outer(held: Inner) }`, and
/// `f = function (x: ghost R) -> u64 { 0; }`. With `nested`, `o: Outer =
/// .outer(.inner(spin))` and `k: u64 = f(o)`; without, `k: u64 =
/// f(.inner(spin))`, with `R` the record's type. A record written in a field
/// of a record a definition is holds what its fields hold, and a record
/// written anywhere else may be projected by what takes it: in an erased
/// position each is a mention of `spin` (`lang.md` 2.8). Against `x: R`,
/// where code runs.
fn record_written(broken: bool, nested: bool) -> (Case, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.u64_ty();
    let i = fx.many("i", nat);
    let itself = fx.var(0);
    let i_use = fx.var(1);
    let body = fx.b.app(itself, &[i_use]);
    let fix = fx.loop_fix("l", &[i], nat, body, Unfold::Opaque);
    let zero = fx.u64_lit(0);
    let value = fx.b.app(fix, &[zero]);
    let nat = fx.u64_ty();
    let spin = fx.define("spin", nat, value, false);

    let inner = fx.b.declare_type_of("Inner", &[], &[], Some(Class::Many));
    let nat = fx.u64_ty();
    let go = fx.many("go", nat);
    let made_inner = fx.b.declare_ctor(inner, "inner", &[go], &[]);
    let outer = fx.b.declare_type_of("Outer", &[], &[], Some(Class::Many));
    let inner_ty = fx.b.type_con(inner);
    let held = fx.many("held", inner_ty);
    let made_outer = fx.b.declare_ctor(outer, "outer", &[held], &[]);

    // The kernel refuses at the mention: the name where the call writes the
    // record, the record's name where a definition holds it.
    let spin_use = fx.b.global(spin);
    let spin_use = if nested { spin_use } else { fx.here(spin_use) };
    let written = fx.ctor_app(made_inner, &[spin_use]);
    let mut named = spin;
    let (record_ty, given) = if nested {
        let whole = fx.ctor_app(made_outer, &[written]);
        let outer_ty = fx.b.type_con(outer);
        let o = fx.define("o", outer_ty, whole, false);
        named = o;
        let o_use = fx.b.global(o);
        (fx.b.type_con(outer), fx.here(o_use))
    } else {
        (fx.b.type_con(inner), written)
    };

    let mark = if broken { Mark::Erased } else { Mark::Many };
    let x = fx.marked(mark, "x", record_ty);
    let nat = fx.u64_ty();
    let f_ty = fx.b.pi(&[x], nat);
    let zero = fx.u64_lit(0);
    let f_value = fx.b.lam(&[x], zero);
    let f = fx.define("f", f_ty, f_value, false);

    let call = fx.call(f, &[given]);
    let nat = fx.u64_ty();
    let k = fx.define("k", nat, call, false);
    let mut info = fx.info();
    set(&mut info.may_not_end, spin, true);
    set(&mut info.may_not_end, k, true);
    // A named record that holds `spin` says so in the checker's table.
    if nested {
        let at = named.index() as usize;
        info.holds_endless.resize(at + 1, 0);
        info.holds_endless[at] = lus_term::check::HOLDS_ALL | lus_term::check::HOLDS_ENDING;
    }
    (fx.case(info, k), named)
}

#[test]
fn a_record_written_in_a_field_of_a_named_one_in_an_erased_argument_is_refused() {
    let (case, o) = record_written(true, true);
    case.refused(Why::MayNotEnd(o));
}

#[test]
fn a_record_written_in_a_field_of_a_named_one_in_a_runtime_argument_passes() {
    record_written(false, true).0.accepted();
}

#[test]
fn a_record_written_in_an_erased_argument_is_refused() {
    let (case, spin) = record_written(true, false);
    case.refused(Why::MayNotEnd(spin));
}

#[test]
fn a_record_written_in_a_runtime_argument_passes() {
    record_written(false, false).0.accepted();
}

/// `spin: u64`, a loop that never ends, and `t = (spin)` of a `ghost`
/// tuple type, an erased definition. The record a definition of the top
/// level is holds the names in its fields, whatever its kind: what takes
/// `t` where code has to end is the mention (`lang.md` 2.8).
#[test]
fn an_erased_definition_that_is_a_record_holds_what_may_not_end() {
    let mut fx = Fx::new();
    let nat = fx.u64_ty();
    let i = fx.many("i", nat);
    let itself = fx.var(0);
    let i_use = fx.var(1);
    let body = fx.b.app(itself, &[i_use]);
    let fix = fx.loop_fix("l", &[i], nat, body, Unfold::Opaque);
    let zero = fx.u64_lit(0);
    let value = fx.b.app(fix, &[zero]);
    let nat = fx.u64_ty();
    let spin = fx.define("spin", nat, value, false);
    let nat = fx.u64_ty();
    let field = fx.many("a", nat);
    let ty = fx.b.tuple_ty_of(&[field], Some(Class::Zero));
    let spin_use = fx.b.global(spin);
    let spin_use = fx.here(spin_use);
    let record = fx.b.tuple(ty, &[spin_use]);
    let t = fx.define("t", ty, record, true);
    let mut info = fx.info();
    set(&mut info.may_not_end, spin, true);
    let at = t.index() as usize;
    info.holds_endless.resize(at + 1, 0);
    info.holds_endless[at] = lus_term::check::HOLDS_ALL | lus_term::check::HOLDS_ENDING;
    fx.case(info, t).accepted();
}

// ---- a loop in a default or in a declared type ---------------------------------

/// A term of type `Natural` that holds a loop, the call of it at `HERE` when it
/// never ends: `loop l(free i: Natural = zero) -> Natural { l(i) }` against `function
/// l(free n: Natural) -> Natural { match n { zero => zero, succ(p) => l(p) } }`, both
/// started at `zero`.
fn nat_loop(fx: &mut Fx, broken: bool) -> lus_term::ids::TermId {
    let nat = fx.nat_ty();
    let state = fx.many("i", nat);
    let zero = fx.ctor(fx.zero);
    if broken {
        let itself = fx.var(0);
        let i = fx.var(1);
        let call = fx.b.app(itself, &[i]);
        let call = fx.here(call);
        let fix = fx.loop_fix("l", &[state], nat, call, Unfold::Transparent);
        return fx.b.app(fix, &[zero]);
    }
    let zero_body = fx.ctor(fx.zero);
    // The `successor` branch stands under [n, l, p].
    let itself = fx.var(1);
    let piece = fx.var(0);
    let call = fx.b.app(itself, &[piece]);
    let scrutinee = fx.var(1);
    let motive = fx.nat_ty();
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, call)],
    );
    let body = fx.with_eq(body, nat);
    let fix = fx.b.fix_of_kind(
        "l",
        FixKind::Function,
        &[state],
        nat,
        body,
        Unfold::Transparent,
    );
    fx.b.app(fix, &[zero])
}

/// `Equal(Natural, zero, loop)`, a type that holds the loop.
fn equal_to_loop(fx: &mut Fx, broken: bool) -> lus_term::ids::TermId {
    let nat = fx.nat_ty();
    let zero = fx.ctor(fx.zero);
    let looped = nat_loop(fx, broken);
    fx.eq_of(nat, zero, looped)
}

/// `f = function (free x: Natural, ghost k: Natural = loop) -> Natural { x }`.
fn in_a_default(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.many("x", nat);
    let looped = nat_loop(&mut fx, broken);
    let k = fx
        .erased("k", nat)
        .with_default(lus_term::term::Default::Given(looped));
    let ty = fx.b.pi(&[x, k], nat);
    let x_use = fx.var(1);
    let body = fx.b.lam(&[x, k], x_use);
    let f = fx.define("f", ty, body, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_loop_that_never_ends_in_a_default_is_refused() {
    in_a_default(true).refused(Why::Recursion);
}

#[test]
fn a_structural_loop_in_a_default_passes() {
    in_a_default(false).accepted();
}

/// `external g: function (free x: Natural, ghost p: Equal(Natural, zero, loop)) -> Natural;`, or a
/// forward declaration of the same type whose definition comes after it.
fn in_a_declared_type(broken: bool, forward: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.many("x", nat);
    let equal = equal_to_loop(&mut fx, broken);
    let p = fx.erased("p", equal);
    let ty = fx.b.pi(&[x, p], nat);
    let kind = if forward {
        GlobalKind::Def
    } else {
        GlobalKind::Extern
    };
    let g = fx.declare("g", ty, None, kind, false);
    if forward {
        let x_use = fx.var(1);
        let body = fx.b.lam(&[x, p], x_use);
        let _ = fx.b.signature.set_global_body(g, body);
    }
    let info = fx.info();
    fx.case(info, g)
}

#[test]
fn a_loop_that_never_ends_in_the_type_of_an_extern_is_refused() {
    in_a_declared_type(true, false).refused(Why::Recursion);
}

#[test]
fn a_structural_loop_in_the_type_of_an_extern_passes() {
    in_a_declared_type(false, false).accepted();
}

#[test]
fn a_loop_that_never_ends_in_the_type_of_a_forward_declaration_is_refused() {
    in_a_declared_type(true, true).refused(Why::Recursion);
}

#[test]
fn a_structural_loop_in_the_type_of_a_forward_declaration_passes() {
    in_a_declared_type(false, true).accepted();
}

/// `public f: function (free x: Natural, ghost p: Equal(Natural, zero, loop)) -> Natural = function
/// (free x: Natural, ghost p: Eq(Natural, zero, loop)) -> Natural { x };`: the loop is in the
/// written type of a definition that has a body.
fn in_the_written_type(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.many("x", nat);
    let equal = equal_to_loop(&mut fx, broken);
    let p = fx.erased("p", equal);
    let ty = fx.b.pi(&[x, p], nat);
    let x_use = fx.var(1);
    let body = fx.b.lam(&[x, p], x_use);
    let f = fx.define("f", ty, body, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_loop_that_never_ends_in_the_written_type_of_a_definition_is_refused() {
    in_the_written_type(true).refused(Why::Recursion);
}

#[test]
fn a_structural_loop_in_the_written_type_of_a_definition_passes() {
    in_the_written_type(false).accepted();
}

/// `T = type T { mk(ghost f: Equal(Natural, zero, loop)); };`
fn in_a_field(broken: bool) -> Case {
    let mut fx = Fx::new();
    let t = fx.b.declare_type("T", &[], &[]);
    let equal = equal_to_loop(&mut fx, broken);
    let f = fx.erased("f", equal);
    fx.b.declare_ctor(t, "mk", &[f], &[]);
    let sort = fx.sort();
    let body = fx.b.type_con(t);
    let global = fx.define("T", sort, body, true);
    let info = fx.info();
    fx.case(info, global)
}

#[test]
fn a_loop_that_never_ends_in_a_field_of_a_constructor_is_refused() {
    in_a_field(true).refused(Why::Recursion);
}

#[test]
fn a_structural_loop_in_a_field_of_a_constructor_passes() {
    in_a_field(false).accepted();
}
