//! `constant` and keys (`lang.md` 2.15): a `constant` carries the value form its
//! closed term computes to, and a key is given, at a call that runs, a value
//! form or such a `constant`. What the key's argument holds counts at the class
//! of the key's type, since the callee uses its value where it uses the key.

use lus_kernel::Why;
use lus_term::ids::{Class, CtorId, GlobalId, TermId, TypeConId};
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, Written};

use crate::fixture::{Case, Fx};

/// `name = function (binders) -> result { body };`, which runs.
fn function(fx: &mut Fx, name: &str, binders: &[Binder], result: TermId, body: TermId) -> GlobalId {
    let ty = fx.b.pi(binders, result);
    let value = fx.b.lam(binders, body);
    fx.define(name, ty, value, false)
}

/// `external name: function (binders) -> result;`.
fn external(fx: &mut Fx, name: &str, binders: &[Binder], result: TermId) -> GlobalId {
    let ty = fx.b.pi(binders, result);
    fx.declare(name, ty, None, GlobalKind::Extern, false)
}

/// A binder `name: constant ty`, a key.
fn key(fx: &mut Fx, name: &str, ty: TermId) -> Binder {
    let mut binder = fx.many(name, ty);
    binder.key = true;
    binder
}

/// `not = function (b: Bool) -> Bool { match b { yes => no, no => yes } }`.
fn not(fx: &mut Fx) -> GlobalId {
    let bool_ty = fx.b.type_con(fx.boolean);
    let b = fx.many("b", bool_ty);
    let scrutinee = fx.var(0);
    let (no, yes) = (fx.ctor(fx.no), fx.ctor(fx.yes));
    let body = fx.b.match_on(
        scrutinee,
        fx.boolean,
        bool_ty,
        &[(fx.yes, no), (fx.no, yes)],
    );
    let body = fx.with_eq(body, bool_ty);
    function(fx, "not", &[b], bool_ty, body)
}

// ---- a `constant` is the value form of its term ---------------------------------

/// How a test breaks the `constant` of `g: Bool = constant not(yes);`.
#[derive(Clone, Copy)]
enum Broken {
    /// Nothing: the value form is `no`.
    Nothing,
    /// The value form is `yes`, which the term does not compute to.
    Value,
    /// The value form is the term again, which is no value form.
    Form,
    /// The term is `flip(yes)`, an external with no equation: it is stuck.
    Stuck,
    /// The value form is `3`, a value of another type than the term's.
    Other,
}

fn constant(broken: Broken) -> Case {
    let mut fx = Fx::new();
    let not = not(&mut fx);
    let bool_ty = fx.b.type_con(fx.boolean);
    let b = fx.many("b", bool_ty);
    let flip = external(&mut fx, "flip", &[b], bool_ty);
    let yes = fx.ctor(fx.yes);
    let head = match broken {
        Broken::Stuck => flip,
        _ => not,
    };
    let written = fx.call(head, &[yes]);
    let form = match broken {
        Broken::Nothing | Broken::Stuck => fx.ctor(fx.no),
        Broken::Value => fx.ctor(fx.yes),
        Broken::Form => fx.call(not, &[yes]),
        Broken::Other => fx.b.u64_lit(3),
    };
    let value = fx.b.const_of(written, form);
    let value = fx.here(value);
    let g = fx.define("g", bool_ty, value, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
fn a_const_that_carries_the_value_of_its_term_passes() {
    constant(Broken::Nothing).accepted();
}

#[test]
fn a_const_whose_value_form_is_not_what_its_term_computes_is_refused() {
    constant(Broken::Value).refused(Why::Const);
}

#[test]
fn a_const_that_carries_no_value_form_is_refused() {
    constant(Broken::Form).refused(Why::Const);
}

#[test]
fn a_const_whose_term_is_stuck_is_refused() {
    constant(Broken::Stuck).refused(Why::Const);
}

/// The value form a `constant` carries is a value of the term's type
/// (`lang.md` 2.15): `3` is no `Bool`.
#[test]
fn a_const_whose_value_form_is_of_another_type_is_refused() {
    constant(Broken::Other).refused_for(Why::Mismatch);
}

/// `h = function (b: Bool) -> Bool { constant not(b) }`, which carries `no`,
/// against `constant not(yes)`.
fn open_term(broken: bool) -> Case {
    let mut fx = Fx::new();
    let not = not(&mut fx);
    let bool_ty = fx.b.type_con(fx.boolean);
    let b = fx.many("b", bool_ty);
    let arg = if broken { fx.var(0) } else { fx.ctor(fx.yes) };
    let written = fx.call(not, &[arg]);
    let form = fx.ctor(fx.no);
    let value = fx.b.const_of(written, form);
    let value = fx.here(value);
    let h = function(&mut fx, "h", &[b], bool_ty, value);
    let info = fx.info();
    fx.case(info, h)
}

#[test]
fn a_const_whose_term_mentions_a_runtime_variable_is_refused() {
    open_term(true).refused(Why::Const);
}

#[test]
fn a_const_whose_term_is_closed_passes() {
    open_term(false).accepted();
}

// ---- a key is given a value form or a `constant` -------------------------------

/// `One = linear type { mk; }`: owned, and a value form with no token inside.
fn owned_tag(fx: &mut Fx) -> (TypeConId, CtorId) {
    let one = fx.b.declare_type_of("One", &[], &[], Some(Class::One));
    let mk = fx.b.declare_ctor(one, "mk", &[], &[]);
    (one, mk)
}

/// `external spend: function (t: ty) -> u64;` and
/// `use_key = function (x: u64, k: constant ty) -> u64 { spend(k) }`, which uses
/// the key's value once at runtime. Both are actions where `ty` is of class
/// `linear` (rule 6 of `lang.md` 1.3), and `owned` says so.
fn through_a_key(fx: &mut Fx, ty: TermId, owned: bool) -> (GlobalId, GlobalId) {
    let u64 = fx.u64_ty();
    let t = fx.many("t", ty);
    let spend = external(fx, "spend", &[t], u64);
    let x = fx.many("x", u64);
    let k = key(fx, "k", ty);
    let k_var = fx.var(0);
    let body = fx.call(spend, &[k_var]);
    let use_key = function(fx, "use_key", &[x, k], u64, body);
    if owned {
        fx.action(spend);
        fx.action(use_key);
    }
    (spend, use_key)
}

/// The program of a token spent twice, once through a key of class `linear`:
/// `external make: function () -> Token; run = function (x: u64) -> u64 {
/// t = make(); a = use_key(x, k = t); spend(t) }`, against `k = mk` of the
/// type `One`, a value form, and no second `spend`.
fn token(broken: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let x = fx.many("x", u64);
    let body = if broken {
        let token = fx.b.global(fx.token);
        let make = external(&mut fx, "make", &[], token);
        fx.action(make);
        let (spend, use_key) = through_a_key(&mut fx, token, true);
        // Under [x, t]: `use_key(x, k = t)`; under [x, t, a]: `spend(t)`.
        let (x_var, t_var) = (fx.var(1), fx.var(0));
        let t_var = fx.here(t_var);
        let call = fx.call(use_key, &[x_var, t_var]);
        let t_again = fx.var(1);
        let spent = fx.call(spend, &[t_again]);
        let rest = fx.binding("a", Written::None, u64, call, spent);
        let made = fx.call(make, &[]);
        fx.binding("t", Written::None, token, made, rest)
    } else {
        let (one, mk) = owned_tag(&mut fx);
        let one_ty = fx.b.type_con(one);
        let (_, use_key) = through_a_key(&mut fx, one_ty, true);
        let x_var = fx.var(0);
        let tag = fx.ctor(mk);
        let tag = fx.here(tag);
        fx.call(use_key, &[x_var, tag])
    };
    let run = function(&mut fx, "run", &[x], u64, body);
    fx.action(run);
    let info = fx.info();
    fx.case(info, run)
}

#[test]
fn a_token_given_to_a_key_of_class_one_is_refused() {
    token(true).refused(Why::Const);
}

#[test]
fn a_value_form_given_to_a_key_of_class_one_passes() {
    token(false).accepted();
}

/// `run = function (x: u64) -> u64 { o = mk; a = use_key(x, k = o);
/// spend(o) }` against `a = use_key(x, k = mk)`: a name bound to a value
/// form is a value form, and given to a key of class `linear` it is used there
/// once, since the callee uses the key's value (`lang.md` 2.15).
fn owned_name(broken: bool) -> Case {
    let mut fx = Fx::new();
    let u64 = fx.u64_ty();
    let (one, mk) = owned_tag(&mut fx);
    let one_ty = fx.b.type_con(one);
    let (spend, use_key) = through_a_key(&mut fx, one_ty, true);
    let x = fx.many("x", u64);
    // Under [x, o]: `use_key(x, k = ...)`; under [x, o, a]: `spend(o)`.
    let x_var = fx.var(1);
    let given = if broken { fx.var(0) } else { fx.ctor(mk) };
    let call = fx.call(use_key, &[x_var, given]);
    let o_again = fx.var(1);
    let o_again = fx.here(o_again);
    let spent = fx.call(spend, &[o_again]);
    let rest = fx.binding("a", Written::None, u64, call, spent);
    let tag = fx.ctor(mk);
    let body = fx.binding("o", Written::None, one_ty, tag, rest);
    let run = function(&mut fx, "run", &[x], u64, body);
    fx.action(run);
    let info = fx.info();
    fx.case(info, run)
}

#[test]
fn an_owned_name_given_to_a_key_and_used_again_is_refused() {
    owned_name(true).refused(Why::Marks);
}

#[test]
fn an_owned_name_used_once_beside_a_key_given_a_value_form_passes() {
    owned_name(false).accepted();
}

/// `run = function (x: u64) -> u64 { use_key(x, k = constant not(yes)) }`
/// against `k = not(yes)`, a closed term that is neither a value form nor a
/// `constant`, with `use_key` over `Bool`.
fn closed_argument(broken: bool) -> Case {
    let mut fx = Fx::new();
    let not = not(&mut fx);
    let bool_ty = fx.b.type_con(fx.boolean);
    let (_, use_key) = through_a_key(&mut fx, bool_ty, false);
    let u64 = fx.u64_ty();
    let x = fx.many("x", u64);
    let yes = fx.ctor(fx.yes);
    let written = fx.call(not, &[yes]);
    let given = if broken {
        written
    } else {
        let no = fx.ctor(fx.no);
        fx.b.const_of(written, no)
    };
    let given = fx.here(given);
    let x_var = fx.var(0);
    let body = fx.call(use_key, &[x_var, given]);
    let run = function(&mut fx, "run", &[x], u64, body);
    let info = fx.info();
    fx.case(info, run)
}

#[test]
fn a_key_given_a_closed_computation_is_refused() {
    closed_argument(true).refused(Why::Const);
}

#[test]
fn a_key_given_a_const_passes() {
    closed_argument(false).accepted();
}

// ---- a key given on as a key -------------------------------------------------

/// `run = function (x: u64, n: constant Bool) -> u64 { use_key(x, k = constant n) }`,
/// where the `constant` carries `n` itself: each copy of `run` has the value form
/// of its key there. Against `n: Bool`, a variable of the program.
fn key_given_on(broken: bool) -> Case {
    let mut fx = Fx::new();
    let bool_ty = fx.b.type_con(fx.boolean);
    let (_, use_key) = through_a_key(&mut fx, bool_ty, false);
    let u64 = fx.u64_ty();
    let x = fx.many("x", u64);
    let n = if broken {
        fx.many("n", bool_ty)
    } else {
        key(&mut fx, "n", bool_ty)
    };
    let (written, form) = (fx.var(0), fx.var(0));
    let given = fx.b.const_of(written, form);
    let given = fx.here(given);
    let x_var = fx.var(1);
    let body = fx.call(use_key, &[x_var, given]);
    let run = function(&mut fx, "run", &[x, n], u64, body);
    let info = fx.info();
    fx.case(info, run)
}

#[test]
fn a_key_given_the_key_of_its_caller_passes() {
    key_given_on(false).accepted();
}

#[test]
fn a_const_that_carries_a_variable_of_the_program_is_refused() {
    key_given_on(true).refused(Why::Const);
}
