//! Typing: one rule for each term, and each global's type is a type and its
//! body has that type.

use lus_core::ids::{GlobalId, MetaId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Term, Unfold};
use lus_kernel::Why;

use crate::fixture::{Case, Fx};

/// `f = function (* n: Nat) -> Nat { n; };`
fn identity(fx: &mut Fx) -> GlobalId {
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let ty = fx.b.pi(&[n], nat);
    let body = fx.var(0);
    let value = fx.b.lam(&[n], body);
    fx.define("f", ty, value, false)
}

/// `tuple (* a: Nat, * b: Nat)`.
fn two_nats(fx: &mut Fx) -> lus_core::ids::TermId {
    let nat = fx.nat_ty();
    let a = fx.many("a", nat);
    let b = fx.many("b", nat);
    fx.b.tuple_ty(&[a, b])
}

/// `Rec = type { rec(* a: u64, tag: u64, * b: u64); };`: the field `tag` is
/// erased, so it occupies no cell and has no path in memory (`lang.md` 2.10).
fn record(fx: &mut Fx) -> lus_core::ids::TypeConId {
    let rec = fx.b.declare_type("Rec", &[], &[]);
    let u64 = fx.u64_ty();
    let a = fx.many("a", u64);
    let tag = fx.erased("tag", u64);
    let b = fx.many("b", u64);
    let _ = fx.b.declare_ctor(rec, "rec", &[a, tag, b], &[]);
    rec
}

// ---- App: each argument has its binder's type ------------------------------

/// `g: Nat = f(unit);` against `g: Nat = f(zero);`.
fn argument(broken: bool) -> Case {
    let mut fx = Fx::new();
    let f = identity(&mut fx);
    let arg = if broken {
        fx.ctor(fx.unit)
    } else {
        fx.ctor(fx.zero)
    };
    let arg = fx.here(arg);
    let call = fx.call(f, &[arg]);
    let nat = fx.nat_ty();
    let g = fx.define("g", nat, call, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn an_argument_of_the_wrong_type_is_refused() {
    argument(true).refused(Why::Mismatch);
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn an_argument_of_its_binders_type_passes() {
    argument(false).accepted();
}

// ---- App: exactly as many arguments as binders ------------------------------

/// `g: Nat = f(zero, zero);` against `g: Nat = f(zero);`.
fn count(broken: bool) -> Case {
    let mut fx = Fx::new();
    let f = identity(&mut fx);
    let zero = fx.ctor(fx.zero);
    let args = if broken { vec![zero, zero] } else { vec![zero] };
    let call = fx.call(f, &args);
    let call = fx.here(call);
    let nat = fx.nat_ty();
    let g = fx.define("g", nat, call, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_call_with_one_argument_too_many_is_refused() {
    count(true).refused(Why::Arity);
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_call_with_one_argument_for_each_binder_passes() {
    count(false).accepted();
}

// ---- Meta: no unknown reaches the kernel -------------------------------------

/// `g: Nat = ?0;` against `g: Nat = zero;`.
fn meta(broken: bool) -> Case {
    let mut fx = Fx::new();
    let body = if broken {
        fx.b.add(Term::Meta(MetaId::new(0)))
    } else {
        fx.ctor(fx.zero)
    };
    let body = fx.here(body);
    let nat = fx.nat_ty();
    let g = fx.define("g", nat, body, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn an_unknown_of_the_elaborator_is_refused() {
    meta(true).refused(Why::Meta);
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn the_term_that_solves_it_passes() {
    meta(false).accepted();
}

// ---- Global: a definition is used after it has a body -----------------------

/// `h: Nat;` with no definition, then `g: Nat = h;`, against `h = zero;`.
fn no_body(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let h = if broken {
        fx.declare("h", nat, None, GlobalKind::Def, false)
    } else {
        let zero = fx.ctor(fx.zero);
        fx.define("h", nat, zero, false)
    };
    let use_of_h = fx.b.global(h);
    let use_of_h = fx.here(use_of_h);
    let g = fx.define("g", nat, use_of_h, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_definition_with_no_body_used_is_refused() {
    no_body(true).refused(Why::NoBody);
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_definition_with_its_body_used_passes() {
    no_body(false).accepted();
}

// ---- Proj: a field of a tuple the tuple has ---------------------------------

/// `function (* t: tuple (* a: Nat, * b: Nat)) -> Nat { t.2; }` against
/// `t.1`.
fn past_the_end(broken: bool) -> Case {
    let mut fx = Fx::new();
    let pair = two_nats(&mut fx);
    let t = fx.many("t", pair);
    let nat = fx.nat_ty();
    let ty = fx.b.pi(&[t], nat);
    let base = fx.var(0);
    let field = if broken {
        fx.b.proj(base, 2, "c")
    } else {
        fx.b.proj(base, 1, "b")
    };
    let field = fx.here(field);
    let value = fx.b.lam(&[t], field);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_projection_past_the_last_field_is_refused() {
    past_the_end(true).refused(Why::Malformed);
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_projection_of_the_last_field_passes() {
    past_the_end(false).accepted();
}

// ---- Tuple: each field has its binder's type --------------------------------

/// `g: tuple (* a: Nat, * b: Nat) = (zero, unit);` against `(zero, zero)`.
fn tuple_field(broken: bool) -> Case {
    let mut fx = Fx::new();
    let pair = two_nats(&mut fx);
    let first = fx.ctor(fx.zero);
    let second = if broken {
        fx.ctor(fx.unit)
    } else {
        fx.ctor(fx.zero)
    };
    let second = fx.here(second);
    let value = fx.b.tuple(pair, &[first, second]);
    let g = fx.define("g", pair, value, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_tuple_with_a_field_of_the_wrong_type_is_refused() {
    tuple_field(true).refused(Why::Mismatch);
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_tuple_whose_fields_have_their_types_passes() {
    tuple_field(false).accepted();
}

// ---- Let: the value has the declared type -----------------------------------

/// `g: Nat = { x: Nat = unit; x; };` against `x: Nat = zero`.
fn let_value(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let value = if broken {
        fx.ctor(fx.unit)
    } else {
        fx.ctor(fx.zero)
    };
    let value = fx.here(value);
    let x = fx.var(0);
    let body = fx.b.let_in("x", nat, value, x);
    let g = fx.define("g", nat, body, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_binding_whose_value_has_not_its_type_is_refused() {
    let_value(true).refused(Why::Mismatch);
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_binding_whose_value_has_its_type_passes() {
    let_value(false).accepted();
}

// ---- Lam: the body has the result of the type it is checked against ---------

/// `f: function (* n: Nat) -> Nat = function (n) { unit; };` against the body
/// `n`. The function is what is checked against the declared type, so the
/// refusal stands at it.
fn lam_body(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let ty = fx.b.pi(&[n], nat);
    let body = if broken { fx.ctor(fx.unit) } else { fx.var(0) };
    let value = fx.b.lam(&[n], body);
    let value = fx.here(value);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_function_whose_body_has_not_its_result_is_refused() {
    lam_body(true).refused(Why::Mismatch);
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_function_whose_body_has_its_result_passes() {
    lam_body(false).accepted();
}

// ---- Fix of kind Loop: the body has the declared result ---------------------

/// `g: Nat = loop l(i: Nat = zero) -> Nat { unit; };` against the body `i`,
/// which leaves the loop at once.
fn loop_body(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let i = fx.many("i", nat);
    // The body stands under [i, l].
    let body = if broken { fx.ctor(fx.unit) } else { fx.var(1) };
    let body = fx.here(body);
    let fix = fx.loop_fix("l", &[i], nat, body, Unfold::Transparent);
    let zero = fx.ctor(fx.zero);
    let value = fx.b.app(fix, &[zero]);
    let g = fx.define("g", nat, value, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_loop_whose_body_has_not_its_result_is_refused() {
    loop_body(true).refused(Why::Mismatch);
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_loop_whose_body_has_its_result_passes() {
    loop_body(false).accepted();
}

// ---- Proj in memory: only a field with a path (lang.md 2.10) ----------------

/// `function (* p: Ptr(Rec)) -> Ptr(u64) { p.tag; }` against `p.b`. `tag` is
/// erased, so it occupies no cell and has no address.
fn memory_path(broken: bool) -> Case {
    let mut fx = Fx::new();
    let rec = record(&mut fx);
    let rec_ty = fx.b.type_con(rec);
    let ptr_rec = fx.ptr_of(rec_ty);
    let p = fx.many("p", ptr_rec);
    let u64 = fx.u64_ty();
    let ptr_u64 = fx.ptr_of(u64);
    let ty = fx.b.pi(&[p], ptr_u64);
    let base = fx.var(0);
    let field = if broken {
        fx.b.proj(base, 1, "tag")
    } else {
        fx.b.proj(base, 2, "b")
    };
    let field = fx.here(field);
    let value = fx.b.lam(&[p], field);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn the_address_of_an_erased_field_is_refused() {
    memory_path(true).refused(Why::Malformed);
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn the_address_of_a_field_with_a_path_passes() {
    memory_path(false).accepted();
}

// ---- A global's type is a type ----------------------------------------------

/// `g: zero = zero;` against `g: Nat = zero;`.
fn global_type(broken: bool) -> Case {
    let mut fx = Fx::new();
    let ty = if broken {
        fx.ctor(fx.zero)
    } else {
        fx.nat_ty()
    };
    let ty = fx.here(ty);
    let body = fx.ctor(fx.zero);
    let g = fx.define("g", ty, body, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_global_whose_type_is_not_a_type_is_refused() {
    global_type(true).refused(Why::Mismatch);
}

#[test]
#[ignore = "the kernel does not type terms yet"]
fn a_global_whose_type_is_a_type_passes() {
    global_type(false).accepted();
}
