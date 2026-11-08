//! Strict positivity (`lang.md` 2.4): a type former occurs in the fields of
//! its constructors only at the head or as the result of a function type,
//! and a parameter the table marks positive is used only there.

use lus_kernel::Why;
use lus_term::ids::{CtorId, GlobalId, TermId, TypeConId};

use crate::fixture::{Case, Fx};

/// The global a `type` expression is bound to: the type former itself, or a
/// function to it when it has parameters. It is erased (`lang.md` 1.3, rule
/// 3).
fn bind_type(fx: &mut Fx, name: &str, type_con: TypeConId, params: usize) -> GlobalId {
    if params == 0 {
        let sort = fx.sort();
        let body = fx.b.type_con(type_con);
        return fx.define(name, sort, body, true);
    }
    let sort = fx.sort();
    let t = fx.erased("T", sort);
    let result = fx.sort();
    let ty = fx.b.pi(&[t], result);
    let t_in_body = fx.var(0);
    let body = fx.type_app(type_con, &[t_in_body]);
    let value = fx.b.lam(&[t], body);
    fx.define(name, ty, value, true)
}

// ---- the type former left of an arrow ----------------------------------------

/// `Bad = type Bad { bad(free f: function (free x: Bad) -> Natural); };` against
/// `Good = type Good { good(free f: function (free x: Natural) -> Good); };`.
fn arrow(broken: bool) -> (Case, CtorId) {
    let mut fx = Fx::new();
    let name = if broken { "Bad" } else { "Good" };
    let own = fx.b.declare_type(name, &[], &[]);
    let own_ty = fx.b.type_con(own);
    let nat = fx.nat_ty();
    let (domain, codomain) = if broken { (own_ty, nat) } else { (nat, own_ty) };
    let x = fx.many("x", domain);
    let field_ty: TermId = fx.b.pi(&[x], codomain);
    let field_ty = fx.here(field_ty);
    let f = fx.many("f", field_ty);
    let ctor_name = if broken { "bad" } else { "good" };
    let ctor = fx.b.declare_ctor(own, ctor_name, &[f], &[]);
    let global = bind_type(&mut fx, name, own, 0);
    let info = fx.info();
    (fx.case(info, global), ctor)
}

#[test]
fn a_type_left_of_an_arrow_in_its_own_field_is_refused() {
    let (case, ctor) = arrow(true);
    case.refused(Why::Positivity { ctor, field: 0 });
}

#[test]
fn a_type_as_the_result_of_a_function_in_its_own_field_passes() {
    arrow(false).0.accepted();
}

// ---- a parameter marked positive and used left of an arrow ------------------

/// `Wrap = type (T: Type) { wrap(free f: function (free x: T) -> Natural); };` with its
/// parameter marked positive, against the same type with it not marked.
fn marked_positive(broken: bool) -> (Case, CtorId) {
    let mut fx = Fx::new();
    let sort = fx.sort();
    let t = fx.erased("T", sort);
    let wrap = fx.b.declare_type("Wrap", &[t], &[]);
    // The field stands under [T].
    let t_in_field = fx.var(0);
    let x = fx.many("x", t_in_field);
    let nat = fx.nat_ty();
    let field_ty = fx.b.pi(&[x], nat);
    let field_ty = fx.here(field_ty);
    let f = fx.many("f", field_ty);
    let ctor = fx.b.declare_ctor(wrap, "wrap", &[f], &[]);
    let global = bind_type(&mut fx, "Wrap", wrap, 1);
    let mut info = fx.info();
    if let Some(entry) = info.positive_params.get_mut(wrap.index() as usize) {
        *entry = vec![broken];
    }
    (fx.case(info, global), ctor)
}

#[test]
fn a_parameter_marked_positive_and_used_left_of_an_arrow_is_refused() {
    let (case, ctor) = marked_positive(true);
    case.refused(Why::Positivity { ctor, field: 0 });
}

#[test]
fn the_same_parameter_not_marked_positive_passes() {
    marked_positive(false).0.accepted();
}

// ---- a type under a parameter that is not marked positive -------------------

/// `Box = type (T: Type) { box(free item: T); };` and `Tree = type Tree {
/// node(free kids: Box(Tree)); };`, with the parameter of `Box` not marked
/// positive, against the same with it marked. A former takes `Tree` in a
/// parameter only when it uses that parameter positively.
fn under_parameter(broken: bool) -> (Case, CtorId) {
    let mut fx = Fx::new();
    let sort = fx.sort();
    let t = fx.erased("T", sort);
    let boxed = fx.b.declare_type("Box", &[t], &[]);
    let t_in_item = fx.var(0);
    let item = fx.many("item", t_in_item);
    let _ = fx.b.declare_ctor(boxed, "box", &[item], &[]);
    let _ = bind_type(&mut fx, "Box", boxed, 1);

    let tree = fx.b.declare_type("Tree", &[], &[]);
    let tree_ty = fx.b.type_con(tree);
    let kids_ty = fx.type_app(boxed, &[tree_ty]);
    let kids_ty = fx.here(kids_ty);
    let kids = fx.many("kids", kids_ty);
    let node = fx.b.declare_ctor(tree, "node", &[kids], &[]);
    let global = bind_type(&mut fx, "Tree", tree, 0);
    let mut info = fx.info();
    if let Some(entry) = info.positive_params.get_mut(boxed.index() as usize) {
        *entry = vec![!broken];
    }
    (fx.case(info, global), node)
}

#[test]
fn a_type_under_a_parameter_not_marked_positive_is_refused() {
    let (case, ctor) = under_parameter(true);
    case.refused(Why::Positivity { ctor, field: 0 });
}

#[test]
fn a_type_under_a_parameter_marked_positive_passes() {
    under_parameter(false).0.accepted();
}

// ---- a type former no global is bound to --------------------------------------

/// `Bad`, or `Good`, as in `arrow`, but with no global bound to it: only the
/// type of `axiom use_it: function (free x: Bad) -> Natural;` mentions it. The former
/// is checked all the same, and its refusal names the global that mentions
/// it.
fn unbound_arrow(broken: bool) -> (Case, CtorId) {
    let mut fx = Fx::new();
    let name = if broken { "Bad" } else { "Good" };
    let own = fx.b.declare_type(name, &[], &[]);
    let own_ty = fx.b.type_con(own);
    let nat = fx.nat_ty();
    let (domain, codomain) = if broken { (own_ty, nat) } else { (nat, own_ty) };
    let x = fx.many("x", domain);
    let field_ty: TermId = fx.b.pi(&[x], codomain);
    let field_ty = fx.here(field_ty);
    let f = fx.many("f", field_ty);
    let ctor = fx.b.declare_ctor(own, "field", &[f], &[]);
    let own_ty = fx.b.type_con(own);
    let x = fx.many("x", own_ty);
    let nat = fx.nat_ty();
    let use_ty = fx.b.pi(&[x], nat);
    let global = fx.declare(
        "use_it",
        use_ty,
        None,
        lus_term::signature::GlobalKind::Extern,
        false,
    );
    let info = fx.info();
    (fx.case(info, global), ctor)
}

#[test]
fn a_type_no_global_is_bound_to_left_of_an_arrow_is_refused() {
    let (case, ctor) = unbound_arrow(true);
    case.refused(Why::Positivity { ctor, field: 0 });
}

#[test]
fn a_type_no_global_is_bound_to_as_the_result_of_a_function_passes() {
    unbound_arrow(false).0.accepted();
}
