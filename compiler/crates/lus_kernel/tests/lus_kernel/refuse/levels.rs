//! Universe levels: the constraints of the whole program have no cycle through
//! a strict step (`lang.md` 1.4). `Type` used as a value of `Type` at level
//! `k` gives a step from its own level up to `k`.

use lus_kernel::Why;
use lus_term::ids::{GlobalId, LevelId, TermId};
use lus_term::level::{LevelContext, Variance};
use lus_term::library::{Found, Known};
use lus_term::signature::GlobalKind;
use lus_term::term::Term;

use crate::fixture::{Case, Fx};

/// `T: Type@l = Type@l;` against `T: Type@k = Type@l;`. The body is a value of
/// its type, so its level is below the type's: with one level for both, the
/// level is below itself.
fn type_in_type(broken: bool) -> Case {
    let mut fx = Fx::new();
    let l = fx.b.level();
    let ty = fx.sort_at(l);
    let body = if broken {
        fx.sort_at(l)
    } else {
        let k = fx.b.level();
        fx.sort_at(k)
    };
    let body = fx.here(body);
    let t = fx.define("T", ty, body, true);
    let info = fx.info();
    fx.case(info, t)
}

#[test]
fn type_as_a_value_of_itself_is_refused() {
    type_in_type(true).refused(Why::Universe);
}

#[test]
fn type_as_a_value_of_a_type_of_its_own_level_passes() {
    type_in_type(false).accepted();
}

/// `A: Type@k = Type@l;` and `B: Type@l = Type@k;` against `B: Type@l =
/// Type@m;`. `A` gives `l < k` and `B` gives `k < l`: a cycle that no one
/// definition shows. The check runs over the constraints of the whole
/// program, so it is refused at the step that closes the cycle, in `B`.
fn two_definitions(broken: bool) -> Case {
    let mut fx = Fx::new();
    let k = fx.b.level();
    let l = fx.b.level();
    let a_ty = fx.sort_at(k);
    let a_body = fx.sort_at(l);
    let _ = fx.define("A", a_ty, a_body, true);
    let b_ty = fx.sort_at(l);
    let b_body = if broken {
        fx.sort_at(k)
    } else {
        let m = fx.b.level();
        fx.sort_at(m)
    };
    let b_body = fx.here(b_body);
    let b = fx.define("B", b_ty, b_body, true);
    let info = fx.info();
    fx.case(info, b)
}

#[test]
fn a_cycle_of_levels_through_two_definitions_is_refused() {
    two_definitions(true).refused(Why::Universe);
}

#[test]
fn two_definitions_whose_levels_only_go_up_pass() {
    two_definitions(false).accepted();
}

/// `T: Type@k = Type@l;` with the scheme `l < k`, read at own levels or at
/// an instance written on the mention (`lang.md` 1.4).
fn polymorphic(fx: &mut Fx) -> (GlobalId, LevelId, LevelId) {
    let k = fx.b.level();
    let l = fx.b.level();
    let ty = fx.sort_at(k);
    let body = fx.sort_at(l);
    let t = fx.define("T", ty, body, true);
    let context = fx.b.signature.add_context(LevelContext {
        levels: vec![k, l],
        edges: vec![(l, k, 1)],
        within: vec![(l, k, 1)],
        variance: vec![Variance::Covariant; 2],
        ..LevelContext::default()
    });
    fx.b.signature.set_context(t, context);
    (t, k, l)
}

/// A mention of `global` that writes the instance `levels`.
fn at_instance(fx: &mut Fx, global: GlobalId, levels: &[LevelId]) -> TermId {
    let sorts: Vec<TermId> = levels.iter().map(|&level| fx.sort_at(level)).collect();
    let instance = fx.b.store.add_terms(&sorts);
    fx.b.add(Term::Global(global, instance))
}

/// `W: T = T;`: `T` unfolds to `Type@l`, and `T` is a value of `Type@k`, so
/// the body asks `k <= l` against `l < k`. At one instance for both
/// mentions, `W: T.{k1, l1} = T.{k1, l1}`, that is a cycle; at two
/// instances, `W: T.{k1, l1} = T.{k2, l2}`, it asks `k2 <= l1` only.
fn a_value_of_itself(instances: bool) -> Case {
    let mut fx = Fx::new();
    let (t, _, _) = polymorphic(&mut fx);
    let levels: Vec<LevelId> = (0..4).map(|_| fx.b.level()).collect();
    let (ty, body) = if instances {
        (
            at_instance(&mut fx, t, &levels[..2]),
            at_instance(&mut fx, t, &levels[2..]),
        )
    } else {
        (
            at_instance(&mut fx, t, &levels[..2]),
            at_instance(&mut fx, t, &levels[..2]),
        )
    };
    let body = fx.here(body);
    let w = fx.define("W", ty, body, true);
    let info = fx.info();
    fx.case(info, w)
}

#[test]
fn a_definition_at_two_instances_is_a_value_of_itself() {
    a_value_of_itself(true).accepted();
}

#[test]
fn a_definition_at_one_instance_is_no_value_of_itself() {
    a_value_of_itself(false).refused_for(Why::Universe);
}

/// What the instance of `T` in [`an_instance`] names.
enum Places {
    /// The levels of the scheme the checker read.
    Own,
    /// A level the scheme says is own, which an earlier global names.
    Earlier,
    /// Levels of a global with no scheme.
    NoScheme,
}

/// `U: Type@m = T.{k2, l2};`. The kernel reads the places of an instance off
/// the checker's scheme and takes each as an own level of its own reading
/// of the scheme: a level an earlier global names was made in an earlier
/// statement, so `O`, which names it outside the context that claims it,
/// is refused; and a global with no scheme takes no instance.
fn an_instance(places: Places) -> Case {
    let mut fx = Fx::new();
    let earlier = fx.b.level();
    let named_earlier = match places {
        Places::Earlier => {
            let above = fx.b.level();
            let ty = fx.sort_at(above);
            let body = fx.sort_at(earlier);
            let body = fx.here(body);
            Some(fx.define("O", ty, body, true))
        }
        _ => None,
    };
    let (t, k, l) = polymorphic(&mut fx);
    match places {
        Places::Own => {}
        Places::Earlier => {
            let ty = fx.sort_at(k);
            let body = fx.sort_at(earlier);
            let named = fx.define("S", ty, body, true);
            let context = fx.b.signature.add_context(LevelContext {
                levels: vec![earlier, k],
                edges: vec![(earlier, k, 1)],
                within: vec![(earlier, k, 1)],
                variance: vec![Variance::Covariant; 2],
                ..LevelContext::default()
            });
            fx.b.signature.set_context(named, context);
            let levels = [fx.b.level(), fx.b.level()];
            let m = fx.b.level();
            let ty = fx.sort_at(m);
            let body = at_instance(&mut fx, named, &levels);
            let _ = fx.define("U", ty, body, true);
            let info = fx.info();
            let o = named_earlier.unwrap_or(named);
            return fx.case(info, o);
        }
        Places::NoScheme => {
            let _ = (k, l);
        }
    }
    let target = match places {
        Places::NoScheme => {
            let k0 = fx.b.level();
            let ty = fx.sort_at(k0);
            let body = fx.sort_at(l);
            fx.define("N", ty, body, true)
        }
        _ => t,
    };
    let levels = [fx.b.level(), fx.b.level()];
    let m = fx.b.level();
    let ty = fx.sort_at(m);
    let body = at_instance(&mut fx, target, &levels);
    let body = fx.here(body);
    let u = fx.define("U", ty, body, true);
    let info = fx.info();
    fx.case(info, u)
}

#[test]
fn an_instance_of_own_levels_passes() {
    an_instance(Places::Own).accepted();
}

#[test]
fn a_level_an_earlier_global_names_is_no_own_level_of_a_later_scheme() {
    an_instance(Places::Earlier).refused(Why::Instance);
}

#[test]
fn an_instance_of_a_global_with_no_scheme_is_refused() {
    an_instance(Places::NoScheme).refused(Why::Instance);
}

/// `O: Type@o2 = Type@o; P: Type@o = Type@x;`, an `external E: Type@o`, and
/// `U: Type@x = E;` against `U: Type@o = E;`. A mention of an `external`
/// stands at new levels only for the levels its statement made (`lang.md`
/// 1.4): `o` is a level of `O`, one at every mention, so `U` asks `o <= x`
/// against `x < o`.
fn an_external_at_an_earlier_level(broken: bool) -> Case {
    let mut fx = Fx::new();
    let (o, o2, x) = (fx.b.level(), fx.b.level(), fx.b.level());
    let ty = fx.sort_at(o2);
    let body = fx.sort_at(o);
    let _ = fx.define("O", ty, body, true);
    let ty = fx.sort_at(o);
    let body = fx.sort_at(x);
    let _ = fx.define("P", ty, body, true);
    let ty = fx.sort_at(o);
    let e = fx.declare("E", ty, None, GlobalKind::Extern, true);
    let ty = if broken { fx.sort_at(x) } else { fx.sort_at(o) };
    let body = fx.b.global(e);
    let body = fx.here(body);
    let u = fx.define("U", ty, body, true);
    let info = fx.info();
    fx.case(info, u)
}

#[test]
fn an_external_at_a_level_an_earlier_global_made_keeps_it() {
    an_external_at_an_earlier_level(true).refused_for(Why::Universe);
}

#[test]
fn an_external_at_a_level_an_earlier_global_made_fits_above_it() {
    an_external_at_an_earlier_level(false).accepted();
}

/// `K = function (T: Type@k) -> Type@m { Type@k }` as a name the library
/// knows, `P: Type@m = Type@x;`, and `U: Type@x = K(Type@j);` against `U` at
/// a level above `m`. The body of `K` reads `k` past its binder, so `K` keeps
/// one level for each own level, `m` too (`lang.md` 1.4): `U` asks
/// `m <= x` against `x < m`.
fn a_known_name_that_reads_its_level(broken: bool) -> Case {
    let mut fx = Fx::new();
    let (k, m, x, j) = (fx.b.level(), fx.b.level(), fx.b.level(), fx.b.level());
    let binder_ty = fx.sort_at(k);
    let binder = fx.erased("T", binder_ty);
    let result = fx.sort_at(m);
    let ty = fx.b.pi(&[binder], result);
    let inner = fx.sort_at(k);
    let body = fx.b.lam(&[binder], inner);
    let known = fx.define("K", ty, body, true);
    fx.b.signature
        .builtins_mut()
        .set(Known::PreludeArrayLength, Found::Global(known));
    let ty = fx.sort_at(m);
    let body = fx.sort_at(x);
    let _ = fx.define("P", ty, body, true);
    let ty = if broken {
        fx.sort_at(x)
    } else {
        let above = fx.b.level();
        fx.sort_at(above)
    };
    let argument = fx.sort_at(j);
    let body = fx.call(known, &[argument]);
    let body = fx.here(body);
    let u = fx.define("U", ty, body, true);
    let info = fx.info();
    fx.case(info, u)
}

#[test]
fn a_known_name_whose_body_reads_its_level_keeps_every_level() {
    a_known_name_that_reads_its_level(true).refused_for(Why::Universe);
}

#[test]
fn a_known_name_whose_body_reads_its_level_is_used_above_it() {
    a_known_name_that_reads_its_level(false).accepted();
}
