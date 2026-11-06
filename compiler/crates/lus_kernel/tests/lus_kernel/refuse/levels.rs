//! Universe levels: the constraints of the whole program have no cycle through
//! a strict step (`lang.md` 1.4). `Type` used as a value of `Type` at level
//! `k` gives a step from its own level up to `k`.

use lus_kernel::Why;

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

/// What the body of the copy in [`a_copy`] is.
enum Body {
    /// `Type@l2`: the body of `T` at the levels the copy says.
    Renamed,
    /// A variable: no copy of the body of `T`.
    Another,
    /// `Type@m`, at a level the copy does not rename `l` to.
    Elsewhere,
}

/// `T: Type@k = Type@l;` and a copy of it at `k2` and `l2`, used as a value
/// of `T`: `U: T = Copy;`. The copy is checked as a definition at its own
/// levels, and is also `T` at the levels it says (`lang.md` 1.4), since
/// conversion takes the two as one head once those levels are equal. So a
/// body that is no copy of `T`'s, or a sort at another level than the one
/// the copy renames its level to, is refused before its levels are read.
fn a_copy(body: Body) -> Case {
    let mut fx = Fx::new();
    let k = fx.b.level();
    let l = fx.b.level();
    let ty = fx.sort_at(k);
    let base_body = fx.sort_at(l);
    let t = fx.define("T", ty, base_body, true);
    let k2 = fx.b.level();
    let l2 = fx.b.level();
    let copy_ty = fx.sort_at(k2);
    let copy_body = match body {
        Body::Renamed => fx.sort_at(l2),
        Body::Another => fx.var(0),
        Body::Elsewhere => {
            let m = fx.b.level();
            fx.sort_at(m)
        }
    };
    let copy_body = fx.here(copy_body);
    let copy = fx.define("T", copy_ty, copy_body, true);
    fx.b.signature.set_instance(
        copy,
        lus_core::instance::Instance {
            base: t,
            levels: vec![(k, k2), (l, l2)],
        },
    );
    let info = fx.info();
    fx.case(info, copy)
}

#[test]
fn a_copy_that_is_its_definition_but_for_levels_passes() {
    a_copy(Body::Renamed).accepted();
}

#[test]
fn a_copy_with_another_body_is_refused() {
    a_copy(Body::Another).refused(Why::Copy);
}

#[test]
fn a_copy_with_a_sort_at_a_level_it_does_not_rename_to_is_refused() {
    a_copy(Body::Elsewhere).refused(Why::Copy);
}
