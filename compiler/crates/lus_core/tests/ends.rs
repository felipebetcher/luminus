//! What may not end (lang.md 2.8): the table over the globals, and the
//! first place in a term that drops the guarantee, on terms built by hand with
//! `lus_core::testing`.
//!
//! An `unbounded` loop is an `Opaque` `Fix` applied where it is written
//! (lang.md 2.8), so the fixture writes `loop spin() unbounded { spin(); }` as
//! `App(Fix, [])`. The builder gives every term the checker origin, so the
//! tests that ask which place is found first make their `Fix` through the
//! store, with an origin of their own.

use lus_core::check::CheckInfo;
use lus_core::check::ends::{fill_may_not_end, global_may_not_end};
use lus_core::check::ends::{term_may_not_end, term_may_not_end_at};
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::ids::{GlobalId, Mark, Origin, TermId};
use lus_core::signature::{GlobalKind, Signature};
use lus_core::store::TermStore;
use lus_core::term::{FixData, FixKind, Term, Unfold};
use lus_core::testing::{Arm, Builder, Prelude};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The table after the groups were run, in the order the driver gives them:
/// callees first, a cycle as one group.
fn run(store: &TermStore, signature: &Signature, groups: &[&[GlobalId]]) -> CheckInfo {
    let mut info = CheckInfo::default();
    for group in groups {
        ok(fill_may_not_end(store, signature, group, &mut info));
    }
    info
}

/// What the table says about each of `ids`.
fn answers(info: &CheckInfo, ids: &[GlobalId]) -> Vec<bool> {
    ids.iter().map(|&id| global_may_not_end(info, id)).collect()
}

/// `loop name() unbounded { name(); }`, standing at `origin`.
fn unbounded_loop(b: &mut Builder, name: &str, result: TermId, origin: Origin) -> TermId {
    // The body stands under the binders and then the loop itself, so with no
    // parameter the loop is index 0.
    let itself = b.var(0);
    let body = b.app(itself, &[]);
    let name = b.name(name);
    let telescope = b.telescope(&[]);
    let id = b.store.add_fix(FixData {
        name,
        kind: FixKind::Loop,
        telescope,
        result,
        body,
        unfold: Unfold::Opaque,
    });
    let fix = b.add_at(Term::Fix(id), origin);
    b.app(fix, &[])
}

/// A definition whose body is an `unbounded` loop, as `abort` of `lang.md`
/// 2.8 is written.
fn define_spinner(b: &mut Builder, name: &str, ty: TermId, origin: Origin) -> GlobalId {
    let body = unbounded_loop(b, name, ty, origin);
    b.define(name, ty, body)
}

/// A global declared with no body yet, so that two definitions of a cycle can
/// mention each other.
fn forward(b: &mut Builder, name: &str, ty: TermId) -> GlobalId {
    b.declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Def)
}

// ---- the table -------------------------------------------------------------

#[test]
fn a_definition_with_an_unbounded_loop_may_not_end() {
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    let info = run(&p.b.store, &p.b.signature, &[&[spin]]);
    assert!(global_may_not_end(&info, spin));
}

#[test]
fn a_definition_that_mentions_one_that_may_not_end_may_not_end() {
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    // `caller = spin();`
    let body = p.call(spin, &[]);
    let caller = p.b.define("caller", p.nat_ty, body);
    let info = run(&p.b.store, &p.b.signature, &[&[spin], &[caller]]);
    assert_eq!(answers(&info, &[spin, caller]), vec![true, true]);
}

#[test]
fn a_mention_without_a_call_is_enough() {
    // `apply(spin)` hands `spin` to someone who calls it (`lang.md` 2.8), so
    // the name alone counts.
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    let apply = p.b.declare("apply", p.nat_ty);
    let head = p.b.global(apply);
    let name = p.b.global(spin);
    let body = p.b.app(head, &[name]);
    let caller = p.b.define("caller", p.nat_ty, body);
    let info = run(&p.b.store, &p.b.signature, &[&[spin], &[apply], &[caller]]);
    assert_eq!(answers(&info, &[spin, caller]), vec![true, true]);
}

#[test]
fn a_chain_of_three_carries_it_to_the_end() {
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    let middle_body = p.call(spin, &[]);
    let middle = p.b.define("middle", p.nat_ty, middle_body);
    let last_body = p.call(middle, &[]);
    let last = p.b.define("last", p.nat_ty, last_body);
    let info = run(&p.b.store, &p.b.signature, &[&[spin], &[middle], &[last]]);
    assert_eq!(answers(&info, &[spin, middle, last]), vec![true; 3]);
}

#[test]
fn a_cycle_where_one_holds_the_loop_carries_it_to_both() {
    let mut p = Prelude::new(false);
    // `even` mentions `odd`, `odd` mentions `even` and holds the loop, so the
    // two are one group and the fixed point over it says yes to both.
    let even = forward(&mut p.b, "even", p.nat_ty);
    let odd = forward(&mut p.b, "odd", p.nat_ty);
    let even_body = p.call(odd, &[]);
    let spinner = unbounded_loop(&mut p.b, "spin", p.nat_ty, Origin(10));
    let head = p.b.global(even);
    let called = p.b.app(head, &[]);
    let odd_body = p.b.let_in("first", p.nat_ty, spinner, called);
    ok(p.b.signature.set_global_body(even, even_body));
    ok(p.b.signature.set_global_body(odd, odd_body));
    let info = run(&p.b.store, &p.b.signature, &[&[even, odd]]);
    assert_eq!(answers(&info, &[even, odd]), vec![true, true]);
}

#[test]
fn a_cycle_where_none_holds_a_loop_ends() {
    let mut p = Prelude::new(false);
    let even = forward(&mut p.b, "even", p.nat_ty);
    let odd = forward(&mut p.b, "odd", p.nat_ty);
    let even_body = p.call(odd, &[]);
    let odd_body = p.call(even, &[]);
    ok(p.b.signature.set_global_body(even, even_body));
    ok(p.b.signature.set_global_body(odd, odd_body));
    let info = run(&p.b.store, &p.b.signature, &[&[even, odd]]);
    assert_eq!(answers(&info, &[even, odd]), vec![false, false]);
}

#[test]
fn a_total_function_ends() {
    // `add` of the prelude: a global whose value is a transparent `Fix` that
    // calls itself.
    let p = Prelude::new(false);
    let info = run(&p.b.store, &p.b.signature, &[&[p.add]]);
    assert!(!global_may_not_end(&info, p.add));
}

#[test]
fn a_global_with_no_body_ends() {
    // An `extern`, an `axiom` and a forward declaration whose definition has
    // not come yet: nothing is there to hold a loop or a mention.
    let mut p = Prelude::new(false);
    let outside = p.b.declare_global(
        "write",
        p.nat_ty,
        None,
        Unfold::Transparent,
        GlobalKind::Extern,
    );
    let stated = p.b.declare("absurd", p.nat_ty);
    let later = forward(&mut p.b, "later", p.nat_ty);
    let info = run(
        &p.b.store,
        &p.b.signature,
        &[&[outside], &[stated], &[later]],
    );
    assert_eq!(answers(&info, &[outside, stated, later]), vec![false; 3]);
}

#[test]
fn a_global_the_signature_does_not_hold_is_a_fault_of_the_compiler() {
    let p = Prelude::new(false);
    let mut info = CheckInfo::default();
    let missing = GlobalId::new(p.b.signature.global_count());
    assert_eq!(
        fill_may_not_end(&p.b.store, &p.b.signature, &[missing], &mut info),
        Err(CoreError::BadId)
    );
}

#[test]
fn the_table_grows_to_the_ids_it_is_asked_about() {
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    let mut info = CheckInfo::default();
    // The table starts empty, and `add` of the prelude comes before `spin`.
    assert!(info.may_not_end.is_empty());
    assert!(!global_may_not_end(&info, spin));
    ok(fill_may_not_end(
        &p.b.store,
        &p.b.signature,
        &[spin],
        &mut info,
    ));
    assert_eq!(info.may_not_end.len(), spin.index() as usize + 1);
    assert!(global_may_not_end(&info, spin));
    // A global past the end of the table is still a no and not a panic.
    assert!(!global_may_not_end(&info, GlobalId::new(1000)));
}

// ---- where it is in a body -------------------------------------------------

/// The body of a definition, wrapped the way each test asks, and whether the
/// definition may not end.
fn spinner_wrapped(wrap: impl Fn(&mut Prelude, TermId) -> TermId) -> bool {
    let mut p = Prelude::new(false);
    let spinner = unbounded_loop(&mut p.b, "spin", p.nat_ty, Origin(10));
    let body = wrap(&mut p, spinner);
    let it = p.b.define("it", p.nat_ty, body);
    let info = run(&p.b.store, &p.b.signature, &[&[it]]);
    global_may_not_end(&info, it)
}

#[test]
fn a_loop_in_a_branch_of_a_match_is_found() {
    assert!(spinner_wrapped(|p, spinner| {
        let scrutinee = p.unary(1);
        let zero_body = p.unary(0);
        let motive = p.nat_ty;
        let (nat, zero, succ) = (p.nat, p.zero, p.succ);
        p.b.match_on(
            scrutinee,
            nat,
            motive,
            &[(zero, zero_body), (succ, spinner)],
        )
    }));
}

#[test]
fn a_loop_in_the_catch_all_of_a_match_is_found() {
    assert!(spinner_wrapped(|p, spinner| {
        let scrutinee = p.unary(1);
        let zero_body = p.unary(0);
        let motive = p.nat_ty;
        let (nat, zero) = (p.nat, p.zero);
        let arms = [Arm {
            ctor: Some(zero),
            names: &[],
            body: zero_body,
        }];
        p.b.match_full(
            scrutinee,
            Some(nat),
            "scrutinee",
            motive,
            &arms,
            Some(spinner),
        )
    }));
}

#[test]
fn a_loop_in_a_let_is_found() {
    assert!(spinner_wrapped(|p, spinner| {
        let body = p.b.var(0);
        p.b.let_in("first", p.nat_ty, spinner, body)
    }));
}

#[test]
fn a_loop_inside_a_lambda_is_found() {
    // The lambda is only built here, never called. A mention is enough.
    assert!(spinner_wrapped(|p, spinner| {
        let binder = p.b.binder(Mark::Many, "x", p.nat_ty);
        p.b.lam(&[binder], spinner)
    }));
}

#[test]
fn a_loop_inside_an_inner_function_is_found() {
    assert!(spinner_wrapped(|p, spinner| {
        let binder = p.b.binder(Mark::Many, "x", p.nat_ty);
        let result = p.nat_ty;
        p.b.fix("inner", &[binder], result, spinner, Unfold::Transparent)
    }));
}

#[test]
fn a_loop_in_a_type_is_found() {
    // In the type of a binder of a function type. A type is an erased
    // position, and what may not end is not allowed in one (`lang.md` 2.8):
    // usage raises LUS5003 there, and the definition may not end all the same.
    assert!(spinner_wrapped(|p, spinner| {
        let binder = p.b.binder(Mark::Many, "x", spinner);
        let result = p.nat_ty;
        p.b.pi(&[binder], result)
    }));
}

#[test]
fn a_mention_in_a_type_is_found() {
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    // `let x: spin() = 0; x`, whose declared type mentions what may not end.
    let head = p.b.global(spin);
    let ty = p.b.app(head, &[]);
    let value = p.unary(0);
    let body = p.b.var(0);
    let it_body = p.b.let_in("x", ty, value, body);
    let it = p.b.define("it", p.nat_ty, it_body);
    let info = run(&p.b.store, &p.b.signature, &[&[spin], &[it]]);
    assert!(global_may_not_end(&info, it));
}

#[test]
fn a_mention_in_an_erased_argument_is_found() {
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    let erased = p.b.erased("x", p.nat_ty);
    let ty = p.b.pi(&[erased], p.nat_ty);
    let proof = p.b.declare("proof", ty);
    let head = p.b.global(proof);
    let name = p.b.global(spin);
    let it_body = p.b.app(head, &[name]);
    let it = p.b.define("it", p.nat_ty, it_body);
    let info = run(&p.b.store, &p.b.signature, &[&[spin], &[proof], &[it]]);
    assert!(global_may_not_end(&info, it));
}

// ---- the first place -------------------------------------------------------

#[test]
fn the_origin_is_the_loop_itself() {
    let mut p = Prelude::new(false);
    let spinner = unbounded_loop(&mut p.b, "spin", p.nat_ty, Origin(21));
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, spinner)),
        Some(Origin(21))
    );
}

#[test]
fn the_origin_is_the_mention_of_the_global() {
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    let mention = p.b.add_at(Term::Global(spin), Origin(31));
    let term = p.b.app(mention, &[]);
    let info = run(&p.b.store, &p.b.signature, &[&[spin]]);
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(31))
    );
}

#[test]
fn a_term_with_none_of_the_two_gives_nothing() {
    let mut p = Prelude::new(false);
    let term = p.unary(3);
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        None
    );
}

#[test]
fn a_mention_of_a_global_the_table_does_not_reach_gives_nothing() {
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    let term = p.call(spin, &[]);
    // The table is shorter than the id asked about: a pass grows it, and
    // before it does the answer is no.
    let info = CheckInfo::default();
    assert!(info.may_not_end.len() <= spin.index() as usize);
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        None
    );
}

#[test]
fn the_value_of_a_let_comes_before_its_body() {
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    let info = run(&p.b.store, &p.b.signature, &[&[spin]]);
    let spinner = unbounded_loop(&mut p.b, "other", p.nat_ty, Origin(41));
    let mention = p.b.add_at(Term::Global(spin), Origin(42));
    let body = p.b.app(mention, &[]);
    let term = p.b.let_in("x", p.nat_ty, spinner, body);
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(41))
    );
}

#[test]
fn the_body_of_a_let_is_reached_when_its_value_holds_nothing() {
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    let info = run(&p.b.store, &p.b.signature, &[&[spin]]);
    let value = p.unary(0);
    let mention = p.b.add_at(Term::Global(spin), Origin(42));
    let body = p.b.app(mention, &[]);
    let term = p.b.let_in("x", p.nat_ty, value, body);
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(42))
    );
}

#[test]
fn the_type_of_a_let_comes_before_its_value() {
    let mut p = Prelude::new(false);
    let mention_first = unbounded_loop(&mut p.b, "in_the_type", p.nat_ty, Origin(51));
    let spinner = unbounded_loop(&mut p.b, "in_the_value", p.nat_ty, Origin(52));
    let body = p.unary(0);
    let term = p.b.let_in("x", mention_first, spinner, body);
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(51))
    );
}

#[test]
fn the_callee_comes_before_the_arguments() {
    let mut p = Prelude::new(false);
    let callee = unbounded_loop(&mut p.b, "callee", p.nat_ty, Origin(61));
    let argument = unbounded_loop(&mut p.b, "argument", p.nat_ty, Origin(62));
    let term = p.b.app(callee, &[argument]);
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(61))
    );
}

#[test]
fn the_arguments_are_taken_in_order() {
    let mut p = Prelude::new(false);
    let head = p.b.global(p.add);
    let first = p.unary(0);
    let second = unbounded_loop(&mut p.b, "second", p.nat_ty, Origin(71));
    let third = unbounded_loop(&mut p.b, "third", p.nat_ty, Origin(72));
    let term = p.b.app(head, &[first, second, third]);
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(71))
    );
}

#[test]
fn the_scrutinee_and_the_motive_come_before_the_branches() {
    let mut p = Prelude::new(false);
    let motive = unbounded_loop(&mut p.b, "in_the_motive", p.nat_ty, Origin(81));
    let in_branch = unbounded_loop(&mut p.b, "in_a_branch", p.nat_ty, Origin(82));
    let scrutinee = p.unary(1);
    let zero_body = p.unary(0);
    let (nat, zero, succ) = (p.nat, p.zero, p.succ);
    let term = p.b.match_on(
        scrutinee,
        nat,
        motive,
        &[(zero, zero_body), (succ, in_branch)],
    );
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(81))
    );
}

#[test]
fn the_branches_come_before_the_catch_all() {
    let mut p = Prelude::new(false);
    let in_branch = unbounded_loop(&mut p.b, "in_a_branch", p.nat_ty, Origin(91));
    let in_default = unbounded_loop(&mut p.b, "in_the_default", p.nat_ty, Origin(92));
    let scrutinee = p.unary(1);
    let motive = p.nat_ty;
    let (nat, zero) = (p.nat, p.zero);
    let arms = [Arm {
        ctor: Some(zero),
        names: &[],
        body: in_branch,
    }];
    let term = p.b.match_full(
        scrutinee,
        Some(nat),
        "scrutinee",
        motive,
        &arms,
        Some(in_default),
    );
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(91))
    );
}

#[test]
fn the_binders_of_a_function_come_before_its_body() {
    let mut p = Prelude::new(false);
    let in_the_type = unbounded_loop(&mut p.b, "in_the_type", p.nat_ty, Origin(101));
    let in_the_body = unbounded_loop(&mut p.b, "in_the_body", p.nat_ty, Origin(102));
    let binder = p.b.binder(Mark::Many, "x", in_the_type);
    let term = p.b.lam(&[binder], in_the_body);
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(101))
    );
}

#[test]
fn a_loop_is_found_before_what_is_inside_it() {
    // The `unbounded` is written on the loop, so that is the place the error
    // points at, whatever the body holds.
    let mut p = Prelude::new(false);
    let spin = define_spinner(&mut p.b, "spin", p.nat_ty, Origin(10));
    let info = run(&p.b.store, &p.b.signature, &[&[spin]]);
    let mention = p.b.add_at(Term::Global(spin), Origin(111));
    let inside = p.b.app(mention, &[]);
    let name = p.b.name("outer");
    let telescope = p.b.telescope(&[]);
    let result = p.nat_ty;
    let id = p.b.store.add_fix(FixData {
        name,
        kind: FixKind::Loop,
        telescope,
        result,
        body: inside,
        unfold: Unfold::Opaque,
    });
    let term = p.b.add_at(Term::Fix(id), Origin(112));
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(112))
    );
}

#[test]
fn the_type_of_a_tuple_comes_before_its_fields() {
    let mut p = Prelude::new(false);
    let in_the_type = unbounded_loop(&mut p.b, "in_the_type", p.nat_ty, Origin(121));
    let in_a_field = unbounded_loop(&mut p.b, "in_a_field", p.nat_ty, Origin(122));
    let term = p.b.tuple(in_the_type, &[in_a_field]);
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(121))
    );
    // And a field is reached when the type holds nothing.
    let ty = p.b.tuple_ty(&[]);
    let term = p.b.tuple(ty, &[in_a_field]);
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(122))
    );
}

#[test]
fn a_projection_goes_through_to_its_base() {
    let mut p = Prelude::new(false);
    let spinner = unbounded_loop(&mut p.b, "spin", p.nat_ty, Origin(131));
    let term = p.b.proj(spinner, 0, "first");
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        Some(Origin(131))
    );
}

#[test]
fn a_transparent_fix_is_walked_and_not_taken_for_a_loop() {
    let mut p = Prelude::new(false);
    let binder = p.b.binder(Mark::Many, "x", p.nat_ty);
    let body = p.b.var(1);
    let result = p.nat_ty;
    let term =
        p.b.fix("total", &[binder], result, body, Unfold::Transparent);
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(&p.b.store, &p.b.signature, &info, term)),
        None
    );
}

// ---- what cannot be --------------------------------------------------------

#[test]
fn a_term_the_store_does_not_hold_is_a_fault_of_the_compiler() {
    let p = Prelude::new(false);
    let info = CheckInfo::default();
    let missing = TermId::new(p.b.store.term_count());
    assert_eq!(
        term_may_not_end(&p.b.store, &p.b.signature, &info, missing),
        Err(CoreError::BadId)
    );
}

#[test]
fn a_walk_that_starts_past_the_limit_gives_too_deep() {
    let mut p = Prelude::new(false);
    let term = p.unary(0);
    let info = CheckInfo::default();
    assert_eq!(
        term_may_not_end_at(&p.b.store, &p.b.signature, &info, term, MAX_DEPTH),
        Err(CoreError::TooDeep)
    );
}

#[test]
fn a_deep_term_is_walked_to_its_end_and_no_deeper() {
    let found = lus_testkit::with_big_stack(|| {
        let mut p = Prelude::new(false);
        let spinner = unbounded_loop(&mut p.b, "spin", p.nat_ty, Origin(141));
        // One `Proj` for each step, so the walk goes down as many times.
        let mut deep = spinner;
        for _ in 0..MAX_DEPTH - 2 {
            deep = p.b.proj(deep, 0, "first");
        }
        let info = CheckInfo::default();
        let found = ok(term_may_not_end(&p.b.store, &p.b.signature, &info, deep));
        // Two steps more and the walk gives up instead of growing the stack.
        for _ in 0..3 {
            deep = p.b.proj(deep, 0, "first");
        }
        assert_eq!(
            term_may_not_end(&p.b.store, &p.b.signature, &info, deep),
            Err(CoreError::TooDeep)
        );
        found
    });
    assert_eq!(found, Some(Origin(141)));
}
