//! Recursion and the table of what may not end (`lang.md` 2.8, 2.14), on
//! definitions built by hand.

use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, Mark, Origin, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{FixKind, Term, Unfold};
use lus_core::testing::{Arm, Prelude};
use lus_kernel::ending::{Cycles, check_ending};
use lus_kernel::{Kernel, Refusal, Why};

/// The table entries a test gives: which globals may not end, which are
/// erased.
#[derive(Default)]
struct Table {
    may_not_end: Vec<GlobalId>,
    erased: Vec<GlobalId>,
}

/// The check of `id` among `globals`, in a program with the table given.
fn check(p: &Prelude, table: &Table, globals: &[GlobalId], id: GlobalId) -> Result<(), Refusal> {
    let count = p.b.signature.global_count() as usize;
    let mut info = CheckInfo {
        may_not_end: vec![false; count],
        erased: vec![false; count],
        ..CheckInfo::default()
    };
    for id in &table.may_not_end {
        info.may_not_end[id.index() as usize] = true;
    }
    for id in &table.erased {
        info.erased[id.index() as usize] = true;
    }
    let mut kernel = Kernel::new(&p.b.store, &p.b.signature, &info);
    kernel.global = id;
    let cycles = Cycles::of(&kernel, globals)?;
    check_ending(&mut kernel, &cycles, id)
}

fn why(result: Result<(), Refusal>) -> Option<Why> {
    result.err().map(|refusal| refusal.why)
}

fn origin(result: Result<(), Refusal>) -> Option<Origin> {
    result.err().map(|refusal| refusal.origin)
}

/// `function (n: Nat) -> Nat`.
fn nat_to_nat(p: &mut Prelude) -> TermId {
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    p.b.pi(&[n], p.nat_ty)
}

/// A global of type `function (n: Nat) -> Nat` whose body comes later, so
/// that the body can name it.
fn declare(p: &mut Prelude, name: &str) -> GlobalId {
    let ty = nat_to_nat(p);
    p.b.declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Def)
}

/// `function (n: Nat) { match n { zero => zero, succ(m) => step } }`, with
/// `step` made under `[n, m]`.
fn by_cases(p: &mut Prelude, step: impl FnOnce(&mut Prelude) -> TermId) -> TermId {
    let scrutinee = p.b.var(0);
    let zero = p.b.ctor(p.zero);
    let succ_body = step(p);
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, zero), (p.succ, succ_body)],
    );
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    p.b.lam(&[n], body)
}

/// `double(n)`, a global that calls itself on `arg`, made under `[n, m]`.
fn double(p: &mut Prelude, arg: u32, at: Origin) -> GlobalId {
    let id = declare(p, "double");
    let body = by_cases(p, |p| {
        let head = p.b.global(id);
        let arg = p.b.var(arg);
        let range = p.b.store.add_terms(&[arg]);
        let call = p.b.add_at(Term::App(head, range), at);
        let once = p.successor(call);
        p.successor(once)
    });
    let _ = p.b.signature.set_global_body(id, body);
    id
}

// ---- recursion of globals ------------------------------------------------------

#[test]
fn a_call_on_a_piece_of_the_parameter_passes() {
    let mut p = Prelude::new(false);
    let id = double(&mut p, 0, Origin(4));
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

#[test]
fn a_local_function_on_a_piece_passes() {
    // `add` of the prelude: a global whose value is a local function.
    let p = Prelude::new(false);
    assert_eq!(check(&p, &Table::default(), &[p.add], p.add), Ok(()));
}

#[test]
fn a_call_on_the_parameter_itself_is_refused() {
    let mut p = Prelude::new(false);
    let id = double(&mut p, 1, Origin(4));
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(4)));
}

#[test]
fn a_piece_rebuilt_with_a_constructor_is_refused() {
    let mut p = Prelude::new(false);
    let id = declare(&mut p, "grow");
    let body = by_cases(&mut p, |p| {
        let piece = p.b.var(0);
        let rebuilt = p.successor(piece);
        p.call(id, &[rebuilt])
    });
    let _ = p.b.signature.set_global_body(id, body);
    assert_eq!(
        why(check(&p, &Table::default(), &[id], id)),
        Some(Why::Recursion)
    );
}

#[test]
fn a_binding_of_a_piece_is_a_piece() {
    // succ(m) => { k = m; again(k) }
    let mut p = Prelude::new(false);
    let id = declare(&mut p, "again");
    let body = by_cases(&mut p, |p| {
        let value = p.b.var(0);
        // Under [n, m, k].
        let k = p.b.var(0);
        let call = p.call(id, &[k]);
        p.b.let_in("k", p.nat_ty, value, call)
    });
    let _ = p.b.signature.set_global_body(id, body);
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

#[test]
fn the_recursion_may_be_on_the_second_parameter() {
    // skip(a, b) = match b { zero => a, succ(c) => skip(a, c) }
    let mut p = Prelude::new(false);
    let a = p.b.binder(Mark::Many, "a", p.nat_ty);
    let second = p.b.binder(Mark::Many, "b", p.nat_ty);
    let ty = p.b.pi(&[a, second], p.nat_ty);
    let id =
        p.b.declare_global("skip", ty, None, Unfold::Transparent, GlobalKind::Def);
    // Under [a, b]; the branch is under [a, b, c].
    let scrutinee = p.b.var(0);
    let first = p.b.var(1);
    let a_in_branch = p.b.var(2);
    let c = p.b.var(0);
    let call = p.call(id, &[a_in_branch, c]);
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, first), (p.succ, call)],
    );
    let lam = p.b.lam(&[a, second], body);
    let _ = p.b.signature.set_global_body(id, lam);
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

#[test]
fn a_self_name_passed_as_a_value_is_refused() {
    // f(n) = apply(f, n), with `apply` an axiom.
    let mut p = Prelude::new(false);
    let fn_ty = nat_to_nat(&mut p);
    let g = p.b.binder(Mark::Many, "g", fn_ty);
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let apply_ty = p.b.pi(&[g, n], p.nat_ty);
    let apply = p.b.declare("apply", apply_ty);
    let id = declare(&mut p, "f");
    let itself = p.b.add_at(Term::Global(id), Origin(6));
    let n = p.b.var(0);
    let body = p.call(apply, &[itself, n]);
    let binder = p.b.binder(Mark::Many, "n", p.nat_ty);
    let lam = p.b.lam(&[binder], body);
    let _ = p.b.signature.set_global_body(id, lam);
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(6)));
}

#[test]
fn two_globals_of_a_cycle_pass_pieces_to_each_other() {
    let mut p = Prelude::new(false);
    let even = declare(&mut p, "even");
    let odd = declare(&mut p, "odd");
    let even_body = by_cases(&mut p, |p| {
        let m = p.b.var(0);
        p.call(odd, &[m])
    });
    let odd_body = by_cases(&mut p, |p| {
        let m = p.b.var(0);
        p.call(even, &[m])
    });
    let _ = p.b.signature.set_global_body(even, even_body);
    let _ = p.b.signature.set_global_body(odd, odd_body);
    let globals = [even, odd];
    assert_eq!(check(&p, &Table::default(), &globals, even), Ok(()));
    assert_eq!(check(&p, &Table::default(), &globals, odd), Ok(()));
}

#[test]
fn a_cycle_that_passes_the_parameter_itself_is_refused() {
    let mut p = Prelude::new(false);
    let even = declare(&mut p, "even");
    let odd = declare(&mut p, "odd");
    let even_body = by_cases(&mut p, |p| {
        let m = p.b.var(0);
        p.call(odd, &[m])
    });
    let odd_body = by_cases(&mut p, |p| {
        let n = p.b.var(1);
        p.call(even, &[n])
    });
    let _ = p.b.signature.set_global_body(even, even_body);
    let _ = p.b.signature.set_global_body(odd, odd_body);
    let globals = [even, odd];
    // Every global of the cycle answers for the cycle.
    assert_eq!(
        why(check(&p, &Table::default(), &globals, even)),
        Some(Why::Recursion)
    );
    assert_eq!(
        why(check(&p, &Table::default(), &globals, odd)),
        Some(Why::Recursion)
    );
}

// ---- local functions and loops -------------------------------------------------

/// A global whose value is the loop `walk(n: Nat)` started at `zero`, with
/// the body of the `succ` case made under `[n, walk, k]`.
fn looping(p: &mut Prelude, unfold: Unfold, step: impl FnOnce(&mut Prelude) -> TermId) -> GlobalId {
    let scrutinee = p.b.var(1);
    let zero = p.b.ctor(p.zero);
    let succ_body = step(p);
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, zero), (p.succ, succ_body)],
    );
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let fix =
        p.b.fix_of_kind("walk", FixKind::Loop, &[n], p.nat_ty, body, unfold);
    let start = p.b.ctor(p.zero);
    let value = p.b.app(fix, &[start]);
    p.b.define("walked", p.nat_ty, value)
}

/// `walk(k)` under `[n, walk, k]`, standing at `at`.
fn walk_call(p: &mut Prelude, at: Origin) -> TermId {
    let head = p.b.var(1);
    let k = p.b.var(0);
    let range = p.b.store.add_terms(&[k]);
    p.b.add_at(Term::App(head, range), at)
}

#[test]
fn a_loop_called_in_tail_position_passes() {
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| walk_call(p, Origin(3)));
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

#[test]
fn a_loop_called_not_in_tail_position_is_refused() {
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        let call = walk_call(p, Origin(3));
        p.successor(call)
    });
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(3)));
}

#[test]
fn an_unbounded_loop_still_calls_in_tail_position_only() {
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Opaque, |p| {
        let call = walk_call(p, Origin(3));
        p.successor(call)
    });
    let table = Table {
        may_not_end: vec![id],
        ..Table::default()
    };
    assert_eq!(why(check(&p, &table, &[id], id)), Some(Why::Recursion));
}

#[test]
fn an_unbounded_loop_owes_no_piece() {
    // walk(n) { walk(n) } unbounded: in tail position, on no piece.
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Opaque, |p| {
        let head = p.b.var(1);
        let n = p.b.var(2);
        p.b.app(head, &[n])
    });
    let table = Table {
        may_not_end: vec![id],
        ..Table::default()
    };
    assert_eq!(check(&p, &table, &[id], id), Ok(()));
}

#[test]
fn a_loop_name_called_in_its_argument_is_refused() {
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        let inner = walk_call(p, Origin(8));
        let head = p.b.var(1);
        p.b.app(head, &[inner])
    });
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(8)));
}

#[test]
fn a_loop_name_called_inside_a_lambda_is_refused() {
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        // function (x: Nat) { walk(k) }, under [n, walk, k, x].
        let head = p.b.var(2);
        let k = p.b.var(1);
        let call = p.b.app(head, &[k]);
        let x = p.b.binder(Mark::Many, "x", p.nat_ty);
        p.b.lam(&[x], call)
    });
    assert_eq!(
        why(check(&p, &Table::default(), &[id], id)),
        Some(Why::Recursion)
    );
}

#[test]
fn a_loop_name_as_a_value_is_refused() {
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| p.b.var(1));
    assert_eq!(
        why(check(&p, &Table::default(), &[id], id)),
        Some(Why::Recursion)
    );
}

#[test]
fn a_loop_with_no_state_calls_itself_by_its_bare_name() {
    // loop spin() unbounded { spin() }
    let mut p = Prelude::new(false);
    let call = p.b.var(0);
    let fix =
        p.b.fix_of_kind("spin", FixKind::Loop, &[], p.nat_ty, call, Unfold::Opaque);
    let id = p.b.define("spin", p.nat_ty, fix);
    let table = Table {
        may_not_end: vec![id],
        ..Table::default()
    };
    assert_eq!(check(&p, &table, &[id], id), Ok(()));
}

/// The type of the fuel of a `decreases` loop, as `Acc` of the prelude
/// without its indices: `Fuel { fuel(below: function (m: Nat) -> Fuel) }`.
fn fuel_type(p: &mut Prelude) -> (TypeConId, lus_core::ids::CtorId) {
    let fuel = p.b.declare_type("Fuel", &[], &[]);
    let m = p.b.binder(Mark::Many, "m", p.nat_ty);
    let result = p.b.type_con(fuel);
    let below_ty = p.b.pi(&[m], result);
    let below = p.b.erased("below", below_ty);
    let ctor = p.b.declare_ctor(fuel, "fuel", &[below], &[]);
    (fuel, ctor)
}

/// `loop walk(x: Nat, f: Fuel) { match f { fuel(below) => call } }`, the
/// call made under `[x, f, walk, below]`.
fn decreasing(p: &mut Prelude, call: impl FnOnce(&mut Prelude) -> TermId) -> GlobalId {
    let (fuel, ctor) = fuel_type(p);
    let scrutinee = p.b.var(1);
    let body_call = call(p);
    let body =
        p.b.match_on(scrutinee, fuel, p.nat_ty, &[(ctor, body_call)]);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let fuel_ty = p.b.type_con(fuel);
    let f = p.b.erased("f", fuel_ty);
    let fix = p.b.fix_of_kind(
        "walk",
        FixKind::Loop,
        &[x, f],
        p.nat_ty,
        body,
        Unfold::Transparent,
    );
    let ty = p.b.pi(&[x, f], p.nat_ty);
    p.b.define("walk_all", ty, fix)
}

#[test]
fn a_decreases_loop_whose_calls_take_a_piece_of_the_fuel_passes() {
    // walk(x, below(_)): the hole decides the measure goes down.
    let mut p = Prelude::new(false);
    let id = decreasing(&mut p, |p| {
        let goal = p.b.type_con(p.nat);
        let decided = p.b.decided(goal);
        let below = p.b.var(0);
        let smaller = p.b.app(below, &[decided]);
        let head = p.b.var(1);
        let x = p.b.var(3);
        p.b.app(head, &[x, smaller])
    });
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

#[test]
fn a_decreases_loop_may_take_a_proof_by_name() {
    // walk(x, below(x)): `lang.md` 2.14 passes a proof outside the decided
    // fragment by name, and the fuel still goes down.
    let mut p = Prelude::new(false);
    let id = decreasing(&mut p, |p| {
        let below = p.b.var(0);
        let proof = p.b.var(3);
        let smaller = p.b.app(below, &[proof]);
        let head = p.b.var(1);
        let x = p.b.var(3);
        p.b.app(head, &[x, smaller])
    });
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

#[test]
fn a_decreases_loop_whose_call_takes_no_decrease_is_refused() {
    // walk(x, f): the fuel itself, with no `below(_)` and no decided hole.
    let mut p = Prelude::new(false);
    let id = decreasing(&mut p, |p| {
        let head = p.b.var(1);
        let x = p.b.var(3);
        let f = p.b.var(2);
        let range = p.b.store.add_terms(&[x, f]);
        p.b.add_at(Term::App(head, range), Origin(12))
    });
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(12)));
}

#[test]
fn a_local_function_on_the_parameter_itself_is_refused() {
    // function go(n) { match n { zero => zero, succ(k) => go(n) } }
    let mut p = Prelude::new(false);
    let scrutinee = p.b.var(1);
    let zero = p.b.ctor(p.zero);
    // Under [n, go, k].
    let head = p.b.var(1);
    let n = p.b.var(2);
    let call = p.b.app(head, &[n]);
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, zero), (p.succ, call)],
    );
    let binder = p.b.binder(Mark::Many, "n", p.nat_ty);
    let fix =
        p.b.fix("go", &[binder], p.nat_ty, body, Unfold::Transparent);
    let ty = nat_to_nat(&mut p);
    let id = p.b.define("go", ty, fix);
    assert_eq!(
        why(check(&p, &Table::default(), &[id], id)),
        Some(Why::Recursion)
    );
}

#[test]
fn a_tuple_branch_in_tail_position_keeps_the_tail() {
    // succ(k) => { (a, b) = pair; walk(k) }: a `match` with one branch.
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        let nat = p.nat_ty;
        let first = p.b.binder(Mark::Many, "a", nat);
        let second = p.b.binder(Mark::Many, "b", nat);
        let pair_ty = p.b.tuple_ty(&[first, second]);
        let k = p.b.var(0);
        let also = p.b.var(0);
        let pair = p.b.tuple(pair_ty, &[k, also]);
        // Under [n, walk, k, a, b].
        let head = p.b.var(3);
        let k = p.b.var(2);
        let call = p.b.app(head, &[k]);
        p.b.match_full(
            pair,
            None,
            "pair",
            nat,
            &[Arm {
                ctor: None,
                names: &["a", "b"],
                body: call,
            }],
            None,
        )
    });
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

// ---- the table of what may not end ----------------------------------------------

/// `spin`, a definition that holds an `unbounded` loop, at `at`.
fn spin(p: &mut Prelude, at: Origin) -> GlobalId {
    let call = p.b.var(0);
    let name = p.b.name("spin");
    let telescope = p.b.telescope(&[]);
    let id = p.b.store.add_fix(lus_core::term::FixData {
        name,
        kind: FixKind::Loop,
        telescope,
        result: p.nat_ty,
        body: call,
        unfold: Unfold::Opaque,
    });
    let fix = p.b.add_at(Term::Fix(id), at);
    p.b.define("spin", p.nat_ty, fix)
}

#[test]
fn an_unbounded_loop_makes_its_entry_true() {
    let mut p = Prelude::new(false);
    let id = spin(&mut p, Origin(21));
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(refused), Some(Why::Ending(id)));
    // The refusal points at the loop.
    assert_eq!(origin(refused), Some(Origin(21)));
    let table = Table {
        may_not_end: vec![id],
        ..Table::default()
    };
    assert_eq!(check(&p, &table, &[id], id), Ok(()));
}

#[test]
fn a_mention_of_a_true_entry_makes_the_entry_true() {
    let mut p = Prelude::new(false);
    let looped = spin(&mut p, Origin(21));
    let mention = p.b.add_at(Term::Global(looped), Origin(22));
    let id = p.b.define("user", p.nat_ty, mention);
    let globals = [looped, id];
    let only_spin = Table {
        may_not_end: vec![looped],
        ..Table::default()
    };
    let refused = check(&p, &only_spin, &globals, id);
    assert_eq!(why(refused), Some(Why::Ending(id)));
    assert_eq!(origin(refused), Some(Origin(22)));
    let both = Table {
        may_not_end: vec![looped, id],
        ..Table::default()
    };
    assert_eq!(check(&p, &both, &globals, id), Ok(()));
}

#[test]
fn an_entry_true_with_no_reason_is_refused() {
    let mut p = Prelude::new(false);
    let zero = p.b.ctor(p.zero);
    let id = p.b.define("plain", p.nat_ty, zero);
    let table = Table {
        may_not_end: vec![id],
        ..Table::default()
    };
    assert_eq!(why(check(&p, &table, &[id], id)), Some(Why::Ending(id)));
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
    // `add` recurses and ends: its entry is false too.
    let add = Table {
        may_not_end: vec![p.add],
        ..Table::default()
    };
    assert_eq!(
        why(check(&p, &add, &[p.add], p.add)),
        Some(Why::Ending(p.add))
    );
}

#[test]
fn a_cycle_true_with_no_reason_is_refused() {
    // Two globals of a cycle, each true only because the other is: the table
    // is the least one, so both are false.
    let mut p = Prelude::new(false);
    let even = declare(&mut p, "even");
    let odd = declare(&mut p, "odd");
    let even_body = by_cases(&mut p, |p| {
        let m = p.b.var(0);
        p.call(odd, &[m])
    });
    let odd_body = by_cases(&mut p, |p| {
        let m = p.b.var(0);
        p.call(even, &[m])
    });
    let _ = p.b.signature.set_global_body(even, even_body);
    let _ = p.b.signature.set_global_body(odd, odd_body);
    let table = Table {
        may_not_end: vec![even, odd],
        ..Table::default()
    };
    let globals = [even, odd];
    assert_eq!(
        why(check(&p, &table, &globals, even)),
        Some(Why::Ending(even))
    );
}

#[test]
fn a_cycle_with_a_loop_in_one_global_is_true_in_every_one() {
    let mut p = Prelude::new(false);
    let looped = spin(&mut p, Origin(21));
    let first = declare(&mut p, "first");
    let second = declare(&mut p, "second");
    let first_body = by_cases(&mut p, |p| {
        // { x = spin; second(m) }: the call stands under [n, m, x].
        let m = p.b.var(1);
        let call = p.call(second, &[m]);
        let spun = p.b.global(looped);
        let ty = p.nat_ty;
        p.b.let_in("x", ty, spun, call)
    });
    let second_body = by_cases(&mut p, |p| {
        let m = p.b.var(0);
        p.call(first, &[m])
    });
    let _ = p.b.signature.set_global_body(first, first_body);
    let _ = p.b.signature.set_global_body(second, second_body);
    let globals = [looped, first, second];
    let only_first = Table {
        may_not_end: vec![looped, first],
        ..Table::default()
    };
    assert_eq!(
        why(check(&p, &only_first, &globals, second)),
        Some(Why::Ending(second))
    );
    let all = Table {
        may_not_end: vec![looped, first, second],
        ..Table::default()
    };
    assert_eq!(check(&p, &all, &globals, first), Ok(()));
    assert_eq!(check(&p, &all, &globals, second), Ok(()));
}

#[test]
fn an_erased_definition_is_never_true() {
    let mut p = Prelude::new(false);
    let id = spin(&mut p, Origin(21));
    let table = Table {
        may_not_end: vec![id],
        erased: vec![id],
    };
    assert_eq!(why(check(&p, &table, &[id], id)), Some(Why::Ending(id)));
}

#[test]
fn a_global_with_no_body_ends() {
    let mut p = Prelude::new(false);
    let id = p.b.declare("opaque", p.nat_ty);
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
    let table = Table {
        may_not_end: vec![id],
        ..Table::default()
    };
    assert_eq!(why(check(&p, &table, &[id], id)), Some(Why::Ending(id)));
}

#[test]
fn a_call_of_a_function_value_does_not_make_the_entry_true() {
    // call(f) = f(zero): a function passed that may not end is counted
    // against whoever mentions it to pass it (`lang.md` 2.8), so the entry
    // is false.
    let mut p = Prelude::new(false);
    let fn_ty = nat_to_nat(&mut p);
    let f = p.b.binder(Mark::Many, "f", fn_ty);
    let ty = p.b.pi(&[f], p.nat_ty);
    let head = p.b.var(0);
    let zero = p.b.ctor(p.zero);
    let body = p.b.app(head, &[zero]);
    let lam = p.b.lam(&[f], body);
    let id = p.b.define("call", ty, lam);
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
    let table = Table {
        may_not_end: vec![id],
        ..Table::default()
    };
    assert_eq!(why(check(&p, &table, &[id], id)), Some(Why::Ending(id)));
}

#[test]
fn a_mention_is_enough_without_a_call() {
    // hand = apply(spin): `spin` is not called here, only passed.
    let mut p = Prelude::new(false);
    let looped = spin(&mut p, Origin(21));
    let hold = p.b.binder(Mark::Many, "x", p.nat_ty);
    let hold_ty = p.b.pi(&[hold], p.nat_ty);
    let keep = p.b.declare("keep", hold_ty);
    let mention = p.b.global(looped);
    let body = p.call(keep, &[mention]);
    let id = p.b.define("hand", p.nat_ty, body);
    let table = Table {
        may_not_end: vec![looped],
        ..Table::default()
    };
    assert_eq!(
        why(check(&p, &table, &[looped, id], id)),
        Some(Why::Ending(id))
    );
}

#[test]
fn a_global_not_given_is_malformed() {
    let p = Prelude::new(false);
    assert_eq!(
        why(check(&p, &Table::default(), &[], p.add)),
        Some(Why::Malformed)
    );
}

#[test]
fn the_cycles_are_found_in_the_order_given() {
    let mut p = Prelude::new(false);
    let even = declare(&mut p, "even");
    let odd = declare(&mut p, "odd");
    let even_body = by_cases(&mut p, |p| {
        let m = p.b.var(0);
        p.call(odd, &[m])
    });
    let odd_body = by_cases(&mut p, |p| {
        let m = p.b.var(0);
        p.call(even, &[m])
    });
    let _ = p.b.signature.set_global_body(even, even_body);
    let _ = p.b.signature.set_global_body(odd, odd_body);
    let info = CheckInfo::default();
    let kernel = Kernel::new(&p.b.store, &p.b.signature, &info);
    let cycles = Cycles::of(&kernel, &[odd, p.add, even, odd]);
    let cycles = cycles.ok();
    assert_eq!(
        cycles.as_ref().map(|cycles| cycles.cycle(even).to_vec()),
        Some(vec![odd, even])
    );
    assert_eq!(
        cycles.as_ref().map(|cycles| cycles.cycle(p.add).to_vec()),
        Some(vec![p.add])
    );
    // `add` recurses through its local function, not through its global.
    assert_eq!(cycles.as_ref().map(|c| c.is_recursive(p.add)), Some(false));
    assert_eq!(cycles.as_ref().map(|c| c.is_recursive(odd)), Some(true));
}
