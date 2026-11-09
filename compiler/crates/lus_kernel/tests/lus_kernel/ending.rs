//! Recursion and the table of what may not end (`lang.md` 2.8, 2.14), on
//! definitions built by hand.

use lus_core::testing::{Arm, Prelude};
use lus_kernel::ending::{Cycles, check_declared, check_ending, check_former_ending};
use lus_kernel::{Kernel, Refusal, Why};
use lus_term::check::CheckInfo;
use lus_term::ids::{GlobalId, Mark, Origin, TermId, TypeConId};
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, FixKind, Term, Unfold};

/// The table entries a test gives: which globals may not end, which are
/// erased, which are records that hold what may not end.
#[derive(Default)]
struct Table {
    may_not_end: Vec<GlobalId>,
    erased: Vec<GlobalId>,
    holds: Vec<GlobalId>,
}

/// The check of `id` among `globals`, in a program with the table given.
fn check(p: &Prelude, table: &Table, globals: &[GlobalId], id: GlobalId) -> Result<(), Refusal> {
    let count = p.b.signature.global_count() as usize;
    let mut info = CheckInfo {
        may_not_end: vec![false; count],
        erased: vec![lus_term::check::Kind::Runs; count],
        ..CheckInfo::default()
    };
    // Each yes takes the rank of its place in the list: an entry rests on
    // the ones listed before it (`compiler.md` 3.4).
    for (rank, id) in (1u32..).zip(&table.may_not_end) {
        info.may_not_end[id.index() as usize] = true;
        info.of_global_mut(*id).ranks.may_not_end = rank;
    }
    for id in &table.erased {
        info.erased[id.index() as usize] = lus_term::check::Kind::Erased;
    }
    if !table.holds.is_empty() {
        info.holds_endless = vec![0; count];
    }
    for (rank, id) in (1u32..).zip(&table.holds) {
        info.holds_endless[id.index() as usize] =
            lus_term::check::HOLDS_ALL | lus_term::check::HOLDS_ENDING;
        let ranks = &mut info.of_global_mut(*id).ranks;
        (ranks.holds_all, ranks.holds_ending) = (rank, rank);
    }
    crate::answers::with_decreasing(&p.b.store, &p.b.signature, &mut info, globals);
    let mut kernel = Kernel::new(&p.b.store, &p.b.signature, &info);
    kernel.global = id;
    let cycles = Cycles::of(&kernel, globals)?;
    check_ending(&mut kernel, &cycles, id)
}

fn why(result: impl std::borrow::Borrow<Result<(), Refusal>>) -> Option<Why> {
    result.borrow().as_ref().err().map(|refusal| refusal.why)
}

fn origin(result: impl std::borrow::Borrow<Result<(), Refusal>>) -> Option<Origin> {
    result.borrow().as_ref().err().map(|refusal| refusal.origin)
}

/// `function (n: Natural) -> Natural`.
fn nat_to_nat(p: &mut Prelude) -> TermId {
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    p.b.pi(&[n], p.nat_ty)
}

/// A global of type `function (n: Natural) -> Natural` whose body comes later, so
/// that the body can name it.
fn declare(p: &mut Prelude, name: &str) -> GlobalId {
    let ty = nat_to_nat(p);
    p.b.declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Def)
}

/// `function (n: Natural) { match n { zero => zero, successor(m) => step } }`, with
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

// ---- hypotheses of a branch and decided holes -------------------------------------

/// `Same = type Same(a: Natural, b: Natural) { }`, a type a hypothesis can be of: the
/// rules of recursion read no type.
fn same_type(p: &mut Prelude) -> TypeConId {
    let a = p.b.erased("a", p.nat_ty);
    let b = p.b.erased("b", p.nat_ty);
    p.b.declare_type("Same", &[], &[a, b])
}

/// `hidden = function (n: Natural) -> Natural { match n { zero => zero, successor(m) =>
/// m } }`, where the `succ` branch has the hypothesis `Same(hidden(arg),
/// succ(m))`, the call made under `[n, m]` at `at`. The body calls nothing.
fn hidden(p: &mut Prelude, arg: u32, at: Origin) -> GlobalId {
    let same = same_type(p);
    let id = declare(p, "hidden");
    let body = by_cases(p, |p| p.b.var(1));
    let head = p.b.global(id);
    let arg = p.b.var(arg);
    let range = p.b.store.add_terms(&[arg]);
    let call = p.b.add_at(Term::App(head, range), at);
    let m = p.b.var(0);
    let succ_m = p.successor(m);
    let former = p.b.type_con(same);
    let ty = p.b.app(former, &[call, succ_m]);
    let hypothesis = p.b.erased("h", ty);
    let body = match p.b.store.term(body) {
        Some(Term::Lam(binders, inner)) => {
            let inner = p.b.with_hypotheses(inner, 1, &[hypothesis]);
            p.b.add(Term::Lam(binders, inner))
        }
        _ => panic!("by_cases makes a function"),
    };
    let _ = p.b.signature.set_global_body(id, body);
    id
}

#[test]
fn a_call_on_the_parameter_in_a_hypothesis_of_a_branch_is_refused() {
    // A hypothesis of a branch is walked like any type (`lang.md` 2.6, 2.8).
    let mut p = Prelude::new(false);
    let id = hidden(&mut p, 1, Origin(4));
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(4)));
}

#[test]
fn a_call_on_a_piece_in_a_hypothesis_of_a_branch_passes() {
    let mut p = Prelude::new(false);
    let id = hidden(&mut p, 0, Origin(4));
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

/// `seen = function (n: Natural) -> Natural { match n { zero => zero, successor(m) =>
/// hole(n, m) } }`, where the goal of the hole is `function (n: Natural, k: Natural)
/// -> Same(seen(k), zero)`: the shape of a hole under a `match` on
/// `self(k)`, whose goal restates the hypothesis of the branch. The hole is
/// erased, so the call in its goal is no call of the recursion, whatever it
/// passes (`lang.md` 2.8, 3.1).
#[test]
fn a_call_in_the_goal_of_a_decided_hole_is_no_recursive_call() {
    let mut p = Prelude::new(false);
    let same = same_type(&mut p);
    let id = declare(&mut p, "seen");
    let body = by_cases(&mut p, |p| {
        // The goal stands under [n, k].
        let k = p.b.var(0);
        let call = p.call(id, &[k]);
        let zero = p.b.ctor(p.zero);
        let former = p.b.type_con(same);
        let fact = p.b.app(former, &[call, zero]);
        let n = p.b.binder(Mark::Many, "n", p.nat_ty);
        let k = p.b.binder(Mark::Many, "k", p.nat_ty);
        let goal = p.b.pi(&[n, k], fact);
        let hole = p.b.decided(goal);
        let n = p.b.var(1);
        let m = p.b.var(0);
        p.b.app(hole, &[n, m])
    });
    let _ = p.b.signature.set_global_body(id, body);
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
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
    // `natural_sum` of the prelude: a global whose value is a local function.
    let p = Prelude::new(false);
    assert_eq!(check(&p, &Table::default(), &[p.add], p.add), Ok(()));
}

#[test]
fn a_call_on_the_parameter_itself_is_refused() {
    let mut p = Prelude::new(false);
    let id = double(&mut p, 1, Origin(4));
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(&refused), Some(Why::Recursion));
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
    let itself = p.b.add_at(Term::own_global(id), Origin(6));
    let n = p.b.var(0);
    let body = p.call(apply, &[itself, n]);
    let binder = p.b.binder(Mark::Many, "n", p.nat_ty);
    let lam = p.b.lam(&[binder], body);
    let _ = p.b.signature.set_global_body(id, lam);
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(&refused), Some(Why::Recursion));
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

/// A global whose value is the loop `walk(n: Natural)` started at `zero`, with
/// the body of the `successor` case made under `[n, walk, k]`.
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
    assert_eq!(why(&refused), Some(Why::Recursion));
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
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(8)));
}

#[test]
fn a_loop_name_called_inside_a_lambda_is_refused() {
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        // function (x: Natural) { walk(k) }, under [n, walk, k, x].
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

/// The type of the fuel of a loop, as `Accessible` of the prelude without its
/// indices: `Fuel { fuel(below: function (m: Natural) -> Fuel) }`.
fn fuel_type(p: &mut Prelude) -> (TypeConId, lus_term::ids::CtorId) {
    let fuel = p.b.declare_type("Fuel", &[], &[]);
    let m = p.b.binder(Mark::Many, "m", p.nat_ty);
    let result = p.b.type_con(fuel);
    let below_ty = p.b.pi(&[m], result);
    let below = p.b.erased("below", below_ty);
    let ctor = p.b.declare_ctor(fuel, "fuel", &[below], &[]);
    (fuel, ctor)
}

/// `loop walk(x: Natural, f: Fuel) { match f { fuel(below) => call } }`, the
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
fn a_loop_whose_calls_take_a_piece_of_its_fuel_passes() {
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
fn a_loop_with_a_fuel_may_take_a_proof_by_name() {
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
fn a_loop_with_a_fuel_whose_call_takes_no_decrease_is_refused() {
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
    assert_eq!(why(&refused), Some(Why::Recursion));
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

// ---- nested loops ----------------------------------------------------------------

/// `loop cols(j: Natural = k) { match j { zero => stop, successor(i) => step } }` of
/// the kind given, applied to `k`, made under `[n, rows, k]`: `stop` stands
/// under `[n, rows, k, j, cols]` and `step` under `[n, rows, k, j, cols, i]`.
fn columns(
    p: &mut Prelude,
    kind: FixKind,
    stop: impl FnOnce(&mut Prelude) -> TermId,
    step: impl FnOnce(&mut Prelude) -> TermId,
) -> TermId {
    let stop = stop(p);
    let step = step(p);
    let scrutinee = p.b.var(1);
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, stop), (p.succ, step)],
    );
    let j = p.b.binder(Mark::Many, "j", p.nat_ty);
    let fix =
        p.b.fix_of_kind("cols", kind, &[j], p.nat_ty, body, Unfold::Transparent);
    let k = p.b.var(0);
    p.b.app(fix, &[k])
}

/// `cols(i)` under `[n, rows, k, j, cols, i]`: the next turn of the inner
/// loop, on a piece of its state.
fn next_column(p: &mut Prelude) -> TermId {
    let head = p.b.var(1);
    let i = p.b.var(0);
    p.b.app(head, &[i])
}

/// `rows(arg)` under `[n, rows, k, j, cols]`, standing at `at`: the jump to
/// the outer loop, with `arg` the index of what it passes.
fn jump(p: &mut Prelude, arg: u32, at: Origin) -> TermId {
    let head = p.b.var(3);
    let arg = p.b.var(arg);
    let range = p.b.store.add_terms(&[arg]);
    p.b.add_at(Term::App(head, range), at)
}

/// `loop mid(j = k) { loop cols(l = j) { match l { zero => rows(k), successor(i)
/// => cols(i) } } }` made under `[n, rows, k]`, the jump at `at`.
fn two_deep(p: &mut Prelude, at: Origin) -> TermId {
    // The innermost body, under [n, rows, k, j, mid, l, cols].
    let head = p.b.var(5);
    let k = p.b.var(4);
    let range = p.b.store.add_terms(&[k]);
    let stop = p.b.add_at(Term::App(head, range), at);
    let step = next_column(p);
    let scrutinee = p.b.var(1);
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, stop), (p.succ, step)],
    );
    let l = p.b.binder(Mark::Many, "l", p.nat_ty);
    let cols = p.b.fix_of_kind(
        "cols",
        FixKind::Loop,
        &[l],
        p.nat_ty,
        body,
        Unfold::Transparent,
    );
    // Under [n, rows, k, j, mid].
    let j = p.b.var(1);
    let inner = p.b.app(cols, &[j]);
    let binder = p.b.binder(Mark::Many, "j", p.nat_ty);
    let mid = p.b.fix_of_kind(
        "mid",
        FixKind::Loop,
        &[binder],
        p.nat_ty,
        inner,
        Unfold::Transparent,
    );
    let k = p.b.var(0);
    p.b.app(mid, &[k])
}

#[test]
fn a_loop_in_tail_position_of_a_loop_may_jump_to_it() {
    // loop rows(n) { match n { zero => zero, succ(k) => loop cols(j = k) {
    //     match j { zero => rows(k), succ(i) => cols(i) } } } }
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        columns(p, FixKind::Loop, |p| jump(p, 2, Origin(5)), next_column)
    });
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

#[test]
fn a_jump_under_an_argument_of_the_inner_body_is_refused() {
    // zero => succ(rows(k)): not in tail position of the inner body, so it
    // is no jump.
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        let stop = |p: &mut Prelude| {
            let call = jump(p, 2, Origin(5));
            p.successor(call)
        };
        columns(p, FixKind::Loop, stop, next_column)
    });
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(5)));
}

#[test]
fn a_jump_from_an_inner_loop_bound_to_a_name_is_refused() {
    // succ(k) => { x = loop cols(j = k) {...}; x }: code after the inner loop
    // waits for its value, so the inner loop is not in tail position.
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        let inner = columns(p, FixKind::Loop, |p| jump(p, 2, Origin(5)), next_column);
        let x = p.b.var(0);
        let ty = p.nat_ty;
        p.b.let_in("x", ty, inner, x)
    });
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(5)));
}

#[test]
fn a_jump_from_a_local_function_is_refused() {
    // The same shape with `cols` a local function: only a loop runs where it
    // is written, so only a loop's tail positions are the outer body's.
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        columns(p, FixKind::Function, |p| jump(p, 2, Origin(5)), next_column)
    });
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(5)));
}

#[test]
fn a_jump_that_does_not_go_down_on_the_outer_state_is_refused() {
    // zero => rows(n): a call of the outer loop owes its decrease, and `n` is
    // no piece of `n`.
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        columns(p, FixKind::Loop, |p| jump(p, 4, Origin(7)), next_column)
    });
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(7)));
}

#[test]
fn a_jump_is_not_a_turn_of_the_inner_loop() {
    // loop cols(j = n) { rows(k) }: the inner loop never calls itself, and
    // the jump owes it nothing.
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        // Under [n, rows, k, j, cols].
        let body = jump(p, 2, Origin(5));
        let j = p.b.binder(Mark::Many, "j", p.nat_ty);
        let fix = p.b.fix_of_kind(
            "cols",
            FixKind::Loop,
            &[j],
            p.nat_ty,
            body,
            Unfold::Transparent,
        );
        let n = p.b.var(2);
        p.b.app(fix, &[n])
    });
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

#[test]
fn a_loop_with_no_state_in_tail_position_may_jump() {
    // succ(k) => loop () { rows(k) }: the bare `Fix` runs where it stands.
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        // Under [n, rows, k, again].
        let head = p.b.var(2);
        let k = p.b.var(1);
        let body = p.b.app(head, &[k]);
        p.b.fix_of_kind(
            "again",
            FixKind::Loop,
            &[],
            p.nat_ty,
            body,
            Unfold::Transparent,
        )
    });
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

#[test]
fn a_jump_may_cross_two_loops() {
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| two_deep(p, Origin(5)));
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

#[test]
fn a_jump_across_a_loop_bound_to_a_name_is_refused() {
    // succ(k) => { x = loop mid(j = k) {...}; x }: the chain of tail
    // positions breaks at the binding.
    let mut p = Prelude::new(false);
    let id = looping(&mut p, Unfold::Transparent, |p| {
        let value = two_deep(p, Origin(5));
        let x = p.b.var(0);
        let ty = p.nat_ty;
        p.b.let_in("x", ty, value, x)
    });
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(5)));
}

// ---- fuels -------------------------------------------------------------------------

/// `below(_)`, with `below` the variable of index `below`: the fuel of the
/// next call, its decrease decided by a hole.
fn below_hole(p: &mut Prelude, below: u32) -> TermId {
    let goal = p.b.type_con(p.nat);
    let decided = p.b.decided(goal);
    let below = p.b.var(below);
    p.b.app(below, &[decided])
}

/// `every_natural_is_accessible: function (n: Natural) -> Fuel`, where a fuel starts.
fn wf_nat(p: &mut Prelude, fuel: TypeConId) -> GlobalId {
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let result = p.b.type_con(fuel);
    let ty = p.b.pi(&[n], result);
    p.b.declare("wf_nat", ty)
}

#[test]
fn a_loop_with_a_fuel_state_passes() {
    // loop walk(x: Natural = zero, fuel = wf_nat(zero)) { walk(x, fuel.below(_)) }:
    // the path `fuel.below` applied is a piece of the fuel.
    let mut p = Prelude::new(false);
    let (fuel, _) = fuel_type(&mut p);
    let entry = wf_nat(&mut p, fuel);
    // Under [x, fuel, walk].
    let head = p.b.var(0);
    let x = p.b.var(2);
    let state = p.b.var(1);
    let below = p.b.proj(state, 0, "below");
    let goal = p.b.type_con(p.nat);
    let decided = p.b.decided(goal);
    let smaller = p.b.app(below, &[decided]);
    let body = p.b.app(head, &[x, smaller]);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let fuel_ty = p.b.type_con(fuel);
    let f = p.b.erased("fuel", fuel_ty);
    let fix = p.b.fix_of_kind(
        "walk",
        FixKind::Loop,
        &[x, f],
        p.nat_ty,
        body,
        Unfold::Transparent,
    );
    let zero = p.b.ctor(p.zero);
    let again = p.b.ctor(p.zero);
    let start = p.call(entry, &[again]);
    let value = p.b.app(fix, &[zero, start]);
    let id = p.b.define("walked", p.nat_ty, value);
    assert_eq!(check(&p, &Table::default(), &[entry, id], id), Ok(()));
}

/// `loop rows(i: Natural, f: Fuel) { match f { fuel(below) => loop cols(j: Natural =
/// i) { match j { zero => jump, succ(l) => cols(l) } } } }`, the jump made
/// under `[i, f, rows, below, j, cols]`.
fn fueled_rows(p: &mut Prelude, jump: impl FnOnce(&mut Prelude) -> TermId) -> GlobalId {
    let (fuel, ctor) = fuel_type(p);
    let stop = jump(p);
    let step = next_column(p);
    let scrutinee = p.b.var(1);
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, stop), (p.succ, step)],
    );
    let j = p.b.binder(Mark::Many, "j", p.nat_ty);
    let cols = p.b.fix_of_kind(
        "cols",
        FixKind::Loop,
        &[j],
        p.nat_ty,
        body,
        Unfold::Transparent,
    );
    // Under [i, f, rows, below].
    let i = p.b.var(3);
    let inner = p.b.app(cols, &[i]);
    let scrutinee = p.b.var(1);
    let body = p.b.match_on(scrutinee, fuel, p.nat_ty, &[(ctor, inner)]);
    let i = p.b.binder(Mark::Many, "i", p.nat_ty);
    let fuel_ty = p.b.type_con(fuel);
    let f = p.b.erased("f", fuel_ty);
    let fix = p.b.fix_of_kind(
        "rows",
        FixKind::Loop,
        &[i, f],
        p.nat_ty,
        body,
        Unfold::Transparent,
    );
    let ty = p.b.pi(&[i, f], p.nat_ty);
    p.b.define("rows_all", ty, fix)
}

#[test]
fn a_jump_takes_a_piece_of_the_outer_fuel() {
    // zero => rows(i, below(_)): the decrease is the outer loop's, on the
    // fuel it had at its last entry.
    let mut p = Prelude::new(false);
    let id = fueled_rows(&mut p, |p| {
        let head = p.b.var(3);
        let i = p.b.var(5);
        let smaller = below_hole(p, 2);
        let range = p.b.store.add_terms(&[i, smaller]);
        p.b.add_at(Term::App(head, range), Origin(9))
    });
    assert_eq!(check(&p, &Table::default(), &[id], id), Ok(()));
}

#[test]
fn a_jump_that_passes_the_outer_fuel_itself_is_refused() {
    // zero => rows(i, f): the fuel of the outer loop does not go down.
    let mut p = Prelude::new(false);
    let id = fueled_rows(&mut p, |p| {
        let head = p.b.var(3);
        let i = p.b.var(5);
        let f = p.b.var(4);
        let range = p.b.store.add_terms(&[i, f]);
        p.b.add_at(Term::App(head, range), Origin(9))
    });
    let refused = check(&p, &Table::default(), &[id], id);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(9)));
}

/// `f = function f(n: Natural) -> Natural { function g(m: Natural, fuel: Fuel) -> Natural {
/// match fuel { fuel(below) => call } }(n, wf_nat(n)) }`, and `wf_nat`: the
/// shape of a fuel the checker infers on a function (`lang.md` 2.14). The
/// declared `Fix` keeps its parameter and never calls itself; the inner one
/// takes the fuel. The call is made under `[n, f, m, fuel, g, below]`.
fn function_fuel(
    p: &mut Prelude,
    call: impl FnOnce(&mut Prelude) -> TermId,
) -> (GlobalId, GlobalId) {
    let (fuel, ctor) = fuel_type(p);
    let entry = wf_nat(p, fuel);
    let call = call(p);
    let scrutinee = p.b.var(1);
    let body = p.b.match_on(scrutinee, fuel, p.nat_ty, &[(ctor, call)]);
    let m = p.b.binder(Mark::Many, "m", p.nat_ty);
    let fuel_ty = p.b.type_con(fuel);
    let f = p.b.erased("fuel", fuel_ty);
    let inner = p.b.fix("g", &[m, f], p.nat_ty, body, Unfold::Transparent);
    // Under [n, f].
    let n = p.b.var(1);
    let again = p.b.var(1);
    let start = p.call(entry, &[again]);
    let body = p.b.app(inner, &[n, start]);
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let outer = p.b.fix("f", &[n], p.nat_ty, body, Unfold::Transparent);
    let ty = nat_to_nat(p);
    (p.b.define("f", ty, outer), entry)
}

#[test]
fn the_inner_fix_of_a_function_fuel_passes() {
    // g(m, below(_)): structural on the fuel, and the outer `Fix` never
    // calls itself.
    let mut p = Prelude::new(false);
    let (id, entry) = function_fuel(&mut p, |p| {
        let head = p.b.var(1);
        let m = p.b.var(3);
        let smaller = below_hole(p, 0);
        p.b.app(head, &[m, smaller])
    });
    assert_eq!(check(&p, &Table::default(), &[entry, id], id), Ok(()));
}

#[test]
fn a_function_fuel_whose_self_call_goes_to_the_outer_fix_is_refused() {
    // f(m): the outer `Fix` takes no fuel, and `m` is no piece of `n`.
    let mut p = Prelude::new(false);
    let (id, entry) = function_fuel(&mut p, |p| {
        let head = p.b.var(4);
        let m = p.b.var(3);
        let range = p.b.store.add_terms(&[m]);
        p.b.add_at(Term::App(head, range), Origin(11))
    });
    let refused = check(&p, &Table::default(), &[entry, id], id);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(11)));
}

// ---- the table of what may not end ----------------------------------------------

/// `spin`, a definition that holds an `unbounded` loop, at `at`.
fn spin(p: &mut Prelude, at: Origin) -> GlobalId {
    let call = p.b.var(0);
    let name = p.b.name("spin");
    let telescope = p.b.telescope(&[]);
    let id = p.b.store.add_fix(lus_term::term::FixData {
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
    assert_eq!(why(&refused), Some(Why::Ending(id)));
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
    let mention = p.b.add_at(Term::own_global(looped), Origin(22));
    let id = p.b.define("user", p.nat_ty, mention);
    let globals = [looped, id];
    let only_spin = Table {
        may_not_end: vec![looped],
        ..Table::default()
    };
    let refused = check(&p, &only_spin, &globals, id);
    assert_eq!(why(&refused), Some(Why::Ending(id)));
    assert_eq!(origin(refused), Some(Origin(22)));
    let both = Table {
        may_not_end: vec![looped, id],
        ..Table::default()
    };
    assert_eq!(check(&p, &both, &globals, id), Ok(()));
}

/// `r0 = (spin,)`, then `r1 = (r0,)` and so on, `depth` records each holding
/// the one before; the globals, `spin` first.
fn nested(p: &mut Prelude, depth: usize) -> Vec<GlobalId> {
    let mut globals = vec![spin(p, Origin(21))];
    let mut field_ty = p.nat_ty;
    for level in 0..depth {
        let binder = p.b.binder(Mark::Many, "inner", field_ty);
        let ty = p.b.tuple_ty(&[binder]);
        let held = p.b.add(Term::own_global(globals[level]));
        let record = p.b.tuple(ty, &[held]);
        globals.push(p.b.define(&format!("r{level}"), ty, record));
        field_ty = ty;
    }
    globals
}

#[test]
fn a_record_that_holds_what_may_not_end_says_so_however_deep() {
    // A record a hundred deep holds `spin` as much as one record does: no
    // depth bounds how far a mention of it reaches (`lang.md` 2.8).
    let mut p = Prelude::new(false);
    let globals = nested(&mut p, 100);
    let records = globals[1..].to_vec();
    let right = Table {
        may_not_end: vec![globals[0]],
        holds: records.clone(),
        ..Table::default()
    };
    for &id in &records {
        assert_eq!(check(&p, &right, &globals, id), Ok(()));
    }
    // An entry that says the deepest record holds nothing is refused, and
    // so is one that says a record holds what it does not.
    let last = *records.last().unwrap();
    let forged = Table {
        may_not_end: vec![globals[0]],
        holds: records[..records.len() - 1].to_vec(),
        ..Table::default()
    };
    assert_eq!(
        why(check(&p, &forged, &globals, last)),
        Some(Why::Ending(last))
    );
    let zero = p.b.ctor(p.zero);
    let plain = p.b.define("plain", p.nat_ty, zero);
    let mut all = globals.clone();
    all.push(plain);
    let claimed = Table {
        may_not_end: vec![globals[0]],
        holds: vec![plain],
        ..Table::default()
    };
    assert_eq!(
        why(check(&p, &claimed, &all, plain)),
        Some(Why::Ending(plain))
    );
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
    // `natural_sum` recurses and ends: its entry is false too.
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
        ..Table::default()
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
    // `natural_sum` recurses through its local function, not through its global.
    assert_eq!(cycles.as_ref().map(|c| c.is_recursive(p.add)), Some(false));
    assert_eq!(cycles.as_ref().map(|c| c.is_recursive(odd)), Some(true));
}

// ---- defaults and declared types --------------------------------------------

/// The check of what `id` declares besides its body: its type.
fn declared(p: &Prelude, id: GlobalId) -> Result<(), Refusal> {
    let mut info = CheckInfo::default();
    crate::answers::with_decreasing(&p.b.store, &p.b.signature, &mut info, &[id]);
    let mut kernel = Kernel::new(&p.b.store, &p.b.signature, &info);
    kernel.global = id;
    check_declared(&kernel, id)
}

/// The check of a type former's telescopes and constructors, named after
/// `id`.
fn former(p: &Prelude, id: GlobalId, type_con: TypeConId) -> Result<(), Refusal> {
    let mut info = CheckInfo::default();
    crate::answers::with_decreasing(&p.b.store, &p.b.signature, &mut info, &[id]);
    let mut kernel = Kernel::new(&p.b.store, &p.b.signature, &info);
    kernel.global = id;
    check_former_ending(&kernel, type_con)
}

/// `loop spin (i: Natural) { spin(i) }` started at `zero`: a loop that never
/// ends, its call standing at `at`.
fn never_ending(p: &mut Prelude, at: Origin) -> TermId {
    let head = p.b.var(0);
    let i = p.b.var(1);
    let range = p.b.store.add_terms(&[i]);
    let call = p.b.add_at(Term::App(head, range), at);
    let state = p.b.binder(Mark::Many, "i", p.nat_ty);
    let fix = p.b.fix_of_kind(
        "spin",
        FixKind::Loop,
        &[state],
        p.nat_ty,
        call,
        Unfold::Transparent,
    );
    let start = p.b.ctor(p.zero);
    p.b.app(fix, &[start])
}

/// `function count (n: Natural) -> Natural { match n { zero => zero, successor(m) =>
/// count(m) } }` applied to `zero`: a recursion on a piece of its parameter.
fn counting(p: &mut Prelude) -> TermId {
    let scrutinee = p.b.var(1);
    let zero = p.b.ctor(p.zero);
    let head = p.b.var(1);
    let m = p.b.var(0);
    let call = p.b.app(head, &[m]);
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, zero), (p.succ, call)],
    );
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let fix = p.b.fix_of_kind(
        "count",
        FixKind::Function,
        &[n],
        p.nat_ty,
        body,
        Unfold::Transparent,
    );
    let start = p.b.ctor(p.zero);
    p.b.app(fix, &[start])
}

/// An `unbounded` loop: it owes no decrease.
fn unbounded(p: &mut Prelude) -> TermId {
    let head = p.b.var(0);
    let i = p.b.var(1);
    let call = p.b.app(head, &[i]);
    let state = p.b.binder(Mark::Many, "i", p.nat_ty);
    let fix = p.b.fix_of_kind(
        "spin",
        FixKind::Loop,
        &[state],
        p.nat_ty,
        call,
        Unfold::Opaque,
    );
    let start = p.b.ctor(p.zero);
    p.b.app(fix, &[start])
}

/// A binder of type `Natural` named `k` whose default is `default`.
fn defaulted(p: &mut Prelude, default: TermId) -> Binder {
    p.b.binder(Mark::Many, "k", p.nat_ty)
        .with_default(lus_term::term::Default::Given(default))
}

/// A global with no body and the type `function (x: Natural, k) -> Natural`, `k` the
/// binder given.
fn extern_with(p: &mut Prelude, k: Binder) -> GlobalId {
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let ty = p.b.pi(&[x, k], p.nat_ty);
    p.b.declare_global("g", ty, None, Unfold::Transparent, GlobalKind::Extern)
}

#[test]
fn a_loop_that_never_ends_in_a_default_of_a_declared_type_is_refused() {
    let mut p = Prelude::new(false);
    let spin = never_ending(&mut p, Origin(21));
    let k = defaulted(&mut p, spin);
    let g = extern_with(&mut p, k);
    let refused = declared(&p, g);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(21)));
}

#[test]
fn a_structural_loop_in_a_default_of_a_declared_type_passes() {
    let mut p = Prelude::new(false);
    let count = counting(&mut p);
    let k = defaulted(&mut p, count);
    let g = extern_with(&mut p, k);
    assert_eq!(declared(&p, g), Ok(()));
}

#[test]
fn an_unbounded_loop_in_a_default_owes_no_decrease() {
    let mut p = Prelude::new(false);
    let spin = unbounded(&mut p);
    let k = defaulted(&mut p, spin);
    let g = extern_with(&mut p, k);
    assert_eq!(declared(&p, g), Ok(()));
}

#[test]
fn a_loop_that_never_ends_in_the_written_type_of_an_extern_is_refused() {
    let mut p = Prelude::new(false);
    let spin = never_ending(&mut p, Origin(22));
    let k = p.b.erased("p", spin);
    let g = extern_with(&mut p, k);
    let refused = declared(&p, g);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(22)));
}

#[test]
fn a_structural_loop_in_the_written_type_of_an_extern_passes() {
    let mut p = Prelude::new(false);
    let count = counting(&mut p);
    let k = p.b.erased("p", count);
    let g = extern_with(&mut p, k);
    assert_eq!(declared(&p, g), Ok(()));
}

#[test]
fn a_loop_that_never_ends_in_the_result_of_a_declared_type_is_refused() {
    let mut p = Prelude::new(false);
    let spin = never_ending(&mut p, Origin(23));
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let ty = p.b.pi(&[x], spin);
    let g =
        p.b.declare_global("g", ty, None, Unfold::Transparent, GlobalKind::Extern);
    assert_eq!(why(declared(&p, g)), Some(Why::Recursion));
}

#[test]
fn the_type_of_a_forward_declaration_is_checked_before_its_body_comes() {
    for (broken, expected) in [(true, Some(Why::Recursion)), (false, None)] {
        let mut p = Prelude::new(false);
        let result = if broken {
            never_ending(&mut p, Origin(24))
        } else {
            counting(&mut p)
        };
        let x = p.b.binder(Mark::Many, "x", p.nat_ty);
        let ty = p.b.pi(&[x], result);
        let g =
            p.b.declare_global("g", ty, None, Unfold::Transparent, GlobalKind::Def);
        assert_eq!(why(declared(&p, g)), expected);
    }
}

#[test]
fn a_loop_that_never_ends_in_a_default_of_the_body_is_refused() {
    // `function (x: Natural, k: Natural = spin) -> Natural { x }`
    let mut p = Prelude::new(false);
    let spin = never_ending(&mut p, Origin(25));
    let k = defaulted(&mut p, spin);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let ty = p.b.pi(&[x, k], p.nat_ty);
    let body_x = p.b.var(1);
    let body = p.b.lam(&[x, k], body_x);
    let g = p.b.define("g", ty, body);
    let refused = check(&p, &Table::default(), &[g], g);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(25)));
}

#[test]
fn a_loop_that_never_ends_in_the_default_of_a_local_function_is_refused() {
    let mut p = Prelude::new(false);
    let spin = never_ending(&mut p, Origin(26));
    let k = defaulted(&mut p, spin);
    let result = p.nat_ty;
    let x = p.b.var(0);
    let inner = p.b.fix_of_kind(
        "inner",
        FixKind::Function,
        &[k],
        result,
        x,
        Unfold::Transparent,
    );
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let ty = p.b.pi(&[n], p.nat_ty);
    let body = p.b.lam(&[n], inner);
    let g = p.b.define("g", ty, body);
    assert_eq!(
        why(check(&p, &Table::default(), &[g], g)),
        Some(Why::Recursion)
    );
}

/// `function count (n: Natural) -> Natural { match n { zero => zero, successor(m) =>
/// function (k: Natural = count(arg)) { k } } }` as a global, `arg` a variable
/// of `[n, count, m]`.
fn default_calls_self(p: &mut Prelude, arg: u32) -> GlobalId {
    let scrutinee = p.b.var(1);
    let zero = p.b.ctor(p.zero);
    let head = p.b.var(1);
    let value = p.b.var(arg);
    let call = p.b.app(head, &[value]);
    let k = defaulted(p, call);
    let k_use = p.b.var(0);
    let lam = p.b.lam(&[k], k_use);
    let body =
        p.b.match_on(scrutinee, p.nat, p.nat_ty, &[(p.zero, zero), (p.succ, lam)]);
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let fix = p.b.fix_of_kind(
        "count",
        FixKind::Function,
        &[n],
        p.nat_ty,
        body,
        Unfold::Transparent,
    );
    let ty = p.b.pi(&[n], p.nat_ty);
    p.b.define("counted", ty, fix)
}

#[test]
fn a_self_call_in_a_default_owes_the_same_decrease_as_one_in_the_body() {
    let mut p = Prelude::new(false);
    let broken = default_calls_self(&mut p, 2);
    assert_eq!(
        why(check(&p, &Table::default(), &[broken], broken)),
        Some(Why::Recursion)
    );
    let mut p = Prelude::new(false);
    let sound = default_calls_self(&mut p, 0);
    assert_eq!(check(&p, &Table::default(), &[sound], sound), Ok(()));
}

/// A type former `T` with the parameter and the index given and one
/// constructor with the field given, and a global named for it.
fn former_with(
    p: &mut Prelude,
    param: Binder,
    index: Binder,
    field: Binder,
) -> (GlobalId, TypeConId) {
    let t = p.b.declare_type("T", &[param], &[index]);
    p.b.declare_ctor(t, "mk", &[field], &[]);
    let ty = p.b.sort();
    let g = p.b.define("T", ty, ty);
    (g, t)
}

/// A binder `f: LOOP` for a loop that never ends, and one for a structural
/// loop.
fn loop_binders(p: &mut Prelude) -> (Binder, Binder) {
    let spin = never_ending(p, Origin(31));
    let count = counting(p);
    (
        p.b.binder(Mark::Many, "f", spin),
        p.b.binder(Mark::Many, "f", count),
    )
}

#[test]
fn a_loop_that_never_ends_in_a_field_of_a_constructor_is_refused() {
    let mut p = Prelude::new(false);
    let (broken, sound) = loop_binders(&mut p);
    let plain = p.b.binder(Mark::Many, "a", p.nat_ty);
    let (g, t) = former_with(&mut p, plain, plain, broken);
    let refused = former(&p, g, t);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(31)));
    let (g, t) = former_with(&mut p, plain, plain, sound);
    assert_eq!(former(&p, g, t), Ok(()));
}

#[test]
fn a_loop_that_never_ends_in_a_parameter_or_an_index_of_a_type_is_refused() {
    let mut p = Prelude::new(false);
    let (broken, sound) = loop_binders(&mut p);
    let plain = p.b.binder(Mark::Many, "a", p.nat_ty);
    let (g, t) = former_with(&mut p, broken, plain, plain);
    assert_eq!(why(former(&p, g, t)), Some(Why::Recursion));
    let (g, t) = former_with(&mut p, plain, broken, plain);
    assert_eq!(why(former(&p, g, t)), Some(Why::Recursion));
    let (g, t) = former_with(&mut p, sound, sound, plain);
    assert_eq!(former(&p, g, t), Ok(()));
}

#[test]
fn a_loop_that_never_ends_in_the_default_of_a_field_is_refused() {
    let mut p = Prelude::new(false);
    let spin = never_ending(&mut p, Origin(32));
    let count = counting(&mut p);
    let plain = p.b.binder(Mark::Many, "a", p.nat_ty);
    let broken = defaulted(&mut p, spin);
    let sound = defaulted(&mut p, count);
    let (g, t) = former_with(&mut p, plain, plain, broken);
    let refused = former(&p, g, t);
    assert_eq!(why(&refused), Some(Why::Recursion));
    assert_eq!(origin(refused), Some(Origin(32)));
    let (g, t) = former_with(&mut p, plain, plain, sound);
    assert_eq!(former(&p, g, t), Ok(()));
}

#[test]
fn a_field_stands_under_the_parameters_of_its_type() {
    // The loop in the field starts at the parameter `a`, variable 0 there, so
    // a walk that left the parameters out of scope would call it malformed.
    let mut p = Prelude::new(false);
    let head = p.b.var(0);
    let i = p.b.var(1);
    let call = p.b.app(head, &[i]);
    let state = p.b.binder(Mark::Many, "i", p.nat_ty);
    let fix = p.b.fix_of_kind(
        "spin",
        FixKind::Loop,
        &[state],
        p.nat_ty,
        call,
        Unfold::Opaque,
    );
    let param = p.b.binder(Mark::Many, "a", p.nat_ty);
    let start = p.b.var(0);
    let seeded = p.b.app(fix, &[start]);
    let field = p.b.binder(Mark::Many, "f", seeded);
    let plain = p.b.binder(Mark::Many, "b", p.nat_ty);
    let (g, t) = former_with(&mut p, param, plain, field);
    assert_eq!(former(&p, g, t), Ok(()));
}

/// A decided hole mentions what its goal and its hypotheses mention, and
/// nothing else (`lang.md` 3.1): the proof term the checker wrote behind it
/// is not read for the table, so a definition that runs, whose hole's proof
/// names one that may not end, ends.
#[test]
fn the_proof_term_of_a_decided_hole_mentions_nothing() {
    let mut p = Prelude::new(false);
    let spin = declare(&mut p, "spin");
    let id = declare(&mut p, "uses");
    let proof = p.b.global(spin);
    let certificate =
        p.b.store
            .add_evidence(lus_term::store::Evidence::Term(proof));
    let decided = p.b.store.add_decided(lus_term::term::DecidedData {
        goal: p.nat_ty,
        hypotheses: lus_term::term::Range::empty(),
        certificate: Some(certificate),
    });
    let body = p.b.add(Term::Decided(decided));
    let _ = p.b.signature.set_global_body(id, body);
    let table = Table {
        may_not_end: vec![spin],
        ..Table::default()
    };
    assert_eq!(check(&p, &table, &[id], id), Ok(()));
}
