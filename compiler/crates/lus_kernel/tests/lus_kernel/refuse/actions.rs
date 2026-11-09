//! An action is not a term (rule 6 of `lang.md` 1.3). The table of actions
//! the signature carries is the one the rule gives: each entry has its reason
//! in the type or the body of its definition, and none is missing. A call
//! that is no term never reduces, gives a new value each time it stands, and
//! stands in code only: never in a type, in a binding written `ghost`, as an
//! argument held at `ghost` or in an erased function. A tracked function calls
//! no action that runs.

use lus_kernel::Why;
use lus_term::check::Kind;
use lus_term::ids::{Class, CtorId, GlobalId, Ix, Origin, TermId, TypeConId};
use lus_term::term::{FixKind, PiClass, Term, Unfold, Written};

use crate::tokens::Tk;

// ---- the table of actions ---------------------------------------------------------

/// `f = function (heap: Heap) -> u64 { spend(heap) }`: it runs and takes a
/// token, so its type makes it an action.
fn takes_a_token(listed: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let token = tk.var(0);
    let body = tk.call(tk.t.spend, &[token]);
    let f = tk.function("f", &[heap], u64, body, Kind::Runs);
    if listed {
        tk.action(f);
    }
    (tk, f)
}

#[test]
fn an_action_by_its_type_missing_from_the_table_is_refused() {
    let (tk, f) = takes_a_token(false);
    tk.refused_for(f, Why::Actions(f));
}

#[test]
fn an_action_by_its_type_in_the_table_passes() {
    takes_a_token(true).0.accepted();
}

/// `noisy = function (n: u64) -> u64 { spend(fresh()) }`: nothing of its type
/// is used once, and its body calls an action, so it is one.
fn calls_an_action(listed: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let n = tk.plain("n", u64);
    let token = tk.call(tk.fresh, &[]);
    let body = tk.call(tk.t.spend, &[token]);
    let noisy = tk.function("noisy", &[n], u64, body, Kind::Runs);
    if listed {
        tk.action(noisy);
    }
    (tk, noisy)
}

#[test]
fn an_action_by_its_body_missing_from_the_table_is_refused() {
    let (tk, noisy) = calls_an_action(false);
    tk.refused_for(noisy, Why::Actions(noisy));
}

#[test]
fn an_action_by_its_body_in_the_table_passes() {
    calls_an_action(true).0.accepted();
}

/// `noisy` is an action, `apply = function (f: function (x: u64) -> u64, n:
/// u64) -> u64 { f(n) }` is none, and `bound = function (a: u64) -> u64 {
/// apply(noisy, a) }`. `bound` calls no action at the head of a call, but it
/// mentions `noisy` where it runs and hands it to `apply`, which calls it:
/// a mention is enough, so `bound` is an action.
fn hands_an_action_on(listed: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let noisy = word_function(&mut tk, true);
    let apply = apply(&mut tk);
    let a = tk.plain("a", u64);
    let (given, arg) = (tk.t.b.global(noisy), tk.var(0));
    let body = tk.call(apply, &[given, arg]);
    let bound = tk.function("bound", &[a], u64, body, Kind::Runs);
    if listed {
        tk.action(bound);
    }
    (tk, bound)
}

#[test]
fn a_definition_that_hands_an_action_on_is_an_action() {
    hands_an_action_on(true).0.accepted();
    let (tk, bound) = hands_an_action_on(false);
    tk.refused_for(bound, Why::Actions(bound));
}

/// `look = function (f: ghost function (x: u64) -> u64, n: u64) -> u64 { n }` and
/// `quiet = function (a: u64) -> u64 { look(noisy, a) }`: an argument for an
/// erased binder is only mentioned, so `quiet` is no action.
#[test]
fn a_mention_of_an_action_in_an_erased_argument_makes_no_action() {
    let build = |listed: bool| {
        let mut tk = Tk::new();
        let u64 = tk.t.u64_ty;
        let noisy = word_function(&mut tk, true);
        let x = tk.plain("x", u64);
        let f_ty = tk.t.b.pi(&[x], u64);
        let f = tk.ghost("f", f_ty);
        let n = tk.plain("n", u64);
        let body = tk.var(0);
        let look = tk.function("look", &[f, n], u64, body, Kind::Runs);
        let a = tk.plain("a", u64);
        let (given, arg) = (tk.t.b.global(noisy), tk.var(0));
        let body = tk.call(look, &[given, arg]);
        let quiet = tk.function("quiet", &[a], u64, body, Kind::Runs);
        if listed {
            tk.action(quiet);
        }
        (tk, quiet)
    };
    build(false).0.accepted();
    let (tk, quiet) = build(true);
    tk.refused_for(quiet, Why::Actions(quiet));
}

/// `pick = function (a: u64) -> Option(function (x: u64) -> u64) {
/// Some(noisy) }`: the name of a definition given as a field of a
/// constructor is held there and runs nothing, in a function as in an
/// instance of a trait. So `pick` is no action.
fn gives_an_action(listed: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let noisy = word_function(&mut tk, true);
    let x = tk.plain("x", u64);
    let f_ty = tk.t.b.pi(&[x], u64);
    let result = tk.t.option_of(f_ty);
    let a = tk.plain("a", u64);
    let given = tk.t.b.global(noisy);
    let body = tk.some_of(f_ty, given);
    let pick = tk.function("pick", &[a], result, body, Kind::Runs);
    if listed {
        tk.action(pick);
    }
    (tk, pick)
}

#[test]
fn a_function_that_gives_an_action_held_in_a_constructor_is_no_action() {
    gives_an_action(false).0.accepted();
    let (tk, pick) = gives_an_action(true);
    tk.refused_for(pick, Why::Actions(pick));
}

/// `pick = function (a: u64) -> Option(function (x: u64) -> u64) {
/// Some(<noisy or same>) }`, `apply_opt = function (o: Option(function (x:
/// u64) -> u64), n: u64) -> u64 { n }` and `held: Eq(u64, apply_opt(pick(1),
/// 1), apply_opt(pick(1), 1)) = Reflexivity;`. `pick` holds the name in a field and
/// is no action, so `pick(1)` is a term. A closed argument is read as it
/// computes: `pick(1)` is `Some(noisy)` there, and holds `noisy`.
fn given_what_a_call_computes(action: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let named = word_function(&mut tk, action);
    let f_ty = |tk: &mut Tk| {
        let x = tk.plain("x", u64);
        tk.t.b.pi(&[x], u64)
    };
    let held_ty = f_ty(&mut tk);
    let result = tk.t.option_of(held_ty);
    let a = tk.plain("a", u64);
    let given = tk.t.b.global(named);
    let body = tk.some_of(held_ty, given);
    let pick = tk.function("pick", &[a], result, body, Kind::Runs);
    let held_ty = f_ty(&mut tk);
    let o_ty = tk.t.option_of(held_ty);
    let o = tk.plain("o", o_ty);
    let n = tk.plain("n", u64);
    let body = tk.var(0);
    let apply_opt = tk.function("apply_opt", &[o, n], u64, body, Kind::Runs);
    let held = same_call(&mut tk, &|tk| {
        let one = tk.lit(1);
        let picked = tk.call(pick, &[one]);
        let one = tk.lit(1);
        tk.call(apply_opt, &[picked, one])
    });
    (tk, held)
}

#[test]
fn a_call_given_a_closed_argument_that_computes_to_an_action_is_no_term() {
    let (tk, held) = given_what_a_call_computes(true);
    tk.refused(held, Why::Action);
}

#[test]
fn a_call_given_a_closed_argument_that_computes_to_no_action_is_a_term() {
    given_what_a_call_computes(false).0.accepted();
}

/// `same = function (x: u64) -> u64 { x }`: it takes and gives nothing used
/// once and calls nothing, so it is a function of its argument.
fn takes_a_word(listed: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let x = tk.plain("x", u64);
    let body = tk.var(0);
    let same = tk.function("same", &[x], u64, body, Kind::Runs);
    if listed {
        tk.action(same);
    }
    (tk, same)
}

#[test]
fn a_definition_in_the_table_that_is_no_action_is_refused() {
    let (tk, same) = takes_a_word(true);
    tk.refused_for(same, Why::Actions(same));
}

#[test]
fn a_definition_that_is_no_action_left_out_of_the_table_passes() {
    takes_a_word(false).0.accepted();
}

/// A declared function is an action by its type alone: `plus` takes and
/// gives words, and `spend` takes a token.
#[test]
fn a_declaration_is_an_action_exactly_when_its_type_says_so() {
    let mut tk = Tk::new();
    let plus = tk.t.plus;
    tk.action(plus);
    tk.refused_for(plus, Why::Actions(plus));
    // `external take: function (heap: Heap) -> u64;`, left out of the table.
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let take_ty = tk.t.b.pi(&[heap], u64);
    let take = tk.t.b.declare("take", take_ty);
    tk.refused_for(take, Why::Actions(take));
    tk.action(take);
    tk.accepted();
}

/// `external wait: function (t: Thread) -> u64;`: it takes a value of class
/// `linear`, so it is an action (rule 6 of `lang.md` 1.3).
#[test]
fn a_resource_makes_an_action() {
    let build = |listed: bool| {
        let mut tk = Tk::new();
        let (thread_ty, u64) = (tk.t.thread_ty, tk.t.u64_ty);
        let thread = tk.plain("t", thread_ty);
        let wait_ty = tk.t.b.pi(&[thread], u64);
        let wait = tk.t.b.declare("wait", wait_ty);
        if listed {
            tk.action(wait);
        }
        (tk, wait)
    };
    build(true).0.accepted();
    let (tk, wait) = build(false);
    tk.refused_for(wait, Why::Actions(wait));
}

/// `external give: function (T: Type, x: T) -> (x: T, token: Heap);`: the
/// class of what it gives is not known, `linear` where `T` is in the program and
/// `tracked` where it is not, and it holds a token at every `T`. A type
/// known to be used once makes an action, whether its class is known or not
/// (rules 2 and 6 of `lang.md` 1.3).
fn gives_a_token_beside_a_variable(listed: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let heap_ty = tk.t.heap_ty;
    let sort = tk.t.b.sort();
    let ty = tk.ghost("T", sort);
    let ty_in_x = tk.var(0);
    let x = tk.plain("x", ty_in_x);
    let ty_in_result = tk.var(1);
    let field = tk.plain("x", ty_in_result);
    let token = tk.plain("token", heap_ty);
    let result = tk.t.b.tuple_ty(&[field, token]);
    let give_ty = tk.t.b.pi(&[ty, x], result);
    let give = tk.t.b.declare("give", give_ty);
    if listed {
        tk.action(give);
    }
    (tk, give)
}

#[test]
fn a_result_known_to_be_used_once_makes_an_action() {
    gives_a_token_beside_a_variable(true).0.accepted();
    let (tk, give) = gives_a_token_beside_a_variable(false);
    tk.refused_for(give, Why::Actions(give));
}

/// `external wrap: function (T: Type, x: T) -> Option(T);`: a result that is
/// not known to be used once makes no action.
#[test]
fn a_result_of_a_class_not_known_makes_no_action() {
    let build = |listed: bool| {
        let mut tk = Tk::new();
        let sort = tk.t.b.sort();
        let ty = tk.ghost("T", sort);
        let ty_in_x = tk.var(0);
        let x = tk.plain("x", ty_in_x);
        let ty_in_result = tk.var(1);
        let result = tk.t.option_of(ty_in_result);
        let wrap_ty = tk.t.b.pi(&[ty, x], result);
        let wrap = tk.t.b.declare("wrap", wrap_ty);
        if listed {
            tk.action(wrap);
        }
        (tk, wrap)
    };
    build(false).0.accepted();
    let (tk, wrap) = build(true);
    tk.refused_for(wrap, Why::Actions(wrap));
}

// ---- a call that is no term stands in code only ------------------------------------

/// `f` is an action by its type. `held: Option(function (heap: Heap) -> u64)
/// = Some(f);` is a constructor applied to the name of an action: it has no
/// binder, its type is not used once, and its body calls nothing. So it is
/// no action, and it is a value: an instance of a trait whose operations
/// take a token is one such (`lang.md` 2.15, 4.7).
fn holds_an_action(listed: bool) -> (Tk, GlobalId) {
    let (mut tk, f) = takes_a_token(true);
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let f_ty = tk.t.b.pi(&[heap], u64);
    let ty = tk.t.option_of(f_ty);
    let given = tk.t.b.global(f);
    let body = tk.some_of(f_ty, given);
    let held = tk.define("held", ty, body, Kind::Runs);
    if listed {
        tk.action(held);
    }
    (tk, held)
}

#[test]
fn a_value_that_holds_an_action_and_calls_none_is_no_action() {
    holds_an_action(false).0.accepted();
    let (tk, held) = holds_an_action(true);
    tk.refused_for(held, Why::Actions(held));
}

/// `f = function (heap: Heap, same: Equal(u64, <call>, <call>)) -> u64 {
/// spend(heap) }`, where the call is `spend(heap)` or `plus(1, 2)`: a call of
/// an action cannot stand in a type.
fn call_in_a_type(broken: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let call = |tk: &mut Tk, here: bool| {
        if broken {
            let token = tk.var(0);
            let call = tk.call(tk.t.spend, &[token]);
            if here { tk.here(call) } else { call }
        } else {
            let (one, two) = (tk.lit(1), tk.lit(2));
            tk.call(tk.t.plus, &[one, two])
        }
    };
    let left = call(&mut tk, true);
    let right = call(&mut tk, false);
    let proof_ty = tk.eq_of(u64, left, right);
    let same = tk.plain("same", proof_ty);
    let token = tk.var(1);
    let body = tk.call(tk.t.spend, &[token]);
    let f = tk.function("f", &[heap, same], u64, body, Kind::Runs);
    tk.action(f);
    (tk, f)
}

#[test]
fn a_call_of_an_action_in_a_type_is_refused() {
    let (tk, f) = call_in_a_type(true);
    tk.refused(f, Why::Action);
}

#[test]
fn a_call_of_a_function_of_its_arguments_in_a_type_passes() {
    call_in_a_type(false).0.accepted();
}

/// `f = function (heap: Heap) -> u64 { pinned: <0> Fact = freeze(heap); 0 }`:
/// a call of a tracked function that gives a fact is still a call in code.
/// With nothing written the binding stands where it is written, and the call
/// takes the token. Written `ghost`, the binding is erased, and the call is
/// refused there.
fn binding_of_a_fact(written: Written) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, fact_ty, u64) = (tk.t.heap_ty, tk.t.fact_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let token = tk.var(0);
    let call = tk.call(tk.freeze, &[token]);
    let call = tk.here(call);
    let rest = tk.lit(0);
    let body = tk.binding(written, "pinned", fact_ty, call, rest);
    let f = tk.function("f", &[heap], u64, body, Kind::Runs);
    tk.action(f);
    (tk, f)
}

#[test]
fn a_binding_of_a_tracked_call_that_gives_a_fact_passes() {
    binding_of_a_fact(Written::None).0.accepted();
}

/// `f = function (heap: Heap) -> u64 { pinned = freeze(heap); spend(heap) }`:
/// the binding's call is counted, so it takes the token, and the token used
/// again after it is used twice (`lang.md` 1.1, rule 6 of 1.3).
#[test]
fn a_binding_of_a_tracked_call_takes_its_token() {
    let mut tk = Tk::new();
    let (heap_ty, fact_ty, u64) = (tk.t.heap_ty, tk.t.fact_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let token = tk.var(0);
    let call = tk.call(tk.freeze, &[token]);
    // Under [heap, pinned].
    let again = tk.var(1);
    let again = tk.here(again);
    let rest = tk.call(tk.t.spend, &[again]);
    let body = tk.binding(Written::None, "pinned", fact_ty, call, rest);
    let f = tk.function("f", &[heap], u64, body, Kind::Runs);
    tk.action(f);
    tk.refused(f, Why::Marks);
}

#[test]
fn a_call_of_an_action_in_a_binding_written_zero_is_refused() {
    let (tk, f) = binding_of_a_fact(Written::Ghost);
    tk.refused(f, Why::Action);
}

/// `keep = function (n: ghost u64, k: u64) -> u64 { k };` and `f = function
/// (heap: Heap) -> u64 { keep(<n>, 0) }`: an argument held at `ghost` is an erased
/// position, so `spend(heap)` cannot stand there. Bound in front of the call,
/// it runs where it is written, and the binder only mentions what it gave.
fn call_as_an_argument(bound: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let n = tk.ghost("n", u64);
    let k = tk.plain("k", u64);
    let body = tk.var(0);
    let keep = tk.function("keep", &[n, k], u64, body, Kind::Runs);
    let heap = tk.plain("heap", heap_ty);
    let token = tk.var(0);
    let call = tk.call(tk.t.spend, &[token]);
    let call = tk.here(call);
    let zero = tk.lit(0);
    let body = if bound {
        // Under [heap, got].
        let got = tk.var(0);
        let rest = tk.call(keep, &[got, zero]);
        tk.binding(Written::None, "got", u64, call, rest)
    } else {
        tk.call(keep, &[call, zero])
    };
    let f = tk.function("f", &[heap], u64, body, Kind::Runs);
    tk.action(f);
    (tk, f)
}

#[test]
fn a_call_of_an_action_as_an_argument_held_at_zero_is_refused() {
    let (tk, f) = call_as_an_argument(false);
    tk.refused(f, Why::Action);
}

#[test]
fn a_call_of_an_action_bound_in_front_of_the_call_passes() {
    call_as_an_argument(true).0.accepted();
}

/// `lemma = function (heap: ghost Heap) -> Fact { freeze(heap) }`: its result is
/// a fact and no binder is used once, so it is erased, and an erased function
/// calls no action.
#[test]
fn a_call_of_an_action_in_an_erased_function_is_refused() {
    let mut tk = Tk::new();
    let (heap_ty, fact_ty) = (tk.t.heap_ty, tk.t.fact_ty);
    let heap = tk.ghost("heap", heap_ty);
    let token = tk.var(0);
    let body = tk.call(tk.freeze, &[token]);
    let body = tk.here(body);
    let lemma = tk.function("lemma", &[heap], fact_ty, body, Kind::Erased);
    tk.refused(lemma, Why::Action);
}

// ---- a call that is no term gives a new value --------------------------------------

/// `external start: function () -> Thread`, which gives a new resource, and
/// `external merge: function (left: Thread, right: Thread) -> Thread`, both
/// actions by their types. Two values of `Thread` may differ, where two
/// tokens of a type that is all there is of them are one (`lang.md` 1.5).
fn threads(tk: &mut Tk) -> (GlobalId, GlobalId) {
    let thread_ty = tk.t.thread_ty;
    let start_ty = tk.t.b.pi(&[], thread_ty);
    let start = tk.t.b.declare("start", start_ty);
    let left = tk.plain("left", thread_ty);
    let right = tk.plain("right", thread_ty);
    let merge_ty = tk.t.b.pi(&[left, right], thread_ty);
    let merge = tk.t.b.declare("merge", merge_ty);
    tk.action(start);
    tk.action(merge);
    (start, merge)
}

/// `f = function () -> Thread { a: Thread = start(); b: Thread = start();
/// same: Eq(Thread, a, b) = Reflexivity; merge(a, b) }`: two calls of one action
/// with the same arguments are two calls, and what they give are two values.
#[test]
fn two_bindings_of_one_action_are_not_one_value() {
    let mut tk = Tk::new();
    let heap_ty = tk.t.thread_ty;
    let (fresh, join) = threads(&mut tk);
    // Under [a, b].
    let (left, right) = (tk.var(1), tk.var(0));
    let proof_ty = tk.eq_of(heap_ty, left, right);
    let witness = tk.var(1);
    let proof = tk.refl_of(heap_ty, witness);
    let proof = tk.here(proof);
    // Under [a, b, same].
    let (a, b) = (tk.var(2), tk.var(1));
    let rest = tk.call(join, &[a, b]);
    let body = tk.binding(Written::None, "same", proof_ty, proof, rest);
    let second = tk.call(fresh, &[]);
    let body = tk.binding(Written::None, "b", heap_ty, second, body);
    let first = tk.call(fresh, &[]);
    let body = tk.binding(Written::None, "a", heap_ty, first, body);
    let f = tk.function("f", &[], heap_ty, body, Kind::Runs);
    tk.action(f);
    tk.refused(f, Why::Mismatch);
}

/// The same with `plus(1, 2)` bound twice: a function of its arguments gives
/// equal results on equal arguments, and a binding is transparent.
#[test]
fn two_bindings_of_one_function_of_its_arguments_are_one_value() {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    // Under [a, b].
    let (left, right) = (tk.var(1), tk.var(0));
    let proof_ty = tk.eq_of(u64, left, right);
    let witness = tk.var(1);
    let proof = tk.refl_of(u64, witness);
    // Under [a, b, same].
    let rest = tk.var(2);
    let body = tk.binding(Written::None, "same", proof_ty, proof, rest);
    let (one, two) = (tk.lit(1), tk.lit(2));
    let second = tk.call(tk.t.plus, &[one, two]);
    let body = tk.binding(Written::None, "b", u64, second, body);
    let (one, two) = (tk.lit(1), tk.lit(2));
    let first = tk.call(tk.t.plus, &[one, two]);
    let body = tk.binding(Written::None, "a", u64, first, body);
    tk.function("f", &[], u64, body, Kind::Runs);
    tk.accepted();
}

/// `f = function (x: ty) -> ty { a: ty = loop (s: ty = x) { s }; same:
/// Eq(ty, a, x) = Reflexivity; a }`. The start value is bound in front of the loop,
/// so the value of `a` is a block that ends with the loop called: `{ start:
/// ty = x; once(start) }`. A loop is a function called where it is written
/// (`lang.md` 2.14): it is a term exactly when a call of that function is.
fn loop_that_gives_its_state(ty: TermId) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let x = tk.plain("x", ty);
    let s = tk.plain("s", ty);
    // The body of the loop stands under [x, start, s, once].
    let state = tk.var(1);
    let once =
        tk.t.b
            .fix_of_kind("once", FixKind::Loop, &[s], ty, state, Unfold::Transparent);
    // Under [x, start].
    let start = tk.var(0);
    let looped = tk.t.b.app(once, &[start]);
    let from = tk.var(0);
    let looped = tk.binding(Written::None, "start", ty, from, looped);
    // Under [x, a].
    let (left, right) = (tk.var(0), tk.var(1));
    let proof_ty = tk.eq_of(ty, left, right);
    let witness = tk.var(0);
    let proof = tk.refl_of(ty, witness);
    let proof = tk.here(proof);
    // Under [x, a, same].
    let rest = tk.var(1);
    let body = tk.binding(Written::None, "same", proof_ty, proof, rest);
    let body = tk.binding(Written::None, "a", ty, looped, body);
    let f = tk.function("f", &[x], ty, body, Kind::Runs);
    (tk, f)
}

/// Where the body of a loop names the action `noisy`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Named {
    /// `look(noisy, s)`, with `look = function (f: ghost function (x: u64) ->
    /// u64, n: u64) -> u64 { n }`: an argument for a binder held at `ghost`.
    Erased,
    /// `{ held: Option(function (x: u64) -> u64) = Some(noisy); s }`: a
    /// field of a constructor.
    Held,
    /// `apply(noisy, s)`: an argument that runs.
    Runs,
}

/// `f = function (x: u64) -> u64 { a: u64 = loop (s: u64 = x) { <body> };
/// same: Eq(u64, a, x) = Reflexivity; a }`, where the body names `noisy` as
/// `named` says and gives `s`. A loop is an action as a definition is: by
/// what its body mentions where it runs (rule 6 of `lang.md` 1.3, 2.14).
fn loop_naming(named: Named) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let noisy = word_function(&mut tk, true);
    let x = tk.plain("x", u64);
    let f_ty = tk.t.b.pi(&[x], u64);
    let f = tk.ghost("f", f_ty);
    let n = tk.plain("n", u64);
    let given = tk.var(0);
    let look = tk.function("look", &[f, n], u64, given, Kind::Runs);
    let apply = apply(&mut tk);
    let x = tk.plain("x", u64);
    let s = tk.plain("s", u64);
    // The body of the loop stands under [x, start, s, once].
    let named_noisy = tk.t.b.global(noisy);
    let body = match named {
        Named::Erased => {
            let state = tk.var(1);
            tk.call(look, &[named_noisy, state])
        }
        Named::Held => {
            let x_of = tk.plain("x", u64);
            let held_ty = tk.t.b.pi(&[x_of], u64);
            let option = tk.t.option_of(held_ty);
            let held = tk.some_of(held_ty, named_noisy);
            // Under [x, start, s, once, held].
            let state = tk.var(2);
            tk.binding(Written::None, "held", option, held, state)
        }
        Named::Runs => {
            let state = tk.var(1);
            tk.call(apply, &[named_noisy, state])
        }
    };
    let once =
        tk.t.b
            .fix_of_kind("once", FixKind::Loop, &[s], u64, body, Unfold::Transparent);
    // Under [x, start].
    let start = tk.var(0);
    let looped = tk.t.b.app(once, &[start]);
    let from = tk.var(0);
    let looped = tk.binding(Written::None, "start", u64, from, looped);
    // Under [x, a].
    let (left, right) = (tk.var(0), tk.var(1));
    let proof_ty = tk.eq_of(u64, left, right);
    let witness = tk.var(0);
    let proof = tk.refl_of(u64, witness);
    let proof = tk.here(proof);
    // Under [x, a, same].
    let rest = tk.var(1);
    let body = tk.binding(Written::None, "same", proof_ty, proof, rest);
    let body = tk.binding(Written::None, "a", u64, looped, body);
    let f = tk.function("f", &[x], u64, body, Kind::Runs);
    if named == Named::Runs {
        tk.action(f);
    }
    (tk, f)
}

#[test]
fn a_loop_that_names_an_action_in_an_erased_argument_is_a_term_and_unfolds() {
    loop_naming(Named::Erased).0.accepted();
}

#[test]
fn a_loop_that_holds_an_action_in_a_field_is_a_term_and_unfolds() {
    loop_naming(Named::Held).0.accepted();
}

#[test]
fn a_loop_that_names_an_action_where_it_runs_is_an_action() {
    let (tk, f) = loop_naming(Named::Runs);
    tk.refused(f, Why::Mismatch);
}

/// How a definition uses `holds = (run = noisy)`, a constant that holds the
/// name of an action in a field.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Uses {
    /// `calls = function (n: u64) -> u64 { holds.run(n) }`.
    Calls,
    /// `hands = function (n: u64) -> u64 { pass(holds, n) }`, with `pass =
    /// function (o: (run: function (x: u64) -> u64), n: u64) -> u64 { n }`.
    Hands,
}

/// A definition that uses `holds` as `uses` says, in the table of actions
/// when `listed` says so. A projection of a closed value is read where it
/// reduces: `holds.run` is `noisy` there, so a call of it mentions `noisy`
/// where it runs. `holds` given along holds `noisy` in a field, which runs
/// nothing (rule 6 of `lang.md` 1.3).
fn using_a_constant(uses: Uses, listed: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let noisy = word_function(&mut tk, true);
    let record_ty = |tk: &mut Tk| {
        let x = tk.plain("x", u64);
        let run_ty = tk.t.b.pi(&[x], u64);
        let run = tk.plain("run", run_ty);
        tk.t.b.tuple_ty(&[run])
    };
    let ty = record_ty(&mut tk);
    let named = tk.t.b.global(noisy);
    let value = tk.t.b.tuple(ty, &[named]);
    let ty = record_ty(&mut tk);
    let holds = tk.define("holds", ty, value, Kind::Runs);
    let n = tk.plain("n", u64);
    let user = match uses {
        Uses::Calls => {
            let base = tk.t.b.global(holds);
            let run = tk.t.b.proj(base, 0, "run");
            let arg = tk.var(0);
            let body = tk.t.b.app(run, &[arg]);
            tk.function("calls", &[n], u64, body, Kind::Runs)
        }
        Uses::Hands => {
            let o_ty = record_ty(&mut tk);
            let o = tk.plain("o", o_ty);
            let m = tk.plain("m", u64);
            let given = tk.var(0);
            let pass = tk.function("pass", &[o, m], u64, given, Kind::Runs);
            let (record, arg) = (tk.t.b.global(holds), tk.var(0));
            let body = tk.call(pass, &[record, arg]);
            tk.function("hands", &[n], u64, body, Kind::Runs)
        }
    };
    if listed {
        tk.action(user);
    }
    (tk, user)
}

#[test]
fn a_definition_that_calls_a_field_of_a_constant_holding_an_action_is_an_action() {
    using_a_constant(Uses::Calls, true).0.accepted();
    let (tk, calls) = using_a_constant(Uses::Calls, false);
    tk.refused_for(calls, Why::Actions(calls));
}

#[test]
fn a_definition_that_hands_a_constant_holding_an_action_along_is_no_action() {
    using_a_constant(Uses::Hands, false).0.accepted();
    let (tk, hands) = using_a_constant(Uses::Hands, true);
    tk.refused_for(hands, Why::Actions(hands));
}

/// A loop over a number is a function of its states: it unfolds, and what
/// it gives is the state it was started with.
#[test]
fn a_loop_over_plain_numbers_unfolds() {
    let u64 = Tk::new().t.u64_ty;
    let (tk, _) = loop_that_gives_its_state(u64);
    tk.accepted();
}

/// A loop that takes a value used once is an action by its type, so it
/// never unfolds: what it gives is a new value, and nothing says it is the
/// one it took. A `Thread` is such a value whose values may differ.
#[test]
fn a_loop_over_a_value_used_once_never_unfolds() {
    let thread = Tk::new().t.thread_ty;
    let (mut tk, f) = loop_that_gives_its_state(thread);
    tk.action(f);
    tk.refused(f, Why::Mismatch);
}

/// `first = function (T: Type, x: T) -> Equal(T, second(T, x), x) { Reflexivity }`,
/// then `second = function (T: Type, x: T) -> T { loop (s: <mark> T = x) {
/// s } }`. `first` is typed before `second`, and unfolds it. Written
/// `tracked`, the state is used once whatever `T` is, so the loop is an
/// action by its type, wherever it is met first, and `second`, which runs
/// it, is one too: its call stands in no type (rule 6 of `lang.md` 1.3,
/// 2.14). With nothing written it is a function of its state.
fn typed_before_its_loop(mark: Written) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    // `first` comes first, over a stand-in for the call of `second`, which
    // takes its place once `second` is made. Under [T, x].
    let sort = tk.t.b.sort();
    let t = tk.plain("T", sort);
    let of_t = tk.var(0);
    let x = tk.plain("x", of_t);
    // The stand-in is written over, so it is a node of its own.
    let stand_in = tk.t.b.store.add_apart(Term::Var(Ix(0)), Origin::CHECKER);
    let (of_t, given) = (tk.var(1), tk.var(0));
    let proof_ty = tk.eq_of(of_t, stand_in, given);
    let (of_t, given) = (tk.var(1), tk.var(0));
    let proof = tk.refl_of(of_t, given);
    let first = tk.function("first", &[t, x], proof_ty, proof, Kind::Erased);
    let sort = tk.t.b.sort();
    let t = tk.plain("T", sort);
    let of_t = tk.var(0);
    let x = tk.plain("x", of_t);
    // The state stands under [T, x], the result under [T, x, s] and the
    // body under [T, x, s, once].
    let of_t = tk.var(1);
    let s = tk.t.b.written(mark, "s", of_t);
    let result = tk.var(2);
    let state = tk.var(1);
    let once = tk.t.b.fix_of_kind(
        "once",
        FixKind::Loop,
        &[s],
        result,
        state,
        Unfold::Transparent,
    );
    // Under [T, x].
    let start = tk.var(0);
    let body = tk.t.b.app(once, &[start]);
    let result = tk.var(1);
    let second = tk.function("second", &[t, x], result, body, Kind::Runs);
    if mark == Written::Tracked {
        tk.action(second);
    }
    // Under [T, x] of `first`.
    let (of_t, given) = (tk.var(1), tk.var(0));
    let call = tk.call(second, &[of_t, given]);
    let node = tk.t.b.store.term(call).expect("the call is in the store");
    let origin = tk.t.b.store.origin(call).expect("the call has a place");
    assert!(tk.t.b.store.overwrite(stand_in, node, origin));
    (tk, first)
}

#[test]
fn a_loop_that_is_an_action_never_unfolds_in_a_global_typed_before_it() {
    let (tk, first) = typed_before_its_loop(Written::Tracked);
    tk.refused_for(first, Why::Action);
}

#[test]
fn a_loop_over_plain_numbers_unfolds_in_a_global_typed_before_it() {
    typed_before_its_loop(Written::None).0.accepted();
}

/// `Pend = tracked type { Mk }`: a token the program makes with its
/// constructor.
fn pend(tk: &mut Tk) -> (TypeConId, CtorId, TermId) {
    let pend =
        tk.t.b
            .declare_type_of("Pend", &[], &[], Some(Class::Tracked));
    let mk = tk.t.b.declare_ctor(pend, "Mk", &[], &[]);
    let ty = tk.t.b.type_con(pend);
    (pend, mk, ty)
}

/// `Pend = tracked type { Mk(n: u64) }`: a token whose values differ, so
/// that two of them are one only where their fields are (`lang.md` 1.5).
fn pend_holding(tk: &mut Tk) -> (TypeConId, CtorId, TermId) {
    let pend =
        tk.t.b
            .declare_type_of("Pend", &[], &[], Some(Class::Tracked));
    let u64 = tk.t.u64_ty;
    let n = tk.plain("n", u64);
    let mk = tk.t.b.declare_ctor(pend, "Mk", &[n], &[]);
    let ty = tk.t.b.type_con(pend);
    (pend, mk, ty)
}

/// `f = function (x: u64) -> u64 { start = <first>; a = loop (s = start) { s
/// }; same: Eq(<ty>, a, <first>) = Reflexivity; <use a>; x }`, with the state a
/// `u64` from `0`, or a `Pend` from `.Mk(0)`, which is taken apart at the
/// end. Nothing of the type of `f` is used once: what makes the loop an
/// action is its own type, whatever stands around it (`lang.md` 2.14, rule
/// 6 of 1.3).
fn loop_inside_a_plain_function(token: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let (pend, mk, pend_ty) = pend_holding(&mut tk);
    let ty = if token { pend_ty } else { u64 };
    let first = |tk: &mut Tk| {
        if token {
            let head = tk.t.b.ctor(mk);
            let zero = tk.lit(0);
            tk.t.b.app(head, &[zero])
        } else {
            tk.lit(0)
        }
    };
    let x = tk.plain("x", u64);
    let s = tk.plain("s", ty);
    // The body of the loop stands under [x, start, s, once].
    let state = tk.var(1);
    let once =
        tk.t.b
            .fix_of_kind("once", FixKind::Loop, &[s], ty, state, Unfold::Transparent);
    // Under [x, start].
    let start = tk.var(0);
    let looped = tk.t.b.app(once, &[start]);
    // Under [x, start, a].
    let left = tk.var(0);
    let right = first(&mut tk);
    let proof_ty = tk.eq_of(ty, left, right);
    let witness = first(&mut tk);
    let proof = tk.refl_of(ty, witness);
    let proof = tk.here(proof);
    // Under [x, start, a, same], and the branch under its field too.
    let rest = if token {
        let (scrutinee, x) = (tk.var(1), tk.var(4));
        tk.match_on(scrutinee, pend, pend_ty, u64, &[(mk, x)])
    } else {
        tk.var(3)
    };
    let body = tk.binding(Written::None, "same", proof_ty, proof, rest);
    let body = tk.binding(Written::None, "a", ty, looped, body);
    let from = first(&mut tk);
    let body = tk.binding(Written::None, "start", ty, from, body);
    let f = tk.function("f", &[x], u64, body, Kind::Runs);
    (tk, f)
}

#[test]
fn a_loop_over_numbers_inside_a_plain_function_unfolds() {
    loop_inside_a_plain_function(false).0.accepted();
}

/// The loop is an action by its type, so its body calls one, and so does
/// the body of `f`.
#[test]
fn a_loop_over_a_tracked_type_inside_a_plain_function_never_unfolds() {
    let (mut tk, f) = loop_inside_a_plain_function(true);
    tk.action(f);
    tk.refused(f, Why::Mismatch);
}

/// `g = function (same: Equal(u64, loop (s = <first>) { 0 }, 0)) -> u64 { 0 }`,
/// with the state a `u64` from `ghost` or a `Pend` from `.Mk`. A loop over
/// numbers is a term and reduces in a type. A loop whose state holds a token
/// is an action by its type, and stands where code does only (rule 6 of
/// `lang.md` 1.3).
fn loop_in_a_type(token: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let (_, mk, pend_ty) = pend(&mut tk);
    let (ty, first) = if token {
        (pend_ty, tk.t.b.ctor(mk))
    } else {
        (u64, tk.lit(0))
    };
    let s = tk.plain("s", ty);
    let zero = tk.lit(0);
    let once =
        tk.t.b
            .fix_of_kind("once", FixKind::Loop, &[s], u64, zero, Unfold::Transparent);
    let looped = tk.t.b.app(once, &[first]);
    let looped = tk.here(looped);
    let zero = tk.lit(0);
    let same_ty = tk.eq_of(u64, looped, zero);
    let same = tk.plain("same", same_ty);
    let body = tk.lit(0);
    let g = tk.function("g", &[same], u64, body, Kind::Runs);
    (tk, g)
}

#[test]
fn a_loop_over_numbers_in_a_type_passes() {
    loop_in_a_type(false).0.accepted();
}

#[test]
fn a_loop_over_a_tracked_type_in_a_type_is_refused() {
    let (tk, g) = loop_in_a_type(true);
    tk.refused(g, Why::Action);
}

/// `f = function (x: u64) -> u64 { r: u64 = loop (i: u64 = 0) { a: u64 =
/// loop (s: <ty> = <first>) { <use s>; 0 }; i }; same: Eq(u64, r, 0) = Reflexivity;
/// x }`, with the inner state a `u64` from `ghost`, or a `Pend` from `.Mk` taken
/// apart. The outer loop takes and gives numbers only; with a `Pend` the loop
/// it runs is an action by its type, so its body calls an action and it is
/// one too (rule 6 of `lang.md` 1.3, 2.14).
fn loop_around_a_loop(token: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let (pend, mk, pend_ty) = pend(&mut tk);
    let (ty, first) = if token {
        (pend_ty, tk.t.b.ctor(mk))
    } else {
        (u64, tk.lit(0))
    };
    let x = tk.plain("x", u64);
    // The inner body stands under [x, i, outer, s, inner].
    let inner_body = if token {
        let (scrutinee, zero) = (tk.var(1), tk.lit(0));
        tk.match_on(scrutinee, pend, pend_ty, u64, &[(mk, zero)])
    } else {
        tk.lit(0)
    };
    let s = tk.plain("s", ty);
    let inner = tk.t.b.fix_of_kind(
        "inner",
        FixKind::Loop,
        &[s],
        u64,
        inner_body,
        Unfold::Transparent,
    );
    let ran = tk.t.b.app(inner, &[first]);
    // The outer body stands under [x, i, outer], and its rest under [x, i,
    // outer, a].
    let state = tk.var(2);
    let outer_body = tk.binding(Written::None, "a", u64, ran, state);
    let i = tk.plain("i", u64);
    let outer = tk.t.b.fix_of_kind(
        "outer",
        FixKind::Loop,
        &[i],
        u64,
        outer_body,
        Unfold::Transparent,
    );
    let zero = tk.lit(0);
    let looped = tk.t.b.app(outer, &[zero]);
    // Under [x, r].
    let (left, right) = (tk.var(0), tk.lit(0));
    let proof_ty = tk.eq_of(u64, left, right);
    let witness = tk.lit(0);
    let proof = tk.refl_of(u64, witness);
    let proof = tk.here(proof);
    // Under [x, r, same].
    let rest = tk.var(2);
    let body = tk.binding(Written::None, "same", proof_ty, proof, rest);
    let body = tk.binding(Written::None, "r", u64, looped, body);
    let f = tk.function("f", &[x], u64, body, Kind::Runs);
    (tk, f)
}

#[test]
fn a_loop_that_runs_a_loop_over_numbers_unfolds() {
    loop_around_a_loop(false).0.accepted();
}

#[test]
fn a_loop_that_runs_a_loop_over_a_tracked_type_never_unfolds() {
    let (mut tk, f) = loop_around_a_loop(true);
    tk.action(f);
    tk.refused(f, Why::Mismatch);
}

/// `f = function (x: u64) -> u64 { a: u64 = loop (s: Pend = .Mk) { <take s
/// apart>; 0 }; x }`: nothing of the type of `f` is used once, and its body
/// runs a loop whose state is a token. That loop is an action by its type,
/// so `f` calls an action and is one (rule 6 of `lang.md` 1.3, 2.14).
fn runs_a_loop_over_a_token(listed: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let (pend, mk, pend_ty) = pend(&mut tk);
    let x = tk.plain("x", u64);
    // The body of the loop stands under [x, s, once].
    let (scrutinee, zero) = (tk.var(1), tk.lit(0));
    let body = tk.match_on(scrutinee, pend, pend_ty, u64, &[(mk, zero)]);
    let s = tk.plain("s", pend_ty);
    let once =
        tk.t.b
            .fix_of_kind("once", FixKind::Loop, &[s], u64, body, Unfold::Transparent);
    let first = tk.t.b.ctor(mk);
    let ran = tk.t.b.app(once, &[first]);
    // Under [x, a].
    let rest = tk.var(1);
    let body = tk.binding(Written::None, "a", u64, ran, rest);
    let f = tk.function("f", &[x], u64, body, Kind::Runs);
    if listed {
        tk.action(f);
    }
    (tk, f)
}

#[test]
fn a_definition_that_runs_a_loop_over_a_token_is_an_action() {
    runs_a_loop_over_a_token(true).0.accepted();
    let (tk, f) = runs_a_loop_over_a_token(false);
    tk.refused_for(f, Why::Actions(f));
}

/// `g = function (x: u64) -> u64 { a: (n: u64, b: Pend) = loop (i: u64 = 0)
/// { (n = i, b = .Mk) }; <take a.b apart>; x }`: the loop takes a number and
/// gives a token, so it is an action by its result alone, and `g` is one.
fn runs_a_loop_that_gives_a_token(listed: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let (pend, mk, pend_ty) = pend(&mut tk);
    let x = tk.plain("x", u64);
    let pair_ty = |tk: &mut Tk| {
        let n = tk.plain("n", u64);
        let b = tk.plain("b", pend_ty);
        tk.t.b.tuple_ty(&[n, b])
    };
    // The body of the loop stands under [x, i, once].
    let result = pair_ty(&mut tk);
    let (state, made) = (tk.var(1), tk.t.b.ctor(mk));
    let given = tk.t.b.tuple(result, &[state, made]);
    let i = tk.plain("i", u64);
    let once = tk.t.b.fix_of_kind(
        "once",
        FixKind::Loop,
        &[i],
        result,
        given,
        Unfold::Transparent,
    );
    let zero = tk.lit(0);
    let ran = tk.t.b.app(once, &[zero]);
    // Under [x, a].
    let whole = tk.var(0);
    let scrutinee = tk.t.b.proj(whole, 1, "b");
    let rest = tk.var(1);
    let rest = tk.match_on(scrutinee, pend, pend_ty, u64, &[(mk, rest)]);
    let ty = pair_ty(&mut tk);
    let body = tk.binding(Written::None, "a", ty, ran, rest);
    let g = tk.function("g", &[x], u64, body, Kind::Runs);
    if listed {
        tk.action(g);
    }
    (tk, g)
}

#[test]
fn a_definition_that_runs_a_loop_that_gives_a_token_is_an_action() {
    runs_a_loop_that_gives_a_token(true).0.accepted();
    let (tk, g) = runs_a_loop_that_gives_a_token(false);
    tk.refused_for(g, Why::Actions(g));
}

/// `f = function (heap: Heap) -> u64 { pinned: <0> Equal(u64, 0, 0) = loop (i:
/// u64 = 0) { a: u64 = loop (s: Pend = .Mk) { <take s apart>; 0 }; Reflexivity };
/// spend(heap) }`. The outer loop gives a fact, and it is an action since the loop it
/// runs is one by its type. With nothing written the binding stands where
/// it is written, as one of any call that is no term does (rule 6 of
/// `lang.md` 1.3). Written `ghost`, it is erased, and the inner loop is refused
/// there.
fn zero_is_zero(tk: &mut Tk) -> TermId {
    let (u64, left, right) = (tk.t.u64_ty, tk.lit(0), tk.lit(0));
    tk.eq_of(u64, left, right)
}

fn binding_of_a_loop_that_runs_one(written: Written) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let (pend, mk, pend_ty) = pend(&mut tk);
    let heap = tk.plain("heap", heap_ty);
    // The inner body stands under [heap, i, outer, s, inner].
    let (scrutinee, zero) = (tk.var(1), tk.lit(0));
    let inner_body = tk.match_on(scrutinee, pend, pend_ty, u64, &[(mk, zero)]);
    let s = tk.plain("s", pend_ty);
    let inner = tk.t.b.fix_of_kind(
        "inner",
        FixKind::Loop,
        &[s],
        u64,
        inner_body,
        Unfold::Transparent,
    );
    let first = tk.t.b.ctor(mk);
    let ran = tk.t.b.app(inner, &[first]);
    let ran = tk.here(ran);
    // The outer body stands under [heap, i, outer], its rest under [heap, i,
    // outer, a].
    let fact_ty = zero_is_zero(&mut tk);
    let zero = tk.lit(0);
    let given = tk.refl_of(u64, zero);
    let outer_body = tk.binding(Written::None, "a", u64, ran, given);
    let i = tk.plain("i", u64);
    let outer = tk.t.b.fix_of_kind(
        "outer",
        FixKind::Loop,
        &[i],
        fact_ty,
        outer_body,
        Unfold::Transparent,
    );
    let zero = tk.lit(0);
    let looped = tk.t.b.app(outer, &[zero]);
    // Under [heap, pinned].
    let token = tk.var(1);
    let rest = tk.call(tk.t.spend, &[token]);
    let fact_ty = zero_is_zero(&mut tk);
    let body = tk.binding(written, "pinned", fact_ty, looped, rest);
    let f = tk.function("f", &[heap], u64, body, Kind::Runs);
    tk.action(f);
    (tk, f)
}

#[test]
fn a_binding_of_a_loop_that_runs_an_action_loop_stands_in_code() {
    binding_of_a_loop_that_runs_one(Written::None).0.accepted();
}

#[test]
fn a_loop_that_runs_an_action_loop_in_a_binding_written_zero_is_refused() {
    let (tk, f) = binding_of_a_loop_that_runs_one(Written::Ghost);
    tk.refused(f, Why::Action);
}

/// `f = function (x: <ty>) -> <result> { got: <ty> = loop () { x }; same:
/// Eq(<ty>, got, x) = Reflexivity; <use got> }`. A loop with no state is called
/// where it is written. Over a number it unfolds to the value it captured;
/// one that gives a `Thread`, a value used once, is an action by its type,
/// and what it gives is a new value (rule 6 of `lang.md` 1.3, 2.14).
fn stateless_loop(token: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.thread_ty, tk.t.u64_ty);
    // `external finish: function (thread: Thread) -> u64`, which takes it.
    let thread = tk.plain("thread", heap_ty);
    let finish_ty = tk.t.b.pi(&[thread], u64);
    let finish = tk.t.b.declare("finish", finish_ty);
    tk.action(finish);
    let ty = if token { heap_ty } else { u64 };
    let x = tk.plain("x", ty);
    // The body stands under [x, once].
    let captured = tk.var(1);
    let once = tk.t.b.fix_of_kind(
        "once",
        FixKind::Loop,
        &[],
        ty,
        captured,
        Unfold::Transparent,
    );
    // Under [x, got].
    let (left, right) = (tk.var(0), tk.var(1));
    let proof_ty = tk.eq_of(ty, left, right);
    let witness = tk.var(1);
    let proof = tk.refl_of(ty, witness);
    let proof = tk.here(proof);
    // Under [x, got, same].
    let got = tk.var(1);
    let rest = if token { tk.call(finish, &[got]) } else { got };
    let body = tk.binding(Written::None, "same", proof_ty, proof, rest);
    let body = tk.binding(Written::None, "got", ty, once, body);
    let f = tk.function("f", &[x], u64, body, Kind::Runs);
    if token {
        tk.action(f);
    }
    (tk, f)
}

#[test]
fn a_loop_with_no_state_over_a_number_unfolds() {
    stateless_loop(false).0.accepted();
}

#[test]
fn a_loop_with_no_state_that_gives_a_value_used_once_never_unfolds() {
    let (tk, f) = stateless_loop(true);
    tk.refused(f, Why::Mismatch);
}

/// `g = function (x: <ty>, same: Equal(<ty>, loop () { x }, x)) -> u64 { <use
/// x> }`: a loop with no state that gives a token is an action, and stands
/// in no type.
fn stateless_loop_in_a_type(token: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let ty = if token { heap_ty } else { u64 };
    let x = tk.plain("x", ty);
    // The body of the loop stands under [x, once].
    let captured = tk.var(1);
    let once = tk.t.b.fix_of_kind(
        "once",
        FixKind::Loop,
        &[],
        ty,
        captured,
        Unfold::Transparent,
    );
    let once = tk.here(once);
    let right = tk.var(0);
    let same_ty = tk.eq_of(ty, once, right);
    let same = tk.plain("same", same_ty);
    // Under [x, same].
    let given = tk.var(1);
    let body = if token {
        tk.call(tk.t.spend, &[given])
    } else {
        given
    };
    let g = tk.function("g", &[x, same], u64, body, Kind::Runs);
    if token {
        tk.action(g);
    }
    (tk, g)
}

#[test]
fn a_loop_with_no_state_over_a_number_in_a_type_passes() {
    stateless_loop_in_a_type(false).0.accepted();
}

#[test]
fn a_loop_with_no_state_that_gives_a_token_in_a_type_is_refused() {
    let (tk, g) = stateless_loop_in_a_type(true);
    tk.refused(g, Why::Action);
}

/// `noisy = function (n: u64) -> u64 { spend(fresh()) };` is an action by its
/// body, and it never unfolds: `Equal(u64, noisy(1), <right>)` holds by `Reflexivity`
/// for no `right`, where the same over `same = function (x: u64) -> u64 { x
/// }` holds for `linear`.
#[test]
fn a_call_of_an_action_never_unfolds() {
    let build = |action: bool| {
        let mut tk = Tk::new();
        let u64 = tk.t.u64_ty;
        let n = tk.plain("n", u64);
        let body = if action {
            let token = tk.call(tk.fresh, &[]);
            tk.call(tk.t.spend, &[token])
        } else {
            tk.var(0)
        };
        let callee = tk.function("callee", &[n], u64, body, Kind::Runs);
        if action {
            tk.action(callee);
        }
        // `f = function () -> u64 { got: u64 = callee(1); same: Equal(u64, got,
        // 1) = Reflexivity; got }`.
        let one = tk.lit(1);
        let call = tk.call(callee, &[one]);
        // Under [got].
        let (left, right) = (tk.var(0), tk.lit(1));
        let proof_ty = tk.eq_of(u64, left, right);
        let witness = tk.lit(1);
        let proof = tk.refl_of(u64, witness);
        let proof = tk.here(proof);
        // Under [got, same].
        let rest = tk.var(1);
        let body = tk.binding(Written::None, "same", proof_ty, proof, rest);
        let body = tk.binding(Written::None, "got", u64, call, body);
        let f = tk.function("f", &[], u64, body, Kind::Runs);
        if action {
            tk.action(f);
        }
        (tk, f)
    };
    build(false).0.accepted();
    let (tk, f) = build(true);
    tk.refused(f, Why::Mismatch);
}

// ---- a function value ---------------------------------------------------------------

/// `same = function (x: u64) -> u64 { x };`, `apply = function (f: function
/// (x: u64) -> u64, n: u64) -> u64 { f(n) };` and `known: Eq(u64, apply(same,
/// 1), 1) = Reflexivity;`: `apply` makes a call through a function value that is not
/// known, and still reduces when it is given a known function that is no
/// action.
#[test]
fn a_call_through_a_known_function_that_is_no_action_reduces_in_a_type() {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let x = tk.plain("x", u64);
    let body = tk.var(0);
    let same = tk.function("same", &[x], u64, body, Kind::Runs);
    let apply = apply(&mut tk);
    let (given, one) = (tk.t.b.global(same), tk.lit(1));
    let left = tk.call(apply, &[given, one]);
    let right = tk.lit(1);
    let proof_ty = tk.eq_of(u64, left, right);
    let witness = tk.lit(1);
    let proof = tk.refl_of(u64, witness);
    tk.define("known", proof_ty, proof, Kind::Erased);
    tk.accepted();
}

/// `apply = function (f: function (x: u64) -> u64, n: u64) -> u64 { f(n) }`.
fn apply(tk: &mut Tk) -> GlobalId {
    let u64 = tk.t.u64_ty;
    let x = tk.plain("x", u64);
    let f_ty = tk.t.b.pi(&[x], u64);
    let f = tk.plain("f", f_ty);
    let n = tk.plain("n", u64);
    let (head, arg) = (tk.var(1), tk.var(0));
    let body = tk.t.b.app(head, &[arg]);
    tk.function("apply", &[f, n], u64, body, Kind::Runs)
}

/// `noisy` is an action whose type is that of a function of its argument.
/// `held: Equal(u64, apply(noisy, 1), apply(noisy, 1)) = Reflexivity;`: an argument
/// that holds a code address holds no action, or the call is no term.
#[test]
fn a_call_that_is_given_an_action_is_no_term() {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let n = tk.plain("n", u64);
    let token = tk.call(tk.fresh, &[]);
    let body = tk.call(tk.t.spend, &[token]);
    let noisy = tk.function("noisy", &[n], u64, body, Kind::Runs);
    tk.action(noisy);
    let apply = apply(&mut tk);
    let call = |tk: &mut Tk, here: bool| {
        let (given, one) = (tk.t.b.global(noisy), tk.lit(1));
        let call = tk.call(apply, &[given, one]);
        if here { tk.here(call) } else { call }
    };
    let left = call(&mut tk, true);
    let right = call(&mut tk, false);
    let proof_ty = tk.eq_of(u64, left, right);
    let witness = call(&mut tk, false);
    let proof = tk.refl_of(u64, witness);
    let held = tk.define("held", proof_ty, proof, Kind::Erased);
    tk.refused(held, Why::Action);
}

/// `noisy = function (n: u64) -> u64 { spend(fresh()) }`, an action whose
/// type is that of a function of its argument, or `same = function (x: u64)
/// -> u64 { x }`, which is no action.
fn word_function(tk: &mut Tk, action: bool) -> GlobalId {
    let u64 = tk.t.u64_ty;
    let n = tk.plain("n", u64);
    if action {
        let token = tk.call(tk.fresh, &[]);
        let body = tk.call(tk.t.spend, &[token]);
        let noisy = tk.function("noisy", &[n], u64, body, Kind::Runs);
        tk.action(noisy);
        noisy
    } else {
        let body = tk.var(0);
        tk.function("same", &[n], u64, body, Kind::Runs)
    }
}

/// `held: Equal(u64, <call>, <call>) = Reflexivity;`, with `call` built afresh for each
/// side and for the witness.
fn same_call(tk: &mut Tk, call: &dyn Fn(&mut Tk) -> TermId) -> GlobalId {
    let u64 = tk.t.u64_ty;
    let left = call(tk);
    let left = tk.here(left);
    let right = call(tk);
    let proof_ty = tk.eq_of(u64, left, right);
    let witness = call(tk);
    let proof = tk.refl_of(u64, witness);
    tk.define("held", proof_ty, proof, Kind::Erased)
}

/// `kept: function (x: u64) -> u64 = <noisy or same>;` and `held: Equal(u64,
/// apply(kept, 1), apply(kept, 1)) = Reflexivity;`. With `noisy`, `kept` mentions
/// an action where it runs, so it is one, and the argument `kept` holds it.
fn given_a_name(action: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let named = word_function(&mut tk, action);
    let x = tk.plain("x", u64);
    let f_ty = tk.t.b.pi(&[x], u64);
    let value = tk.t.b.global(named);
    let kept = tk.define("kept", f_ty, value, Kind::Runs);
    if action {
        tk.action(kept);
    }
    let apply = apply(&mut tk);
    let held = same_call(&mut tk, &|tk| {
        let (given, one) = (tk.t.b.global(kept), tk.lit(1));
        tk.call(apply, &[given, one])
    });
    (tk, held)
}

#[test]
fn a_call_given_a_constant_that_names_an_action_is_no_term() {
    let (tk, held) = given_a_name(true);
    tk.refused(held, Why::Action);
}

#[test]
fn a_call_given_a_constant_that_names_a_function_of_its_arguments_is_a_term() {
    given_a_name(false).0.accepted();
}

/// `holds: Option(function (x: u64) -> u64) = Some(<noisy or same>);`, `g =
/// function (k: const Option(function (x: u64) -> u64), a: u64) -> u64 { a
/// };` and `held: Eq(u64, g(holds, 1), g(holds, 1)) = Reflexivity;`: a record
/// constant that holds the name of an action, given for a key, holds that
/// action.
fn key_given_a_record(action: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let named = word_function(&mut tk, action);
    let x = tk.plain("x", u64);
    let f_ty = tk.t.b.pi(&[x], u64);
    let record_ty = tk.t.option_of(f_ty);
    let value = tk.t.b.global(named);
    let value = tk.some_of(f_ty, value);
    let holds = tk.define("holds", record_ty, value, Kind::Runs);
    let mut k = tk.plain("k", record_ty);
    k.key = true;
    let a = tk.plain("a", u64);
    let body = tk.var(0);
    let g = tk.function("g", &[k, a], u64, body, Kind::Runs);
    let held = same_call(&mut tk, &|tk| {
        let (given, one) = (tk.t.b.global(holds), tk.lit(1));
        tk.call(g, &[given, one])
    });
    (tk, held)
}

#[test]
fn a_key_given_a_record_constant_that_holds_an_action_is_no_term() {
    let (tk, held) = key_given_a_record(true);
    tk.refused(held, Why::Action);
}

#[test]
fn a_key_given_a_record_constant_of_functions_of_their_arguments_is_a_term() {
    key_given_a_record(false).0.accepted();
}

/// `g = function (k: const function (x: u64) -> u64, a: u64) -> u64 { a }` and
/// `caller = function (a: u64) -> u64 { g(<noisy or same>, a) }`. A key is a
/// closed value inside the body, and a call through it a term there, so what
/// a call gives it holds no action its type does not show (rule 6 of
/// `lang.md` 1.3, 2.15).
fn key_given_a_name(action: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let named = word_function(&mut tk, action);
    let x = tk.plain("x", u64);
    let f_ty = tk.t.b.pi(&[x], u64);
    let mut k = tk.plain("k", f_ty);
    k.key = true;
    let a = tk.plain("a", u64);
    let body = tk.var(0);
    let g = tk.function("g", &[k, a], u64, body, Kind::Runs);
    let a = tk.plain("a", u64);
    let given = tk.t.b.global(named);
    let given = tk.here(given);
    let value = tk.var(0);
    let body = tk.call(g, &[given, value]);
    let caller = tk.function("caller", &[a], u64, body, Kind::Runs);
    (tk, caller)
}

#[test]
fn a_key_given_an_action_its_type_does_not_show_is_refused() {
    let (tk, caller) = key_given_a_name(true);
    tk.refused(caller, Why::Action);
}

#[test]
fn a_key_given_a_function_of_its_arguments_is_accepted() {
    key_given_a_name(false).0.accepted();
}

/// `g = function (k: constant function (<taken>) -> u64, a: u64) -> u64 { a
/// };` given a lambda. With `<taken>` the heap, the lambda is `function (heap)
/// { spend(heap) }`: it takes a token, an action its type shows, which a call
/// through the key is no term by. With `x: u64`, it is `function (x) {
/// noisy(x) }`, an action its type does not show (`lang.md` 2.15).
fn key_given_a_lambda(takes_a_token: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let noisy = word_function(&mut tk, true);
    let taken = |tk: &mut Tk| {
        if takes_a_token {
            let heap_ty = tk.t.heap_ty;
            tk.plain("heap", heap_ty)
        } else {
            tk.plain("x", u64)
        }
    };
    let t = taken(&mut tk);
    let f_ty = tk.t.b.pi(&[t], u64);
    let mut k = tk.plain("k", f_ty);
    k.key = true;
    let a = tk.plain("a", u64);
    let body = tk.var(0);
    let g = tk.function("g", &[k, a], u64, body, Kind::Runs);
    let t = taken(&mut tk);
    let inner = tk.var(0);
    let callee = if takes_a_token { tk.t.spend } else { noisy };
    let inner = tk.call(callee, &[inner]);
    let given = tk.t.b.lam(&[t], inner);
    let given = tk.here(given);
    let a = tk.plain("a", u64);
    let value = tk.var(0);
    let body = tk.call(g, &[given, value]);
    let caller = tk.function("caller", &[a], u64, body, Kind::Runs);
    // The lambda mentions an action where it runs.
    tk.action(caller);
    (tk, caller)
}

#[test]
fn a_key_given_a_lambda_that_acts_by_its_body_is_refused() {
    let (tk, caller) = key_given_a_lambda(false);
    tk.refused(caller, Why::Action);
}

#[test]
fn a_key_given_a_lambda_whose_type_shows_its_action_is_accepted() {
    key_given_a_lambda(true).0.accepted();
}

/// `peek = function (o: Option(<f>), n: u64) -> u64 { n };` and `g = function
/// (k: const Option(<f>), same: Eq(u64, peek(k, 1), peek(k, 1))) -> u64 { 0
/// }`, where `<f>` is `function (heap: Heap) -> u64` or `function (x: u64) ->
/// u64`. A key holds only the actions its type shows: one it hides is
/// refused where the key is given, and a call through one its type shows
/// makes the callee an action. So given on, it holds no action the call
/// could run, and the call is a term either way (rule 6 of `lang.md` 1.3).
fn key_passed_on(takes_a_token: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let f_ty = |tk: &mut Tk| {
        let taken = if takes_a_token {
            let heap_ty = tk.t.heap_ty;
            tk.plain("heap", heap_ty)
        } else {
            tk.plain("x", u64)
        };
        let f_ty = tk.t.b.pi(&[taken], u64);
        tk.t.option_of(f_ty)
    };
    let o_ty = f_ty(&mut tk);
    let o = tk.plain("o", o_ty);
    let n = tk.plain("n", u64);
    let body = tk.var(0);
    let peek = tk.function("peek", &[o, n], u64, body, Kind::Runs);
    let k_ty = f_ty(&mut tk);
    let mut k = tk.plain("k", k_ty);
    k.key = true;
    let call = |tk: &mut Tk, here: bool| {
        let (key, one) = (tk.var(0), tk.lit(1));
        let call = tk.call(peek, &[key, one]);
        if here { tk.here(call) } else { call }
    };
    let left = call(&mut tk, true);
    let right = call(&mut tk, false);
    let same_ty = tk.eq_of(u64, left, right);
    let same = tk.ghost("same", same_ty);
    let body = tk.lit(0);
    let g = tk.function("g", &[k, same], u64, body, Kind::Runs);
    (tk, g)
}

#[test]
fn a_call_given_a_key_whose_type_holds_an_action_is_a_term() {
    key_passed_on(true).0.accepted();
}

#[test]
fn a_call_given_a_key_of_functions_of_their_arguments_is_a_term() {
    key_passed_on(false).0.accepted();
}

/// `g = function (f: <0> function (x: u64) -> u64, same: Equal(u64, f(1), f(1)))
/// -> u64 { 0 }`: the type of `g` calls through `f`, so `f` is a function
/// value whose calls are terms there, and every call of `g` gives it what may
/// stand in a type (rule 6 of `lang.md` 1.3). A function held at `ghost` is
/// closed, so a call through it is a term too.
fn call_through_a_parameter(written: Written) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let x = tk.plain("x", u64);
    let f_ty = tk.t.b.pi(&[x], u64);
    let f = tk.t.b.written(written, "f", f_ty);
    let call = |tk: &mut Tk, here: bool| {
        let (head, one) = (tk.var(0), tk.lit(1));
        let call = tk.t.b.app(head, &[one]);
        if here { tk.here(call) } else { call }
    };
    let left = call(&mut tk, true);
    let right = call(&mut tk, false);
    let proof_ty = tk.eq_of(u64, left, right);
    let same = tk.plain("same", proof_ty);
    let body = tk.lit(0);
    let g = tk.function("g", &[f, same], u64, body, Kind::Runs);
    (tk, g)
}

#[test]
fn a_call_through_a_binder_the_type_calls_through_is_a_term() {
    call_through_a_parameter(Written::None).0.accepted();
}

#[test]
fn a_call_through_a_function_held_at_zero_is_a_term() {
    call_through_a_parameter(Written::Ghost).0.accepted();
}

/// `g = function (f: function (x: u64) -> u64, same: Equal(u64, f(1), f(1))) ->
/// <result> { <body> }`: an erased function holds every binder at `ghost`, so
/// the type of a binder may call through an earlier one, which is closed
/// (`lang.md` 1.2, rule 6 of 1.3). With a fact for a result and no binder
/// used once `g` is erased; with `u64` for a result it runs, and its type
/// calls through `f`, so the call through `f` is a term there too.
fn call_in_a_later_binder(erased: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (u64, fact_ty) = (tk.t.u64_ty, tk.t.fact_ty);
    let fact = tk.t.b.declare("fact", fact_ty);
    let x = tk.plain("x", u64);
    let f_ty = tk.t.b.pi(&[x], u64);
    let f = tk.plain("f", f_ty);
    let call = |tk: &mut Tk, here: bool| {
        let (head, one) = (tk.var(0), tk.lit(1));
        let call = tk.t.b.app(head, &[one]);
        if here { tk.here(call) } else { call }
    };
    let left = call(&mut tk, true);
    let right = call(&mut tk, false);
    let same_ty = tk.eq_of(u64, left, right);
    let same = tk.plain("same", same_ty);
    let g = if erased {
        let body = tk.t.b.global(fact);
        tk.function("g", &[f, same], fact_ty, body, Kind::Erased)
    } else {
        let body = tk.lit(0);
        tk.function("g", &[f, same], u64, body, Kind::Runs)
    };
    (tk, g)
}

#[test]
fn a_call_through_a_binder_in_the_type_of_a_later_one_is_a_term_in_an_erased_function() {
    call_in_a_later_binder(true).0.accepted();
}

#[test]
fn a_call_through_a_binder_in_the_type_of_a_later_one_is_a_term_in_a_function_that_runs() {
    call_in_a_later_binder(false).0.accepted();
}

/// `Box = free type { mk(more: <field>) }` and `f = function (b: Box) -> u64 {
/// match b { mk(more) => { held: 0 <result> = more(<argument>); 0 } } }`. A
/// variable held at `ghost` is closed whatever bound it, a pattern too (`lang.md`
/// 2.15). The field is a function type that is erased, of class `ghost`, or one
/// that runs, of class `free`: a call through the first is a term in a binding
/// written `ghost`, and a call through the second is no term.
fn call_through_a_field(erased: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (u64, fact_ty) = (tk.t.u64_ty, tk.t.fact_ty);
    let fact = tk.t.b.declare("fact", fact_ty);
    let (domain, range) = if erased {
        (fact_ty, fact_ty)
    } else {
        (u64, u64)
    };
    let e = tk.plain("e", domain);
    let field_ty = tk.t.b.pi(&[e], range);
    let boxed =
        tk.t.b
            .declare_type_of("Box", &[], &[], Some(lus_term::ids::Class::Many));
    let field = tk.plain("more", field_ty);
    let mk = tk.t.b.declare_ctor(boxed, "mk", &[field], &[]);
    let box_ty = tk.t.b.type_con(boxed);
    let b = tk.plain("b", box_ty);
    // Under [b, more].
    let head = tk.var(0);
    let arg = if erased {
        tk.t.b.global(fact)
    } else {
        tk.lit(1)
    };
    let call = tk.t.b.app(head, &[arg]);
    let call = tk.here(call);
    let rest = tk.lit(0);
    let branch = tk.binding(Written::Ghost, "held", range, call, rest);
    let scrutinee = tk.var(0);
    let body = tk.match_on(scrutinee, boxed, box_ty, u64, &[(mk, branch)]);
    let f = tk.function("f", &[b], u64, body, Kind::Runs);
    (tk, f)
}

#[test]
fn a_call_through_a_field_of_class_zero_bound_by_a_pattern_is_a_term() {
    call_through_a_field(true).0.accepted();
}

#[test]
fn a_call_through_a_field_that_runs_bound_by_a_pattern_is_no_term() {
    let (tk, f) = call_through_a_field(false);
    tk.refused(f, Why::Action);
}

/// `external congruence: function (f: function (x: u64) -> u64, a: u64, b: u64, same:
/// Eq(u64, a, b)) -> Eq(u64, f(a), f(b));`: its result is a fact and no
/// binder is used once, so it is erased and holds every binder at `ghost`,
/// whatever its type. So `f` is closed, and the calls through it in the
/// result are terms.
#[test]
fn a_binder_of_an_erased_function_is_held_at_zero() {
    let mut tk = Tk::new();
    let u64 = tk.t.u64_ty;
    let x = tk.plain("x", u64);
    let f_ty = tk.t.b.pi(&[x], u64);
    let f = tk.plain("f", f_ty);
    let a = tk.plain("a", u64);
    let b = tk.plain("b", u64);
    let (left, right) = (tk.var(1), tk.var(0));
    let same_ty = tk.eq_of(u64, left, right);
    let same = tk.plain("same", same_ty);
    // Under [f, a, b, same].
    let (head, arg) = (tk.var(3), tk.var(2));
    let left = tk.t.b.app(head, &[arg]);
    let (head, arg) = (tk.var(3), tk.var(1));
    let right = tk.t.b.app(head, &[arg]);
    let result = tk.eq_of(u64, left, right);
    let cong_ty = tk.t.b.pi(&[f, a, b, same], result);
    tk.t.b.declare("cong", cong_ty);
    tk.accepted();
}

/// `g = function (f: function (x: u64) -> u64, same: Equal(u64, apply(f, 1),
/// apply(f, 1))) -> u64 { 0 }`: `apply` is no action, and the code address it
/// is given is not closed, so the call is no term.
#[test]
fn a_call_given_a_code_address_that_is_not_closed_is_no_term() {
    let build = || {
        let mut tk = Tk::new();
        let u64 = tk.t.u64_ty;
        let apply = apply(&mut tk);
        let x = tk.plain("x", u64);
        let f_ty = tk.t.b.pi(&[x], u64);
        let f = tk.plain("f", f_ty);
        let call = |tk: &mut Tk, here: bool| {
            let (given, one) = (tk.var(0), tk.lit(1));
            let call = tk.call(apply, &[given, one]);
            if here { tk.here(call) } else { call }
        };
        let left = call(&mut tk, true);
        let right = call(&mut tk, false);
        let proof_ty = tk.eq_of(u64, left, right);
        let same = tk.plain("same", proof_ty);
        let body = tk.lit(0);
        let g = tk.function("g", &[f, same], u64, body, Kind::Runs);
        (tk, g)
    };
    let (tk, g) = build();
    tk.refused(g, Why::Action);
}

/// `external Family: function (k: Option(function (heap: Heap) -> u64)) ->
/// Type;` and `g = function (x: ghost Family(Some(f))) -> u64 { 0 }`, with `f`
/// an action. A type former is of class `ghost`, so no binder of it is in the
/// program and no argument of it is a code address the call could run: the
/// call is a term whatever its argument holds.
#[test]
fn a_call_of_a_callee_of_class_zero_given_an_action_is_a_term() {
    let (mut tk, f) = takes_a_token(true);
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let f_ty = tk.t.b.pi(&[heap], u64);
    let k_ty = tk.t.option_of(f_ty);
    let k = tk.plain("k", k_ty);
    let sort = tk.t.b.sort();
    let family_ty = tk.t.b.pi(&[k], sort);
    let family = tk.t.b.declare("Family", family_ty);
    tk.kind(family, Kind::Erased);
    let given = tk.t.b.global(f);
    let instance = tk.some_of(f_ty, given);
    let x_ty = tk.call(family, &[instance]);
    let x = tk.ghost("x", x_ty);
    let body = tk.lit(0);
    tk.function("g", &[x], u64, body, Kind::Runs);
    tk.accepted();
}

/// `g = function (k: ghost function (heap: Heap) -> u64, heap: ghost Heap, same: 0
/// Eq(u64, k(heap), k(heap))) -> u64 { 0 }`: a function that runs and takes
/// a token is an action by its type, whatever names it. A call through `k`
/// is a call of an action, held at `ghost` or not, and stands in no type.
#[test]
fn a_call_through_a_function_value_whose_type_takes_a_token_is_no_term() {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let taken = tk.plain("heap", heap_ty);
    let k_ty = tk.t.b.pi(&[taken], u64);
    let k = tk.ghost("k", k_ty);
    let heap = tk.ghost("heap", heap_ty);
    let call = |tk: &mut Tk, here: bool| {
        let (head, token) = (tk.var(1), tk.var(0));
        let call = tk.t.b.app(head, &[token]);
        if here { tk.here(call) } else { call }
    };
    let left = call(&mut tk, true);
    let right = call(&mut tk, false);
    let same_ty = tk.eq_of(u64, left, right);
    let same = tk.ghost("same", same_ty);
    let body = tk.lit(0);
    let g = tk.function("g", &[k, heap, same], u64, body, Kind::Runs);
    tk.refused(g, Why::Action);
}

// ---- a tracked function emits no code -----------------------------------------------

/// `t = tracked function (heap: Heap) -> <result> { <call> }`, where the call
/// is `spend(heap)`, which runs, or `renew(heap, 0)`, which is tracked.
fn tracked_caller(broken: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let token = tk.var(0);
    let (result, body) = if broken {
        let call = tk.call(tk.t.spend, &[token]);
        (u64, tk.here(call))
    } else {
        let at = tk.lit(0);
        (heap_ty, tk.call(tk.t.renew, &[token, at]))
    };
    let caller = tk.function_of(
        "caller",
        &[heap],
        result,
        body,
        PiClass::Tracked,
        Kind::Tracked,
    );
    tk.action(caller);
    (tk, caller)
}

#[test]
fn a_call_of_an_action_that_runs_from_a_tracked_function_is_refused() {
    let (tk, caller) = tracked_caller(true);
    tk.refused(caller, Why::Action);
}

#[test]
fn a_call_of_a_tracked_action_from_a_tracked_function_passes() {
    tracked_caller(false).0.accepted();
}

/// `external pass: function (T: Type, x: T) -> T;` and `t = tracked function
/// (heap: Heap) -> Heap { pass(Heap, heap) }`. `pass` runs, since its result
/// is of a class not known, and it is no action, since nothing it takes or
/// gives is known to be used once. Its call in the body of a tracked
/// function is a term, as it is in a type: nothing of it is in the program.
#[test]
fn a_call_of_a_function_that_runs_and_is_no_action_from_a_tracked_function_passes() {
    let mut tk = Tk::new();
    let heap_ty = tk.t.heap_ty;
    let sort = tk.t.b.sort();
    let ty = tk.t.b.erased("T", sort);
    let of = tk.var(0);
    let x = tk.plain("x", of);
    let result = tk.var(1);
    let pass_ty = tk.t.b.pi_of(&[ty, x], result, PiClass::Computed);
    let pass = tk.t.b.declare("pass", pass_ty);
    tk.kind(pass, Kind::Runs);
    let heap = tk.plain("heap", heap_ty);
    let token = tk.var(0);
    let body = tk.call(pass, &[heap_ty, token]);
    let caller = tk.function_of(
        "caller",
        &[heap],
        heap_ty,
        body,
        PiClass::Tracked,
        Kind::Tracked,
    );
    tk.action(caller);
    tk.accepted();
}

/// `t = tracked function (heap: Heap, n: u64, same: Equal(u64, n, 0)) ->
/// <result> { match same { Reflexivity => <call> } }`, where the call is
/// `spend(heap)`, which runs, or `renew(heap, 0)`, which is tracked. The
/// branch makes `n` the number `0`, and it is still the body of a tracked
/// function, where nothing runs.
fn tracked_caller_in_a_branch(broken: bool) -> (Tk, GlobalId) {
    let mut tk = Tk::new();
    let (heap_ty, u64) = (tk.t.heap_ty, tk.t.u64_ty);
    let heap = tk.plain("heap", heap_ty);
    let n = tk.plain("n", u64);
    let (left, right) = (tk.var(0), tk.lit(0));
    let same_ty = tk.eq_of(u64, left, right);
    let same = tk.plain("same", same_ty);
    // Under [heap, n, same].
    let (left, right) = (tk.var(1), tk.lit(0));
    let scrutinee_ty = tk.eq_of(u64, left, right);
    let token = tk.var(2);
    let (result, call) = if broken {
        let call = tk.call(tk.t.spend, &[token]);
        (u64, tk.here(call))
    } else {
        let at = tk.lit(0);
        (heap_ty, tk.call(tk.t.renew, &[token, at]))
    };
    let scrutinee = tk.var(0);
    let (eq, refl) = (tk.eq, tk.refl);
    let body = tk.match_on(scrutinee, eq, scrutinee_ty, result, &[(refl, call)]);
    let caller = tk.function_of(
        "caller",
        &[heap, n, same],
        result,
        body,
        PiClass::Tracked,
        Kind::Tracked,
    );
    tk.action(caller);
    (tk, caller)
}

#[test]
fn a_call_of_an_action_that_runs_in_a_branch_of_a_tracked_function_is_refused() {
    let (tk, caller) = tracked_caller_in_a_branch(true);
    tk.refused(caller, Why::Action);
}

#[test]
fn a_call_of_a_tracked_action_in_a_branch_of_a_tracked_function_passes() {
    tracked_caller_in_a_branch(false).0.accepted();
}
