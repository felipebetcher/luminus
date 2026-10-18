//! The kernel against the checker on the built-in forms of memory and on
//! holes whose goal is over parts (`lang.md` 0, 2.10, 3.1). Each program is
//! built by hand, once, and given to both: the kernel checks it whole, and
//! the checker runs the passes that count it and type its forms. The two
//! share no code, so they agree by accident only when both are right.
//!
//! The typing of the checker reads the type a binding declares and does not
//! type its value against it, and the kernel does. So the checker is also
//! asked the type of the value of each binding, and that type has to be the
//! one the binding declares: there the two say what each form gives.
//!
//! Each test says what `lang.md` asks of its program, and asks it of both.
//! A test whose name ends in `is_where_the_checkers_differ` is one the two
//! answer differently: it is not run, and what is written beside it is the
//! rule the two read differently.
//!
//! The certificate of a hole is not read by the passes of the checker: it
//! is checked where the hole is decided, against the problem the checker
//! makes of the goal. So the checker's answer to a hole is its own checker
//! of certificates on its own problem, and the kernel's is the kernel's
//! check of the definition the hole stands in.

#[allow(dead_code)]
#[path = "refuse/forms.rs"]
mod forms;

use forms::{
    E, Fm, HERE, Local, Param, Point, Proof, Resource, TwoCells, block, call, cell, cut, end,
    field, frame, ghost, half, here, lit, mend, of, plain, tuple, tuple_ty, v, whole,
};
use lus_core::arith::certificate::{Certificate, EndAt, FactRef, check as checker_check};
use lus_core::arith::problem::Problem;
use lus_core::arith::translate::translate;
use lus_core::check::CheckInfo;
use lus_core::check::action::fill_actions;
use lus_core::check::erased::check_group;
use lus_core::check::nosize::SizeReason;
use lus_core::check::typing::{Locals, type_of};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{GlobalId, Lvl, Origin, TermId};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::term::{Binder, PiClass, SortClass, Term, Written};
use lus_core::testing::Scope;
use lus_core::value::{Env, Value};
use lus_decide::omega::{Decision, decide};
use lus_kernel::{Refusal, Why};

// ---- the two checkers side by side ----------------------------------------------

/// Runs `work` on a context that holds what the fixture holds, and puts it
/// back.
fn with_cx<R>(fm: &mut Fm, work: impl FnOnce(&mut Cx, &mut LevelGraph) -> R) -> R {
    let mut levels = fm.c.b.level_graph();
    let mut cx = fm.c.b.take_cx();
    let out = work(&mut cx, &mut levels);
    let (store, signature, _) = cx.into_parts();
    fm.c.b.store = store;
    fm.c.b.signature = signature;
    out
}

/// What the checker says of `id`: every global is counted in the order it
/// was declared, with the table of actions worked out first, the body of
/// `id` is typed, and so is the value of each of its bindings. `Err` says
/// what it refuses the definition for.
fn checker_says(fm: &mut Fm, id: GlobalId) -> Result<(), String> {
    checker_says_with(fm, id, Marks::LeftOut)
}

/// How the type the checker finds for the value of a binding is compared
/// with the type the binding declares.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Marks {
    /// As the checker writes it.
    AsWritten,
    /// With `tracked` left out where the checker writes it at the head of
    /// a field of the tuple type that a form gives.
    LeftOut,
}

fn checker_says_with(fm: &mut Fm, id: GlobalId, marks: Marks) -> Result<(), String> {
    let said = with_cx(fm, |cx, levels| {
        let mut info = CheckInfo::default();
        let no_size =
            |_: &mut Cx, _: &mut LevelGraph, _: Lvl, _: &Value, _: &[Value]| Ok(None::<SizeReason>);
        for global in (0..cx.signature().global_count()).map(GlobalId::new) {
            fill_actions(cx, &[global], &mut info).map_err(|error| format!("{error:?}"))?;
            let counted = check_group(cx, levels, &mut info, &[global], &no_size)
                .map_err(|error| format!("{error:?}"))?;
            for (counted, errors) in counted {
                if counted == id && !errors.is_empty() {
                    let codes: Vec<u16> = errors.iter().map(|error| error.code.number()).collect();
                    return Err(format!("LUS{codes:?}"));
                }
            }
        }
        let Some(body) = cx.signature().global(id).and_then(|decl| decl.body) else {
            return Err("the definition has no body".to_string());
        };
        type_of(cx, levels, &mut Locals::new(), body)
            .map(|_| ())
            .map_err(|error| format!("{error:?}"))?;
        bindings_typed(cx, levels, body, marks)
    });
    match said {
        Ok(None) => Ok(()),
        Ok(Some((number, found, declared))) => Err(format!(
            "binding {number} declares `{}` and its value has the type `{}`",
            fm.c.b.print(declared),
            fm.c.b.print(found)
        )),
        Err(said) => Err(said),
    }
}

/// The type the checker finds for the value of each binding of a body is
/// the type the binding declares. The typing of the checker reads the
/// declared type of a binding and leaves its value to what made the term,
/// so the test asks it of each value: that is where the two say what a
/// form gives.
///
/// Gives the first binding where the two types differ, by its number, with
/// the type found and the type declared.
fn bindings_typed(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    body: TermId,
    marks: Marks,
) -> Result<Option<(usize, TermId, TermId)>, String> {
    let said = |error: CoreError| format!("{error:?}");
    let mut locals = Locals::new();
    let mut term = body;
    let mut number = 0usize;
    if let Some(Term::Lam(telescope, inner)) = cx.store().term(term) {
        let binders = cx.store().telescope(telescope).map(<[_]>::to_vec);
        for binder in binders.unwrap_or_default() {
            let env = locals.env().clone();
            let ty = eval(cx, &env, binder.ty).map_err(said)?;
            locals.push_bound(ty);
        }
        term = inner;
    }
    while let Some(Term::Let(id)) = cx.store().term(term) {
        let Some(data) = cx.store().let_data(id) else {
            return Err("the store does not hold the binding".to_string());
        };
        let found = type_of(cx, levels, &mut locals, data.value).map_err(said)?;
        let env = locals.env().clone();
        let declared = eval(cx, &env, data.ty).map_err(said)?;
        let written = quote(cx, locals.depth(), &found, QuoteMode::Folded).map_err(said)?;
        let found = match marks {
            Marks::AsWritten => found,
            Marks::LeftOut => {
                let plain = with_no_tracked(cx, written);
                eval(cx, &env, plain).map_err(said)?
            }
        };
        let at = ConvAt {
            depth: locals.depth(),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let same = convert(cx, levels, at, &found, &declared, &mut NoSolving).map_err(said)?;
        if !same.is_equal() {
            return Ok(Some((number, written, data.ty)));
        }
        locals.push_bound(declared);
        term = data.body;
        number += 1;
    }
    Ok(None)
}

/// A tuple type with nothing written where `tracked` is written at the head
/// of a field. Any other term is as it was.
fn with_no_tracked(cx: &mut Cx, ty: TermId) -> TermId {
    let Some(Term::TupleTy(telescope, class)) = cx.store().term(ty) else {
        return ty;
    };
    let Some(binders) = cx.store().telescope(telescope) else {
        return ty;
    };
    let binders: Vec<Binder> = binders
        .iter()
        .map(|binder| Binder {
            written: match binder.written {
                Written::Tracked => Written::None,
                other => other,
            },
            ..*binder
        })
        .collect();
    let telescope = cx.store_mut().add_telescope(&binders);
    cx.store_mut()
        .add(Term::TupleTy(telescope, class), Origin::CHECKER)
}

/// What the kernel says of the whole program: the reasons it refuses `id`
/// for, or nothing. The rest of the program is the fixture, which the
/// kernel takes: a refusal of another global fails the test with that
/// refusal, since the list kept for `id` would otherwise be empty and an
/// empty list says no reason at all.
#[track_caller]
fn kernel_says(fm: &Fm, id: GlobalId) -> Result<(), Vec<Why>> {
    fm.run().map_err(|refusals| {
        let (of_id, others): (Vec<_>, Vec<_>) =
            refusals.iter().partition(|refusal| refusal.global == id);
        assert!(
            others.is_empty(),
            "the kernel refuses the fixture: {}",
            named(fm, &others)
        );
        of_id.iter().map(|refusal| refusal.why).collect()
    })
}

/// Each refusal, with the name of the global it stops.
fn named(fm: &Fm, refusals: &[&Refusal]) -> String {
    let signature = &fm.c.b.signature;
    let said: Vec<String> = refusals
        .iter()
        .map(|refusal| {
            let name = signature
                .global(refusal.global)
                .map_or_else(|| "?".to_string(), |decl| fm.c.b.text(decl.name));
            format!("`{name}`: {:?} at {:?}", refusal.why, refusal.origin)
        })
        .collect();
    said.join(", ")
}

/// Both take the program, as `lang.md` asks.
#[track_caller]
fn both_accept((mut fm, id): (Fm, GlobalId)) {
    let checker = checker_says(&mut fm, id);
    let kernel = kernel_says(&fm, id);
    assert_eq!(kernel, Ok(()), "the kernel refuses it");
    assert_eq!(checker, Ok(()), "the checker refuses it");
}

/// Both refuse the program, as `lang.md` asks, the kernel for that reason.
#[track_caller]
fn both_refuse((mut fm, id): (Fm, GlobalId), why: Why) {
    let checker = checker_says(&mut fm, id);
    let kernel = kernel_says(&fm, id);
    assert_eq!(kernel, Err(vec![why]), "the kernel");
    assert!(checker.is_err(), "the checker takes it");
}

// ---- the cell of a local -----------------------------------------------------------

#[test]
fn a_local_with_an_address_is_written_read_and_ended() {
    both_accept(forms::local(Local::Kept));
}

#[test]
fn a_resource_moved_out_of_its_cell_lets_the_cell_end() {
    both_accept(forms::resource(Resource::MovedOut));
    both_refuse(forms::resource(Resource::Left), Why::Dies);
}

#[test]
fn two_cells_each_end_with_their_own_mark_and_access() {
    both_accept(forms::two_cells(TwoCells::Kept));
    both_refuse(forms::two_cells(TwoCells::AccessOfTheOther), Why::Mismatch);
    both_refuse(forms::two_cells(TwoCells::MarkOfTheOther), Why::Mismatch);
}

#[test]
fn the_end_of_a_cell_at_a_half_is_refused() {
    // Part 1 ends the cell (`lang.md` 2.10).
    both_refuse(forms::local(Local::EndedBelowWhole), Why::Whole);
}

#[test]
fn a_frame_mark_used_twice_is_refused() {
    both_refuse(forms::local(Local::MarkUsedTwice), Why::Marks);
}

#[test]
fn a_frame_mark_that_no_end_takes_is_refused() {
    both_refuse(forms::local(Local::MarkDropped), Why::Marks);
    both_refuse(forms::local(Local::MarkOutsideAnEnd), Why::FrameMark);
}

#[test]
fn an_access_used_by_two_reads_is_refused() {
    both_refuse(forms::local(Local::AccessUsedAgain), Why::Marks);
}

#[test]
#[ignore = "2.10: a read asks `Full(content)`, and the checker's passes do not type the \
            arguments of a call against its parameters"]
fn a_read_of_an_empty_cell_is_where_the_checkers_differ() {
    // The proof given to the read is `.Full(7)`, of `Full(.Init(7))`, where
    // the cell holds `.Uninit`. The kernel refuses it.
    both_refuse(forms::local(Local::ReadEmpty), Why::Mismatch);
}

/// The type the checker finds for the value of each binding of the
/// program, as the checker writes it, is the type the kernel takes the
/// binding at.
#[track_caller]
fn written_alike((mut fm, id): (Fm, GlobalId)) {
    assert_eq!(kernel_says(&fm, id), Ok(()), "the kernel refuses it");
    let checker = checker_says_with(&mut fm, id, Marks::AsWritten);
    assert_eq!(checker, Ok(()), "the checker");
}

#[test]
fn the_two_agree_on_what_the_cell_of_a_local_gives() {
    // The kernel takes `x = cell(u64)` at `(at: Ref(u64), access:
    // Access(at, .Uninit), frame: Frame(at))`. The checker finds `(at:
    // Ref(u64), access: tracked Access(at, .Uninit), frame: tracked
    // Frame(at))`. The two types do not convert, in either checker, and
    // the kernel refuses the second as a type: an `Access` is of class
    // `tracked` with the mark and without it.
    written_alike(forms::local(Local::Kept));
}

#[test]
fn the_two_agree_on_what_a_cut_gives() {
    // The kernel takes `c = cut(access)` at `(shell: Shell(p, old), x:
    // Access(p.x, old.x), y: Access(p.y, old.y))`. The checker finds the
    // same fields with `tracked` written at the head of each.
    written_alike(forms::point(whole(), Point::Same));
}

// ---- a record cut and mended ---------------------------------------------------------

#[test]
fn a_record_is_cut_and_mended_at_part_1() {
    both_accept(forms::point(whole(), Point::Same));
    both_accept(forms::point(whole(), Point::Written));
    both_accept(forms::fill(true));
    both_accept(forms::fill(false));
}

#[test]
fn a_record_is_cut_and_mended_at_a_half() {
    both_accept(forms::point(half(), Point::Same));
}

#[test]
fn a_record_is_cut_and_mended_at_a_part_that_is_a_variable() {
    both_accept(forms::point(v("q"), Point::Same));
}

#[test]
fn a_tracked_function_cuts_and_mends() {
    both_accept(forms::point_as(whole(), Point::Same, true));
    both_accept(forms::point_as(half(), Point::Same, true));
}

#[test]
fn a_record_with_a_field_that_mentions_another_is_written_and_mended() {
    both_accept(forms::grow(true));
    both_refuse(forms::grow(false), Why::Mend);
}

#[test]
fn a_cell_of_a_some_type_is_cut_to_the_fields_of_its_value() {
    both_accept(forms::through());
}

#[test]
fn a_tracked_field_comes_out_at_a_cut() {
    // At part 1 as itself, and below it scaled by the part of the cell:
    // `part_of(part, 1)`, which the definition of `memory.lus` computes to
    // the part, and which the fixture leaves as it is written.
    let part_of = Fm::new().c.part_of;
    let product = |outer: E, inner: E| call(E::Global(part_of), &[outer, inner]);
    both_accept(forms::open(whole(), whole()));
    both_accept(forms::open(half(), product(half(), whole())));
    both_accept(forms::open(E::Part(1, 4), product(E::Part(2, 8), whole())));
    both_refuse(forms::open(half(), whole()), Why::Mismatch);
}

#[test]
fn a_token_with_no_part_comes_out_of_a_whole_access_alone() {
    both_accept(forms::keeper(whole()));
    both_refuse(forms::keeper(half()), Why::NoPart);
    both_refuse(forms::keeper(v("q")), Why::NoPart);
}

#[test]
fn a_mend_with_a_field_at_another_part_is_refused() {
    both_refuse(forms::point(half(), Point::AnotherPart), Why::Mend);
    both_refuse(forms::point(whole(), Point::AnotherPart), Why::Mend);
}

#[test]
fn a_mend_with_fields_that_are_not_those_of_the_cut_is_refused() {
    both_refuse(forms::point(whole(), Point::PiecesSwapped), Why::Mend);
    both_refuse(forms::point(whole(), Point::OneFieldTwice), Why::Mend);
    both_refuse(forms::point(whole(), Point::AnotherContent), Why::Mend);
}

#[test]
fn a_mend_at_part_1_takes_a_content_with_a_proof_in_an_erased_field() {
    both_accept(forms::tagged(5));
}

#[test]
#[ignore = "2.10: the content of a mend is a value of the type of the cell, and the checker \
            does not type the erased fields of the content of a mend"]
fn a_mend_to_a_content_with_a_wrong_proof_is_where_the_checkers_differ() {
    // The erased field of `.Tagged(5, proof)` is `.Refl` at 6, of
    // `Eq(6, 6)`, where the field has the type `Eq(5, 5)`. The kernel
    // refuses it.
    both_refuse(forms::tagged(6), Why::Mismatch);
}

// ---- a hole over parts ----------------------------------------------------------------

/// A goal over parts with the facts it is decided from, under names.
struct Goal<'a> {
    /// The names in scope, the outermost first.
    names: &'a [&'a str],
    /// The types of the hypotheses.
    known: &'a [E],
    goal: E,
}

/// The problem the checker makes of a goal.
fn checker_reads(fm: &mut Fm, asked: &Goal) -> Problem {
    let mut scope = Scope::new();
    scope.push_all(asked.names);
    let goal = fm.term(&mut scope, &asked.goal);
    let known: Vec<TermId> = asked
        .known
        .iter()
        .map(|ty| fm.term(&mut scope, ty))
        .collect();
    let depth = u32::try_from(asked.names.len()).unwrap_or(u32::MAX);
    with_cx(fm, |cx, levels| {
        let env = (0..depth).fold(Env::empty(), |env, level| env.push(Value::var(Lvl(level))));
        let value =
            |cx: &Cx, term: TermId| eval(cx, &env, term).unwrap_or_else(|error| panic!("{error}"));
        let goal = value(cx, goal);
        let known: Vec<(TermId, Value)> = known.iter().map(|ty| (*ty, value(cx, *ty))).collect();
        match translate(cx, levels, Lvl(depth), &goal, &known) {
            Ok(Ok(translated)) => translated.problem,
            Ok(Err(reason)) => panic!("the goal was not in the fragment: {reason:?}"),
            Err(error) => panic!("{error}"),
        }
    })
}

/// The certificate the procedure finds for a problem with no solution.
fn found(problem: &Problem) -> Certificate {
    match decide(problem, &[]) {
        Decision::Proved(certificate) => certificate,
        other => panic!("{problem:?} has no certificate: {other:?}"),
    }
}

/// ```text
/// within = function (p: Part, small: PartLe(p, 1/2)) -> PartLe(p, 1) { _ };
/// ```
/// The lemma with its hole decided by `certificate`, the goal as the
/// checker is asked it, and the fixture.
fn within(
    certificate: impl FnOnce(&Problem) -> Certificate,
) -> (Fm, GlobalId, Certificate, Problem) {
    let mut fm = Fm::new();
    let part_le = fm.part_le();
    let part = E::Closed(fm.c.part_ty);
    let le = |p: E, q: E| call(E::Global(part_le), &[p, q]);
    let small = le(v("p"), half());
    let goal = le(v("p"), whole());
    let asked = Goal {
        names: &["p", "small"],
        known: std::slice::from_ref(&small),
        goal: goal.clone(),
    };
    let problem = checker_reads(&mut fm, &asked);
    let certificate = certificate(&problem);
    let locals = [ghost("p", part), ghost("small", small)];
    let hole = fm.decided_from(
        &locals,
        &[v("small")],
        goal.clone(),
        forms::unread(certificate.clone()),
        Some(HERE),
    );
    let id = fm.lemma("within", &locals, goal, call(hole, &[v("p"), v("small")]));
    (fm, id, certificate, problem)
}

#[test]
fn a_part_within_a_half_is_within_the_whole_by_its_certificate() {
    // The problem is `1 - 2p >= 0`, `p - 1 > 0` and `p > 0`.
    let (mut fm, id, certificate, problem) = within(found);
    assert_eq!(checker_check(&problem, &certificate), Ok(()));
    assert_eq!(checker_says(&mut fm, id), Ok(()));
    assert_eq!(kernel_says(&fm, id), Ok(()));
}

#[test]
fn a_hole_over_parts_with_a_wrong_certificate_is_refused() {
    // The certificate ends at the hypothesis, which is no fact that cannot
    // hold.
    let wrong = |_: &Problem| Certificate::End(EndAt::NotPositive(FactRef::Problem(0)));
    let (fm, id, certificate, problem) = within(wrong);
    assert!(checker_check(&problem, &certificate).is_err());
    assert_eq!(kernel_says(&fm, id), Err(vec![Why::Evidence]));
}

#[test]
fn a_hole_over_parts_with_the_certificate_of_another_goal_is_refused() {
    // A certificate found for the same goal with the hypothesis
    // `PartLe(p, 1/3)`: it multiplies the facts by other numbers.
    let other = |problem: &Problem| {
        let mut other = problem.clone();
        if let Some(first) = other.facts.first_mut() {
            first.terms = first
                .terms
                .iter()
                .map(|(unknown, by)| (*unknown, by * 3 / 2))
                .collect();
        }
        // `1 - 3p >= 0` and `p - 1 > 0`: three times the second.
        found(&other)
    };
    let (fm, id, certificate, problem) = within(other);
    assert!(checker_check(&problem, &certificate).is_err());
    assert_eq!(kernel_says(&fm, id), Err(vec![Why::Evidence]));
}

/// The goal of the hole of `forms::whole_by_proof`, as the checker is
/// asked it: `Eq(q, 1)` from `PartLe(1, q)` and `PartLe(q, 1)`.
fn checker_reads_whole(fm: &mut Fm, how: Proof) -> Problem {
    let Some(part_le) = fm.c.b.signature.builtins().part_le else {
        panic!("the fixture declares `PartLe`");
    };
    let part = E::Closed(fm.c.part_ty);
    let le = |p: E, q: E| call(E::Global(part_le), &[p, q]);
    let known = match how {
        Proof::NoHypothesis => Vec::new(),
        Proof::Right | Proof::Wrong => vec![le(whole(), v("q")), le(v("q"), whole())],
    };
    let asked = Goal {
        names: &["q", "most", "least"],
        known: &known,
        goal: fm.eq(part, v("q"), whole()),
    };
    checker_reads(fm, &asked)
}

#[test]
fn an_access_cast_along_an_equation_of_parts_proved_by_a_certificate_is_whole() {
    let (mut fm, id) = forms::whole_by_proof(Proof::Right);
    let problem = checker_reads_whole(&mut fm, Proof::Right);
    assert_eq!(
        checker_check(&problem, &forms::proof_of_whole(Proof::Right)),
        Ok(())
    );
    assert_eq!(checker_says(&mut fm, id), Ok(()));
    assert_eq!(kernel_says(&fm, id), Ok(()));
}

#[test]
fn an_access_cast_along_an_equation_of_parts_with_a_wrong_certificate_is_refused() {
    for how in [Proof::Wrong, Proof::NoHypothesis] {
        let (mut fm, id) = forms::whole_by_proof(how);
        let problem = checker_reads_whole(&mut fm, how);
        assert!(checker_check(&problem, &forms::proof_of_whole(how)).is_err());
        assert_eq!(kernel_says(&fm, id), Err(vec![Why::Evidence]));
    }
}

#[test]
fn an_access_at_a_part_nothing_is_known_of_is_not_cut_as_a_whole() {
    // Without the cast the access is at `q`, and the record holds a token
    // with no part.
    both_refuse(forms::keeper(v("q")), Why::NoPart);
}

// ---- what the end of a cell gives and asks ------------------------------------------

/// ```text
/// local = function () -> u64 {
///     x: (at: Ref(u64), access: Access(at, .Uninit, <part>), frame: Frame(at)) = cell(u64);
///     w = write(x.at, x.access, 7);            // when `written`
///     done: <gives> = end(x.frame, <the access>);
///     1
/// };
/// ```
fn ended(gives: E, part: E, written: bool) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let at = of("x", 0);
    let empty = fm.access(u.clone(), v("#at"), fm.uninit(u.clone()), part);
    let x_ty = tuple_ty(&[
        ("#at", fm.ref_of(u.clone())),
        ("#access", empty),
        ("#frame", frame(v("#at"))),
    ]);
    let mut bindings = vec![("x", x_ty, cell(u.clone()))];
    let access = if written {
        bindings.push((
            "w",
            fm.written(u.clone(), at.clone(), lit(7)),
            fm.write(u.clone(), at, of("x", 1), lit(7)),
        ));
        of("w", 0)
    } else {
        of("x", 1)
    };
    bindings.push(("done", gives, here(end(of("x", 2), access))));
    let id = fm.acting("local", &[], u, block(&bindings, lit(1)));
    (fm, id)
}

#[test]
fn the_end_of_a_cell_gives_unit() {
    // The end takes the access and the mark back and gives nothing
    // (`lang.md` 2.10).
    let unit = E::Con(Fm::new().c.unit);
    both_accept(ended(unit.clone(), whole(), false));
    both_accept(ended(unit.clone(), whole(), true));
    written_alike(ended(unit.clone(), whole(), true));
    let word = E::Closed(Fm::new().c.u64_ty);
    both_refuse(ended(word, whole(), false), Why::Mismatch);
    // `2/2` is the literal `1`.
    both_accept(ended(unit, E::Part(2, 2), false));
}

/// What a cell holds where it ends.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ends {
    /// A content nothing is known of, of a `u64`.
    SomeWord,
    /// A content nothing is known of, of a resource.
    SomeResource,
    /// A `Point`, of class `*`.
    APoint,
    /// A `Keeper`, which holds a token.
    AKeeper,
    /// A `Tagged`, of class `*` with an erased field.
    ATagged,
}

/// A cell that ends holding `what`. A content nothing is known of is the
/// content `c` of an access that `forge` gives; a record is written in.
fn ends_holding(what: Ends) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let ty = match what {
        Ends::SomeWord => fm.u64(),
        Ends::SomeResource => E::Global(fm.res),
        Ends::APoint => E::Con(fm.point),
        Ends::AKeeper => E::Con(fm.keeper),
        Ends::ATagged => E::Con(fm.tagged),
    };
    let at = of("x", 0);
    let mut bindings = vec![("x", fm.cell_ty(ty.clone()), cell(ty.clone()))];
    let param = match what {
        Ends::SomeWord | Ends::SomeResource => {
            let sort = E::Closed(fm.c.b.sort());
            let any = fm.access(v("T"), v("at"), v("content"), v("part"));
            let token = [
                plain("T", sort),
                plain("at", fm.ref_of(v("T"))),
                plain("content", fm.content(v("T"))),
                plain("part", E::Closed(fm.c.part_ty)),
            ];
            let mut taken = token.to_vec();
            taken.push(plain("access", any.clone()));
            let sink = fm.declare("sink", &taken, fm.unit(), PiClass::Tracked);
            let forge = fm.declare("forge", &token, any, PiClass::Tracked);
            fm.action(sink);
            fm.action(forge);
            let empty = fm.uninit(ty.clone());
            bindings.push((
                "kept",
                fm.unit(),
                call(
                    E::Global(sink),
                    &[ty.clone(), at.clone(), empty, whole(), of("x", 1)],
                ),
            ));
            bindings.push((
                "other",
                fm.access(ty.clone(), at.clone(), v("c"), whole()),
                call(E::Global(forge), &[ty.clone(), at, v("c"), whole()]),
            ));
            bindings.push(("done", fm.unit(), end(of("x", 2), here(v("other")))));
            ghost("c", fm.content(ty))
        }
        Ends::APoint | Ends::AKeeper | Ends::ATagged => {
            bindings.push((
                "w",
                fm.written(ty.clone(), at.clone(), v("r")),
                fm.write(ty.clone(), at, of("x", 1), v("r")),
            ));
            bindings.push(("done", fm.unit(), end(of("x", 2), here(of("w", 0)))));
            plain("r", ty)
        }
    };
    let id = fm.acting("local", &[param], fm.u64(), block(&bindings, lit(1)));
    (fm, id)
}

#[test]
fn a_cell_ends_empty_or_holding_a_copyable_content() {
    // Where a cell ends its content is `.Uninit` or of class `*` (`lang.md`
    // 2.10): a content nothing is known of is of the class of its type.
    both_accept(ends_holding(Ends::SomeWord));
    both_accept(ends_holding(Ends::APoint));
    both_accept(ends_holding(Ends::ATagged));
    both_refuse(ends_holding(Ends::SomeResource), Why::Dies);
    both_refuse(ends_holding(Ends::AKeeper), Why::Dies);
}

// ---- a record with a tracked field, empty ------------------------------------------

/// The token the pieces of a cut are said to hold beside the cells.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Token {
    /// None: the cut gives the shell and the cells.
    None,
    /// An access to an empty cell.
    Empty,
    /// An access to a full cell.
    Full,
}

/// ```text
/// open = function (at: Ref(u64), p: Ref(Held(at)), w: 0 u64, access: Access(p, .Uninit))
///     -> Access(p, .Uninit) {
///     c: (shell: Shell(p, .Uninit), n: Access(p.n, .Uninit), <a token>) = cut(access);
///     mend(.Uninit, c.shell, c.n)
/// };
/// ```
fn empty_held(token: Token) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = call(E::Con(fm.held), &[v("at")]);
    let empty = fm.uninit(ty.clone());
    let mut fields = vec![
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), empty.clone(), whole()),
        ),
        (
            "#n",
            fm.access(u.clone(), field(v("p"), 0), fm.uninit(u.clone()), whole()),
        ),
    ];
    let inside = |fm: &Fm, content: E| fm.access(u.clone(), v("at"), content, whole());
    match token {
        Token::None => {}
        Token::Empty => fields.push(("#access", inside(&fm, fm.uninit(u.clone())))),
        Token::Full => fields.push(("#access", inside(&fm, fm.init(u.clone(), v("w"))))),
    }
    let whole_access = fm.access(ty.clone(), v("p"), empty.clone(), whole());
    let params = [
        plain("at", fm.ref_of(u.clone())),
        plain("p", fm.ref_of(ty)),
        ghost("w", u),
        plain("access", whole_access.clone()),
    ];
    let bindings = [("c", tuple_ty(&fields), here(cut(v("access"))))];
    let body = block(&bindings, mend(empty, of("c", 0), &[of("c", 1)]));
    let id = fm.acting("open", &params, whole_access, body);
    (fm, id)
}

#[test]
fn an_empty_record_with_a_tracked_field_is_cut_to_its_cells_alone() {
    // A `tracked` field of the content comes out at the cut, and `.Uninit`
    // has no field: the cut gives the shell and one empty access for each
    // field in the program (`lang.md` 2.10).
    both_accept(empty_held(Token::None));
    written_alike(empty_held(Token::None));
    both_refuse(empty_held(Token::Empty), Why::Mismatch);
    both_refuse(empty_held(Token::Full), Why::Mismatch);
}

/// What the mend of a `Held` built in its cell is given for its token.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Built {
    /// The access the content names.
    Its,
    /// Nothing.
    Nothing,
    /// An access that holds another value than the content names.
    Another,
}

/// ```text
/// build = function (at: Ref(u64), p: Ref(Held(at)), w: 0 u64, z: 0 u64,
///                   access: Access(p, .Uninit), tok: Access(at, .Init(<w or z>)))
///     -> Access(p, .Held(5, w, tok)) {
///     c = cut(access);
///     x = write(p.n, c.n, 5);
///     mend(.Held(5, w, tok), c.shell, x.access, <a token>)
/// };
/// ```
fn built_held(how: Built) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = call(E::Con(fm.held), &[v("at")]);
    let empty = fm.uninit(ty.clone());
    let n_at = field(v("p"), 0);
    let pieces = tuple_ty(&[
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), empty.clone(), whole()),
        ),
        (
            "#n",
            fm.access(u.clone(), n_at.clone(), fm.uninit(u.clone()), whole()),
        ),
    ]);
    let holds = match how {
        Built::Another => v("z"),
        Built::Its | Built::Nothing => v("w"),
    };
    let token = fm.access(u.clone(), v("at"), fm.init(u.clone(), holds), whole());
    let built = call(E::Ctor(fm.held_of), &[v("at"), lit(5), v("w"), v("tok")]);
    let content = fm.init(ty.clone(), built);
    let params = [
        plain("at", fm.ref_of(u.clone())),
        plain("p", fm.ref_of(ty.clone())),
        ghost("w", u.clone()),
        ghost("z", u.clone()),
        plain("access", fm.access(ty.clone(), v("p"), empty, whole())),
        plain("tok", token),
    ];
    let bindings = [
        ("c", pieces, cut(v("access"))),
        (
            "x",
            fm.written(u.clone(), n_at.clone(), lit(5)),
            fm.write(u, n_at, of("c", 1), lit(5)),
        ),
    ];
    let given = match how {
        Built::Nothing => vec![of("x", 0)],
        Built::Its | Built::Another => vec![of("x", 0), here(v("tok"))],
    };
    let result = fm.access(ty, v("p"), content.clone(), whole());
    let mended = mend(content, of("c", 0), &given);
    let mended = match how {
        Built::Nothing => here(mended),
        Built::Its | Built::Another => mended,
    };
    let id = fm.acting("build", &params, result, block(&bindings, mended));
    (fm, id)
}

#[test]
fn a_record_built_in_its_cell_takes_its_tracked_field_at_the_mend() {
    // The mend at part 1 takes the shell, the access to each field and the
    // `tracked` fields, each at the type the content gives it (`lang.md`
    // 2.10).
    both_accept(built_held(Built::Its));
    both_refuse(built_held(Built::Nothing), Why::Mend);
    both_refuse(built_held(Built::Another), Why::Mismatch);
}

// ---- a tuple with erased fields in a cell ------------------------------------------

/// The tuple type of a cell, and the fields its cut is said to give.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shape {
    /// `(k: 0 u64, self: Point)`, a some-type, cut to the fields of the
    /// `Point`.
    SomeThrough,
    /// The same, cut to the one cell of its value.
    SomeByField,
    /// `(k: 0 u64, v: Point)`, cut to the fields of the `Point`.
    GhostThenRecordThrough,
    /// The same, cut to the one cell `v`.
    GhostThenRecordByField,
    /// `(k: 0 u64, a: u64, b: u64)`, cut to `a` and `b` at their own numbers.
    GhostThenTwoWords,
    /// The same, with the cells numbered as if `k` were none.
    GhostThenTwoWordsRenumbered,
    /// `(v: Point, k: 0 u64)`, cut to the one cell `v`.
    RecordThenGhost,
    /// The same, cut to the fields of the `Point`.
    RecordThenGhostThrough,
    /// `(a: u64, v: Point)`, cut to `a` and `v`.
    WordThenRecord,
    /// `(k: 0 u64, v: u64)`, cut to the one cell `v`.
    GhostThenWord,
    /// `(k: 0 u64, self: u64)`, a some-type of a value with no fields, cut
    /// to one cell.
    SomeWord,
}

/// ```text
/// shape = function (p: Ref(<tuple type>), <its fields, erased>, access: Access(p, <the tuple>))
///     -> <the pieces> {
///     c: <the pieces> = cut(access);
///     c
/// };
/// ```
fn tuple_cell(shape: Shape) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let point = E::Con(fm.point);
    let entry = |name: &str, written: Written, ty: &E| (name.to_string(), written, ty.clone());
    let (ty, fields, ghosts): (E, Vec<E>, Vec<Param>) = match shape {
        Shape::SomeThrough | Shape::SomeByField => (
            E::TupleTy(vec![
                entry("#k", Written::Ghost, &u),
                entry("self", Written::None, &point),
            ]),
            vec![v("k"), v("old")],
            vec![ghost("k", u.clone()), ghost("old", point.clone())],
        ),
        Shape::GhostThenRecordThrough | Shape::GhostThenRecordByField => (
            E::TupleTy(vec![
                entry("#k", Written::Ghost, &u),
                entry("#v", Written::None, &point),
            ]),
            vec![v("k"), v("old")],
            vec![ghost("k", u.clone()), ghost("old", point.clone())],
        ),
        Shape::GhostThenTwoWords | Shape::GhostThenTwoWordsRenumbered => (
            E::TupleTy(vec![
                entry("#k", Written::Ghost, &u),
                entry("#a", Written::None, &u),
                entry("#b", Written::None, &u),
            ]),
            vec![v("k"), v("a"), v("b")],
            vec![
                ghost("k", u.clone()),
                ghost("a", u.clone()),
                ghost("b", u.clone()),
            ],
        ),
        Shape::RecordThenGhost | Shape::RecordThenGhostThrough => (
            E::TupleTy(vec![
                entry("#v", Written::None, &point),
                entry("#k", Written::Ghost, &u),
            ]),
            vec![v("old"), v("k")],
            vec![ghost("k", u.clone()), ghost("old", point.clone())],
        ),
        Shape::WordThenRecord => (
            E::TupleTy(vec![
                entry("#a", Written::None, &u),
                entry("#v", Written::None, &point),
            ]),
            vec![v("a"), v("old")],
            vec![ghost("a", u.clone()), ghost("old", point.clone())],
        ),
        Shape::GhostThenWord | Shape::SomeWord => (
            E::TupleTy(vec![
                entry("#k", Written::Ghost, &u),
                entry(
                    if shape == Shape::SomeWord {
                        "self"
                    } else {
                        "#v"
                    },
                    Written::None,
                    &u,
                ),
            ]),
            vec![v("k"), v("a")],
            vec![ghost("k", u.clone()), ghost("a", u.clone())],
        ),
    };
    let old = fm.init(ty.clone(), tuple(ty.clone(), &fields));
    let piece = |fm: &Fm, of: &E, number: u32, value: E| {
        fm.access(
            of.clone(),
            field(v("p"), number),
            fm.init(of.clone(), value),
            whole(),
        )
    };
    let x_and_y = |fm: &Fm| {
        vec![
            ("#x", piece(fm, &u, 0, of("old", 0))),
            ("#y", piece(fm, &u, 1, of("old", 1))),
        ]
    };
    let cells = match shape {
        Shape::SomeThrough | Shape::GhostThenRecordThrough | Shape::RecordThenGhostThrough => {
            x_and_y(&fm)
        }
        Shape::SomeByField | Shape::GhostThenRecordByField => {
            vec![("#v", piece(&fm, &point, 1, v("old")))]
        }
        Shape::GhostThenTwoWords => vec![
            ("#a", piece(&fm, &u, 1, v("a"))),
            ("#b", piece(&fm, &u, 2, v("b"))),
        ],
        Shape::GhostThenTwoWordsRenumbered => vec![
            ("#a", piece(&fm, &u, 0, v("a"))),
            ("#b", piece(&fm, &u, 1, v("b"))),
        ],
        Shape::RecordThenGhost => vec![("#v", piece(&fm, &point, 0, v("old")))],
        Shape::WordThenRecord => vec![
            ("#a", piece(&fm, &u, 0, v("a"))),
            ("#v", piece(&fm, &point, 1, v("old"))),
        ],
        Shape::GhostThenWord | Shape::SomeWord => vec![("#v", piece(&fm, &u, 1, v("a")))],
    };
    let mut pieces = vec![("#shell", fm.shell(ty.clone(), v("p"), old.clone(), whole()))];
    pieces.extend(cells);
    let pieces = tuple_ty(&pieces);
    let mut params = vec![plain("p", fm.ref_of(ty.clone()))];
    params.extend(ghosts);
    params.push(plain("access", fm.access(ty, v("p"), old, whole())));
    let bindings = [("c", pieces.clone(), here(cut(v("access"))))];
    let id = fm.acting("shape", &params, pieces, block(&bindings, v("c")));
    (fm, id)
}

#[test]
fn a_tuple_in_a_cell_is_cut_to_its_fields_in_the_program() {
    // A tuple is a record, cut into one access for each field in the
    // program, at the number of the field (`lang.md` 2.10).
    both_accept(tuple_cell(Shape::GhostThenTwoWords));
    both_refuse(tuple_cell(Shape::GhostThenTwoWordsRenumbered), Why::Cell);
    both_accept(tuple_cell(Shape::RecordThenGhost));
    both_refuse(tuple_cell(Shape::RecordThenGhostThrough), Why::Mismatch);
    both_accept(tuple_cell(Shape::WordThenRecord));
}

#[test]
fn a_some_type_in_a_cell_is_cut_to_the_fields_of_its_value() {
    // A some-type is a tuple type whose last field is named `self` and
    // whose other fields are erased, and its cut goes through to the fields
    // of the value (`lang.md` 2.3, 2.10, 2.13).
    both_accept(tuple_cell(Shape::SomeThrough));
    both_refuse(tuple_cell(Shape::SomeByField), Why::Mismatch);
    // A value with no fields is no record: it has no field with an address.
    both_refuse(tuple_cell(Shape::SomeWord), Why::Cell);
}

#[test]
fn a_tuple_of_erased_fields_and_then_a_record_is_cut_field_by_field() {
    // No field of the source is named `self`, so `(k: 0 u64, v: Point)` is
    // a record: its cut gives the shell and the cell of `v`, and does not
    // go through to `x` and `y` (`lang.md` 2.3, 2.10). Read through, the
    // first cell would be at `k`, an erased field, which has no address.
    let (fm, id) = tuple_cell(Shape::GhostThenRecordByField);
    assert_eq!(kernel_says(&fm, id), Ok(()));
    let (fm, id) = tuple_cell(Shape::GhostThenRecordThrough);
    assert_eq!(kernel_says(&fm, id), Err(vec![Why::Cell]));
}

#[test]
#[ignore = "2.3, 2.10: a some-type is told by its field `self`; the checker tells it by its \
            marks, and cuts every tuple of erased fields and one record through to the fields \
            of the record"]
fn a_tuple_of_erased_fields_and_then_a_record_is_where_the_checkers_differ() {
    both_accept(tuple_cell(Shape::GhostThenRecordByField));
    both_refuse(tuple_cell(Shape::GhostThenRecordThrough), Why::Cell);
}

#[test]
fn a_tuple_of_an_erased_field_and_a_word_is_where_the_checkers_differ() {
    // `(k: 0 u64, v: u64)` in a cell is cut to the shell and the cell of
    // `v`. The kernel gives them. The checker refuses the cut as malformed.
    both_accept(tuple_cell(Shape::GhostThenWord));
}

// ---- the cell of a field whose type mentions other fields --------------------------

/// A record with a field whose type mentions others, and how the cell of
/// that field is written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mentions {
    /// `Chain(a: u64, b: Rows(a), c: Link(a, b))`: `c` mentions `b`, and `a`
    /// through it. The cell of `c` leaves out both, in the order they are
    /// declared.
    Through,
    /// The same, with `a` read off the content and only `b` left out.
    ThroughOneLeftOut,
    /// As `Through`, with the value of the cell type of `c` named `c` and
    /// not `self`: a tuple type that is no some-type.
    ThroughNamed,
    /// `Two(a: u64, b: u64, c: Grid(b, a))`: the cell of `c` leaves out `a`
    /// and then `b`.
    Both,
    /// The same, with `b` left out before `a`, the order `c` names them in.
    BothAsNamed,
    /// `Ghosted(n: u64, k: 0 u64, data: Rows(k))`: the cell of `data`
    /// leaves out the erased field it mentions.
    Erased,
    /// The same, with the cell of `data` at the `k` the content has.
    ErasedKept,
}

/// ```text
/// dep = function (p: Ref(R), old: 0 R, access: Access(p, old)) -> <the pieces> {
///     c: <the pieces> = cut(access);
///     c
/// };
/// ```
fn dependent_cell(how: Mentions) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let rows_of = fm.rows;
    let rows = move |of: E| call(E::Global(rows_of), &[of]);
    let entry = |name: &str, written: Written, ty: E| (name.to_string(), written, ty);
    let word = |fm: &Fm, number: u32| {
        fm.access(
            u.clone(),
            field(v("p"), number),
            fm.init(u.clone(), of("old", number)),
            whole(),
        )
    };
    let (ty, mut cells, last, value) = match how {
        Mentions::Through | Mentions::ThroughOneLeftOut | Mentions::ThroughNamed => {
            let value_name = if how == Mentions::ThroughNamed {
                "#c"
            } else {
                "self"
            };
            let link = fm.family(
                "Link",
                &[plain("n", u.clone()), plain("r", rows(v("n")))],
                SortClass::Many,
            );
            let link = move |n: E, r: E| call(E::Global(link), &[n, r]);
            let (chain, _) = fm.record(
                "Chain",
                &[],
                &[
                    plain("a", u.clone()),
                    plain("b", rows(v("a"))),
                    plain("c", link(v("a"), v("b"))),
                ],
            );
            let b_cell = E::TupleTy(vec![
                entry("#a", Written::Ghost, u.clone()),
                entry("self", Written::None, rows(v("#a"))),
            ]);
            let b_value = tuple(b_cell.clone(), &[of("old", 0), of("old", 1)]);
            let b = fm.access(
                b_cell.clone(),
                field(v("p"), 1),
                fm.init(b_cell, b_value),
                whole(),
            );
            let cells = vec![("#a", word(&fm, 0)), ("#b", b)];
            let (last, value) = if how != Mentions::ThroughOneLeftOut {
                let last = E::TupleTy(vec![
                    entry("#a", Written::Ghost, u.clone()),
                    entry("#b", Written::Ghost, rows(v("#a"))),
                    entry(value_name, Written::None, link(v("#a"), v("#b"))),
                ]);
                let value = tuple(last.clone(), &[of("old", 0), of("old", 1), of("old", 2)]);
                (last, value)
            } else {
                let last = E::TupleTy(vec![
                    entry("#b", Written::Ghost, rows(of("old", 0))),
                    entry("self", Written::None, link(of("old", 0), v("#b"))),
                ]);
                let value = tuple(last.clone(), &[of("old", 1), of("old", 2)]);
                (last, value)
            };
            (E::Con(chain), cells, last, value)
        }
        Mentions::Both | Mentions::BothAsNamed => {
            let grid = fm.family(
                "Grid",
                &[plain("w", u.clone()), plain("h", u.clone())],
                SortClass::Many,
            );
            let grid = move |w: E, h: E| call(E::Global(grid), &[w, h]);
            let (two, _) = fm.record(
                "Two",
                &[],
                &[
                    plain("a", u.clone()),
                    plain("b", u.clone()),
                    plain("c", grid(v("b"), v("a"))),
                ],
            );
            let cells = vec![("#a", word(&fm, 0)), ("#b", word(&fm, 1))];
            let (first, second) = if how == Mentions::Both {
                (("#a", 0), ("#b", 1))
            } else {
                (("#b", 1), ("#a", 0))
            };
            let last = E::TupleTy(vec![
                entry(first.0, Written::Ghost, u.clone()),
                entry(second.0, Written::Ghost, u.clone()),
                entry("self", Written::None, grid(v("#b"), v("#a"))),
            ]);
            let value = tuple(
                last.clone(),
                &[of("old", first.1), of("old", second.1), of("old", 2)],
            );
            (E::Con(two), cells, last, value)
        }
        Mentions::Erased | Mentions::ErasedKept => {
            let (ghosted, _) = fm.record(
                "Ghosted",
                &[],
                &[
                    plain("n", u.clone()),
                    ghost("k", u.clone()),
                    plain("data", rows(v("k"))),
                ],
            );
            let cells = vec![("#n", word(&fm, 0))];
            let (last, value) = if how == Mentions::Erased {
                let last = E::TupleTy(vec![
                    entry("#k", Written::Ghost, u.clone()),
                    entry("self", Written::None, rows(v("#k"))),
                ]);
                let value = tuple(last.clone(), &[of("old", 1), of("old", 2)]);
                (last, value)
            } else {
                (rows(of("old", 1)), of("old", 2))
            };
            (E::Con(ghosted), cells, last, value)
        }
    };
    let old = fm.init(ty.clone(), v("old"));
    cells.push((
        "#last",
        fm.access(
            last.clone(),
            field(v("p"), 2),
            fm.init(last, value),
            whole(),
        ),
    ));
    let mut pieces = vec![("#shell", fm.shell(ty.clone(), v("p"), old.clone(), whole()))];
    pieces.extend(cells);
    let pieces = tuple_ty(&pieces);
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        ghost("old", ty.clone()),
        plain("access", fm.access(ty, v("p"), old, whole())),
    ];
    let bindings = [("c", pieces.clone(), here(cut(v("access"))))];
    let id = fm.acting("dep", &params, pieces, block(&bindings, v("c")));
    (fm, id)
}

#[test]
fn the_cell_of_a_field_leaves_out_every_field_its_type_mentions() {
    // The cell of a field whose type mentions other fields has the type of
    // the field with those left out, directly or through one it mentions,
    // in the order they are declared (`lang.md` 2.10, 2.13).
    both_accept(dependent_cell(Mentions::Through));
    both_refuse(dependent_cell(Mentions::ThroughOneLeftOut), Why::Mismatch);
    both_accept(dependent_cell(Mentions::Both));
    both_refuse(dependent_cell(Mentions::BothAsNamed), Why::Mismatch);
    both_accept(dependent_cell(Mentions::Erased));
    both_refuse(dependent_cell(Mentions::ErasedKept), Why::Mismatch);
    written_alike(dependent_cell(Mentions::Through));
}

#[test]
fn the_cell_type_of_a_dependent_field_is_a_some_type() {
    // The cell of a field whose type mentions other fields has a some-type,
    // with its value in `self`: a tuple type that names the value otherwise
    // is a record, and is not that type (`lang.md` 2.3, 2.10).
    let (fm, id) = dependent_cell(Mentions::ThroughNamed);
    assert_eq!(kernel_says(&fm, id), Err(vec![Why::Mismatch]));
}

#[test]
#[ignore = "2.3, 2.10: the cell type of a dependent field is a some-type, told by its field \
            `self`; the checker tells it by its marks and takes a value of any name"]
fn the_name_of_the_value_of_a_dependent_cell_is_where_the_checkers_differ() {
    both_refuse(dependent_cell(Mentions::ThroughNamed), Why::Mismatch);
}

/// The field whose address is taken, and the type the address is said to
/// have.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Address {
    /// `data` of a `Buf`, at the cell type that leaves `cap` out.
    DataLeftOut,
    /// The same, at `Ref(Rows(3))`.
    DataAtThree,
    /// `tag` of the some-type of `Stack`, at the cell type that leaves
    /// `items` out.
    TagLeftOut,
    /// The same, at the `Ref` of the some-type.
    TagAsTheWhole,
    /// `access` of a `Held`, a `tracked` field.
    Tracked,
    /// `value` of a `Held`, an erased field.
    Erased,
}

/// `addr = function (at: Ref(u64), p: Ref(R)) -> <a type> { a: <a type> = p.<field>.ref; a };`
fn field_address(how: Address) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let entry = |name: &str, written: Written, ty: E| (name.to_string(), written, ty);
    let (rows, tag) = (fm.rows, fm.tag);
    let (cell_ty, number, declared) = match how {
        Address::DataLeftOut | Address::DataAtThree => {
            let left_out = E::TupleTy(vec![
                entry("#cap", Written::Ghost, u.clone()),
                entry("self", Written::None, call(E::Global(rows), &[v("#cap")])),
            ]);
            let declared = match how {
                Address::DataLeftOut => left_out,
                _ => call(E::Global(rows), &[lit(3)]),
            };
            (E::Con(fm.buf), 1, declared)
        }
        Address::TagLeftOut | Address::TagAsTheWhole => {
            let some = E::TupleTy(vec![
                entry("#items", Written::Ghost, u.clone()),
                entry(
                    "self",
                    Written::None,
                    call(E::Con(fm.stack), &[v("#items")]),
                ),
            ]);
            let left_out = E::TupleTy(vec![
                entry("#items", Written::Ghost, u.clone()),
                entry("self", Written::None, call(E::Global(tag), &[v("#items")])),
            ]);
            let declared = match how {
                Address::TagLeftOut => left_out,
                _ => some.clone(),
            };
            (some, 1, declared)
        }
        Address::Tracked => (call(E::Con(fm.held), &[v("at")]), 2, u.clone()),
        Address::Erased => (call(E::Con(fm.held), &[v("at")]), 1, u.clone()),
    };
    let declared = fm.ref_of(declared);
    let params = [plain("at", fm.ref_of(u)), plain("p", fm.ref_of(cell_ty))];
    let bindings = [("a", declared.clone(), here(field(v("p"), number)))];
    let id = fm.function("addr", &params, declared, block(&bindings, v("a")));
    (fm, id)
}

#[test]
fn the_address_of_a_field_is_a_ref_of_the_type_of_its_cell() {
    // `p.f.ref` is a `Ref` of the type of the cell of `f`, and an erased
    // field and a `tracked` field occupy no cell (`lang.md` 2.10).
    both_accept(field_address(Address::DataLeftOut));
    both_refuse(field_address(Address::DataAtThree), Why::Mismatch);
    both_accept(field_address(Address::TagLeftOut));
    both_refuse(field_address(Address::TagAsTheWhole), Why::Mismatch);
    both_refuse(field_address(Address::Tracked), Why::Cell);
    both_refuse(field_address(Address::Erased), Why::Cell);
}

// ---- a token that comes out below part 1 -------------------------------------------

/// ```text
/// Lent = type (at: Ref(u64)) { Lent(n: u64, value: 0 u64, access: Access(at, value, <held>)) };
///
/// parts = function (at: Ref(u64), p: Ref(Lent(at)), old: 0 Lent(at), q: 0 Part,
///                   access: Access(p, old, <part>)) -> Access(p, old, <part>) {
///     c: (shell: Shell(p, old, <part>), n: Access(p.n, old.n, <part>),
///         access: Access(at, old.value, <inside>)) = cut(access);
///     mend(old, c.shell, c.n, c.access)
/// };
/// ```
fn lent(held: E, part: E, inside: E) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let token = fm.access(u.clone(), v("at"), fm.init(u.clone(), v("value")), held);
    let (lent, _) = fm.record(
        "Lent",
        &[ghost("at", fm.ref_of(u.clone()))],
        &[
            plain("n", u.clone()),
            ghost("value", u.clone()),
            plain("access", token),
        ],
    );
    let ty = call(E::Con(lent), &[v("at")]);
    let old = fm.init(ty.clone(), v("old"));
    let out = fm.access(u.clone(), v("at"), fm.init(u.clone(), of("old", 1)), inside);
    let pieces = tuple_ty(&[
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), old.clone(), part.clone()),
        ),
        (
            "#n",
            fm.access(
                u.clone(),
                field(v("p"), 0),
                fm.init(u.clone(), of("old", 0)),
                part.clone(),
            ),
        ),
        ("#access", out),
    ]);
    let whole_access = fm.access(ty.clone(), v("p"), old.clone(), part);
    let params = [
        plain("at", fm.ref_of(u)),
        plain("p", fm.ref_of(ty.clone())),
        ghost("old", ty),
        ghost("q", E::Closed(fm.c.part_ty)),
        plain("access", whole_access.clone()),
    ];
    let bindings = [("c", pieces, here(cut(v("access"))))];
    let body = block(&bindings, mend(old, of("c", 0), &[of("c", 1), of("c", 2)]));
    let id = fm.acting("parts", &params, whole_access, body);
    (fm, id)
}

#[test]
fn a_token_held_at_a_part_comes_out_at_the_product_of_the_two_parts() {
    // Below part 1 a token with a part comes out at its part scaled by the
    // part of the cell, `part_of(outer, inner)`, the part of the cell first
    // (`lang.md` 2.10). A part is its one spelling, so `4/6` is `2/3`. The
    // fixture declares `part_of` with no body: that a product of two
    // literals computes to a literal is the definition of `memory.lus`,
    // which `holes/ok/parts_computed` checks with both checkers.
    let part_of = Fm::new().c.part_of;
    let product = |outer: E, inner: E| call(E::Global(part_of), &[outer, inner]);
    let held = || E::Part(2, 3);
    let cell = || E::Part(3, 4);
    // At part 1 it comes out as itself.
    both_accept(lent(held(), whole(), held()));
    both_accept(lent(held(), whole(), E::Part(4, 6)));
    // Below it at the product, however each part is written.
    both_accept(lent(held(), cell(), product(cell(), held())));
    both_accept(lent(held(), cell(), product(E::Part(6, 8), E::Part(4, 6))));
    both_accept(lent(whole(), held(), product(held(), whole())));
    both_refuse(lent(held(), cell(), held()), Why::Mismatch);
    both_refuse(lent(held(), cell(), cell()), Why::Mismatch);
    // A product with a part that is no literal stays a product, the part
    // of the cell first.
    both_accept(lent(held(), v("q"), product(v("q"), held())));
    both_refuse(lent(held(), v("q"), product(held(), v("q"))), Why::Mismatch);
    both_refuse(lent(held(), v("q"), v("q")), Why::Mismatch);
}

// ---- the fixture -------------------------------------------------------------

#[test]
fn the_kernel_takes_the_fixture_where_u64_is_an_integer_as_machine_lus_defines_it() {
    // `u64 = Integer(.Unsigned, .W64)`, a definition over the one declared
    // former of the integer types, which the table holds (`lang.md` 2.11,
    // section 5). A definition of a type is erased by its type (1.2).
    let fm = Fm::new();
    let decl = fm.c.b.signature.global(fm.c.u64);
    assert!(
        decl.is_some_and(|decl| decl.body.is_some()),
        "`u64` is a definition"
    );
    fm.accepted();
}

#[test]
fn a_refusal_of_the_fixture_carries_its_reason() {
    // A table of kinds that says `u64` runs, where its type says it is
    // erased and it ends, is refused (`lang.md` 1.2). The kernel says so
    // of `u64`, with that reason.
    let mut fm = Fm::new();
    let word = fm.c.u64;
    fm.set_kind(word, lus_core::check::Kind::Runs);
    let refusals = fm.run().expect_err("the kernel refuses the table");
    let said: Vec<(GlobalId, Why)> = refusals.iter().map(|r| (r.global, r.why)).collect();
    assert_eq!(said, vec![(word, Why::Erased)]);
}

#[test]
#[should_panic(expected = "the kernel refuses the fixture: `u64`: Erased")]
fn a_refusal_of_the_fixture_is_not_read_as_a_refusal_with_no_reason() {
    // What the kernel says of one definition is never an empty list of
    // reasons: a refusal of a declaration it stands on is said as that.
    let (mut fm, id) = forms::local(Local::Kept);
    let word = fm.c.u64;
    fm.set_kind(word, lus_core::check::Kind::Runs);
    let _ = kernel_says(&fm, id);
}
