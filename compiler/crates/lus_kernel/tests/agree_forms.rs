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

use forms::{E, Fm, HERE, Local, Point, Proof, Resource, TwoCells, call, ghost, half, v, whole};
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
use lus_core::store::Evidence;
use lus_core::term::{Binder, Term, Written};
use lus_core::testing::Scope;
use lus_core::value::{Env, Value};
use lus_decide::omega::{Decision, decide};
use lus_kernel::Why;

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
/// for, or nothing.
fn kernel_says(fm: &Fm, id: GlobalId) -> Result<(), Vec<Why>> {
    fm.run().map_err(|refusals| {
        refusals
            .iter()
            .filter(|refusal| refusal.global == id)
            .map(|refusal| refusal.why)
            .collect()
    })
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
#[ignore = "1.2: a mark that changes nothing is an error, and the checker writes `tracked` at \
            the head of the access and of the frame mark that the cell of a local gives"]
fn what_the_cell_of_a_local_gives_is_where_the_checkers_differ() {
    // The kernel takes `x = cell(u64)` at `(at: Ref(u64), access:
    // Access(at, .Uninit), frame: Frame(at))`. The checker finds `(at:
    // Ref(u64), access: tracked Access(at, .Uninit), frame: tracked
    // Frame(at))`. The two types do not convert, in either checker, and
    // the kernel refuses the second as a type: an `Access` is of class
    // `tracked` with the mark and without it.
    written_alike(forms::local(Local::Kept));
}

#[test]
#[ignore = "1.2: a mark that changes nothing is an error, and the checker writes `tracked` at \
            the head of the shell and of each access that a cut gives"]
fn what_a_cut_gives_is_where_the_checkers_differ() {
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
    // At part 1 as itself, and below it scaled by the part of the cell.
    both_accept(forms::open(whole(), whole()));
    both_accept(forms::open(half(), half()));
    both_accept(forms::open(E::Part(1, 4), E::Part(2, 8)));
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
        Evidence::Arithmetic(certificate.clone()),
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
