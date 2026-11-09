//! `loop`, and how a recursion ends (`lang.md` 2.14 and 2.8), over the real
//! library, so that `Accessible`, `every_natural_is_accessible` and `NaturalLess` are the ones the prelude
//! defines.
//!
//! Each test writes one file beside `std/` and reads the core term the
//! run made, the errors it reported, and the proof holes it left open.

use crate::elab_lib;
use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{ReportedHole, collect, dump, holes, load, top};

/// The disk with one file that is not on it, so that the silent
/// `import prelude` finds `std/prelude.lus` and nothing of `std/`
/// is written to.
struct WithSource {
    path: String,
    text: String,
}

impl Files for WithSource {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        if path == self.path {
            return Ok(self.text.clone());
        }
        DiskFiles.read(path)
    }

    fn identity(&self, path: &str) -> Option<String> {
        if path == self.path {
            return Some(self.path.clone());
        }
        DiskFiles.identity(path)
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let mut found = DiskFiles.list(dir)?;
        if let Some(name) = self.path.strip_prefix(&format!("{dir}/")) {
            found.push(name.to_string());
            found.sort();
        }
        Some(found)
    }
}

/// What one run left: the errors, the core of the file, and the holes that
/// stayed open.
struct Out {
    diagnostics: Vec<Diagnostic>,
    dump: String,
    open_holes: Vec<ReportedHole>,
}

impl Out {
    /// The code of each error, in order.
    fn codes(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect()
    }

    /// The errors as `code message`, which is what a failing test shows.
    fn shown(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| format!("{} {}", diag.code, diag.message))
            .collect()
    }

    /// The goal of each open hole, in the order they were found.
    fn goals(&self) -> Vec<String> {
        self.open_holes
            .iter()
            .map(|hole| hole.goal.clone())
            .collect()
    }

    /// The whole run passed and left no hole open.
    fn is_clean(&self) -> bool {
        self.diagnostics.is_empty()
    }
}

/// One source of a test, elaborated against the real library.
fn run(text: &str) -> Out {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/one_loop_of_a_test.lus");
        let files = WithSource {
            path: path.clone(),
            text: text.to_string(),
        };
        let mut session = load(&files, &[("std".to_string(), library)], &[path]);
        collect(&mut session);
        let mut diagnostics: Vec<Diagnostic> = session.diagnostics().to_vec();
        let mut elaboration = top::elaborate_with(&session, |ctx| ctx.report_holes());
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        // The file stands under the root `std`, which names its module.
        let dump = match session.module_by_name("std.one_loop_of_a_test") {
            Some(module) => dump::print_module(&mut elaboration, module),
            None => String::new(),
        };
        // The holes of the library are the library's; a test reads its own.
        let file = session
            .module_by_name("std.one_loop_of_a_test")
            .and_then(|module| session.module(module))
            .map(|module| module.file);
        let open_holes = holes::reported(elaboration.ctx_mut())
            .into_iter()
            .filter(|hole| Some(hole.loc.file) == file)
            .collect();
        Out {
            diagnostics,
            dump,
            open_holes,
        }
    })
}

/// The body of one definition as the dump writes it.
fn body_of(out: &Out, name: &str) -> String {
    let wanted = format!("{name} = ");
    out.dump
        .lines()
        .find_map(|line| line.strip_prefix(wanted.as_str()))
        .unwrap_or_default()
        .to_string()
}

// ---- structural recursion ---------------------------------------------------

/// A `loop` over a `Natural` state that exits at `.Zero` and goes around at
/// `.Successor(j)`: every call passes a piece of the state, so the structural check
/// accepts it and no fuel is made (`lang.md` 2.14, step 1).
#[test]
fn a_structural_loop_takes_no_fuel() {
    let out = run(&lus_testkit::program!("a_structural_loop_takes_no_fuel"));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("loop _("), "{body}");
    assert!(!body.contains("every_natural_is_accessible"), "{body}");
    assert!(!body.contains("unbounded"), "{body}");
    assert_eq!(out.goals(), Vec::<String>::new());
}

/// The same for a `function`: a structural one is the function as written.
#[test]
fn a_structural_function_takes_no_fuel() {
    let out = run(&lus_testkit::program!(
        "a_structural_function_takes_no_fuel"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "down");
    assert!(!body.contains("every_natural_is_accessible"), "{body}");
    assert!(body.contains("down(k)"), "{body}");
}

/// Ackermann on two `Natural`s: one call keeps `m` and passes a piece of
/// `n`, the others pass a piece of `m`, so the function recurses on `(m, n)`
/// in lexicographic order and takes no fuel (`lang.md` 2.8).
#[test]
fn a_recursion_on_two_parameters_in_lexicographic_order_takes_no_fuel() {
    let out = run(&lus_testkit::program!(
        "a_recursion_on_two_parameters_in_lexicographic_order_takes_no_fuel"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "ackermann");
    assert!(!body.contains("every_natural_is_accessible"), "{body}");
}

// ---- a fuel the checker makes -------------------------------------------------

/// A loop over `u64` state: no state goes down structurally, so the checker
/// finds the measure from the test that leaves and makes the fuel
/// (`lang.md` 2.14, step 2): a state `Accessible(Natural, NaturalLess, m)` started at `every_natural_is_accessible`,
/// and `below(_)` at each call.
#[test]
fn a_loop_that_is_not_structural_gets_the_fuel_of_its_measure() {
    let out = run(&lus_testkit::program!(
        "a_loop_that_is_not_structural_gets_the_fuel_of_its_measure"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "count_up");
    assert!(body.contains("every_natural_is_accessible("), "{body}");
    assert!(body.contains("Accessible("), "{body}");
    assert!(body.contains("below("), "{body}");
    assert!(
        !body.contains('?'),
        "an unknown is left in the core: {body}"
    );
    // The sum and the decrease, each once: the attempt with no fuel left
    // nothing behind.
    assert_eq!(
        out.goals(),
        vec![
            "Fits(Sum, lower, 1)",
            "truncated_difference(upper, sum) < truncated_difference(upper, lower)",
        ]
    );
}

/// What one run of a source left, to hold beside another run of it.
#[derive(Debug, PartialEq, Eq)]
struct Trace {
    dump: String,
    goals: Vec<String>,
    terms: u32,
    metas: u32,
    globals: u32,
}

/// Two runs of one source: the first as a run goes, and the second starting
/// every statement from the fuels the first ended with. Each gives what it
/// left and how many times it took a statement back.
fn run_and_run_again(text: &str) -> ((Trace, u32), (Trace, u32)) {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/one_loop_of_a_test.lus");
        let files = WithSource {
            path: path.clone(),
            text: text.to_string(),
        };
        let traced = |fuels: Option<&top::Fuels>| {
            let mut session = load(
                &files,
                &[("std".to_string(), library.clone())],
                std::slice::from_ref(&path),
            );
            collect(&mut session);
            let mut elaboration = match fuels {
                Some(fuels) => top::elaborate_from_with(&session, fuels, |ctx| ctx.report_holes()),
                None => top::elaborate_with(&session, |ctx| ctx.report_holes()),
            };
            assert!(
                elaboration.diagnostics().is_empty(),
                "{:#?}",
                elaboration.diagnostics()
            );
            let dump = match session.module_by_name("std.one_loop_of_a_test") {
                Some(module) => dump::print_module(&mut elaboration, module),
                None => String::new(),
            };
            let goals = holes::reported(elaboration.ctx_mut())
                .into_iter()
                .map(|hole| hole.goal)
                .collect();
            let cx = elaboration.ctx().cx();
            let trace = Trace {
                dump,
                goals,
                terms: cx.store().term_count(),
                metas: cx.metas().count(),
                globals: cx.signature().global_count(),
            };
            (trace, elaboration.rewinds(), elaboration.fuels().clone())
        };
        let (first, first_rewinds, fuels) = traced(None);
        assert_eq!(fuels.len(), 1, "{fuels:?}");
        let (again, again_rewinds, fuels_again) = traced(Some(&fuels));
        assert_eq!(fuels_again, fuels);
        ((first, first_rewinds), (again, again_rewinds))
    })
}

/// A proof hole written in the body is elaborated once in each attempt. The
/// attempt with no fuel is taken back whole, so the hole is reported once,
/// with the numbers the second attempt gave it.
#[test]
fn a_rewind_leaves_no_trace_of_the_first_attempt() {
    let out = run(&lus_testkit::program!(
        "a_rewind_leaves_no_trace_of_the_first_attempt"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let goals = out.goals();
    assert_eq!(
        goals
            .iter()
            .filter(|goal| goal.as_str() == "natural(lower) <= natural(upper)")
            .count(),
        1,
        "{goals:?}"
    );
    assert_eq!(goals.len(), 3, "{goals:?}");
    // The first run tried with no fuel and took the loop back; the second
    // started with the fuel and never tried without it. What they leave is
    // the same, down to the number of terms, unknowns and globals: the
    // attempt that was taken back left nothing.
    let ((first, first_rewinds), (again, again_rewinds)) = run_and_run_again(
        &lus_testkit::program!("a_rewind_leaves_no_trace_of_the_first_attempt"),
    );
    assert_eq!(first_rewinds, 1);
    assert_eq!(again_rewinds, 0);
    assert_eq!(first, again);
}

/// A `function` whose measure the checker finds: the declared function
/// keeps its binders and calls an inner `Fix` that takes the fuel, entered
/// with `every_natural_is_accessible` (`lang.md` 2.14).
#[test]
fn a_function_that_is_not_structural_calls_an_inner_fix_with_the_fuel() {
    let out = run(&lus_testkit::program!(
        "a_function_that_is_not_structural_calls_an_inner_fix_with_the_fuel"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "last");
    assert!(
        body.starts_with("function (index: u64, upper: u64)"),
        "{body}"
    );
    assert!(
        body.contains(
            "every_natural_is_accessible(truncated_difference(natural(Bits64, upper), natural(Bits64, index)))"
        ),
        "{body}"
    );
    assert!(body.contains("below("), "{body}");
    // A caller sees the declared parameters only.
    assert!(
        out.dump
            .contains("last : function (index: u64, upper: u64) -> u64"),
        "{}",
        out.dump
    );
    assert!(
        body_of(&out, "use_it").contains("last(0, n)"),
        "{}",
        out.dump
    );
}

/// The same for a local function, which stays a `Fix` of its own.
#[test]
fn a_local_function_keeps_its_fix_around_the_one_with_the_fuel() {
    let out = run(&lus_testkit::program!(
        "a_local_function_keeps_its_fix_around_the_one_with_the_fuel"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "outer");
    assert!(
        body.contains(
            "every_natural_is_accessible(truncated_difference(natural(Bits64, n), natural(Bits64, index)))"
        ),
        "{body}"
    );
    // The declared `Fix` and the inner one that takes the fuel.
    assert_eq!(body.matches("function _").count(), 2, "{body}");
}

// ---- no proof that it ends ---------------------------------------------------

/// No state goes down structurally, and the one candidate, `natural(n)`, stays
/// where it is: LUS5005 with the candidate and its counterexample, at the loop
/// (`lang.md` 2.14, step 3).
#[test]
fn a_loop_with_no_measure_cannot_be_proved_to_end() {
    let text = lus_testkit::program!("a_loop_with_no_measure_cannot_be_proved_to_end");
    let out = run(&text);
    assert_eq!(out.codes(), vec!["LUS5005"], "{:#?}", out.shown());
    let diag = &out.diagnostics[0];
    assert!(diag.message.contains("no state of this loop"), "{diag:#?}");
    assert!(
        diag.notes
            .iter()
            .any(|note| note.message == "write a `fuel`, or `unbounded` on a loop"),
        "{diag:#?}"
    );
    assert!(
        diag.notes
            .iter()
            .any(|note| note.message.contains("natural(n) = 0 breaks it")),
        "{diag:#?}"
    );
    // It stands at the loop.
    let at = text.find("loop").unwrap_or(0);
    assert_eq!(diag.loc.span.start as usize, at, "{diag:#?}");
}

/// A side of a test that holds a loop leaves when that loop's `self` is its
/// only call: inside the inner loop `self` names it, not the outer one
/// (`lang.md` 2.14). So `truncated_difference(2, natural(k))` is a candidate, and goes down.
#[test]
fn an_inner_loop_on_the_side_that_leaves_keeps_the_test() {
    let out = run(&lus_testkit::program!(
        "an_inner_loop_on_the_side_that_leaves_keeps_the_test"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// A function stands at the first call that does not go down.
#[test]
fn a_function_with_no_measure_is_refused_at_its_call() {
    let text = lus_testkit::program!("a_function_with_no_measure_is_refused_at_its_call");
    let out = run(&text);
    assert_eq!(out.codes(), vec!["LUS5005"], "{:#?}", out.shown());
    let diag = &out.diagnostics[0];
    assert!(
        diag.message.contains("no parameter of this function"),
        "{diag:#?}"
    );
    let call = text.find("self(n)").unwrap_or(0);
    assert_eq!(diag.loc.span.start as usize, call, "{diag:#?}");
}

// ---- `unbounded` ------------------------------------------------------------

/// An `unbounded` loop has no fuel and never unfolds (`lang.md` 2.14).
#[test]
fn an_unbounded_loop_has_no_fuel_and_is_opaque() {
    let out = run(&lus_testkit::program!(
        "an_unbounded_loop_has_no_fuel_and_is_opaque"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("unbounded"), "{body}");
    assert!(!body.contains("every_natural_is_accessible"), "{body}");
}

// ---- nested loops -------------------------------------------------------------

/// An inner loop that is the last statement of the outer body may jump to the
/// outer loop from its own tail positions (`lang.md` 2.14): both loops get the
/// measure of their test, and the jump owes the decrease of the outer one.
#[test]
fn an_inner_loop_in_tail_position_jumps_to_the_outer_one() {
    let out = run(&lus_testkit::program!(
        "an_inner_loop_in_tail_position_jumps_to_the_outer_one"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(
        passes(&lus_testkit::program!(
            "an_inner_loop_in_tail_position_jumps_to_the_outer_one"
        )),
        Vec::<String>::new()
    );
    let goals = out.goals();
    assert!(
        goals.contains(&"truncated_difference(n, sum) < truncated_difference(n, i)".to_string()),
        "{goals:?}"
    );
    assert!(
        goals.contains(&"truncated_difference(m, sum) < truncated_difference(m, j)".to_string()),
        "{goals:?}"
    );
}

/// An inner loop bound to a name is not in tail position, so a call of the
/// outer label from inside it is no jump (`lang.md` 2.14).
#[test]
fn a_call_of_the_outer_label_from_a_bound_inner_loop_is_refused() {
    let out = run(&lus_testkit::program!(
        "a_call_of_the_outer_label_from_a_bound_inner_loop_is_refused"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(
        passes(&lus_testkit::program!(
            "a_call_of_the_outer_label_from_a_bound_inner_loop_is_refused"
        )),
        vec!["LUS5002"]
    );
}

// ---- the state --------------------------------------------------------------

/// A state variable with no `= e` whose record a rebind opened before the
/// loop (`lang.md` 2.10 and 2.14).
#[test]
fn a_state_variable_with_no_value_reads_the_record_a_rebind_opened() {
    let out = run(&lus_testkit::program!(
        "a_state_variable_with_no_value_reads_the_record_a_rebind_opened"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    // The name outside the loop is no variable any more: it is the fields as
    // they are now, put together again.
    // The rebind binds no name of the source, so the field it replaced is the
    // nameless local it made.
    assert!(body.contains("Counter(_, c.left)"), "{body}");
}

/// A written fuel is a state whose start value mentions a state before it:
/// its type is read with that state as a variable, so it follows the state
/// from turn to turn, and the loop is structural on it (`lang.md` 2.14).
#[test]
fn a_written_fuel_follows_the_state_before_it() {
    let out = run(&lus_testkit::program!(
        "a_written_fuel_follows_the_state_before_it"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "count_up");
    assert!(
        body.contains(
            "Accessible(Natural, NaturalLess, truncated_difference(natural(Bits64, count), natural(Bits64, i"
        ),
        "{body}"
    );
}

// ---- where the result type comes from ---------------------------------------

/// The type of the loop comes from the place it stands in.
#[test]
fn a_loop_takes_the_type_its_place_asks_for() {
    let out = run(&lus_testkit::program!(
        "a_loop_takes_the_type_its_place_asks_for"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(
        body_of(&out, "walk").contains("-> u64 unbounded"),
        "{}",
        out.dump
    );
}

/// A loop with an exit and no `-> R`, whose value is bound: the type comes
/// from the exit.
#[test]
fn a_loop_with_an_exit_and_no_result_type_is_inferred() {
    let out = run(&lus_testkit::program!(
        "a_loop_with_an_exit_and_no_result_type_is_inferred"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// A loop with no exit and nothing to take its type from (`lang.md` 2.14).
#[test]
fn a_loop_with_no_exit_and_no_type_cannot_be_inferred() {
    let out = run(&lus_testkit::program!(
        "a_loop_with_no_exit_and_no_type_cannot_be_inferred"
    ));
    assert_eq!(out.codes(), vec!["LUS2002"], "{:#?}", out.shown());
}

/// A state started by a literal leaves its type out: a `self` or an exit
/// fixes it (`lang.md` 2.14).
#[test]
fn a_state_started_by_a_literal_takes_its_type_from_the_body() {
    let out = run(&lus_testkit::program!(
        "a_state_started_by_a_literal_takes_its_type_from_the_body"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// Where nothing fixes it, the literal is "cannot infer", as any literal is.
#[test]
fn a_state_started_by_a_literal_that_nothing_fixes_cannot_be_inferred() {
    let out = run(&lus_testkit::program!(
        "a_state_started_by_a_literal_that_nothing_fixes_cannot_be_inferred"
    ));
    assert_eq!(out.codes(), vec!["LUS2002"], "{:#?}", out.shown());
}

/// An invariant is a state of class `ghost` with no start value: found at the
/// entry and at every `self`, by unification and by 3.1 (`lang.md` 2.14).
#[test]
fn an_invariant_is_found_at_the_entry_and_at_each_self() {
    let out = run(&lus_testkit::program!(
        "an_invariant_is_found_at_the_entry_and_at_each_self"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
}

// ---- the library ------------------------------------------------------------

/// The codes the passes over the core give a source, after the elaborator.
fn passes(text: &str) -> Vec<String> {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/one_loop_of_a_test.lus");
        let files = WithSource {
            path: path.clone(),
            text: text.to_string(),
        };
        let mut session = load(&files, &[("std".to_string(), library)], &[path]);
        collect(&mut session);
        let mut elaboration = top::elaborate(&session);
        lus_elab::passes::run(&mut elaboration)
            .iter()
            .map(|diag| diag.code.to_string())
            .collect()
    })
}

// ---- a prelude that lacks what a fuel needs -----------------------------------

#[test]
fn a_prelude_with_no_fuel_leaves_the_recursion_to_the_structural_check() {
    // The prelude of this run states `Natural` and nothing of `lang.md` 2.8, so
    // no fuel can be made: the recursion elaborates as written, and the
    // structural check is what refuses it.
    let out = elab_lib::main(&lus_testkit::program!(
        "main/a_prelude_with_no_fuel_leaves_the_recursion_to_the_structural_check"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert!(
        !out.dump.contains("every_natural_is_accessible"),
        "{}",
        out.dump
    );
}

// ---- start values -------------------------------------------------------------

/// A start value sees the states before it, and a state with no `= e`
/// starts from the variable of its name outside (`lang.md` 2.14).
#[test]
fn a_start_value_sees_the_states_before_it() {
    let out = run(&lus_testkit::program!(
        "a_start_value_sees_the_states_before_it"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    // Each start value is a binding around the entry, in order, and the
    // loop is entered with the variables they make.
    assert!(body.contains("i: u64 = n;"), "{body}");
    assert!(body.contains("j: u64 = i;"), "{body}");
    assert!(body.contains("other'1: u64 = other;"), "{body}");
    assert!(body.contains(")(i, j, other'1)"), "{body}");
}

/// A state's own name in its start value is the one outside the loop.
#[test]
fn a_state_s_own_name_in_its_start_value_is_the_outer_one() {
    let out = run(&lus_testkit::program!(
        "a_state_s_own_name_in_its_start_value_is_the_outer_one"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("x'1: u64 = x;"), "{body}");
    assert!(body.contains("y: u64 = x'1;"), "{body}");
}

/// A state of class `ghost` with no start value is found at the entry and at
/// every `self` (`lang.md` 2.14).
#[test]
fn a_ghost_state_with_no_start_value_is_found_at_the_entry_and_at_self() {
    let out = run(&lus_testkit::program!(
        "a_ghost_state_with_no_start_value_is_found_at_the_entry_and_at_self"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// A label on a loop that nothing mentions (`lang.md` 2.14).
#[test]
fn a_label_on_a_loop_that_nothing_mentions_is_an_error() {
    let out = run(&lus_testkit::program!(
        "a_label_on_a_loop_that_nothing_mentions_is_an_error"
    ));
    assert_eq!(out.codes(), vec!["LUS1012"], "{:#?}", out.shown());
}

// ---- recursions the review of the fuel found ----------------------------------

/// A function that calls itself by the name a forward declaration gave it
/// gets its fuel as one that calls itself by `self` (`lang.md` 2.2 and 2.8).
#[test]
fn a_recursion_through_a_forward_declaration_gets_a_fuel() {
    let out = run(&lus_testkit::program!(
        "a_recursion_through_a_forward_declaration_gets_a_fuel"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(
        passes(&lus_testkit::program!(
            "a_recursion_through_a_forward_declaration_gets_a_fuel"
        )),
        Vec::<String>::new()
    );
    let body = body_of(&out, "count");
    assert!(body.contains("every_natural_is_accessible("), "{body}");
    assert!(body.contains("below("), "{body}");
}

/// A `loop` that never ends in the default of a parameter, and one in the
/// type of an `external`: each owes its end (`lang.md` 2.8).
#[test]
fn a_loop_that_never_ends_in_a_default_or_a_declared_type_is_refused() {
    for case in 1..=2 {
        let text = lus_testkit::program!(&format!(
            "a_loop_that_never_ends_in_a_default_or_a_declared_type_is_refused_case_{case}"
        ));
        let out = run(&text);
        assert_eq!(out.codes(), vec!["LUS5005"], "{:#?}", out.shown());
        let at = text.find("loop").unwrap_or(0);
        assert_eq!(out.diagnostics[0].loc.span.start as usize, at);
    }
}

/// The same loop with a measure, in a default: it gets its fuel, and a caller
/// that leaves the argument out is checked with it.
#[test]
fn a_loop_with_a_measure_in_a_default_gets_its_fuel() {
    let out = run(&lus_testkit::program!(
        "a_loop_with_a_measure_in_a_default_gets_its_fuel"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(
        passes(&lus_testkit::program!(
            "a_loop_with_a_measure_in_a_default_gets_its_fuel"
        )),
        Vec::<String>::new()
    );
    assert_eq!(out.goals(), vec!["half(Successor(m)) < Successor(m)"]);
}

/// A loop that never ends, in the type of a proof the body gives: the
/// comparison of `.Reflexivity` with that type would unfold it for ever. It is the
/// loop's end that is owed (`lang.md` 2.14).
#[test]
fn a_loop_that_never_ends_forced_by_the_body_is_refused_for_its_end() {
    let out = run(&lus_testkit::program!(
        "a_loop_that_never_ends_forced_by_the_body_is_refused_for_its_end"
    ));
    assert_eq!(out.codes(), vec!["LUS5005"], "{:#?}", out.shown());
}

/// A function whose measure the checker found computes at closed
/// arguments: its fuel starts from `every_natural_is_accessible`, and `every_natural_below_is_accessible` of the prelude
/// gives the `Accessible` of each next turn by taking the number apart, never the
/// proof a hole gave (`lang.md` 2.14).
#[test]
fn a_recursion_with_an_inferred_measure_computes_at_closed_arguments() {
    let out = run(&lus_testkit::program!(
        "a_recursion_with_an_inferred_measure_computes_at_closed_arguments"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// A write in the body to a local from outside with no address, whole or a
/// field of it, is a rebinding that the next turn would not see
/// (`lang.md` 2.14 "Writes"): LUS4023, which says to carry it as a state.
#[test]
fn a_local_from_outside_rebound_in_the_body_is_refused() {
    let out = run(&lus_testkit::program!(
        "a_local_from_outside_rebound_in_the_body_is_refused"
    ));
    assert_eq!(
        out.codes(),
        vec!["LUS4023", "LUS4023"],
        "{:#?}",
        out.shown()
    );
    for message in out.shown() {
        assert!(
            message.contains("with no address") && message.contains("carry it as a state"),
            "{message}"
        );
    }
}

/// A write in the body to a local with an address writes its cell, so the
/// access to the cell changes from turn to turn and is a state (`lang.md`
/// 2.14 "Writes"). Left out of the states, the `self` asks the access as
/// the loop found it, and that hole fails: the cell holds what the turn
/// wrote.
#[test]
fn a_cell_written_in_the_body_with_no_state_for_its_access_is_refused() {
    let out = run(&lus_testkit::program!(
        "a_cell_written_in_the_body_with_no_state_for_its_access_is_refused"
    ));
    assert_eq!(out.codes(), vec!["LUS3002"], "{:#?}", out.shown());
    let message = &out.shown()[0];
    assert!(
        message.contains("`x.access` asks the cell to hold `a`")
            && message.contains("says it holds `i`"),
        "{message}"
    );
}

/// The same with the access as a state: the write goes to the cell, and
/// the local and a read through its address both give what the last turn
/// wrote.
#[test]
fn a_cell_written_in_the_body_with_its_access_as_a_state_is_written() {
    let out = run(&lus_testkit::program!(
        "a_cell_written_in_the_body_with_its_access_as_a_state_is_written"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    // The body writes the cell, and carries no hidden copy of the local.
    let body = body_of(&out, "last");
    assert!(body.contains("write(u64, x"), "{body}");
}

/// An address from outside written whole in the body is a rebinding, as
/// any other local is: a write through it would be a path from it.
#[test]
fn an_address_from_outside_rebound_in_the_body_is_refused() {
    let out = run(&lus_testkit::program!(
        "an_address_from_outside_rebound_in_the_body_is_refused"
    ));
    assert_eq!(out.codes(), vec!["LUS4023"], "{:#?}", out.shown());
    assert!(
        out.shown()[0].contains("`t` is a local from outside the loop, with no address"),
        "{:#?}",
        out.shown()
    );
}

/// A token from outside that the body uses by its name: the name reaches
/// the token the loop holds from turn to turn, so the one the call gives
/// back is what the `self` finds (`lang.md` 2.14 "Tokens").
#[test]
fn a_captured_token_used_by_its_name_is_the_one_the_loop_holds() {
    let out = run(&lus_testkit::program!(
        "a_captured_token_used_by_its_name_is_the_one_the_loop_holds"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// The same value carried as a state is what the next turn sees.
#[test]
fn a_value_that_changes_from_turn_to_turn_is_a_state() {
    let out = run(&lus_testkit::program!(
        "a_value_that_changes_from_turn_to_turn_is_a_state"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// A definition refused with LUS5005 keeps its declared type and no body, so
/// a later proof that needs it to reduce reports its own mistake
/// (`lang.md` 2.8 and section 8).
#[test]
fn a_definition_that_cannot_be_proved_to_end_is_never_unfolded() {
    let out = run(&lus_testkit::program!(
        "a_definition_that_cannot_be_proved_to_end_is_never_unfolded"
    ));
    assert_eq!(
        out.codes(),
        vec!["LUS5005", "LUS2001"],
        "{:#?}",
        out.shown()
    );
}

// ---- a loop that is an action ------------------------------------------------

/// Two loops that are actions by their types alone: `carries` holds a token
/// as a state, and the value of `gives` holds one. Neither body calls an
/// action. A loop is a call of a function of its type, so each is a call
/// that is no term (`lang.md` 2.14 and rule 6 of 1.3).
///
/// The binding of such a loop has no definition: its name is a new value,
/// so the equation the `match` on `done.b` records speaks of `done` and not
/// of the loop, which stands in code only.
#[test]
fn a_loop_that_is_an_action_by_its_type_is_bound_as_a_new_value() {
    let out = run(&lus_testkit::program!(
        "a_loop_that_is_an_action_by_its_type_is_bound_as_a_new_value"
    ));
    assert!(out.is_clean(), "{:#?}", out.shown());
    for name in ["carries", "gives"] {
        let body = body_of(&out, name);
        let Some((_, after)) = body.split_once("match done.b") else {
            panic!("{name}: no match on done.b: {body}");
        };
        assert!(after.contains("Equal(Pend, done.b, Mk)"), "{name}: {body}");
        assert!(!after.contains("loop"), "{name}: {body}");
    }
}
