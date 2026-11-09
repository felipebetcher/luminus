//! The measure the checker finds for a recursion that is not structural
//! (`lang.md` 2.14), over the real library, so that `Natural`, `List`, `length`,
//! `truncated_difference` and `natural` are the ones the prelude and `fixed_integers` define.
//!
//! The list of candidates is read from LUS5005: a loop whose call passes its
//! state on as it is rules out every candidate, and the error lists each one
//! it tried, in order.

use lus_diag::diagnostic::{Data, Diagnostic};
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

/// What one run left: the errors, the core of the file, and every hole the
/// checker decided or failed to decide.
struct Out {
    diagnostics: Vec<Diagnostic>,
    dump: String,
    holes: Vec<ReportedHole>,
}

impl Out {
    /// The errors as `code message`, which is what a failing test shows.
    fn shown(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| format!("{} {}", diag.code, diag.message))
            .collect()
    }

    /// The candidates LUS5005 says it tried, in order, when the run reported
    /// exactly that error.
    fn tried(&self) -> Vec<String> {
        let [diag] = self.diagnostics.as_slice() else {
            panic!("one error was expected: {:#?}", self.shown());
        };
        assert_eq!(diag.code.to_string(), "LUS5005", "{:#?}", self.shown());
        let Some((_, Data::List(entries))) = diag.data.iter().find(|(key, _)| *key == "tried")
        else {
            panic!("LUS5005 has no list of what it tried: {diag:#?}");
        };
        entries
            .iter()
            .map(|entry| match entry {
                Data::Map(pairs) => pairs
                    .iter()
                    .find(|(key, _)| key == "measure")
                    .map(|(_, value)| match value {
                        Data::Str(text) => text.clone(),
                        other => format!("{other:?}"),
                    })
                    .unwrap_or_default(),
                other => format!("{other:?}"),
            })
            .collect()
    }

    /// The goal of each hole, in the order they were found.
    fn goals(&self) -> Vec<String> {
        self.holes.iter().map(|hole| hole.goal.clone()).collect()
    }
}

/// One source of a test, elaborated against the real library.
fn run(text: &str) -> Out {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/one_measure_of_a_test.lus");
        let files = WithSource {
            path: path.clone(),
            text: text.to_string(),
        };
        let mut session = load(&files, &[("std".to_string(), library)], &[path]);
        collect(&mut session);
        let mut diagnostics: Vec<Diagnostic> = session.diagnostics().to_vec();
        let mut elaboration = top::elaborate_with(&session, |ctx| ctx.report_holes());
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        let dump = match session.module_by_name("std.one_measure_of_a_test") {
            Some(module) => dump::print_module(&mut elaboration, module),
            None => String::new(),
        };
        // The holes of the library are the library's; a test reads its own.
        let file = session
            .module_by_name("std.one_measure_of_a_test")
            .and_then(|module| session.module(module))
            .map(|module| module.file);
        let holes = holes::reported(elaboration.ctx_mut())
            .into_iter()
            .filter(|hole| Some(hole.loc.file) == file)
            .collect();
        Out {
            diagnostics,
            dump,
            holes,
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

// ---- the list ---------------------------------------------------------------

/// A test that leaves, then the states: `u64` ones in declaration order, the
/// `Natural` one, the `List` one. The call passes every state on as it is, so no
/// candidate goes down and LUS5005 lists them all.
#[test]
fn the_candidates_come_in_the_order_of_the_list() {
    let out = run(&lus_testkit::program!("every_kind"));
    assert_eq!(
        out.tried(),
        vec![
            "truncated_difference(limit, i)",
            "natural(i)",
            "natural(k)",
            "count",
            "length(rest)",
        ]
    );
}

/// Both sides of the test go around, so it is no candidate: only the state
/// is tried.
#[test]
fn a_test_whose_sides_both_go_around_is_no_candidate() {
    let out = run(&lus_testkit::program!("a_test_that_does_not_leave"));
    assert_eq!(out.tried(), vec!["natural(i)"]);
}

/// The test is on `j`, which the body binds, so the measure cannot be written
/// with it where the loop's head stands.
#[test]
fn a_test_on_a_name_the_body_binds_is_no_candidate() {
    let out = run(&lus_testkit::program!(
        "a_test_on_a_name_the_body_binds_is_no_candidate"
    ));
    assert_eq!(out.tried(), vec!["natural(i)"]);
}

/// A state the body rebinds before the test is a name of the body there, and
/// the test speaks of the new value and not of the state.
#[test]
fn a_test_after_a_rebind_of_its_name_is_no_candidate() {
    let out = run(&lus_testkit::program!(
        "a_test_after_a_rebind_of_its_name_is_no_candidate"
    ));
    assert_eq!(
        out.tried(),
        vec!["truncated_difference(10, i)", "natural(i)"]
    );
}

/// A `match a < b` counts as the binding with exits does: its `.No` branch
/// leaves.
#[test]
fn a_test_in_a_match_gives_the_width() {
    let out = run(&lus_testkit::program!("a_test_in_a_match_gives_the_width"));
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(
        body.contains("every_natural_is_accessible(truncated_difference(natural(Bits64, limit), "),
        "{body}"
    );
    assert!(
        out.goals().contains(
            &"truncated_difference(limit, sum) < truncated_difference(limit, i)".to_string()
        ),
        "{:?}",
        out.goals()
    );
}

/// No test and no state of a kind the list knows: a tuple is no inductive
/// value, so it has no `nodes`.
#[test]
fn a_loop_with_no_candidate_is_an_empty_list() {
    let out = run(&lus_testkit::program!(
        "a_loop_with_no_candidate_is_an_empty_list"
    ));
    assert_eq!(out.tried(), Vec::<String>::new());
    let [diag] = out.diagnostics.as_slice() else {
        panic!("{:#?}", out.shown());
    };
    assert!(
        diag.notes
            .iter()
            .any(|note| note.message.starts_with("the list is empty")),
        "{diag:#?}"
    );
}

/// Each candidate comes with the counterexample that ruled it out, as LUS3001
/// shows it.
#[test]
fn each_candidate_comes_with_its_counterexample() {
    let out = run(&lus_testkit::program!("a_test_that_does_not_leave"));
    let [diag] = out.diagnostics.as_slice() else {
        panic!("{:#?}", out.shown());
    };
    let Some((_, Data::List(entries))) = diag.data.iter().find(|(key, _)| *key == "tried") else {
        panic!("{diag:#?}");
    };
    let [Data::Map(pairs)] = entries.as_slice() else {
        panic!("{entries:#?}");
    };
    let keys: Vec<&str> = pairs.iter().map(|(key, _)| key.as_str()).collect();
    assert_eq!(keys, vec!["measure", "goal", "counterexample"]);
    assert!(
        pairs.contains(&(
            "goal".to_string(),
            Data::Str("natural(i) < natural(i)".to_string())
        )),
        "{pairs:#?}"
    );
}

/// LUS5005 says which states the structural check tried first.
#[test]
fn the_error_names_the_states_tried_for_structural_recursion() {
    let out = run(&lus_testkit::program!("every_kind"));
    let [diag] = out.diagnostics.as_slice() else {
        panic!("{:#?}", out.shown());
    };
    let Some((_, Data::List(names))) = diag.data.iter().find(|(key, _)| *key == "structural")
    else {
        panic!("{diag:#?}");
    };
    assert_eq!(names.len(), 4, "{names:#?}");
}

// ---- one search after another -----------------------------------------------

/// `seen` is a `Natural` state and comes before `length(rest)`, but it counts up.
/// It is tried first and taken back, and nothing of it is left. The loop
/// takes the list apart only through a call, so it is no piece of the list and
/// the structural check refuses it.
#[test]
fn a_candidate_that_failed_leaves_nothing_behind() {
    let out = run(&lus_testkit::program!(
        "a_candidate_that_failed_leaves_nothing_behind"
    ));
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    let body = body_of(&out, "count_items");
    // The fuel is the list's, and so is the measure every call goes below.
    assert!(
        body.contains("every_natural_is_accessible(length("),
        "{body}"
    );
    assert!(
        !body.contains('?'),
        "an unknown is left in the core: {body}"
    );
}

/// Two loops that the checker finds a measure for, one inside the other. Each
/// search is its own: the inner one judges its calls only.
#[test]
fn two_loops_have_a_search_each() {
    let out = run(&lus_testkit::program!("two_loops_have_a_search_each"));
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    let goals = out.goals();
    assert!(
        goals.contains(
            &"truncated_difference(cols, sum) < truncated_difference(cols, col)".to_string()
        ),
        "{goals:?}"
    );
    assert!(
        goals.contains(
            &"truncated_difference(rows, sum) < truncated_difference(rows, row)".to_string()
        ),
        "{goals:?}"
    );
}

/// A `function` asks for its measure as a loop does, and its parameters are
/// the state.
#[test]
fn a_function_asks_for_its_measure_as_a_loop_does() {
    let out = run(&lus_testkit::program!(
        "a_function_asks_for_its_measure_as_a_loop_does"
    ));
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(
        out.goals().contains(
            &"truncated_difference(limit, sum) < truncated_difference(limit, n)".to_string()
        ),
        "{:?}",
        out.goals()
    );
}

/// An outer loop and an inner one in its tail position, whose exit jumps to
/// the outer loop keeping `i` and halving `r`. The jump stands inside the
/// inner loop, whose fuel is in scope there, and the inner measure is not
/// known while the outer one is sought. The first candidate of the outer
/// loop does not go down at the jump, and the search sees it: it takes the
/// second, `truncated_difference(natural(r), natural(0))` (`lang.md` 2.14).
#[test]
fn a_jump_from_an_inner_loop_is_judged_before_the_inner_measure_is_known() {
    let out = run(&lus_testkit::program!(
        "a_jump_from_an_inner_loop_is_judged_before_the_inner_measure_is_known"
    ));
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    let goals = out.goals();
    assert!(
        goals
            .iter()
            .any(|goal| goal.starts_with("truncated_difference(quotient, ")),
        "{goals:?}"
    );
    assert!(
        !goals
            .iter()
            .any(|goal| goal == "truncated_difference(n, i) < truncated_difference(n, i)"),
        "{goals:?}"
    );
}

/// The same jump passing `i` and `r` on as they are: no candidate of the
/// outer loop goes down at it, and that is LUS5005 with all four tried, not
/// a hole that fails once a candidate was taken.
#[test]
fn a_jump_from_an_inner_loop_that_does_not_go_down_rules_out_every_candidate() {
    let out = run(&lus_testkit::program!(
        "a_jump_from_an_inner_loop_that_does_not_go_down_rules_out_every_candidate"
    ));
    assert_eq!(
        out.tried(),
        vec![
            "truncated_difference(n, i)",
            "truncated_difference(r, 0)",
            "natural(i)",
            "natural(r)"
        ]
    );
}

/// A wrapping product in the body leaves a fact that pins its quotient to
/// more values than the search walks through. That fact shares no atom with
/// the goals of `i`, so it is set aside and the measure is the test's
/// (`lang.md` 3.1).
#[test]
fn a_fact_that_shares_no_atom_with_the_goal_is_set_aside() {
    let out = run(&lus_testkit::program!(
        "a_fact_that_shares_no_atom_with_the_goal_is_set_aside"
    ));
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    let body = body_of(&out, "l");
    assert!(
        body.contains(
            "Accessible(Natural, NaturalLess, truncated_difference(33, natural(Bits64, i'1)))"
        ),
        "{body}"
    );
}
