//! `decreases _`: the measure the checker finds (`lang.md` 2.14), over the
//! real library, so that `Nat`, `List`, `length`, `sub` and `nat` are the ones
//! the prelude and `machine` define.
//!
//! The list of candidates is read from LUS3004: a loop whose call passes its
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

    /// The candidates LUS3004 says it tried, in order, when the run reported
    /// exactly that error.
    fn tried(&self) -> Vec<String> {
        let [diag] = self.diagnostics.as_slice() else {
            panic!("one error was expected: {:#?}", self.shown());
        };
        assert_eq!(diag.code.to_string(), "LUS3004", "{:#?}", self.shown());
        let Some((_, Data::List(entries))) = diag.data.iter().find(|(key, _)| *key == "tried")
        else {
            panic!("LUS3004 has no list of what it tried: {diag:#?}");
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
        let mut elaboration = top::elaborate(&session);
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        let dump = match session.module_by_name("one_measure_of_a_test") {
            Some(module) => dump::print_module(&mut elaboration, module),
            None => String::new(),
        };
        let holes = holes::reported(elaboration.ctx_mut());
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
/// `Nat` one, the `List` one. The call passes every state on as it is, so no
/// candidate goes down and LUS3004 lists them all.
const EVERY_KIND: &str = "\
pub stall = function (* limit: u64, * items: List(u64)) -> Nat {
    loop step(i: u64 = 0, count: Nat = 0, rest: List(u64) = items, k: u64 = 0) decreases _ {
        yes(below) = i < limit else {
            no(_) => count,
        };
        step(i, count, rest, k);
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn the_candidates_come_in_the_order_of_the_list() {
    let out = run(EVERY_KIND);
    assert_eq!(
        out.tried(),
        vec![
            "sub(nat(limit), nat(i))",
            "nat(i)",
            "nat(k)",
            "count",
            "length(rest)",
        ]
    );
}

/// Both sides of the test go around, so it is no candidate: only the state
/// is tried.
const A_TEST_THAT_DOES_NOT_LEAVE: &str = "\
pub stall = function (* limit: u64) -> u64 {
    loop step(i: u64 = 0) decreases _ {
        yes(below) = i < limit else {
            no(_) => step(i),
        };
        step(i);
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_test_whose_sides_both_go_around_is_no_candidate() {
    let out = run(A_TEST_THAT_DOES_NOT_LEAVE);
    assert_eq!(out.tried(), vec!["nat(i)"]);
}

/// The test is on `j`, which the body binds, so the measure cannot be written
/// with it where the loop's head stands.
const A_TEST_ON_A_NAME_OF_THE_BODY: &str = "\
pub stall = function (* limit: u64) -> u64 {
    loop step(i: u64 = 0) decreases _ {
        j = i;
        yes(below) = j < limit else {
            no(_) => j,
        };
        step(i);
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_test_on_a_name_the_body_binds_is_no_candidate() {
    let out = run(A_TEST_ON_A_NAME_OF_THE_BODY);
    assert_eq!(out.tried(), vec!["nat(i)"]);
}

/// A state the body rebinds before the test is a name of the body there, and
/// the test speaks of the new value and not of the state.
const A_TEST_ON_A_REBOUND_STATE: &str = "\
pub stall = function (* limit: u64) -> u64 {
    loop step(i: u64 = 0) decreases _ {
        yes(small) = i < 10 else {
            no(_) => i,
        };
        i = i + 1;
        yes(below) = i < limit else {
            no(_) => i,
        };
        step(0);
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_test_after_a_rebind_of_its_name_is_no_candidate() {
    let out = run(A_TEST_ON_A_REBOUND_STATE);
    assert_eq!(out.tried(), vec!["sub(nat(10), nat(i))", "nat(i)"]);
}

/// A `match a < b` counts as the binding with exits does: its `no` branch
/// leaves.
const A_TEST_IN_A_MATCH: &str = "\
pub walk = function (* limit: u64) -> u64 {
    loop step(i: u64 = 0) decreases _ {
        match i < limit {
            yes(below) => step(i + 1),
            no(_) => i,
        };
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_test_in_a_match_gives_the_width() {
    let out = run(A_TEST_IN_A_MATCH);
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("wf_nat(sub(nat(limit), 0))"), "{body}");
    assert!(
        out.goals()
            .contains(&"Lt(sub(nat(limit), nat(sum)), sub(nat(limit), nat(i)))".to_string()),
        "{:?}",
        out.goals()
    );
}

/// No test and no state of a kind the list knows.
const NO_CANDIDATE: &str = "\
pub stall = function (* start: Unit) -> Unit {
    loop step(state: Unit = start) decreases _ {
        step(state);
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_loop_with_no_candidate_is_an_empty_list() {
    let out = run(NO_CANDIDATE);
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
#[ignore = "waits for the ending check"]
fn each_candidate_comes_with_its_counterexample() {
    let out = run(A_TEST_THAT_DOES_NOT_LEAVE);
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
            Data::Str("Lt(nat(i), nat(i))".to_string())
        )),
        "{pairs:#?}"
    );
}

// ---- one search after another -----------------------------------------------

/// `seen` is a `Nat` state and comes before `length(rest)`, but it counts up.
/// It is tried first and taken back, and nothing of it is left.
const A_CANDIDATE_TAKEN_BACK: &str = "\
pub count_items = function (items: List(u64)) -> Nat {
    loop step(rest: List(u64) = items, seen: Nat = 0) decreases _ {
        match rest {
            nil => seen,
            cons(head, tail) => step(tail, succ(seen)),
        };
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_candidate_that_failed_leaves_nothing_behind() {
    let out = run(A_CANDIDATE_TAKEN_BACK);
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    let body = body_of(&out, "count_items");
    // The fuel is the list's, and so is the measure every call goes below.
    assert!(body.contains("wf_nat(length(u64, items))"), "{body}");
    assert!(body.contains("Acc(Nat, Lt, length(u64, rest))"), "{body}");
    assert!(body.contains("below(length(u64, tail), _)"), "{body}");
    assert!(
        !body.contains("?"),
        "an unknown is left in the core: {body}"
    );
    // The one decrease was decided once, with the measure that was taken; the
    // hole `seen` failed is not among the holes of the run.
    assert_eq!(
        out.goals(),
        vec!["Lt(length(tail), length(cons(head, tail)))"]
    );
}

/// Two loops that ask for their measure, one inside the other. Each search is
/// its own: the inner one judges its calls only.
const TWO_SEARCHES: &str = "\
pub grid = function (* rows: u64, * cols: u64) -> u64 {
    loop outer(row: u64 = 0) decreases _ {
        yes(more_rows) = row < rows else {
            no(_) => row,
        };
        done = loop inner(col: u64 = 0) decreases _ {
            yes(more_cols) = col < cols else {
                no(_) => col,
            };
            inner(col + 1);
        };
        outer(row + 1);
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn two_loops_have_a_search_each() {
    let out = run(TWO_SEARCHES);
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    let goals = out.goals();
    assert!(
        goals.contains(&"Lt(sub(nat(cols), nat(sum)), sub(nat(cols), nat(col)))".to_string()),
        "{goals:?}"
    );
    assert!(
        goals.contains(&"Lt(sub(nat(rows), nat(sum)), sub(nat(rows), nat(row)))".to_string()),
        "{goals:?}"
    );
}

/// A loop with no call owes no decrease, so the first candidate holds.
const NO_CALL: &str = "\
pub walk = function (* n: Nat) -> Nat {
    loop go(k = n) -> Nat decreases _ { k; };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_loop_with_no_call_takes_the_first_candidate() {
    let out = run(NO_CALL);
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("wf_nat(n)"), "{body}");
}

/// A `function` takes `decreases _` too, and its parameters are the state.
const A_FUNCTION: &str = "\
pub down = function down(n: Nat) -> Nat decreases _ {
    match n {
        zero => zero,
        succ(k) => down(k),
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_function_asks_for_its_measure_as_a_loop_does() {
    let out = run(A_FUNCTION);
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert_eq!(out.goals(), vec!["Lt(k, succ(k))"]);
}
