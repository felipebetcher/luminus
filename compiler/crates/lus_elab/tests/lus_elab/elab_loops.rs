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
const STRUCTURAL_LOOP: &str = "\
public walk = function (n: Natural) -> Natural {
    loop (k: Natural = n) {
        match k {
            .Zero { k }
            .Successor(j) { self(k = j) }
        }
    }
};
";

#[test]
fn a_structural_loop_takes_no_fuel() {
    let out = run(STRUCTURAL_LOOP);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("loop _("), "{body}");
    assert!(!body.contains("wf_nat"), "{body}");
    assert!(!body.contains("unbounded"), "{body}");
    assert_eq!(out.goals(), Vec::<String>::new());
}

/// The same for a `function`: a structural one is the function as written.
const STRUCTURAL_FUNCTION: &str = "\
public down = function (n: Natural) -> Natural {
    match n {
        .Zero { n }
        .Successor(k) { self(k) }
    }
};
";

#[test]
fn a_structural_function_takes_no_fuel() {
    let out = run(STRUCTURAL_FUNCTION);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "down");
    assert!(!body.contains("wf_nat"), "{body}");
    assert!(body.contains("down(k)"), "{body}");
}

// ---- a fuel the checker makes -------------------------------------------------

/// A loop over `u64` state: no state goes down structurally, so the checker
/// finds the measure from the test that leaves and makes the fuel
/// (`lang.md` 2.14, step 2): a state `Accessible(Natural, NaturalLess, m)` started at `every_natural_is_accessible`,
/// and `below(_)` at each call.
const COUNTED_LOOP: &str = "\
public count_up = function (upper: u64) -> u64 {
    loop (lower: u64 = 0, upper) {
        .Yes(proof = nonempty) = lower < upper else {
            .No { lower }
        };
        self(lower = lower + 1, upper)
    }
};
";

#[test]
fn a_loop_that_is_not_structural_gets_the_fuel_of_its_measure() {
    let out = run(COUNTED_LOOP);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "count_up");
    assert!(body.contains("wf_nat("), "{body}");
    assert!(body.contains("Acc("), "{body}");
    assert!(body.contains("below("), "{body}");
    assert!(
        !body.contains('?'),
        "an unknown is left in the core: {body}"
    );
    // The sum and the decrease, each once: the attempt with no fuel left
    // nothing behind.
    assert_eq!(
        out.goals(),
        vec!["Fits(Add, lower, 1)", "sub(upper, sum) < sub(upper, lower)",]
    );
}

/// A proof hole written in the body is elaborated once in each attempt. The
/// attempt with no fuel is taken back whole, so the hole is reported once,
/// with the numbers the second attempt gave it.
const A_HOLE_IN_A_LOOP_WITH_A_FUEL: &str = "\
public count_up = function (upper: u64) -> u64 {
    loop (lower: u64 = 0, upper) {
        .Yes(proof = nonempty) = lower < upper else {
            .No { lower }
        };
        fact: natural(lower) <= natural(upper) = _;
        self(lower = lower + 1, upper)
    }
};
";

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

#[test]
fn a_rewind_leaves_no_trace_of_the_first_attempt() {
    let out = run(A_HOLE_IN_A_LOOP_WITH_A_FUEL);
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
    let ((first, first_rewinds), (again, again_rewinds)) =
        run_and_run_again(A_HOLE_IN_A_LOOP_WITH_A_FUEL);
    assert_eq!(first_rewinds, 1);
    assert_eq!(again_rewinds, 0);
    assert_eq!(first, again);
}

/// A `function` whose measure the checker finds: the declared function
/// keeps its binders and calls an inner `Fix` that takes the fuel, entered
/// with `every_natural_is_accessible` (`lang.md` 2.14).
const COUNTED_FUNCTION: &str = "\
public last = function (index: u64, upper: u64) -> u64 {
    .Yes(proof = more) = index < upper else {
        .No { index }
    };
    self(index = index + 1, upper)
};

public use_it = function (n: u64) -> u64 {
    last(index = 0, upper = n)
};
";

#[test]
fn a_function_that_is_not_structural_calls_an_inner_fix_with_the_fuel() {
    let out = run(COUNTED_FUNCTION);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "last");
    assert!(
        body.starts_with("function (index: u64, upper: u64)"),
        "{body}"
    );
    assert!(
        body.contains("wf_nat(sub(natural(Bits64, upper), natural(Bits64, index)))"),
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
const COUNTED_LOCAL_FUNCTION: &str = "\
public outer = function (n: u64) -> u64 {
    go = function (index: u64) -> u64 {
        .Yes(proof = more) = index < n else {
            .No { index }
        };
        self(index = index + 1)
    };
    go(index = 0)
};
";

#[test]
fn a_local_function_keeps_its_fix_around_the_one_with_the_fuel() {
    let out = run(COUNTED_LOCAL_FUNCTION);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "outer");
    assert!(
        body.contains("wf_nat(sub(natural(Bits64, n), natural(Bits64, index)))"),
        "{body}"
    );
    // The declared `Fix` and the inner one that takes the fuel.
    assert_eq!(body.matches("function _").count(), 2, "{body}");
}

// ---- no proof that it ends ---------------------------------------------------

/// No state goes down structurally, and the one candidate, `natural(n)`, stays
/// where it is: LUS5005 with the candidate and its counterexample, at the loop
/// (`lang.md` 2.14, step 3).
const NO_MEASURE: &str = "\
public spin = function (n: u64) -> u64 {
    loop (n) {
        self(n)
    }
};
";

#[test]
fn a_loop_with_no_measure_cannot_be_proved_to_end() {
    let out = run(NO_MEASURE);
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
    let at = NO_MEASURE.find("loop").unwrap_or(0);
    assert_eq!(diag.loc.span.start as usize, at, "{diag:#?}");
}

/// A side of a test that holds a loop leaves when that loop's `self` is its
/// only call: inside the inner loop `self` names it, not the outer one
/// (`lang.md` 2.14). So `truncated_difference(2, natural(k))` is a candidate, and goes down.
const AN_INNER_LOOP_ON_THE_SIDE_THAT_LEAVES: &str = "\
public f = function (a: u64) -> u64 {
    loop (k: u64 = and(a, b = 1).result) {
        .Yes = k < 2 else {
            .No { loop (i: u64 = and(a, b = 1).result) { .Yes = i < 3 else { .No { i } }; self(i = i + 1) } }
        };
        self(k = k + 1)
    }
};
";

#[test]
fn an_inner_loop_on_the_side_that_leaves_keeps_the_test() {
    let out = run(AN_INNER_LOOP_ON_THE_SIDE_THAT_LEAVES);
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// A function stands at the first call that does not go down.
const A_FUNCTION_WITH_NO_MEASURE: &str = "\
public bad = function (n: Natural) -> Natural {
    match n {
        .Zero { .Zero }
        .Successor(n1) { self(n) }
    }
};
";

#[test]
fn a_function_with_no_measure_is_refused_at_its_call() {
    let out = run(A_FUNCTION_WITH_NO_MEASURE);
    assert_eq!(out.codes(), vec!["LUS5005"], "{:#?}", out.shown());
    let diag = &out.diagnostics[0];
    assert!(
        diag.message.contains("no parameter of this function"),
        "{diag:#?}"
    );
    let call = A_FUNCTION_WITH_NO_MEASURE.find("self(n)").unwrap_or(0);
    assert_eq!(diag.loc.span.start as usize, call, "{diag:#?}");
}

// ---- `unbounded` ------------------------------------------------------------

/// An `unbounded` loop has no fuel and never unfolds (`lang.md` 2.14).
const UNBOUNDED: &str = "\
public walk = function (n: u64) -> u64 {
    loop (n) unbounded { self(n) }
};
";

#[test]
fn an_unbounded_loop_has_no_fuel_and_is_opaque() {
    let out = run(UNBOUNDED);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("unbounded"), "{body}");
    assert!(!body.contains("wf_nat"), "{body}");
}

// ---- nested loops -------------------------------------------------------------

/// An inner loop that is the last statement of the outer body may jump to the
/// outer loop from its own tail positions (`lang.md` 2.14): both loops get the
/// measure of their test, and the jump owes the decrease of the outer one.
const NESTED: &str = "\
public first_zero = function (n: u64, m: u64) -> u64 {
    found: u64 = loop rows (i: u64 = 0) {
        .Yes(proof = more_rows) = i < n else { .No { n } };
        loop (j: u64 = 0) {
            .Yes(proof = more_cols) = j < m else { .No { rows(i = i + 1) } };
            match j == i {
                .Yes { i }
                .No { self(j = j + 1) }
            }
        }
    };
    found
};
";

#[test]
fn an_inner_loop_in_tail_position_jumps_to_the_outer_one() {
    let out = run(NESTED);
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(passes(NESTED), Vec::<String>::new());
    let goals = out.goals();
    assert!(
        goals.contains(&"sub(n, sum) < sub(n, i)".to_string()),
        "{goals:?}"
    );
    assert!(
        goals.contains(&"sub(m, sum) < sub(m, j)".to_string()),
        "{goals:?}"
    );
}

/// An inner loop bound to a name is not in tail position, so a call of the
/// outer label from inside it is no jump (`lang.md` 2.14).
const NESTED_AND_BOUND: &str = "\
public bad = function (n: u64) -> u64 {
    loop outer (n) unbounded {
        m: u64 = loop (m: u64 = n) unbounded {
            outer(n = m)
        };
        m
    }
};
";

#[test]
fn a_call_of_the_outer_label_from_a_bound_inner_loop_is_refused() {
    let out = run(NESTED_AND_BOUND);
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(passes(NESTED_AND_BOUND), vec!["LUS5002"]);
}

// ---- the state --------------------------------------------------------------

/// A state variable with no `= e` whose record a rebind opened before the
/// loop (`lang.md` 2.10 and 2.14).
const A_REBOUND_RECORD_AS_A_FIRST_VALUE: &str = "\
public Counter = type { public Counter(seen: u64, left: u64) };

public walk = function (start: u64, c: Counter) -> u64 {
    mutable c.seen = start;
    loop (c) unbounded { c.seen }
};
";

#[test]
fn a_state_variable_with_no_value_reads_the_record_a_rebind_opened() {
    let out = run(A_REBOUND_RECORD_AS_A_FIRST_VALUE);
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
const A_WRITTEN_FUEL: &str = "\
public count_up = function (count: u64) -> u64 {
    loop (i: u64 = 0, fuel = wf_nat(n = sub(count, i))) {
        .Yes(proof = more) = i < count else { .No { i } };
        self(i = i + 1, fuel = fuel.below(_))
    }
};
";

#[test]
fn a_written_fuel_follows_the_state_before_it() {
    let out = run(A_WRITTEN_FUEL);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "count_up");
    assert!(
        body.contains("Acc(Natural, NaturalLess, sub(natural(Bits64, count), natural(Bits64, i"),
        "{body}"
    );
}

// ---- where the result type comes from ---------------------------------------

/// The type of the loop comes from the place it stands in.
const FROM_THE_PLACE: &str = "\
public walk = function (n: u64) -> u64 {
    loop (k: u64 = n) unbounded { k }
};
";

#[test]
fn a_loop_takes_the_type_its_place_asks_for() {
    let out = run(FROM_THE_PLACE);
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(
        body_of(&out, "walk").contains("-> u64 unbounded"),
        "{}",
        out.dump
    );
}

/// A loop with an exit and no `-> R`, whose value is bound: the type comes
/// from the exit.
const INFERRED: &str = "\
public walk = function (n: u64) -> u64 {
    found = loop (k = n) unbounded { k };
    found
};
";

#[test]
fn a_loop_with_an_exit_and_no_result_type_is_inferred() {
    let out = run(INFERRED);
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// A loop with no exit and nothing to take its type from (`lang.md` 2.14).
const NO_EXIT_AND_NO_TYPE: &str = "\
public walk = function (n: u64) -> u64 {
    found = loop (k: u64 = n) unbounded { self(k) };
    n
};
";

#[test]
fn a_loop_with_no_exit_and_no_type_cannot_be_inferred() {
    let out = run(NO_EXIT_AND_NO_TYPE);
    assert_eq!(out.codes(), vec!["LUS2002"], "{:#?}", out.shown());
}

/// An invariant is a state of class `ghost` with no start value: found at the
/// entry and at every `self`, by unification and by 3.1 (`lang.md` 2.14).
const INVARIANT: &str = "\
public fill = function (m: Natural) -> Natural {
    loop (k: Natural = m, j: Natural = .Zero, invariant_holds: k + j == m) {
        match k {
            .Zero { j }
            .Successor(rest) { self(k = rest, j = .Successor(j)) }
        }
    }
};
";

#[test]
fn an_invariant_is_found_at_the_entry_and_at_each_self() {
    let out = run(INVARIANT);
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
    let out = elab_lib::main(
        "\
public walk = function (n: Natural, m: Natural) -> Natural {
    match n {
        .zero { m }
        .successor(k) { self(m, k) }
    }
};
",
    );
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    assert!(!out.dump.contains("wf_nat"), "{}", out.dump);
}

// ---- start values -------------------------------------------------------------

/// A start value sees the states before it, and a state with no `= e`
/// starts from the variable of its name outside (`lang.md` 2.14).
const STARTS: &str = "\
public walk = function (n: u64, other: u64) -> u64 {
    loop (i: u64 = n, j = i, other) unbounded {
        match i < j {
            .Yes { other }
            .No { self(i, j, other) }
        }
    }
};
";

#[test]
fn a_start_value_sees_the_states_before_it() {
    let out = run(STARTS);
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
const OWN_NAME: &str = "\
public walk = function (x: u64) -> u64 {
    loop (x: u64 = x, y: u64 = x) unbounded {
        x
    }
};
";

#[test]
fn a_state_s_own_name_in_its_start_value_is_the_outer_one() {
    let out = run(OWN_NAME);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("x'1: u64 = x;"), "{body}");
    assert!(body.contains("y: u64 = x'1;"), "{body}");
}

/// A state of class `ghost` with no start value is found at the entry and at
/// every `self` (`lang.md` 2.14).
const FOUND_STATE: &str = "\
public walk = function (count: u64, other: u64) -> u64 {
    loop (x = count, other, same: x == x) unbounded {
        match x < other {
            .Yes { x }
            .No { self(x, other) }
        }
    }
};
";

#[test]
fn a_ghost_state_with_no_start_value_is_found_at_the_entry_and_at_self() {
    let out = run(FOUND_STATE);
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// A label on a loop that nothing mentions (`lang.md` 2.14).
const LABEL_NEVER_MENTIONED: &str = "\
public walk = function (n: u64) -> u64 {
    loop go(n) unbounded { n }
};
";

#[test]
fn a_label_on_a_loop_that_nothing_mentions_is_an_error() {
    let out = run(LABEL_NEVER_MENTIONED);
    assert_eq!(out.codes(), vec!["LUS1012"], "{:#?}", out.shown());
}

// ---- recursions the review of the fuel found ----------------------------------

/// A function that calls itself by the name a forward declaration gave it
/// gets its fuel as one that calls itself by `self` (`lang.md` 2.2 and 2.8).
const THROUGH_A_FORWARD_DECLARATION: &str = "\
public count: function (n: u64) -> u64;

public count = function (n: u64) -> u64 {
    .Yes(proof = more) = 0 < n else { .No { 0 } };
    count(n = n / 2)
};

public use_it = function (n: u64) -> u64 { count(n) };
";

#[test]
fn a_recursion_through_a_forward_declaration_gets_a_fuel() {
    let out = run(THROUGH_A_FORWARD_DECLARATION);
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(passes(THROUGH_A_FORWARD_DECLARATION), Vec::<String>::new());
    let body = body_of(&out, "count");
    assert!(body.contains("wf_nat("), "{body}");
    assert!(body.contains("below("), "{body}");
}

/// A `loop` that never ends in the default of a parameter, and one in the
/// type of an `external`: each owes its end (`lang.md` 2.8).
const IN_A_DEFAULT: &str = "\
public f = function (x: u64, k: Natural = loop (n: Natural = .Successor(.Zero)) { self(n = n) }) -> u64 { x };
";

const IN_AN_EXTERN: &str = "\
public zero: Natural = .Zero;
external g: function (x: u64, p: Equal(zero, loop (i: u64 = 0) { self(i) })) -> u64;
";

#[test]
fn a_loop_that_never_ends_in_a_default_or_a_declared_type_is_refused() {
    for text in [IN_A_DEFAULT, IN_AN_EXTERN] {
        let out = run(text);
        assert_eq!(out.codes(), vec!["LUS5005"], "{:#?}", out.shown());
        let at = text.find("loop").unwrap_or(0);
        assert_eq!(out.diagnostics[0].loc.span.start as usize, at);
    }
}

/// The same loop with a measure, in a default: it gets its fuel, and a caller
/// that leaves the argument out is checked with it.
const A_MEASURE_IN_A_DEFAULT: &str = "\
public f = function (x: u64, k: Natural = loop (n: Natural = .Successor(.Successor(.Zero))) {
    match n {
        .Zero { n }
        .Successor(m) { self(n = half(n)) }
    }
}) -> u64 { x };

public use_f = function (x: u64) -> u64 { f(x) };
";

#[test]
fn a_loop_with_a_measure_in_a_default_gets_its_fuel() {
    let out = run(A_MEASURE_IN_A_DEFAULT);
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(passes(A_MEASURE_IN_A_DEFAULT), Vec::<String>::new());
    assert_eq!(out.goals(), vec!["half(Successor(m)) < Successor(m)"]);
}

/// A loop that never ends, in the type of a proof the body gives: the
/// comparison of `.Reflexivity` with that type would unfold it for ever. It is the
/// loop's end that is owed (`lang.md` 2.14).
const FORCED_IN_THE_BODY: &str = "\
zero: u64 = 0;

public f = function (x: u64) -> u64 {
    p: zero == loop (i: u64 = x) { self(i) } = .Reflexivity;
    x
};
";

#[test]
fn a_loop_that_never_ends_forced_by_the_body_is_refused_for_its_end() {
    let out = run(FORCED_IN_THE_BODY);
    assert_eq!(out.codes(), vec!["LUS5005"], "{:#?}", out.shown());
}

/// A function whose measure the checker found computes at closed
/// arguments: its fuel starts from `every_natural_is_accessible`, and `every_natural_below_is_accessible` of the prelude
/// gives the `Accessible` of each next turn by taking the number apart, never the
/// proof a hole gave (`lang.md` 2.14).
const AN_INFERRED_MEASURE_COMPUTES: &str = "\
bits = function (n: Natural) -> Natural {
    match n {
        .Zero { 0 }
        .Successor(m) { .Successor(self(half(m))) }
    }
};

two: bits(5) == 2 = .Reflexivity;

count = function (from: u64) -> u64 {
    loop (i: u64 = from, k: u64 = 0) {
        .Yes = i < 5 else { .No { k } };
        self(i = i + 1, k = xor(a = k, b = 1).result)
    }
};

one: count(from = 0) == 1 = .Reflexivity;
";

#[test]
fn a_recursion_with_an_inferred_measure_computes_at_closed_arguments() {
    let out = run(AN_INFERRED_MEASURE_COMPUTES);
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// A definition refused with LUS5005 keeps its declared type and no body, so
/// a later proof that needs it to reduce reports its own mistake
/// (`lang.md` 2.8 and section 8).
const MENTIONS_ONE_THAT_FAILED: &str = "\
bad = function (x: u64) -> u64 { loop (i: u64 = x) { self(i) } };

p: bad(x = 3) == 3 = .Reflexivity;
";

/// A write in the body to a local from outside with no address, whole or a
/// field of it, is a rebinding that the next turn would not see
/// (`lang.md` 2.14 "Writes"): LUS4023, which says to carry it as a state.
const REBOUND_IN_THE_BODY: &str = "\
public last = function (x: u64) -> u64 {
    y = x;
    loop (i: u64 = 0) {
        .Yes = i < 3 else { .No { y } };
        mutable y = i;
        self(i = i + 1)
    }
};

public Pair = type { public Pair(left: u64, right: u64) };

public field = function (x: u64) -> u64 {
    p = Pair.Pair(left = x, right = x);
    loop (i: u64 = 0) {
        .Yes = i < 3 else { .No { p.left } };
        mutable p.left = i;
        self(i = i + 1)
    }
};
";

#[test]
fn a_local_from_outside_rebound_in_the_body_is_refused() {
    let out = run(REBOUND_IN_THE_BODY);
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
const A_CELL_WRITTEN_WITH_NO_STATE: &str = "\
public last = function (a: u64) -> u64 {
    x: u64 = a;
    at = x.pointer;
    loop (i: u64 = 0) {
        .Yes = i < 3 else { .No { i } };
        mutable x = i;
        self(i = i + 1)
    }
};
";

#[test]
fn a_cell_written_in_the_body_with_no_state_for_its_access_is_refused() {
    let out = run(A_CELL_WRITTEN_WITH_NO_STATE);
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
const A_CELL_WRITTEN_WITH_ITS_ACCESS_AS_A_STATE: &str = "\
(Access) = std.memory;

public last = function (a: u64) -> (by_name: u64, by_address: u64) {
    x: u64 = a;
    at = x.pointer;
    done: (held: ghost u64, access: Access(x.pointer, held)) = loop (
        i: u64 = 0,
        held: ghost u64 = a,
        access: Access(x.pointer, held),
    ) {
        .Yes = i < 3 else { .No { } };
        mutable x = i;
        self(i = i + 1)
    };
    by_address = at.dereference;
    (by_name = x, by_address)
};
";

#[test]
fn a_cell_written_in_the_body_with_its_access_as_a_state_is_written() {
    let out = run(A_CELL_WRITTEN_WITH_ITS_ACCESS_AS_A_STATE);
    assert!(out.is_clean(), "{:#?}", out.shown());
    // The body writes the cell, and carries no hidden copy of the local.
    let body = body_of(&out, "last");
    assert!(body.contains("write(u64, x"), "{body}");
}

/// An address from outside written whole in the body is a rebinding, as
/// any other local is: a write through it would be a path from it.
const AN_ADDRESS_REBOUND_IN_THE_BODY: &str = "\
(Pointer) = std.memory;

public last = function (a: u64, r: Pointer(u64), s: Pointer(u64)) -> u64 {
    t = r;
    loop (i: u64 = and(a, b = 1).result) {
        .Yes = i < 2 else { .No { i } };
        mutable t = s;
        self(i = i + 1)
    }
};
";

#[test]
fn an_address_from_outside_rebound_in_the_body_is_refused() {
    let out = run(AN_ADDRESS_REBOUND_IN_THE_BODY);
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
const A_CAPTURED_TOKEN_USED_BY_ITS_NAME: &str = "\
public Mark = tracked type { Mark };

pass = tracked function (mark: Mark) -> (mark: Mark) { (mark) };

public f = function (a: u64, mark: Mark) -> (got: u64, mark: Mark) {
    got: u64 = loop (i: u64 = and(a, b = 1).result) {
        .Yes = i < 3 else { .No { i } };
        pass(mark = mark);
        self(i = i + 1)
    };
    (got)
};
";

#[test]
fn a_captured_token_used_by_its_name_is_the_one_the_loop_holds() {
    let out = run(A_CAPTURED_TOKEN_USED_BY_ITS_NAME);
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// The same value carried as a state is what the next turn sees.
const CARRIED_AS_A_STATE: &str = "\
public last = function (x: u64) -> u64 {
    loop (i: u64 = 0, y: u64 = x) {
        .Yes = i < 3 else { .No { y } };
        self(i = i + 1, y = i)
    }
};
";

#[test]
fn a_value_that_changes_from_turn_to_turn_is_a_state() {
    let out = run(CARRIED_AS_A_STATE);
    assert!(out.is_clean(), "{:#?}", out.shown());
}

#[test]
fn a_definition_that_cannot_be_proved_to_end_is_never_unfolded() {
    let out = run(MENTIONS_ONE_THAT_FAILED);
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
const LOOPS_THAT_ARE_ACTIONS: &str = "\
Pend = tracked type { Mk };

public carries = function (x: u64) -> u64 {
    b = Pend.Mk;
    done: (n: u64, b: Pend) = loop (i: u64 = 0, b: Pend) {
        .Yes = i < 2 else { .No { (n = i, b = b) } };
        self(i = i + 1, b = b)
    };
    .Mk = done.b;
    done.n
};

public gives = function (x: u64) -> u64 {
    done: (n: u64, b: Pend) = loop (i: u64 = 0) {
        .Yes = i < 2 else { .No { (n = i, b = Pend.Mk) } };
        self(i = i + 1)
    };
    .Mk = done.b;
    done.n
};
";

/// The binding of such a loop has no definition: its name is a new value,
/// so the equation the `match` on `done.b` records speaks of `done` and not
/// of the loop, which stands in code only.
#[test]
fn a_loop_that_is_an_action_by_its_type_is_bound_as_a_new_value() {
    let out = run(LOOPS_THAT_ARE_ACTIONS);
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
