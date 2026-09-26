//! `loop` and `decreases` (`lang.md` 2.14 and 2.8), over the real library, so
//! that `Acc`, `acc`, `wf_nat`, `wf_lex`, `Lex` and `Lt` are the ones the
//! prelude defines.
//!
//! Each test writes one file beside `std/` and reads the core term the
//! run made, the errors it reported, and the proof holes it left open.

mod elab_lib;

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

    /// The hypotheses of one open hole, in the order they were bound.
    fn hypotheses(&self, at: usize) -> Vec<String> {
        match self.open_holes.get(at) {
            Some(hole) => hole.hypotheses.clone(),
            None => Vec::new(),
        }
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
        let mut elaboration = top::elaborate(&session);
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        // The file stands under the root `std`, which names its module.
        let dump = match session.module_by_name("std.one_loop_of_a_test") {
            Some(module) => dump::print_module(&mut elaboration, module),
            None => String::new(),
        };
        let open_holes = holes::reported(elaboration.ctx_mut());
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

// ---- one measure ------------------------------------------------------------

/// A `loop` over `Nat` state that exits at `zero` and goes around at
/// `succ(k)`: the translation at the end of `lang.md` 2.14, with the call of
/// the name owing that the measure went down.
const ONE_MEASURE: &str = "\
pub walk = function (* n: Nat) -> Nat {
    loop go(k = n) -> Nat decreases k {
        match k {
            zero => zero,
            succ(j) => go(j),
        };
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_loop_is_a_fix_applied_to_the_first_values_and_the_first_fuel() {
    let out = run(ONE_MEASURE);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("loop go("), "{body}");
    // `App(Fix, [first, wf_nat(first)])`.
    assert!(body.contains("})(n, wf_nat(n))"), "{body}");
    // The body is opened with `acc(below) = fuel;`, a `match` on the fuel.
    assert!(body.contains("match _ as"), "{body}");
    assert!(body.contains("acc(below)"), "{body}");
    // The call gives the state and the fuel of the next turn.
    assert!(body.contains("go(j, below("), "{body}");
}

#[test]
#[ignore = "waits for the ending check"]
fn a_call_with_no_proof_owes_that_the_measure_went_down() {
    let out = run(ONE_MEASURE);
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(out.goals().len(), 1, "{:?}", out.goals());
    // `j` is the measure of the next turn and `k` is the one of this turn.
    // The branch says `k` is `succ(j)`, and a goal is shown as it was
    // decided, under what the branch refines (`lang.md` 2.6).
    assert_eq!(out.goals(), vec!["Lt(j, succ(j))"]);
    assert_eq!(out.hypotheses(0), Vec::<String>::new());
}

/// The same call with the proof passed by name (`lang.md` 2.14). `le_refl`
/// proves `Le(succ(j), succ(j))`, which is `Lt(j, succ(j))`.
const PROOF_BY_NAME: &str = "\
pub walk = function (* n: Nat) -> Nat {
    loop go(k = n) -> Nat decreases k {
        match k {
            zero => zero,
            succ(j) => go(j, decreases: le_refl),
        };
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_call_that_gives_the_proof_by_name_owes_nothing() {
    let out = run(PROOF_BY_NAME);
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(out.goals(), Vec::<String>::new());
}

// ---- the state --------------------------------------------------------------

/// A state variable with no `= e` whose record a rebind opened before the
/// loop (`lang.md` 2.10 and 2.14).
const A_REBOUND_RECORD_AS_A_FIRST_VALUE: &str = "\
pub Counter = type Counter { pub counter(* seen: Nat, * left: Nat); };

pub walk = function (* start: Nat, * c: Counter) -> Nat {
    c.seen = start;
    loop go(c) -> Nat unbounded { c.seen; };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_state_variable_with_no_value_reads_the_record_a_rebind_opened() {
    let out = run(A_REBOUND_RECORD_AS_A_FIRST_VALUE);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    // The name outside the loop is no variable any more: it is the fields as
    // they are now, put together again. The rebind binds no name of the
    // source, so the field it replaced is the nameless local it made.
    assert!(body.contains("counter(_, c.left)"), "{body}");
}

// ---- where the result type comes from ---------------------------------------

/// The type of the loop comes from the place it stands in, with no `-> R`.
const FROM_THE_PLACE: &str = "\
pub walk = function (* n: Nat) -> Nat {
    loop go(k = n) decreases k { k; };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_loop_takes_the_type_its_place_asks_for() {
    let out = run(FROM_THE_PLACE);
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(body_of(&out, "walk").contains("loop go("), "{}", out.dump);
}

/// A loop with an exit and no `-> R`, whose value is bound: the type comes
/// from the exit.
const INFERRED: &str = "\
pub walk = function (n: u64) -> u64 {
    found = loop (k = n) unbounded { k };
    found
};
";

#[test]
fn a_loop_with_an_exit_and_no_result_type_is_inferred() {
    let out = run(INFERRED);
    assert!(out.is_clean(), "{:#?}", out.shown());
}

/// A loop with no exit, no `-> R`, and nothing to take its type from
/// (`lang.md` 2.14).
const NO_EXIT_AND_NO_TYPE: &str = "\
pub walk = function (* n: Nat) -> Nat {
    found = loop go(k = n) unbounded { go(k); };
    n;
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_loop_with_no_exit_and_no_type_cannot_be_inferred() {
    let out = run(NO_EXIT_AND_NO_TYPE);
    assert_eq!(out.codes(), vec!["LUS2002"], "{:#?}", out.shown());
}

// ---- two measures -----------------------------------------------------------

/// `decreases (a, b)`: the fuel is over `Lex` and starts as `wf_lex`
/// (`lang.md` 2.8).
const TWO_MEASURES: &str = "\
pub walk = function (* n: Nat, * m: Nat) -> Nat {
    loop go(a = n, b = m) -> Nat decreases (a, b) {
        match b {
            zero => a,
            succ(j) => go(a, j),
        };
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_pair_of_measures_is_a_fuel_over_lex_that_starts_as_wf_lex() {
    let out = run(TWO_MEASURES);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("Acc(tuple ("), "{body}");
    assert!(body.contains("Lex(Nat, Nat"), "{body}");
    assert!(body.contains("wf_lex(Nat, Nat"), "{body}");
    // The branch says `b` is `succ(j)`.
    assert_eq!(
        out.goals(),
        vec!["Lex(Nat, Nat, Lt, Lt, (a, j), (a, succ(j)))"]
    );
}

// ---- `unbounded` ------------------------------------------------------------

/// An `unbounded` loop has no fuel and never unfolds (`lang.md` 2.14).
const UNBOUNDED: &str = "\
pub walk = function (* n: Nat) -> Nat {
    loop go(k = n) -> Nat unbounded { go(k); };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn an_unbounded_loop_has_no_fuel_and_is_opaque() {
    let out = run(UNBOUNDED);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("unbounded"), "{body}");
    assert!(body.contains("})(n)"), "{body}");
    assert!(!body.contains("wf_nat"), "{body}");
    assert!(!body.contains("acc("), "{body}");
}

// ---- a `function` with `decreases` -----------------------------------------

/// `function walk(n: Nat) -> Nat decreases n` at the top level: the declared
/// function is a `Lam` over a call of the inner `Fix` (`lang.md` 2.8).
const TOP_LEVEL_FUNCTION: &str = "\
pub walk = function walk(* n: Nat) -> Nat decreases n {
    match n {
        zero => zero,
        succ(j) => walk(j),
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_function_with_decreases_is_a_lambda_over_its_fix() {
    let out = run(TOP_LEVEL_FUNCTION);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.starts_with("function (* n: Nat) {"), "{body}");
    assert!(body.contains("function walk("), "{body}");
    assert!(body.contains("})(n, wf_nat(n))"), "{body}");
    assert!(body.contains("walk(j, below("), "{body}");
    assert_eq!(out.goals().len(), 1, "{:?}", out.goals());
}

/// The same inside a definition, where the function is a local value.
const LOCAL_FUNCTION: &str = "\
pub outer = function (* n: Nat) -> Nat {
    walk = function walk(* k: Nat) -> Nat decreases k {
        match k {
            zero => zero,
            succ(j) => walk(j),
        };
    };
    walk(n);
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_local_function_with_decreases_is_built_the_same_way() {
    let out = run(LOCAL_FUNCTION);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "outer");
    assert!(body.contains("function walk("), "{body}");
    assert!(body.contains("wf_nat(k)"), "{body}");
    assert_eq!(out.goals().len(), 1, "{:?}", out.goals());
}

/// A `decreases` with no self name: the measure is pointless and no error.
const NO_SELF_NAME: &str = "\
pub walk = function (* n: Nat) -> Nat decreases n { n; };
";

#[test]
#[ignore = "waits for the ending check"]
fn a_decreases_with_no_self_name_is_no_error() {
    let out = run(NO_SELF_NAME);
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(body_of(&out, "walk").contains("wf_nat(n)"), "{}", out.dump);
}

// ---- what a loop refuses ----------------------------------------------------

/// `decreases _` asks the checker for the measure (`lang.md` 2.14), and the
/// one candidate, the `Nat` state `k`, stays where it is at the call.
const INFERRED_MEASURE: &str = "\
pub walk = function (* n: Nat) -> Nat {
    loop go(k = n) -> Nat decreases _ { go(k); };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_measure_the_checker_cannot_find_is_reported() {
    let out = run(INFERRED_MEASURE);
    assert_eq!(out.codes(), vec!["LUS3004"], "{:#?}", out.shown());
}

/// An `unbounded` loop owes no decrease, so it takes no `decreases:`.
const DECREASES_ON_UNBOUNDED: &str = "\
pub walk = function (* n: Nat) -> Nat {
    loop go(k = n) -> Nat unbounded { go(k, decreases: le_refl); };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn an_unbounded_loop_takes_no_proof_of_a_decrease() {
    let out = run(DECREASES_ON_UNBOUNDED);
    assert_eq!(out.codes(), vec!["LUS2009"], "{:#?}", out.shown());
}

/// A call of a loop knows `decreases` and no other name.
const ANOTHER_NAME: &str = "\
pub walk = function (* n: Nat) -> Nat {
    loop go(k = n) -> Nat decreases k { go(k, other: n); };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_call_of_a_loop_knows_no_other_name() {
    let out = run(ANOTHER_NAME);
    assert_eq!(out.codes(), vec!["LUS2009"], "{:#?}", out.shown());
}

/// A call that gives the wrong number of state values.
const WRONG_COUNT: &str = "\
pub walk = function (* n: Nat) -> Nat {
    loop go(k = n, other = n) -> Nat decreases k { go(k); };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_call_of_a_loop_gives_every_state_variable() {
    let out = run(WRONG_COUNT);
    assert_eq!(out.codes(), vec!["LUS2008"], "{:#?}", out.shown());
}

/// A state value whose type is not the type of its state variable.
const WRONG_TYPE: &str = "\
pub walk = function (* n: Nat, items: List(Nat)) -> Nat {
    loop go(k = n) -> Nat decreases k { go(items); };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn an_argument_of_the_wrong_type_is_a_mismatch() {
    let out = run(WRONG_TYPE);
    assert_eq!(out.codes(), vec!["LUS2001"], "{:#?}", out.shown());
}

/// The measure of a `decreases` is a `Nat` (`lang.md` 2.8).
const MEASURE_IS_NO_NAT: &str = "\
pub walk = function (* n: Nat, items: List(Nat)) -> Nat {
    loop go(k = n, rest = items) -> Nat decreases rest { k; };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_measure_that_is_no_nat_is_a_mismatch() {
    let out = run(MEASURE_IS_NO_NAT);
    assert_eq!(out.codes(), vec!["LUS2001"], "{:#?}", out.shown());
}

// ---- the shapes the library writes ------------------------------------------

/// A walk over a list whose measure is the length of what is left, which is
/// how the library writes a loop over a structure (`lang.md` 2.14).
const OVER_A_LIST: &str = "\
pub walk = function (items: List(Nat), * n: Nat) -> Nat {
    loop drain(rest = items, seen = n) -> Nat decreases length(rest) {
        match rest {
            nil => seen,
            cons(head, tail) => drain(tail, seen),
        };
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_measure_may_be_a_call_on_the_state() {
    let out = run(OVER_A_LIST);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("wf_nat(length(Nat, items))"), "{body}");
    // The branch says `rest` is `cons(head, tail)`.
    assert_eq!(
        out.goals(),
        vec!["Lt(length(tail), length(cons(head, tail)))"]
    );
}

/// Three measures nest: `(a, (b, c))` (`lang.md` 2.8).
const NESTED_MEASURES: &str = "\
pub walk = function (* n: Nat, * m: Nat, * o: Nat) -> Nat {
    loop go(a = n, b = m, c = o) -> Nat decreases (a, (b, c)) {
        match c {
            zero => a,
            succ(j) => go(a, b, j),
        };
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn measures_nest_in_pairs() {
    let out = run(NESTED_MEASURES);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    // The second part of the pair is a pair itself, so its order and its
    // accessibility are the `Lex` and the `wf_lex` of the two inside it.
    assert!(body.contains("wf_lex(Nat, tuple ("), "{body}");
    assert!(body.contains("function (pair"), "{body}");
    let goal = out.goals().first().cloned().unwrap_or_default();
    assert_eq!(
        goal,
        "Lex(Nat, tuple (* first: Nat, * second: Nat), Lt, function (small: tuple (* first: Nat, * second: Nat), big: tuple (* first: Nat, * second: Nat)) { Lex(Nat, Nat, Lt, Lt, small, big); }, (a, (b, j)), (a, (b, succ(j))))"
    );
}

/// A measure is no call, so a tuple of measures takes no name in front of a
/// colon, and it holds two measures.
const NAMED_MEASURE: &str = "\
pub walk = function (* n: Nat, * m: Nat) -> Nat {
    loop go(a = n, b = m) -> Nat decreases (a, second: b) { a; };
};
";

/// More than two measures nest, so a tuple of three is none.
const THREE_MEASURES: &str = "\
pub walk = function (* n: Nat, * m: Nat, * o: Nat) -> Nat {
    loop go(a = n, b = m, c = o) -> Nat decreases (a, b, c) { a; };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_tuple_of_measures_is_a_pair_and_takes_no_name() {
    let named = run(NAMED_MEASURE);
    assert_eq!(named.codes(), vec!["LUS2009"], "{:#?}", named.shown());
    let three = run(THREE_MEASURES);
    assert_eq!(three.codes(), vec!["LUS2008"], "{:#?}", three.shown());
}

// ---- what a hole of a proposition is ----------------------------------------

/// A `_` whose type is a proposition is a proof, and a proof is erased
/// wherever it is written (`lang.md` section 3): as the first value of a
/// state variable, as an argument of a call of the loop, and as a binding of
/// a block outside any loop.
const HOLES_THAT_ARE_PROOFS: &str = "\
pub walk = function (* n: Nat) -> Nat {
    fact: Le(n, n) = _;
    loop go(k = n, ok: Le(k, n) = _) -> Nat decreases k {
        match k {
            zero => zero,
            succ(j) => go(j, _),
        };
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_hole_of_a_proposition_stays_open_wherever_it_is_written() {
    let out = run(HOLES_THAT_ARE_PROOFS);
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(
        out.goals(),
        vec!["Le(n, n)", "Le(n, n)", "Le(j, n)", "Lt(j, succ(j))"]
    );
    // The call owes the decrease under everything in scope: the binding of
    // the block outside the loop and what the state says (`lang.md` 3.1).
    // A hypothesis is shown as the decision read it, so `k` is what the
    // branch says it is (`lang.md` 2.6).
    assert_eq!(
        out.hypotheses(3),
        vec!["fact: Le(n, n)", "ok: Le(succ(j), n)"]
    );
}

/// A `_` that is no proof still has to be solved: nothing fixes this state
/// value, so it is LUS2002 (`lang.md` 2.3).
const A_HOLE_THAT_IS_NO_PROOF: &str = "\
pub walk = function (* n: Nat) -> Nat {
    loop go(k = n) -> Nat decreases k {
        match k {
            zero => zero,
            succ(j) => go(_),
        };
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_hole_that_is_no_proof_is_not_left_open() {
    let out = run(A_HOLE_THAT_IS_NO_PROOF);
    assert_eq!(out.codes(), vec!["LUS2002"], "{:#?}", out.shown());
}

// ---- a call that gives implicit binders -------------------------------------

/// A `function` with `decreases` may have implicit binders, and its self call
/// gives the explicit ones by position (`lang.md` 2.3).
const IMPLICIT_BINDERS: &str = "\
pub walk = function walk(n: Nat, k: Nat, e: Eq(Nat, n, n)) -> Nat decreases k {
    match k {
        zero => n,
        succ(j) => walk(j, e),
    };
};
";

/// The same call, with the implicit binder passed by name.
const IMPLICIT_BY_NAME: &str = "\
pub walk = function walk(n: Nat, k: Nat, e: Eq(Nat, n, n)) -> Nat decreases k {
    match k {
        zero => n,
        succ(j) => walk(j, e, n: n),
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_self_call_counts_the_binders_a_caller_writes() {
    let positional = run(IMPLICIT_BINDERS);
    assert!(positional.is_clean(), "{:#?}", positional.shown());
    assert_eq!(positional.goals(), vec!["Lt(j, succ(j))"]);
    let by_name = run(IMPLICIT_BY_NAME);
    assert!(by_name.is_clean(), "{:#?}", by_name.shown());
    assert_eq!(by_name.goals(), vec!["Lt(j, succ(j))"]);
}

// ---- what the scope around the `Fix` holds ----------------------------------

/// A measure that speaks of a binder of an enclosing scope: the `Fix` of a
/// `function` stands under the binders of the declared function, so the
/// measure has to be read again there and not shifted onto them.
const A_MEASURE_THAT_CAPTURES: &str = "\
pub outer = function (* m: Nat) -> Nat {
    walk = function walk(* k: Nat) -> Nat decreases add(k, m) {
        match k { zero => zero, succ(j) => walk(j), };
    };
    walk(m);
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_measure_may_speak_of_a_binder_of_an_enclosing_scope() {
    let out = run(A_MEASURE_THAT_CAPTURES);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "outer");
    assert!(body.contains("walk(j, below(add(j, m), _))"), "{body}");
    assert!(body.contains("(k, wf_nat(add(k, m)))"), "{body}");
    assert_eq!(out.goals(), vec!["Lt(add(j, m), add(succ(j), m))"]);
}

/// The same for a state type of a `loop` written inside a local function.
const A_LOOP_INSIDE_A_LOCAL_FUNCTION: &str = "\
pub outer = function (* n: Nat) -> Nat {
    inner = function inner(* k: Nat) -> Nat {
        loop go(x = k, same: Eq(Nat, x, x) = refl) -> Nat decreases add(x, k) {
            match x {
                zero => k,
                succ(j) => go(j, refl),
            };
        };
    };
    inner(n);
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_loop_inside_a_local_function_reads_its_scope() {
    let out = run(A_LOOP_INSIDE_A_LOCAL_FUNCTION);
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(out.goals(), vec!["Lt(add(j, k), add(succ(j), k))"]);
}

// ---- the library ------------------------------------------------------------

/// Every diagnostic of a run over files of the real library.
fn library(inputs: &[&str]) -> Vec<String> {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let inputs: Vec<String> = inputs
            .iter()
            .map(|name| format!("{library}/{name}"))
            .collect();
        let mut session = load(&DiskFiles, &[("std".to_string(), library)], &inputs);
        collect(&mut session);
        let mut found: Vec<Diagnostic> = session.diagnostics().to_vec();
        let run = top::elaborate(&session);
        found.extend(run.diagnostics().iter().cloned());
        found
            .iter()
            .map(|diag| format!("{} {}", diag.code, diag.message))
            .collect()
    })
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn the_unbounded_loop_of_the_library_elaborates() {
    assert_eq!(library(&["effects.lus"]), Vec::<String>::new());
}

#[test]
#[ignore = "waits for the ending check"]
fn the_loop_of_the_library_over_a_structure_elaborates() {
    // `free` walks a `Stack` with the length of what is left as its measure.
    // The paths on the pointer and on the permission check (`lang.md` 2.10),
    // and the chain that comes back, at the address that was read, is cast to
    // the address it is declared at (`lang.md` 3.4).
    assert_eq!(library(&["chain.lus"]), Vec::<String>::new());
}

// ---- a prelude that lacks what a `decreases` needs ---------------------------

#[test]
#[ignore = "waits for the ending check"]
fn a_decreases_names_what_the_prelude_does_not_define() {
    // The prelude of this run states `Nat` and nothing of `lang.md` 2.8, so
    // the measure has no order to go down in.
    let out = elab_lib::main(
        "\
pub walk = function (* n: Nat) -> Nat {
    loop go(k = n) -> Nat decreases k { k; };
};
",
    );
    assert_eq!(out.codes(), vec!["LUS1004"], "{:?}", out.messages());
    assert_eq!(out.field("name"), vec!["Lt"]);
}

/// A loop with no state and no fuel is the `Fix` itself: a call with no
/// argument is no call.
const NO_STATE: &str = "\
pub walk = function (* n: Nat) -> Nat {
    loop go() -> Nat unbounded { go(); };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn a_loop_with_no_state_and_no_fuel_is_the_fix_itself() {
    let out = run(NO_STATE);
    assert!(out.is_clean(), "{:#?}", out.shown());
    let body = body_of(&out, "walk");
    assert!(body.contains("loop go() -> Nat unbounded"), "{body}");
    assert!(!body.contains("})()"), "{body}");
}

// ---- a state variable that holds a proof of every value ----------------------

/// A state variable whose type is a function type to a proposition is one
/// proof for every value of its parameters, so it is erased like any other
/// proof (`lang.md` section 3) and its argument at a call of the loop stands
/// in an erased position, where an operator has no statement to stand in
/// front of (`lang.md` 2.12).
const A_PROOF_OF_EVERY_VALUE: &str = "\
pub walk = function (* n: Nat, * w: u64) -> Nat {
    loop go(k = n, fits: function (m: Nat) -> Le(k, add(k, m)) = _) -> Nat decreases k {
        match k {
            zero => zero,
            succ(j) => go(j, w + w),
        };
    };
};
";

#[test]
#[ignore = "waits for the ending check"]
fn an_argument_at_a_state_variable_of_a_function_type_to_a_proof_is_erased() {
    let out = run(A_PROOF_OF_EVERY_VALUE);
    assert_eq!(out.codes(), vec!["LUS2016"], "{:#?}", out.shown());
}

// ---- start values -------------------------------------------------------------

/// A start value sees the states before it, and a state with no `= e`
/// starts from the variable of its name outside (`lang.md` 2.14).
const STARTS: &str = "\
pub walk = function (n: u64, other: u64) -> u64 {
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
pub walk = function (x: u64) -> u64 {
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

/// A state of class `0` with no start value is found at the entry and at
/// every `self` (`lang.md` 2.14).
const FOUND_STATE: &str = "\
pub walk = function (count: u64, other: u64) -> u64 {
    loop (x = count, other, same: Eq(x, x)) unbounded {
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
pub walk = function (n: u64) -> u64 {
    loop go(n) unbounded { n }
};
";

#[test]
fn a_label_on_a_loop_that_nothing_mentions_is_an_error() {
    let out = run(LABEL_NEVER_MENTIONED);
    assert_eq!(out.codes(), vec!["LUS1012"], "{:#?}", out.shown());
}
