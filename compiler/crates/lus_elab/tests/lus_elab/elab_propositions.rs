//! A proposition that a call leaves out (`lang.md` 2.3), from source over
//! the real `std/` and through the kernel: an implicit binder whose type is
//! of class `ghost` and is stated of values, and that nothing else in the
//! signature mentions, is answered by a hypothesis in scope.

use lus_core::ids::GlobalId;
use lus_elab::{DiskFiles, Files, ReadError, collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

/// The path the program of a test is read at.
const MAIN: &str = "main.lus";

/// The files of the disk, and one program that is not on it.
struct WithMain {
    text: String,
}

impl Files for WithMain {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match path == MAIN {
            true => Ok(self.text.clone()),
            false => DiskFiles.read(path),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        match path == MAIN {
            true => Some(MAIN.to_string()),
            false => DiskFiles.identity(path),
        }
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        DiskFiles.list(dir)
    }
}

/// What one program left: the code and the message of each error of the checker, and what
/// the kernel refuses of the program's own definitions when there is none.
struct Out {
    codes: Vec<String>,
    kernel: Vec<String>,
}

/// Checks one program over `std/`, and then its definitions by the kernel.
fn run(text: &str) -> Out {
    let files = WithMain {
        text: text.to_string(),
    };
    let std = repo_root().join("std");
    with_big_stack(move || {
        let roots = vec![("std".to_string(), std.to_string_lossy().into_owned())];
        let inputs = vec![MAIN.to_string()];
        let mut session = load(&files, &roots, &inputs);
        collect(&mut session);
        let phase_one: Vec<String> = session
            .diagnostics()
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
        let mut run = top::elaborate(&session);
        let mut diagnostics = run.diagnostics().to_vec();
        diagnostics.extend(passes::run(&mut run));
        let codes: Vec<String> = diagnostics
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        if !codes.is_empty() {
            return Out {
                codes,
                kernel: Vec::new(),
            };
        }
        let own: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| !session.name_of(declared.module).starts_with("std"))
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        assert!(!own.is_empty(), "the program declares nothing");
        let ctx = run.ctx();
        let cx = ctx.cx();
        let is_some_value = |name| ctx.text_of(name) == lus_core::term::SOME_VALUE;
        // Each definition named `main` is the `main` of its program
        // (`lang.md` 4.2).
        let mains: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| ctx.text_of(defined.name) == "main")
            .map(|defined| defined.global)
            .collect();
        let kernel = match lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &own,
            &is_some_value,
            &mains,
        ) {
            Ok(()) => Vec::new(),
            Err(refusals) => refusals
                .iter()
                .map(|refusal| format!("{:?}", refusal.why))
                .collect(),
        };
        Out { codes, kernel }
    })
}

/// The declarations every program here starts with. `Fits` is a declared
/// fact of two numbers. `needs` asks one that nothing else in its signature
/// mentions, `count` asks a number that nothing mentions, and the result of
/// `witness` mentions the fact it asks. `Holds` is a `ghost type` over a value,
/// and `weaken` is an erased callee that takes one by position.
const DECLARED: &str = "\
external Fits: function (a: Natural, b: Natural) -> ghost Type;
external needs: function (a: Natural, b: Natural, fits: Fits(a, b), x: u64) -> u64;
external count: function (n: Natural, x: u64) -> u64;
external witness: function (a: Natural, b: Natural, fits: Fits(a, b), x: u64)
    -> (got: u64, kept: fits == fits);
Holds = ghost type (a: Natural) { Holds(b: Natural = _, fits: Fits(a, b)) };
weaken = function (a: Natural = _, holds: Holds(a)) -> Holds(a) { holds };
";

/// Checks one body under the declarations.
fn with(body: &str) -> Out {
    run(&format!("{DECLARED}{body}"))
}

fn accepted(out: &Out) {
    assert_eq!(out.codes, Vec::<String>::new());
    assert_eq!(out.kernel, Vec::<String>::new());
}

fn refused(out: &Out, code: &str, says: &str) {
    let [only] = out.codes.as_slice() else {
        panic!("one error is expected: {:?}", out.codes);
    };
    assert!(
        only.starts_with(code) && only.contains(says),
        "the error is {only}"
    );
}

/// The call fixes both numbers, and the one hypothesis of that type answers.
#[test]
fn a_hypothesis_of_the_type_answers_a_proposition_left_out() {
    accepted(&with(
        "\
main = function (a: Natural, b: Natural, h: Fits(a, b), x: u64) -> u64 {
    needs(x, a = a, b = b)
};
",
    ));
}

/// Two hypotheses of one type say the same: the innermost is taken.
#[test]
fn two_hypotheses_of_one_proposition_are_one_answer() {
    accepted(&with(
        "\
main = function (a: Natural, b: Natural, h: Fits(a, b), k: Fits(a, b), x: u64) -> u64 {
    needs(x, a = a, b = b)
};
",
    ));
    accepted(&with(
        "\
main = function (a: Natural, b: Natural, h: Fits(a, b), k: Fits(a, b), x: u64) -> u64 {
    needs(x)
};
",
    ));
}

/// The call fixes neither number: the only hypothesis that unifies fixes
/// both.
#[test]
fn the_only_hypothesis_that_unifies_fixes_what_the_call_leaves_open() {
    accepted(&with(
        "\
main = function (a: Natural, b: Natural, h: Fits(a, b), x: u64) -> u64 {
    needs(x)
};
",
    ));
}

/// Two hypotheses that state two propositions both unify: nothing is
/// chosen, and the error names them.
#[test]
fn two_propositions_that_unify_are_not_chosen_between() {
    let out = with(
        "\
main = function (a: Natural, b: Natural, c: Natural, h: Fits(a, b), k: Fits(a, c), x: u64) -> u64 {
    needs(x)
};
",
    );
    refused(
        &out,
        "LUS2002",
        "cannot infer `fits`: `k`, `h` are each a `Fits(_, _)`; write `fits = ...`",
    );
}

/// Where the call fixes the numbers, the hypothesis of another proposition
/// is no answer.
#[test]
fn a_hypothesis_of_another_proposition_does_not_answer() {
    let out = with(
        "\
main = function (a: Natural, b: Natural, h: Fits(b, a), x: u64) -> u64 {
    needs(x, a = a, b = b)
};
",
    );
    refused(&out, "LUS2002", "cannot infer `fits`; write `fits = ...`");
}

/// A number is data: which one is given says something, so none in scope
/// is taken.
#[test]
fn a_binder_of_data_is_not_searched() {
    let out = with(
        "\
main = function (m: Natural, x: u64) -> u64 {
    count(x)
};
",
    );
    refused(&out, "LUS2002", "cannot infer `n`; write `n = ...`");
}

/// The result of `witness` mentions its fact, so which proof is given
/// shows in the type of the call: the call names it.
#[test]
fn a_proposition_that_the_signature_mentions_is_not_searched() {
    let out = with(
        "\
main = function (a: Natural, b: Natural, h: Fits(a, b), x: u64) -> u64 {
    (got) = witness(x, a = a, b = b);
    got
};
",
    );
    refused(&out, "LUS2002", "cannot infer `fits`; write `fits = ...`");
    accepted(&with(
        "\
main = function (a: Natural, b: Natural, h: Fits(a, b), x: u64) -> u64 {
    (got) = witness(x, a = a, b = b, fits = h);
    got
};
",
    ));
}

/// `_` in the place of a positional binder of an erased callee asks the
/// same, for a `ghost type` over a value.
#[test]
fn a_hole_in_the_place_of_a_proposition_is_answered_the_same_way() {
    accepted(&with(
        "\
main = function (a: Natural, h: Holds(a)) -> Holds(a) {
    weaken(_)
};
",
    ));
}

/// A field of a tuple value that is a proposition is found as a binder is.
#[test]
fn a_field_left_out_of_a_tuple_value_is_answered_by_a_hypothesis() {
    accepted(&with(
        "\
main = function (a: Natural, b: Natural, h: Fits(a, b), x: u64) -> (got: u64, fits: Fits(a, b)) {
    (got = x)
};
",
    ));
}

/// An order is a goal form: section 3 decides it from the hypotheses, and
/// the search is not asked.
#[test]
fn a_goal_form_is_decided_and_not_searched() {
    accepted(&with(
        "\
external below: function (a: Natural, b: Natural, less_or_equal: a <= b, x: u64) -> u64;
main = function (a: Natural, b: Natural, c: Natural, ab: a <= b, bc: b <= c, x: u64) -> u64 {
    below(x, a = a, b = c)
};
",
    ));
}
