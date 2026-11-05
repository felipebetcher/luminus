//! The constructors of a `type` in the closure of `lang.md` 3.2, from
//! source over the real `std/` and through the kernel: they are injective
//! and disjoint, so an equation between two values of one constructor gives
//! the equation of their fields, and one between two constructors is a
//! contradiction, which proves any goal of 3.1 and of 3.2.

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

/// Checks one program.
fn with(body: &str) -> Out {
    run(body)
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

/// One hypothesis between two values of one constructor gives the equation
/// of the field.
#[test]
fn a_constructor_is_injective() {
    accepted(&with(
        "\
main = function (a: u64 = _, b: u64 = _, h: Option.Some(value = a) == Option.Some(value = b))
    -> a == b {
    _
};
",
    ));
}

/// The field of a field: the equation of two lists gives the one of their
/// tails, and that one the one of the heads under it.
#[test]
fn a_field_written_with_a_constructor_gives_its_own_fields() {
    accepted(&with(
        "\
main = function (a: u64 = _, b: u64 = _, c: u64 = _, d: u64 = _, rest: List(u64) = _, more: List(u64) = _,
                 h: List.Prepend(a, .Prepend(c, rest)) == List.Prepend(b, .Prepend(d, more)))
    -> (heads: c == d, tails: rest == more) {
    (_, _)
};
",
    ));
}

/// Two hypotheses say one value is two values of one constructor: the
/// closure makes those equal, and the fields follow.
#[test]
fn two_constructors_that_the_hypotheses_make_equal_give_their_fields() {
    accepted(&with(
        "\
main = function (x: Option(u64) = _, a: u64 = _, b: u64 = _, h: x == .Some(value = a),
                 k: x == .Some(value = b)) -> a == b {
    _
};
",
    ));
}

/// Two constructors of one value are a contradiction, and it proves a goal
/// of 3.2 and a goal of 3.1.
#[test]
fn two_different_constructors_prove_any_goal() {
    accepted(&with(
        "\
equal = function (x: Option(u64) = _, a: u64 = _, c: u64 = _, d: u64 = _, h: x == .Some(value = a),
                  k: x == .None) -> c == d {
    _
};

below = function (x: Option(u64) = _, a: u64 = _, n: Natural, h: x == .Some(value = a),
                  k: x == .None) -> n < 0 {
    _
};

direct = function (a: u64 = _, n: Natural, h: Option.Some(value = a) == Option.None) -> n < 0 {
    _
};
",
    ));
}

/// A branch that the hypotheses contradict still writes its value: `Empty`
/// is decided there, and the `match` on it has no branch.
#[test]
fn a_branch_under_a_contradiction_is_closed_by_a_match_on_empty() {
    accepted(&with(
        "\
main = function (x: Option(u64), a: u64, h: x == .Some(value = a), k: x == .None) -> u64 {
    absurd: Empty = _;
    match absurd { }
};
",
    ));
}

/// A function is not injective: equal results say nothing of the
/// arguments.
#[test]
fn a_function_call_is_not_injective() {
    let out = with(
        "\
external f: function (x: u64) -> Option(u64);
main = function (a: u64 = _, b: u64 = _, h: f(x = a) == f(x = b)) -> a == b {
    _
};
",
    );
    refused(&out, "LUS3002", "");
}

/// Two values of one constructor with other fields are no contradiction.
#[test]
fn one_constructor_is_no_contradiction() {
    let out = with(
        "\
main = function (a: u64 = _, b: u64 = _, c: u64 = _, h: Option.Some(value = a) == Option.Some(value = b))
    -> a == c {
    _
};
",
    );
    refused(&out, "LUS3002", "");
}

/// The equation of a field is a hypothesis of 3.1 that the decided term
/// holds: the kernel reads the same problem.
#[test]
fn a_field_equation_is_a_hypothesis_of_decided_arithmetic() {
    accepted(&with(
        "\
main = function (n: u64 = _, m: u64 = _, h: Option.Some(value = n) == Option.Some(value = m))
    -> natural(n) <= natural(m) {
    _
};
",
    ));
}

/// A hole of a function type stands under its parameters, so a parameter is
/// a hypothesis like any other and its constructors are read (`lang.md` 3,
/// 3.1).
#[test]
fn a_parameter_of_the_goal_is_read_by_its_constructors() {
    let out = with(
        "\
main = function (n: u64, m: u64) -> Unit {
    step: function (h: Option.Some(value = n) == Option.Some(value = m))
        -> natural(n) <= natural(m) = _;
    .Unit
};
",
    );
    accepted(&out);
}

/// `Integer` is read by 3.1: a quotient by a literal owes `NotZero(2)`, whose
/// parameter is an equation between two integers written with a
/// constructor, and the kernel reads the problem the checker read.
#[test]
fn an_equation_between_integers_is_left_to_decided_arithmetic() {
    accepted(&with(
        "\
main = function (x: i32) -> i32 {
    x / 2 + x % 2
};
",
    ));
}

/// A hypothesis between two erased arrays at `List(Content(T))` proves
/// nothing at `Array(T, n)`: the chain has the type of its steps.
#[test]
fn a_hypothesis_at_another_type_does_not_prove_the_goal() {
    let out = with(
        "\
main = function (T: Type = _, n: Natural = _, a: ghost Array(T, n) = _, b: ghost Array(T, n) = _,
                 same: Equal(a, b, T = List(Content(T)))) -> a == b {
    .Reflexivity
};
",
    );
    refused(&out, "LUS2001", "");
}
